module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.Moorings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Tally
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Missing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochGood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochSelmer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
import OAI.NumberTheory.BirchSwinnertonDyer.Independence

/-!
# Treasury: Bloch calculation

Read out the volume and fee formulas. Also verify the freedom of multiplier.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury

open Common P6.SampleSpec BSDSpec.Ports BSDSpec.Samples BSDSpec.Abelian BSDSpec.Ports.Treasury

set_option autoImplicit false
variable (A : AV ℚ)

section Costs

lemma delta (p : Nat.Primes) :
    (A.selEuler p : ℂ) =
      drop (ofCovariant A.euler) p 0 * drop tateEuler p 0 ^ A.spec.rank := by
  rw [tateEuler_eq, drop_ofCovariant, drop_ofCovariant]
  exact A.selEuler_eq _

lemma local_weight (C : Arithmetic A.spec) (p : Nat.Primes) (v : FinitePrime ℚ)
    (h : q v = p.val) :
    A.selLocal p = C.Y.tamagawa v * A.selEuler p := by
  have tam : C.Y.tamagawa v = A.spec.tamagawa v :=
    letI := (C.C.finite v).alg
    A.spec_isAV.stable.tamagawa v (C.C.finite v) _ (C.Y.finite v).special
  rw [tam, (prime_unique p v).mp h, A.spec_tamagawa]
  exact A.selLocal_eq p

variable [A.BlochSetup] [Finite A.Sha]

local notation "V" => A.G.cof

lemma bloch_punctured (C : Arithmetic A.spec)
    (real : realIndex A.spec = A.realComponents)
    (low : ∀ p, Low atlas (profile V) p (Nat.card A.MarkIdx))
    (cris : ∀ p, A.GoodAt (ratPlace p) → CrisDet atlas (profile V) p (A.selEuler p))
    {x : ∀ p, A.MarkIdx → (A.G.cof.localRep p).V.Z1}
    (hx : ∀ p i, (V).bub p (A.selBasis p i) = CRep.H1.mk (x p i)) :
    Punctured atlas (profile V) (blochBeta C A.blochMult) A.selLocal A.selEuler
      (fun p i => (A.marking i).z p) (fun p i g => x p i g) |A.perG.det| A.spec.GoodOutside
      (fun S => C.B * ‖gap (ofCovariant A.euler) S 0‖ * ‖gap tateEuler S 0‖ ^ A.spec.rank) := by
  rw [blochBeta, real, A.spec_isAV.stable.shaOrder, A.spec_shaOrder,
    A.spec_isAV.stable.dualTorsion, A.spec_dualTorsion,
    mul_comm _ (Nat.card A.Sha : ℚ), mul_div_assoc]
  let b : ℚ := Nat.card A.Sha * A.selBeta
  have bpos : 0 < b :=
    mul_pos (by exact_mod_cast (Nat.card_pos (α := A.Sha))) A.selBeta_pos
  have ix (S) : index b A.selLocal S = A.selIndex S := by
    funext p
    unfold index b
    rw [mul_assoc, A.selIndex_eq]
    rfl
  refine punctured (β := b) ⟨abs_pos.mpr A.det_perG_ne_zero, bpos,
    fun p => ⟨A.selLocal_pos p, A.selEuler_pos p⟩⟩ ?_ low ?_ ?_ ?_
  · intro p
    obtain ⟨S, hp, h⟩ := A.gSmall_ex p
    have st := A.strict_exponent hp h
    rw [← ix, index, Finset.prod_empty, mul_one] at st
    refine pieces (M := A.marking) (hp := hp) (f := A.gFlow) (h := h)
      (t := A.selBasis p) st (hx p) ?_ ?_
    · obtain ⟨W, g, m⟩ := (A.eventually_off_good.and (Filter.eventually_ge_atTop {p})).exists
      have k := A.buoyFee_g h g p (Finset.mem_insert_self _ _)
      have mp : p ∈ W := m (Finset.mem_singleton_self p)
      rw [Coeff.buoyFee, ite_eq_left rfl, ite_eq_left mp, Coeff.credit, ite_eq_left mp, zero_sub, neg_inj] at k
      exact k
    · intro q hq
      obtain ⟨W, g, m⟩ := (A.eventually_off_good.and (Filter.eventually_ge_atTop {q})).exists
      have mq : q ∈ W := m (Finset.mem_singleton_self q)
      have k := A.buoyFee_g h g q (Finset.mem_insert_of_mem mq)
      rw [Coeff.buoyFee, ite_eq_right hq, ite_eq_left mq, neg_inj] at k
      exact k
  · intro S hg p hp
    have g := (goodOutside_qq A S).mp hg p hp
    exact ⟨cris p g, by rw [A.selLocal_eq, g.tamagawa_eq_one, Nat.cast_one, one_mul]⟩
  · intro S
    rw [ix]
    exact A.finite_selIndex S
  · intro S hg
    rw [ix, A.tprod_selIndex, mul_comm, Arithmetic.B_eq A, tateEuler_eq, gap_ofCovariant,
      gap_ofCovariant]
    exact A.sel_factor_volume_good ((goodOutside_qq A S).mp hg)

open Common.Hodge CRep

/-- The Bloch volume readout on a frame — still with no reference to the
construction of the potentials. -/
lemma on_frame :
    ∃ f : Frame (arithmetic A) (AnchorImpl.betti A.G) (AnchorImpl.incl A) (AnchorImpl.proj A),
      f.m = A.blochMult ∧ Bloch atlas f := by
  obtain ⟨f, hp, hm, hl, hz⟩ := frame A
  choose x hx using fun p i => H1.mk_surjective ((V).bub p (A.selBasis p i))
  have he := bloch_punctured A (arithmetic A) (realIndex_eq A.toGS) (low_g A)
    (fun _ => crisDet_g A) (x := x) (fun p i => (hx p i).symm)
  refine ⟨f, hm, _, _, _, (fun p i g => x p i g), (isEuler_iff A _).mpr rfl,
    delta A, local_weight A _, ?_, ?_⟩
  · rw [hp, hm, hz]
    exact he
  · rw [hl]
    intro p i
    obtain ⟨d, hd⟩ := Tangent.mk_surjective (base p) _ (A.selBasis p i)
    refine ⟨_, _, P5.Libra.kummerTag_of A.G p (A.basisG i) d ?_ _ ?_⟩
    · rw [hd, AV.selBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
      exact A.G.lieBasisOver_apply _ _
    · exact (column_iff ..).mpr ⟨x p i, by rw [hd, hx], rfl⟩

end Costs

/-! ## Multipliers -/

section

open _root_.CategoryTheory CategoryTheory Extension

variable (D : Dual A.spec) (Q : Fin A.rank → D.D) (m : ℕ)

lemma push_iff {E : Extension A.spec (Fin A.rank)} (c : Chart A E) :
    (∀ i, E.Push (Pi.single i 1) (D.ext (m • Q i))) ↔
      c.q = m • (Dual.equiv A D ∘ Q) := by
  rw [funext_iff]
  refine forall_congr' fun i => (Extension.push_iff c (chart A _) _).trans ?_
  rw [← Dual.equiv_apply, map_nsmul]
  simp [Pi.single_apply, eq_comm]

lemma of_compact (E : Extension A.spec (Fin A.rank)) (h : CompactLifts E.p)
    {Q : Fin A.rank → A.dual.pts ℚ} (pos : 0 < m) (ev : Even m)
    (f : E.group ⟶ A.bloch (m • Q))
    (hf : f ≫ A.blochProj (m • Q) = proj A E) :
    A.IsBlochMult Q m := by
  obtain ⟨B, b, l, g⟩ := h
  have le (p : Nat.Primes) : B p ≤ E.group.boundedOver ℚ_[p] :=
    (E.group.bc (algebraMap ℚ ℚ_[p])).le_bounded (b p).1
  refine ⟨pos, ev, fun p x => ?_, fun x => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := l p x
    exact ⟨_, f.onPts_mem_boundedOver _ (le p hy), congr($(hf).onPts ℚ_[p] y)⟩
  · obtain ⟨y, rfl, hy⟩ := g x
    exact ⟨_, f.onPts_mem_allBounded ((E.group.mem_allBounded y).mpr
      (fun p => le p (hy p))), congr($(hf).onPts ℚ y)⟩

lemma multiplier_iff :
    Multiplier D Q m ↔ A.IsBlochMult (Dual.equiv A D ∘ Q) m := by
  constructor
  · rintro ⟨hp, he, E, h, k⟩
    obtain ⟨x, i, l, r⟩ := chart A E
    obtain rfl : x = _ := (push_iff A D Q m (E := E) ⟨x, i, l, r⟩).mp k
    exact of_compact A m E h hp he i.hom r
  · intro h
    exact ⟨h.pos, h.even, ofPoint A _, compactLifts A h,
      (push_iff A D Q m (selfChart A _)).mpr rfl⟩

end

variable [Finite A.Sha] (B : Basin)

open AnchorImpl

lemma flexible : Flexible (machine B) pantry (moorings B) atlas A.spec := by
  intro D Q P hQ hP
  obtain ⟨k, hk, hv⟩ := A.exists_isBlochMult (Dual.equiv A D ∘ Q)
  refine ⟨⟨k, hk, fun m hp hd => (multiplier_iff ..).mpr (hv m hp hd)⟩, fun m h => ?_⟩
  have hm := (multiplier_iff ..).mp h
  -- Promote the requested multiplier to a full Bloch setup
  choose l h₁ h₂ using fun i => hm.global_lift (P i)
  obtain ⟨arch⟩ := A.nonempty_archFrame _ hm.even l
  let s : A.BlochSetup :=
    ⟨P, _, hP, IsMWBasis.map hQ (Dual.equiv A D), m, hm, l, h₁, h₂, arch⟩
  refine ⟨A.G.spec, pantry_valid A.G, incl A, proj A, arithmetic A, ?_⟩
  rw [moorings_betti]
  obtain ⟨f, he, hb⟩ := on_frame A
  refine ⟨f, ?_, he, rfl, ?_, hb⟩
  · exact fun S hg p hp => A.G_goodAt ((goodOutside_qq A S).mp hg p hp)
  · intro i
    exact (Extension.same_iff (Extension.chart A _) (Extension.selfChart A
      (fun _ => Dual.equiv A D (Q i)))).mpr (Dual.equiv_apply ..)

public theorem bloch :
    (∃ (F : Arithmetic A.spec)
      (f : Frame F ((moorings B).betti _ (pantry.bloch_valid _ A.spec_isAV))
        ((moorings B).incl _ A.spec_isAV) ((moorings B).proj _ A.spec_isAV)),
      torsionOrder F.dual.D ∣ f.m ∧ Bloch atlas f) ∧
    Flexible (machine B) pantry (moorings B) atlas A.spec := by
  refine ⟨⟨arithmetic A, ?_⟩, flexible A B⟩
  rw [moorings_betti, moorings_incl, moorings_proj]
  obtain ⟨f, he, hb⟩ := on_frame A
  refine ⟨f, ?_, hb⟩
  rw [he]
  exact A.torsCount_dvd_default

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
