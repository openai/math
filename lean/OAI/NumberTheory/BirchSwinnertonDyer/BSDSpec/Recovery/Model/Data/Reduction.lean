module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import Mathlib.Algebra.CharP.CharAndCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Newton
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting

/-!
# Count predictions from an abelian scheme

Away from an integer chosen so the equations extend.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open AlgebraicGeometry CategoryTheory Filter IsLocalRing
open BSD BSD.Common Abelian
open scoped nonZeroDivisors

open RingNet in
public theorem exists_loc_even {P : LocStage ℤ⁰ → Prop}
    (hP : ∀ᶠ i in atTop, P i) :
    ∃ (N : ℕ) (h : (N:ℤ) ∈ ℤ⁰), 0 < N ∧ Even N ∧ P ⟨N,h⟩ := by
  obtain ⟨i,h⟩ := eventually_atTop.mp hP
  have h0 := mem_nonZeroDivisors_iff_ne_zero.mp i.mem
  let N := 2*i.val.natAbs
  have hN : 0 < N := mul_pos (by decide) (Int.natAbs_pos.mpr h0)
  refine ⟨N, mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity), hN,
    even_two_mul _, h _ ?_⟩
  change i.val ∣ (N:ℤ)
  rw [show N = 2*i.val.natAbs from rfl, Nat.cast_mul]
  exact dvd_mul_of_dvd_right Int.dvd_natAbs_self _

variable {p N : ℕ}

lemma lifts (hp : p.Prime) (hn : ¬ p ∣ N)
    (R : Type) [CommRing R] [IsLocalRing R] (hR : Nat.card (ResidueField R) = p) :
    Nonempty (Localization.Away (N:ℤ) →+* R) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (ResidueField R) := (Nat.card_pos_iff.mp (hR.symm ▸ hp.pos)).2
  let := Fintype.ofFinite (ResidueField R)
  rw [Nat.card_eq_fintype_card] at hR
  have := charP_of_card_eq_prime hR
  refine ⟨IsLocalization.Away.lift (N : ℤ) (g := algebraMap ℤ R) ?_⟩
  rwa [map_natCast, ← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]

lemma extension (hp : p.Prime)
    {R : Type} [Field R] (hR : Nat.card R = p)
    {k : ℕ} {K : Type} [Field K] (hK : Nat.card K = p^k) :
    Finite K ∧ Nonempty (Algebra R K) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite R := (Nat.card_pos_iff.mp (hR.symm ▸ hp.pos)).2
  have : Finite K := (Nat.card_pos_iff.mp (hK.symm ▸ pow_pos hp.pos k)).2
  let := Fintype.ofFinite R
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hR hK
  have := charP_of_card_eq_prime_pow hK
  let f := (ZMod.castHom (dvd_refl p) K).comp
    (ZMod.ringEquivOfPrime R hp hR).symm.toRingHom
  exact ⟨inferInstance, ⟨f.toAlgebra⟩⟩

lemma proper_bc {R S : Type} [CommRing R] [CommRing S]
    (H : GS R) [IsProper H.scheme.hom] (f : R →+* S) : IsProper (H.bc f).scheme.hom :=
  MorphismProperty.of_isPullback (P := @IsProper) (H.space.isPullback_bc f)
    (inferInstanceAs (IsProper H.scheme.hom))

lemma local_count (M : Data) (T : Target) (v : FinitePrime ℚ) (L : FiniteLocal v)
    (hp : (q v).Prime)
    (G : GS (integers L.F)) [G.IsSmooth] [G.GeomConnected] [IsProper G.scheme.hom]
    (η : G.bc (algebraMap _ L.F) ≅ T.av.av.toGS.bc (algebraMap ℚ L.F))
    (hc : ∀ F : Type, ∀ [Field F] [Finite F] (f : integers L.F →+* F),
      (Nat.card (G.pt f) : ℚ) = M.count F) :
    (T.P (q v)).natDegree = 2*T.g ∧ M.Counted T (q v) := by
  let R : Type := integers L.F
  have hr : (G.spec.bc (residue R)).IsAV := by
    have := proper_bc G (residue R)
    exact AV.spec_isAV ⟨_, (G.bc (residue R)).isAV_of_proper⟩
  let m := G.spec.modelEquiv.symm G.model
  have hs : Smooth m.obj.hom := inferInstanceAs (Smooth G.scheme.hom)
  have hg : IsProper m.obj.hom := inferInstanceAs (IsProper G.scheme.hom)
  let f : (G.spec.bc (algebraMap _ L.F)).Hom (T.A.over L.F) :=
    (Points.homEquiv _ _).symm η.hom
  have hf : ∀ {S : Type} [CommRing S] (a : L.F →+* S), Function.Bijective (f.app a) :=
    (GS.isIso_iff_app η.hom).mp inferInstance
  have ct := T.av.counted
  have hP : toC (T.P (q v)) = T.A.euler v := congrFun T.D_eq v
  constructor
  · rw [← natDegree_toC, hP, T.g_eq]
    exact (ct.shape.good_iff _).mp ⟨L, G.spec, m, hs, hg, hr, f, hf⟩
  intro k hk K _ hK
  obtain ⟨_, ⟨_⟩⟩ := extension hp (ct.residueCard v L) hK
  have hcount : (T.A.count v k : ℚ) = M.count K := by
    rw [ct.goodCount v L G.spec m hs hg hr f hf hk K hK]
    exact hc K ((algebraMap (ResidueField R) K).comp (residue R))
  rw [← hcount, T.g_eq, eigen, hP, ← ct.formula v hk, Points.normalized]
  simp

public theorem of_abelian_scheme (M : Data) (T : Target) (N : ℕ) (hN : 0 < N)
    (ι : Localization.Away (N:ℤ) →+* ℚ)
    (H : GS (Localization.Away (N:ℤ))) [H.IsSmooth] [H.GeomConnected]
    [IsProper H.scheme.hom] (e : H.bc ι ≅ T.av.av.toGS)
    (hc : ∀ F : Type, ∀ [Field F] [Finite F] (f : Localization.Away (N:ℤ) →+* F),
      (Nat.card (H.pt f) : ℚ) = M.count F) :
    T.Bound N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → M.Counted T p := by
  suffices ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      (T.P p).natDegree = 2*T.g ∧ M.Counted T p from
    ⟨⟨hN, fun p hp hn => (this p hp hn).1⟩, fun p hp hn => (this p hp hn).2⟩
  intro p hp hn
  let w := ratPlace ⟨p,hp⟩
  let v : FinitePrime ℚ := w.toPrime
  have hq : q v = p := w.q_eq.symm
  obtain ⟨L⟩ : Nonempty (FiniteLocal v) :=
    ⟨⟨w.Completion, w.p, w.dense, w.norm_le_one_iff⟩⟩
  obtain ⟨φ⟩ := lifts hp hn (integers L.F) ((T.av.counted.residueCard v L).trans hq)
  have h : (algebraMap (integers L.F) L.F).comp φ = (algebraMap ℚ L.F).comp ι :=
    IsLocalization.ringHom_ext (Submonoid.powers (N:ℤ)) (Subsingleton.elim _ _)
  obtain ⟨η⟩ : Nonempty ((H.bc φ).bc (algebraMap _ L.F) ≅
      T.av.av.toGS.bc (algebraMap ℚ L.F)) := by
    change Nonempty (H.bc ((algebraMap _ L.F).comp φ) ≅ _)
    rw [h]
    exact ⟨(GS.baseChange _).mapIso e⟩
  have := proper_bc H φ
  rw [← hq]
  exact local_count M T v L (hq.symm ▸ hp) (H.bc φ) η
    (fun F _ _ f => hc F (f.comp φ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
