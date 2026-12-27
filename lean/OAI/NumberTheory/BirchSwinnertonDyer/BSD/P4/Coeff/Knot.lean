module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shower

/-!
# Contraction at rigid samples

Use a tuple y in the pool serving as the rational K¹ basis,
z in strict cocycles for the other block, and u (bubbled from
a tangent basis) for the local-condition basis.

Then (y,z) independent iff (u,ℓz) independent. For bases, the
weight calculation gives Mag(y,z) + thawIx(y,t) as a local
quantity: fee at p on (u,ℓz) plus fees away, less the usual
credit if p omitted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common Strict Strict.Ordinary _root_.CategoryTheory CategoryTheory

variable {V : Coeff} {p : Nat.Primes} {S : Finset Nat.Primes}
  (h : V.Small S p)

local notation "M" => V.repS h
local notation "X" => diagram (V.repS h)
local notation "L(" q ")" => MatRep.toCRep (V.atPrime q p)

lemma Rigid.two_iff (g : V.Rigid p) (hp : p ∈ S) :
    Finite ((X).Dh 2) ↔ V.Full p :=
  ((g.full_impl hp h).trans ((M).prRank hp).ok).symm

lemma Rigid.ph_length (g : V.Rigid p) :
    alog p ((X).Ph 2) = ∑ q ∈ S, alog p (L(q).H 2) := by
  have z (q : S) : Finite (((X).L q).homology 2) := g.finite_two q
  rw [alog_congr p ((X).finitePi 2).toEquiv, alog_pi]
  exact S.sum_attach (fun q => alog p (L(q).H 2))

lemma Rigid.thin (g : V.Rigid p) (hp : p ∈ S) :
    Finite ((X).Ph 2) ∧ Subsingleton ((X).Dh 3) := by
  have z (q : S) : Finite (((X).L q).homology 2) := g.finite_two q
  exact ⟨Finite.of_injective _ ((X).finitePi 2).injective,
    ((M).prRank hp).amp 3 (by decide) (by decide)⟩

open Function ZWeight
open Module hiding Finite Injective

variable (hp : p ∈ S)
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]
local notation "W" => MatRep.V (V.matRep p)
local notation "Z" => GalAbs ℚ → V.ι → ℚ_[p]
local notation "L" => V.localRep p
local notation "P" => CRep.H1 (MatRep.V (V.localRep p))
local notation "s" => sloop V h

variable {I J A : Type} [Finite I] [Finite J] [Finite A]
  {y : I → GalAbs ℚ → V.ι → ℚ_[p]}
  {z : A → GalAbs ℚ → V.ι → ℚ_[p]}

lemma Rigid.full (g : V.Rigid p) (f : V.Flow) (hf : V.Frost p) (h : V.Small S p) :
    V.Full p := by
  have hp := Finset.mem_insert_self p S
  have h' := h.mono (Finset.subset_insert p S)
  have : Finite ((V.sloop h').X.Ph 2) := (g.thin h' hp).1
  have := (f.frost_iff hp h').mp hf
  exact (g.two_iff h' hp).mp (V.sloop h').thin_strict

variable (V p)

lemma ell_exists :
    ∃ l : (Z) →ₗ[K] P, ∀ z : (W).Z1, l z = (W).restH1 (ratPlace p).loc (CRep.H1.mk z) := by
  let t : (W).cocycles →ₗ[K] P := ((W).restH1 (ratPlace p).loc).comp CRep.H1.mk
  obtain ⟨l, e⟩ := t.exists_extend
  exact ⟨l, fun z => DFunLike.congr_fun e z⟩

/-- Localization map, linearly extended (arbitrary off cocycles). -/
def ell : (Z) →ₗ[K] P := (V.ell_exists p).choose

lemma ell_apply (z : (W).Z1) :
    V.ell p z = (W).restH1 (ratPlace p).loc (CRep.H1.mk z) :=
  (V.ell_exists p).choose_spec z

variable {V p}

lemma Rigid.ell_mem (g : V.Rigid p) (x : Z) (hx : x ∈ V.sDrops p) :
    V.ell p x ∈ V.sheet p p ↔ x ∈ V.pool p := by
  let z : (W).Z1 := ⟨x, hx.1⟩
  rw [V.mem_pool, and_iff_right hx, V.mem_dwells]
  change V.ell p z ∈ _ ↔ _
  rw [ell_apply, CRep.restH1_mk]
  refine (V.mem_sponge p p ((W).restZ1 _ z)).symm.trans ?_
  refine ⟨fun he q => ?_, fun he => he p⟩
  by_cases e : q = p
  · subst q; exact he
  have := g.away e
  apply (V.mem_sponge p q ((W).restZ1 (ratPlace q).loc z)).mpr
  rw [show V.sheet p q = ⊤ from Subsingleton.elim ..]
  trivial

private lemma independ_at {D : Type} [AddCommGroup D] [Module K D]
    {E : Type} [AddCommGroup E] [Module K E]
    (v : D →ₗ[K] E) (S : Submodule K D) {b : I → D} {c : A → D}
    (hb : LinearIndependent K b) (hm : ∀ i, b i ∈ S)
    (hv : ∀ x ∈ S, v x = 0 ↔ x ∈ Submodule.span K (Set.range b)) (hc : ∀ i, c i ∈ S) :
    LinearIndependent K (Sum.elim b c) ↔ LinearIndependent K (v ∘ c) := by
  refine ⟨?_, independent_sum v hb (fun i =>
    (hv _ (hm i)).mpr (Submodule.subset_span (Set.mem_range_self i)))⟩
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A
  simp only [Fintype.linearIndependent_iff]
  intro li x hx j
  have hz : -(∑ j, x j • c j) ∈ S :=
    S.neg_mem (S.sum_mem fun j _ => S.smul_mem _ (hc j))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ((hv _ hz).mp (by
    rw [map_neg, map_sum, neg_eq_zero]
    simp only [map_smul]; exact hx))
  exact li (Sum.elim a x) (by simp [Fintype.sum_sum_type,ha]) (.inr j)

variable {u : J → (V.localRep p).V.H1}

omit [Finite I] in
lemma based_pool (b : Based p (V.boatInc p) y) (i) : y i ∈ V.pool p :=
  (V.span_boatInc p).le (b.spans i)

lemma Rigid.joint (g : V.Rigid p) (b : Based p (V.boatInc p) y)
    (a : Based p (V.raftInc p p) u) (hz : ∀ i, z i ∈ V.sDrops p) :
    LinearIndependent K (Sum.elim y z) ↔
      LinearIndependent K (Sum.elim u (V.ell p ∘ z)) := by
  let S := V.sheet p p
  refine (independ_at (S.mkQ.comp (V.ell p)) (V.sDrops p) b.indep
    (fun i => (based_pool b i).1) (fun x hx => ?_) hz).trans
    (independent_sum_iff S.mkQ a.indep ?_).symm
  · rw [b.span.trans (V.span_boatInc p)]
    exact (Submodule.Quotient.mk_eq_zero ..).trans (g.ell_mem x hx)
  · rw [Submodule.ker_mkQ]
    exact (a.span.trans (V.span_raftInc p p)).symm

/-! ### Aggregates -/

include hp in
private lemma relatives_cost (a : Nat.Primes → ℤ) :
    -a p + ∑ q : S, a q = ∑ q ∈ S.erase p, a q := by
  change -a p + ∑ q ∈ S.attach, a q = _
  rw [S.sum_attach a, ← Finset.add_sum_erase _ _ hp]
  abel

abbrev plank : (s).X.Dh 1 →ₛₗ[toK] (Z) :=
  (V.prLift h).comp (M).prEquiv.symm.toLinearMap

local notation "here" => (Subtype.mk p hp : S)

abbrev plankLoc : (s).X.Ph 1 →ₛₗ[toK] P :=
  focus (fin M) (c := here) (.refl ..) (L).zInc.H1

lemma plank_dp (x) : plankLoc h hp ((X).dp 1 x) = V.ell p (plank h x) := by
  obtain ⟨x, rfl⟩ := (M).prEquiv.surjective x
  change (L).zInc.H1 (fin M ((X).dp 1 ((M).prEquiv x)) here) =
    V.ell p (V.prLift h ((M).prEquiv.symm ((M).prEquiv x)))
  rw [← Plumb.gp_dg, fin_gp, CRep.Plan.pr_down, LinearEquiv.symm_apply_apply]
  let z : (W).Z1 := ⟨V.prLift h x, (V.mem_sDrops h x).1⟩
  change _ = V.ell p z
  rw [ell_apply, CRep.restH1_mk, CRep.restH1_mk]
  exact CRep.SHom.H1_mk (L).zInc _

private lemma relatives {Y : Nat.Primes → Type}
    [∀ q, AddCommGroup (Y q)] [∀ q, Module R (Y q)]
    {N : Type} [AddCommGroup N] [Module R N]
    (away : ∀ q, q ≠ p → Finite (Y q))
    (e : N ≃ₗ[R] ∀ q : S, Y q)
    {v : Y p →ₛₗ[toK] P} {w : N →ₛₗ[toK] P}
    (hw : ∀ x, w x = v (e x here)) (b : Based p v u) :
    Based p w u ∧
    weight p w u = weight p v u + ∑ q ∈ S.erase p, (alog p (Y q) : ℤ) := by
  let d q := (alog p (Y q) : ℤ)
  have ha : Around p (fun q : S => Y q) here (fun q => d q) :=
    ⟨fun q ne => ⟨away _ (fun h => ne (Subtype.ext h)), rfl⟩⟩
  have : w = focus e (c := here) (.refl ..) v := LinearMap.ext hw
  rw [this, ← relatives_cost hp d, ← add_assoc, ← sub_eq_add_neg]
  exact ha.weigh e (.refl ..) b

def toll (V : Coeff) (p : Nat.Primes) {I : Type} (u : I → (V.localRep p).V.H1) : ℤ :=
  weight p (V.localRep p).zInc.H1 u - alog p ((V.localRep p).toCRep.H 2)

private lemma Rigid.plank_loc (g : V.Rigid p) (b : Based p (L).zInc.H1 u) :
    Based p (plankLoc h hp) u ∧
    weight p (plankLoc h hp) u - alog p ((s).X.Ph 2) =
      V.toll p u + ∑ q ∈ S.erase p, V.feeAway p q := by
  obtain ⟨d, w⟩ := relatives hp (Y := fun q => L(q).H1)
    (fun _ ne => g.finite_away ne) (fin M) (w := plankLoc h hp) (fun _ => rfl) b
  refine ⟨d, ?_⟩
  change _ - (alog p ((X).Ph 2) : ℤ) = _
  rw [w, g.ph_length h, ← Finset.add_sum_erase _ _ hp, Nat.cast_add, Nat.cast_sum]
  simp only [feeAway, toll, Finset.sum_sub_distrib]
  change _ - _ = _ - (alog p (L(p).H 2) : ℤ) + _
  abel

private lemma plank_raft (a : Based p (V.raftInc p p) u) :
    Based p ((plankLoc h hp).comp (s).F.subtype) u ∧
    weight p ((plankLoc h hp).comp (s).F.subtype) u =
      weight p (V.raftInc p p) u + ∑ q ∈ S.erase p, (alog p (V.raft p q) : ℤ) :=
  relatives hp (Y := fun q => V.raft p q) (fun _ ne => V.finite_raft_of_ne ne)
    (V.bay h).spanIso (fun _ => rfl) a

private lemma across {N N' : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N']
    (e : N ≃ₗ[R] N') {v : N' →ₛₗ[toK] (Z)} (b : Based p v y) :
    Based p (v.comp e.toLinearMap) y ∧ weight p (v.comp e.toLinearMap) y = weight p v y := by
  simpa only [add_zero] using
    (Keel.bij (f := e.toLinearMap) e.bijective).weight_pull b

include hp in
private lemma Rigid.contracted (g : V.Rigid p) (f : V.Flow) (hf : V.Frost p)
    (b : Based p (V.boatInc p) y) (a : Based p (V.raftInc p p) u)
    (d : Based p (V.prLift h) (Sum.elim y z))
    (c : Based p (L).zInc.H1 (Sum.elim u (V.ell p ∘ z))) :
    V.Mag S p (Sum.elim y z) + V.trim p - weight p (V.boatInc p) y +
        weight p (V.raftInc p p) u + ∑ q ∈ S.erase p, (alog p (V.raft p q) : ℤ) =
      V.toll p (Sum.elim u (V.ell p ∘ z)) + ∑ q ∈ S.erase p, V.feeAway p q := by
  have : Finite ((s).X.Ph 2) := (g.thin h hp).1
  have := (f.frost_iff hp h).mp hf
  obtain ⟨by', wy⟩ :
      Based p ((plank h).comp ((s).kd 1)) y ∧
      weight p ((plank h).comp ((s).kd 1)) y = weight p (V.boatInc p) y :=
    across (f.sheer hp h) b
  obtain ⟨bd, wd⟩ :
      Based p (plank h) (Sum.elim y z) ∧
      weight p (plank h) (Sum.elim y z) = weight p (V.prLift h) (Sum.elim y z) :=
    across (M).prEquiv.symm d
  obtain ⟨bp, wp⟩ := g.plank_loc h hp c
  obtain ⟨bu, wu⟩ := plank_raft h hp a
  have k := (s).contraction (g.thin h hp).2 (V.ell p) (plank_dp h hp) by' bu bd bp
  rw [wy, wd, wu] at k
  rw [f.trim_eq hp h hf, ← alog_congr p (s).ckThree.toEquiv,
    V.Mag_eq_weight _ _ _ h, ← wp, ← k]
  change _ - (alog p ((s).X.Dh 2) : ℤ) + _ - _ + _ + _ = _
  abel

theorem Rigid.contraction (g : V.Rigid p) (h : V.Small (insert p S) p)
    (f : V.Flow) (hf : V.Frost p)
    (b : Based p (V.boatInc p) y) (t : Basis J K (V.tangent p))
    (hz : ∀ i, z i ∈ V.sDrops p)
    (c : Based p (L).zInc.H1 (Sum.elim (V.bub p ∘ t) (V.ell p ∘ z))) :
    V.Mag (insert p S) p (Sum.elim y z) + V.thawIx S p y t =
      V.toll p (Sum.elim (V.bub p ∘ t) (V.ell p ∘ z)) +
      ∑ q ∈ S.erase p, V.feeAway p q - (if p ∈ S then 0 else (V.crys p).valuation) := by
  have a := based_page (f.fixed p) t
  have ij : Nat.card I = Nat.card J := by
    rw [b.card, ← (V.pool_invertsP p).finrank, hf, finrank_eq_nat_card_basis t]
  have card : Nat.card (I ⊕ A) = Nat.card V.ι := by
    rw [Nat.card_sum, ij, ← Nat.card_sum, c.card,
      ← (L).zLattice.invertsP_H1.finrank]
    exact (g.local_rank p).trans (_root_.ite_eq_left rfl)
  have pS := Finset.mem_insert_self p S
  have d := g.based_impl pS h (g.full f hf h) card
    (by rintro (i|i); exact (based_pool b i).1; exact hz i)
    ((g.joint b a hz).mpr c.indep)
  have e := g.contracted h pS f hf b a d c
  rw [Finset.erase_insert_eq_erase] at e
  rw [thawIx, ← e]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
