module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloTower

/-!
# Fields and levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open P2

variable {K F : Level} {E M : IntermediateField ℚ Qbar}

lemma fixing_le : E.fixingSubgroup ≤ M.fixingSubgroup ↔ M ≤ E := by
  rw [← IntermediateField.le_iff_le, InfiniteGalois.fixedField_fixingSubgroup]

lemma gal_le : Gal F ≤ Gal K ↔ K ≤ F := fixing_le

lemma mem_field_iff {x : Qbar} : x ∈ E ↔ ∀ σ ∈ E.fixingSubgroup, σ x = x := by
  rw [← IntermediateField.mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]

namespace Gal

variable (K)

lemma index : (Gal K).index = K.degree :=
  K.toIntermediateField.finrank_eq_fixingSubgroup_index.symm

lemma normal : (Gal K).Normal := inferInstance
lemma isOpen : IsOpen (Gal K : Set GQ) := K.toIntermediateField.fixingSubgroup_isOpen

lemma conj_mem {σ : GQ} (h : σ ∈ Gal K) (τ : GQ) :
    τ * σ * τ⁻¹ ∈ Gal K :=
  (normal K).conj_mem _ h _

def conj (τ : GQ) : Gal K →* Gal K :=
  ((MulAut.conj τ).toMonoidHom.comp (Gal K).subtype).codRestrict _ fun x =>
    conj_mem K x.2 _

lemma conj_mul (g h : GQ) (x : Gal K) :
    conj K (g*h) x = conj K g (conj K h x) := by
  apply Subtype.ext
  change g*h*x.val* _ = g*(h*x.val*h⁻¹)*g⁻¹
  simp [mul_assoc]

lemma exists_core (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) (hle : H ≤ Gal K) :
    ∃ L : Level, K ≤ L ∧ Gal L = H.normalCore := by
  have op : IsOpen (H.normalCore : Set GQ) := by
    have := H.quotient_finite_of_isOpen hH
    let hfin : H.FiniteIndex := ⟨Nat.card_pos (α := GQ ⧸ H) |>.ne'⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (H.normalCore_isClosed (H.isClosed_of_isOpen hH))
  have h := H.normalCore_le.trans hle
  obtain ⟨L, hL⟩ := K.exists_level_above H.normalCore op
    (h.trans K.fixing_eq_ker.le)
  rw [← L.fixing_eq_ker] at hL
  exact ⟨L, gal_le.mp (hL.le.trans h), hL⟩

/-- Pass to the normal closure of the field cut out by an action.
Its degree over the base level is controlled by the target size
and the (usually much smaller!) number of conjugates. -/
lemma action {G : Type*} [Group G] [Finite G] (f : Gal F →* G)
    (hf : IsOpen (f.ker : Set (Gal F)))
    (hn : ∀ τ ∈ Gal K, ∀ σ ∈ f.ker, conj F τ σ ∈ f.ker) :
    ∃ L : Level, F ≤ L ∧ L.degree ∣ (Nat.card G) ^ K.degree * F.degree ∧
      (∀ σ : Gal F, σ.val ∈ Gal L ↔ ∀ τ, f (conj F τ σ) = 1) ∧
      (∀ σ : Gal F, σ.val ∈ Gal L → f σ = 1) := by
  obtain ⟨L, hle, hL⟩ := exists_core F (f.ker.map (Gal F).subtype)
    ((isOpen F).isOpenMap_subtype_val _ hf) (Subgroup.map_subtype_le _)
  have hc (σ : Gal F) : σ.val ∈ Gal L ↔ ∀ τ, f (conj F τ σ) = 1 := by
    rw [hL]
    constructor
    · intro h τ
      obtain ⟨x, hx, e⟩ := h τ
      rw [← show x = conj F τ σ from Subtype.ext e]
      exact hx
    · intro h τ
      exact ⟨_, h τ, rfl⟩
  refine ⟨L, hle, ?_, hc, ?_⟩; swap
  · intro σ hσ
    have h : conj F 1 σ = σ := Subtype.ext (by change 1*σ.val*_ = _; simp)
    simpa only [h] using (hc σ).mp hσ 1
  choose s hs using K.surjective_res
  let g : Gal F →* (K.G → G) := MonoidHom.pi fun i => f.comp (conj F (s i))
  have : g.ker.map (Gal F).subtype ≤ Gal L := by
    rintro _ ⟨σ, hσ, rfl⟩
    apply (hc σ).mpr
    intro τ
    have ha : τ * (s (K.res τ))⁻¹ ∈ Gal K := by
      rw [mem_gal_iff, map_mul, map_inv, hs, mul_inv_cancel]
    have hb : conj F (s (K.res τ)) σ ∈ f.ker := congrFun (show g σ = 1 from hσ) (K.res τ)
    have hh := hn _ ha _ hb
    rw [← conj_mul, inv_mul_cancel_right] at hh
    exact hh
  rw [← index L]
  apply (Subgroup.index_dvd_of_le this).trans
  rw [Subgroup.index_map_subtype, index F, Subgroup.index_ker, ← K.card_G, ← Nat.card_fun]
  exact mul_dvd_mul (Subgroup.card_subgroup_dvd_card _) (dvd_refl _)

end Gal

open IntermediateField

lemma exists_ge_level (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E] :
    ∃ L : Level, E ≤ L.toIntermediateField := by
  obtain ⟨K⟩ : Nonempty Level := inferInstance
  obtain ⟨L, _, h⟩ := Gal.exists_core K (E.fixingSubgroup ⊓ Gal K)
    (E.fixingSubgroup_isOpen.inter (Gal.isOpen K)) inf_le_right
  exact ⟨L, fixing_le.mp (h.le.trans (Subgroup.normalCore_le _ |>.trans inf_le_left))⟩

lemma finrank_eq_relIndex (h : E ≤ M) :
    Module.finrank ℚ M = Module.finrank ℚ E * M.fixingSubgroup.relIndex E.fixingSubgroup := by
  rw [finrank_eq_fixingSubgroup_index, finrank_eq_fixingSubgroup_index, mul_comm,
    Subgroup.relIndex_mul_index (fixing_le.mpr h)]

lemma degree_bound [FiniteDimensional ℚ E] (h : E ≤ M)
    {α : Type*} [Finite α] (f : E.fixingSubgroup → α)
    (hf : ∀ σ τ, f σ = f τ → (σ.val)⁻¹ * τ.val ∈ M.fixingSubgroup) :
    FiniteDimensional ℚ M ∧ Module.finrank ℚ M ≤ Module.finrank ℚ E * Nat.card α := by
  let H := M.fixingSubgroup.subgroupOf E.fixingSubgroup
  let g (x : E.fixingSubgroup ⧸ H) := f x.out
  have hg : Function.Injective g := by
    intro x y e
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact QuotientGroup.eq.mpr (hf _ _ e)
  have := Finite.of_injective g hg
  constructor
  · apply FiniteDimensional.of_finrank_pos
    rw [finrank_eq_relIndex h]
    exact mul_pos Module.finrank_pos (Nat.card_pos (α := E.fixingSubgroup ⧸ H))
  · rw [finrank_eq_relIndex h]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg)

/-- Extend by adjoining a tuple. -/
def adjoinTuple (E : IntermediateField ℚ Qbar) {ι : Type*} (x : ι → Qbar) :
    IntermediateField ℚ Qbar :=
  E ⊔ adjoin ℚ (Set.range x)

namespace adjoinTuple

variable {ι : Type*} {x : ι → Qbar}

lemma le_iff : adjoinTuple E x ≤ M ↔ E ≤ M ∧ ∀ i, x i ∈ M := by
  rw [adjoinTuple, sup_le_iff, adjoin_le_iff, Set.range_subset_iff]
  rfl

lemma le : E ≤ adjoinTuple E x := le_sup_left

lemma mem (i : ι) : x i ∈ adjoinTuple E x := (le_iff.mp le_rfl).2 i

lemma fixing {σ : GQ} : σ ∈ (adjoinTuple E x).fixingSubgroup ↔
    σ ∈ E.fixingSubgroup ∧ ∀ i, σ (x i) = x i := by
  rw [adjoinTuple, fixingSubgroup_sup, Subgroup.mem_inf, IntermediateField.mem_fixingSubgroup_iff (adjoin _ _)]
  refine and_congr_right fun _ => ⟨fun h i => h _ (subset_adjoin _ _ ⟨_, rfl⟩), fun h y hy => ?_⟩
  induction hy using adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact h i
  | algebraMap => exact σ.commutes _
  | add => rw [map_add]; congr 1
  | mul => rw [map_mul]; congr 1
  | inv => rw [map_inv₀]; congr 1

instance finite [FiniteDimensional ℚ E] [Finite ι] : FiniteDimensional ℚ (adjoinTuple E x) := by
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  unfold adjoinTuple
  infer_instance

end adjoinTuple

section

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X]

lemma equivariant_choice (a : G → Y → Y)
    (am : ∀ g h y, a (g*h) y = a g (a h y))
    (P : X → Y → Prop) (ap : ∀ x y, P x y → ∀ g, P (g • x) (a g y))
    (hp : ∀ x, ∃ y, P x y ∧ ∀ g : G, g • x = x → a g y = y) :
    ∃ f : X → Y, (∀ x, P x (f x)) ∧ ∀ (g : G) x, f (g • x) = a g (f x) := by
  let q := Quotient.mk (MulAction.orbitRel G X)
  have h (x : X) : ∃ g : G, g • (q x).out = x :=
    Quotient.exact (s := MulAction.orbitRel G X) (Quotient.out_eq (q x)).symm
  choose g hg using h
  choose y hy hf using hp
  refine ⟨fun x => a (g x) (y (q x).out), ?_, ?_⟩
  · intro x
    simpa only [hg] using ap _ _ (hy (q x).out) (g x)
  intro b x
  have e : q (b • x) = q x := Quotient.sound ⟨_, rfl⟩
  have h' : (g (b • x)) • (q x).out = b • x := by rw [← e, hg]
  dsimp only
  rw [e, ← am]
  convert congrArg (a (g (b • x))) (hf (q x).out ((g (b • x))⁻¹ * (b * g x)) (by
    rw [mul_smul, mul_smul, hg, inv_smul_eq_iff, h'])).symm using 1
  rw [← am, mul_inv_cancel_left]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
