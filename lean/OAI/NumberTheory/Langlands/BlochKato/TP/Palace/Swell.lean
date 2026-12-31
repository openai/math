module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Tuning
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real

/-!
# Swell

Simple predicate of how coefficients mix ambient cloud vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open scoped NNReal Pointwise

variable {E : Point}
  {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  (A : ACloud E X) (B : ACloud E Y)
  {I J : Type} [Fintype I] [Fintype J] (M : Matrix J I ℝ)

attribute [local instance] ACloud.real

/-- Coefficient matrix M acting through the real structure. -/
def Swell (x : I → X) (y : J → X) : Prop :=
  ∃ v : I → A.tame, x = (fun i ↦ (v i).val) ∧ y = (fun j ↦ (mix M v j).val)

abbrev lyre (I : Type) [Fintype I] := ACloud.pi (fun _ : I ↦ A)

def swellT : (lyre A I).tame →ₗ[E.R] (lyre A J).tame where
  toFun x := (ACloud.piFinite _).symm (mix M (ACloud.piFinite _ x))
  map_add' x y := by rw [map_add, mix_add, map_add]
  map_smul' r x := by
    rw [map_smul, mix_smul (fun a _ _ ↦ map_smul (A.action a) _ _), map_smul, RingHom.id_apply]

lemma swellT_spec (v : (lyre A I).tame) : Swell A M v (swellT A M v) :=
  ⟨ACloud.piFinite _ v, rfl, rfl⟩

lemma swell_iff (x : I → X) (y : J → X) :
    Swell A M x y ↔ ∃ v : (lyre A I).tame, x = v ∧ y = swellT A M v := by
  constructor
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨(ACloud.piFinite _).symm v, rfl, rfl⟩
  · rintro ⟨v, rfl, rfl⟩; exact swellT_spec ..

lemma swell_zero : Swell A M 0 0 :=
  (swell_iff ..).mpr ⟨0, rfl, by rw [map_zero]; rfl⟩

/-- Size multiplier bounding the effect of M uniformly. -/
def accent : ℝ≥0 := 1 + ∑ j, ∑ i, (|M j i|).toNNReal

lemma accent_pos : 0 < accent M := lt_of_lt_of_le zero_lt_one le_self_add

variable {A M} {x : I → X} {y : J → X}

lemma Swell.tame (h : Swell A M x y) : x ∈ (lyre A I).tame ∧ y ∈ (lyre A J).tame := by
  obtain ⟨_, rfl, rfl⟩ := (swell_iff ..).mp h
  exact ⟨Subtype.property _, Subtype.property _⟩

omit [Fintype J] in
lemma Swell.unique (h : Swell A M x y) {z} (g : Swell A M x z) : y = z := by
  obtain ⟨v, rfl, rfl⟩ := h
  obtain ⟨w, e, rfl⟩ := g
  rw [show v = w from funext fun i ↦ Subtype.ext (congrFun e i)]

lemma Swell.smul (h : Swell A M x y) (r : E.R) : Swell A M (r • x) (r • y) := by
  obtain ⟨v, rfl, rfl⟩ := (swell_iff ..).mp h
  exact (swell_iff ..).mpr ⟨r • v, rfl, by rw [map_smul]; rfl⟩

omit [Fintype J] in
lemma Swell.map (h : Swell A M x y) (f : X →ₗ[E.R] Y)
    (hf : ∀ v ∈ A.tame, f v ∈ B.tame) :
    Swell B M (f ∘ x) (f ∘ y) := by
  let g : A.tame →ₗ[E.R] B.tame := f.restrict (fun v hv ↦ hf v hv)
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨g ∘ v, rfl, by rw [mix_map g (A.map_act _ g)]; rfl⟩

lemma Swell.ball (h : Swell A M x y) {r : ℝ≥0} (hx : x ∈ (lyre A I).ball r) :
    y ∈ (lyre A J).ball (accent M * r) := by
  obtain ⟨v, rfl, rfl⟩ := h
  intro j
  have le : ∑ i, (|M j i|).toNNReal ≤ accent M :=
    le_trans (Finset.single_le_sum (f := fun k ↦ ∑ i, (|M k i|).toNNReal)
      (fun _ _ ↦ bot_le) (Finset.mem_univ j)) le_add_self
  apply A.mono (mul_le_mul_left le r)
  change (mix M v j).val ∈ _
  rw [Finset.sum_mul, mix, AddSubmonoidClass.coe_finsetSum]
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact A.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact A.add (A.act_mem (Real.le_coe_toNNReal _) (hx i)) ih

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
