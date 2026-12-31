module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressBare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel

/-!
# Conveniences for linear vertices and prices
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open scoped ComplexConjugate

variable [Zoom]

/-- linear bundled. -/
def linearMap (Λ vol0 : KC) (g : Jet) : Jet →ₗ[KC] KM where
  toFun := linear Λ vol0 g
  map_add' h k := (EE.linDensity_linear ..).add h.1 h.2.1 h.2.2 k.1 k.2.1 k.2.2
  map_smul' c h := (EE.linDensity_linear ..).smul c h.1 h.2.1 h.2.2

lemma linearMap_apply (Λ vol0 : KC) (g h : Jet) :
    linearMap Λ vol0 g h = linear Λ vol0 g h := rfl

def flip (h : Jet) : Jet :=
  (h.1.map conj, (fun i => (h.2.1 i).map conj), fun i j => (h.2.2 i j).map conj)

lemma linear_conj (Λ vol0 : KC) (g h : Jet) :
    (linear Λ vol0 g h).map conj =
      linear (conj Λ) (conj vol0) (flip g) (flip h) := by
  have hm (φ : KC →+* KC) (A : KM) : (A.map φ)⁻¹ = A⁻¹.map φ := by
    rw [← φ.mapMatrix_apply, Matrix.inv_def, Matrix.inv_def, ← φ.map_det, ← φ.map_adjugate]
    ext i j : 1
    simp
  rw [linear, linear, EE.map_linDensity, ← hm]
  rfl

section
variable [Theory]

lemma linear_price {Λ vol0 : KC} {g h : Jet} {fee p r : ℝ}
    (hg : Ground fee p Λ vol0 g) (hh : Count p r h) :
    Price (r - 2 * p - 200 * fee) (linear Λ vol0 g h) := by
  rw [show (200 : ℝ) = (1 + 1) * 100 by norm_num]
  simpa [vertex_one _ _ hg.metric] using
    vertex_price hg (fun _ : Fin 1 => hh)

lemma linear_arc {Λ vol0 : K → KC} (hΛ : Arc Λ) (hv : Arc vol0)
    {g : K → Jet} (hg : Arc g) (hd : Arc fun x => (g x).1.det⁻¹)
    (hm : ∀ x ∈ delta, EE.IsMetric (g x).1)
    {h : K → Jet} (hh : Arc h) :
    Arc (fun x => linear (Λ x) (vol0 x) (g x) (h x)) :=
  have h' : Arc fun x (_ : Fin 1) => h x := fun _ => hh
  (vertex_arc hΛ hv hg hd h').congr (fun x hx => vertex_one _ _ (hm x hx) _)

lemma linear_liftsOn {A R : Type} [Reps A R] {U : Set A} {Λ vol0 : A → KC}
    (hΛ : LiftsOn Λ U) (hv : LiftsOn vol0 U)
    {g : A → Jet} (hg : LiftsOn g U) (hd : LiftsOn (fun x => (g x).1.det⁻¹) U)
    (hm : ∀ x ∈ U, EE.IsMetric (g x).1)
    {h : A → Jet} (hh : LiftsOn h U) :
    LiftsOn (fun x => linear (Λ x) (vol0 x) (g x) (h x)) U :=
  have h' : LiftsOn (fun x (_ : Fin 1) => h x) U := .pi (fun _ => hh)
  (vertex_liftsOn hΛ hv hg hd h').congr (fun x hx => vertex_one _ _ (hm x hx) _)

end

namespace Count
variable {p q r s : ℝ} {x y : Jet}

/-- Decrease zero-cost and/or increase derivative fee. -/
theorem weaken (hx : Count p r x) (hs : s ≤ r) (hq : p ≤ q) : Count q s x :=
  ⟨hx.zero.mono hs, hx.one.mono (sub_le_sub hs hq),
   hx.two.mono (sub_le_sub hs (mul_le_mul_of_nonneg_left hq (by norm_num)))⟩

theorem mono (hx : Count p r x) (hs : s ≤ r) : Count p s x := hx.weaken hs le_rfl

@[simp]
theorem nil : Count p r 0 := ⟨Price.zero, Price.zero, Price.zero⟩

theorem add (hx : Count p r x) (hy : Count p r y) : Count p r (x + y) :=
  ⟨hx.zero.add hy.zero, hx.one.add hy.one, hx.two.add hy.two⟩

theorem sub (hx : Count p r x) (hy : Count p r y) : Count p r (x - y) :=
  ⟨hx.zero.sub hy.zero, hx.one.sub hy.one, hx.two.sub hy.two⟩

theorem neg (hx : Count p r x) : Count p r (-x) :=
  ⟨hx.zero.neg, hx.one.neg, hx.two.neg⟩

theorem smul {c : KC} (hc : Price s c) (hx : Count p r x) : Count p (s + r) (c • x) := by
  constructor
  · exact hc.smul hx.zero
  · rw [add_sub_assoc]
    exact hc.smul hx.one
  · rw [add_sub_assoc]
    exact hc.smul hx.two

theorem smul_zero {c : KC} (hc : Price 0 c) (hx : Count p r x) : Count p r (c • x) := by
  simpa only [zero_add] using Count.smul hc hx

theorem sum {ι : Type*} {t : Finset ι} {f : ι → Jet} (hf : ∀ i ∈ t, Count p r (f i)) :
    Count p r (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .nil
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end Count

namespace Ground
variable {fee p q : ℝ} {Λ vol0 : KC} {g : Jet}

theorem weaken (hg : Ground fee p Λ vol0 g) (hq : p ≤ q) : Ground fee q Λ vol0 g :=
  ⟨hg.nonneg, hg.metric, hg.cosmo.mono (by linarith), hg.vol, hg.jet.weaken le_rfl hq, hg.inv⟩

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare
