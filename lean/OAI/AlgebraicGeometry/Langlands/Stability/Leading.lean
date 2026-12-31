module

public import OAI.AlgebraicGeometry.Langlands.Stability.Same
import OAI.AlgebraicGeometry.Langlands.Stability.Fraction

/-! One-variable initial forms. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {K F : Type} [NormedField K] [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra K F]

lemma Lifts.inverse {x : F} {a : Res F} (h : Lifts x a) (ha : a ≠ 0) :
    Lifts x⁻¹ a⁻¹ := by
  have n := h.unit.mp ha
  obtain ⟨b,hb⟩ := lifts_of_mem (x := x⁻¹) (by simp [n])
  have e := h.mul hb
  rw [mul_inv_cancel₀ (show x ≠ 0 by rintro rfl; simp at n)] at e
  simpa [eq_inv_of_mul_eq_one_right (e.unique .one)] using hb

variable (K) in
def Leading (Z : Subfield (Res F)) (x : F) : Prop :=
  ∃ (c : K) (y : F) (a : Res F), c • y = x ∧ Lifts y a ∧ a ≠ 0 ∧ a ∈ Z

variable {Z : Subfield (Res F)} {x y : F}

namespace Leading

lemma base (c : K) : Leading K Z (algebraMap K F c) :=
  ⟨c,1,1,by simp [Algebra.smul_def],.one,one_ne_zero,Z.one_mem⟩

lemma mul (h : Leading K Z x) (g : Leading K Z y) : Leading K Z (x*y) := by
  obtain ⟨c,u,a,rfl,w,na,ha⟩ := h
  obtain ⟨d,v,b,rfl,w',nb,hb⟩ := g
  exact ⟨c*d,u*v,a*b,by simp only [Algebra.smul_def,map_mul]; ring,
    w.mul w', mul_ne_zero na nb, Z.mul_mem ha hb⟩

lemma inv (h : Leading K Z x) : Leading K Z x⁻¹ := by
  obtain ⟨c,u,a,rfl,w,na,ha⟩ := h
  exact ⟨c⁻¹,u⁻¹,a⁻¹,by simp [Algebra.smul_def,mul_comm],
    w.inverse na, inv_ne_zero na, Z.inv_mem ha⟩

lemma near (h : Leading K Z y) (e : ‖x - y‖ < ‖x‖) : Leading K Z x := by
  obtain ⟨c,u,a,rfl,w,na,ha⟩ := h
  rw [← nclose e, norm_smul, w.unit.mp na, mul_one] at e
  have hc := (norm_nonneg _).trans_lt e
  refine ⟨c,c⁻¹ • x,a,smul_inv_smul₀ (norm_pos_iff.mp hc) _,w.replace ?_,na,ha⟩
  rw [norm_sub_rev, ← mul_lt_mul_iff_right₀ hc, mul_one,← norm_smul, smul_sub,
    smul_inv_smul₀ (norm_pos_iff.mp hc)]
  exact e

lemma all [IsAlgClosed K] {x : F} (hd : Dense (K⟮x⟯ : Set F))
    (h : ∀ c, Leading K Z (x - algebraMap K F c)) (y : F) :
    Leading K Z y := by
  rcases eq_or_ne y 0 with rfl | hn
  · simpa using base (Z := Z) (0 : K)
  obtain ⟨z,hz,e⟩ := Metric.mem_closure_iff.mp (hd y) _ (norm_pos_iff.mpr hn)
  rw [dist_eq_norm] at e
  exact near (fractional (Leading K Z) base h (fun _ _ => mul) (fun _ => inv) hz) e

lemma value (h : ∀ x, Leading K Z x) : SameValue K F := by
  intro x
  obtain ⟨c,u,a,rfl,w,na,-⟩ := h x
  exact ⟨c,by rw [norm_smul,w.unit.mp na,mul_one]⟩

lemma residue (h : ∀ x, Leading K Z x)
    (sub : ∀ (c : K) b, Lifts (algebraMap K F c) b → b ∈ Z)
    (a : Res F) : a ∈ Z := by
  obtain ⟨x,hx⟩ := exists_lift a
  obtain ⟨c,u,b,rfl,w,nb,hb⟩ := h x
  rw [Algebra.smul_def] at hx
  have t := hx.le
  rw [norm_mul,w.unit.mp nb,mul_one] at t
  obtain ⟨s,hs⟩ := lifts_of_mem t
  rw [hx.unique (hs.mul w)]
  exact Z.mul_mem (sub _ _ hs) hb

def Round (K : Type) [NormedField K] [NormedAlgebra K F] (x : F) : Prop :=
  ‖x‖ = 1 ∧ ∀ c, 1 ≤ ‖x - algebraMap K F c‖

lemma round [IsAlgClosed K] (g : Round K x)
    (hd : Dense (K⟮x⟯ : Set F))
    (sub : ∀ (c : K) b, Lifts (algebraMap K F c) b → b ∈ Z)
    {a : Res F} (hx : Lifts x a) (ha : a ∈ Z) (y : F) : Leading K Z y := by
  refine all hd (fun c => ?_) _
  by_cases h : ‖algebraMap K F c‖ ≤ 1
  · obtain ⟨b,hb⟩ := lifts_of_mem h
    have t := hx.sub hb
    exact ⟨1,_,_,one_smul ..,t,t.unit.mpr (le_antisymm t.le (g.2 c)),
      Z.sub_mem ha (sub _ _ hb)⟩
  · apply near (base (-c))
    rw [map_neg,sub_neg_eq_add, sub_add_cancel, g.1]
    refine lt_of_not_ge fun hz => h ?_
    exact sub_sub_cancel x (algebraMap K F c) ▸ nsub g.1.le hz
end Leading

lemma immediate_of_dense [IsUltrametricDist K] [IsAlgClosed K] (hd : Dense (K⟮x⟯ : Set F))
    (g : ∀ c, ∃ d, ‖x - algebraMap K F d‖ < ‖x - algebraMap K F c‖) :
    Immediate K F := by
  let Z := (⊥ : IntermediateField (Res K) (Res F)).toSubfield
  have w : ∀ x, Leading K Z x := by
    apply Leading.all hd
    intro c
    obtain ⟨d,e⟩ := g c
    exact Leading.near (Leading.base (d-c)) (by rwa [map_sub,sub_sub_sub_cancel_right])
  apply immediate (Leading.value w)
  rw [sameRes_iff]
  have sub (c : K) b (hb : Lifts (algebraMap K F c) b) : b ∈ Z :=
    (hb.mem_bot K).mpr ⟨c,by simp⟩
  intro a
  exact Leading.residue w sub a

end OAI.AlgebraicGeometry.Langlands.Stability
