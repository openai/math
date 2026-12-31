module

public import OAI.AlgebraicGeometry.Langlands.Betti.Opposed
public import Mathlib.LinearAlgebra.Trace

/-!
# Linear traces over sectors
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

variable {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]


lemma trace_project (p : Module.End ℂ V) (S : Submodule ℂ V)
    (mem : ∀ x, p x ∈ S) (fix : ∀ x ∈ S, p x = x)
    (f : Module.End ℂ V) (g : Module.End ℂ S)
    (h : ∀ x : S, f x = g x) :
    LinearMap.trace ℂ V (f ∘ₗ p) = LinearMap.trace ℂ S g := by
  let q := p.codRestrict S mem
  rw [show f ∘ₗ p = (f ∘ₗ S.subtype) ∘ₗ q from rfl, LinearMap.trace_comp_comm']
  congr 1
  exact LinearMap.ext fun x => Subtype.ext (show p (f x) = _ from by rw [h, fix _ (g x).property])

lemma trace_project_id (p : Module.End ℂ V) (S : Submodule ℂ V)
    (mem : ∀ x, p x ∈ S) (fix : ∀ x ∈ S, p x = x) :
    LinearMap.trace ℂ V p = Module.finrank ℂ S :=
  (trace_project p S mem fix .id .id fun _ => rfl).trans (LinearMap.trace_id ..)

namespace Opposed

variable {F G : ℤ → Submodule ℂ V} (h : Opposed k F G)

lemma trace_band (f : Module.End ℂ V) (hf : ∀ a x, x ∈ F a → f x ∈ F a) (a) :
    let val a := LinearMap.trace ℂ (F a) (f.restrict (fun {x} => hf a x))
    LinearMap.trace ℂ V (f ∘ₗ h.colors.p a) = val a - val (a+1) := by
  intro val
  have e b : LinearMap.trace ℂ V (f ∘ₗ h.cut b) = val b :=
    trace_project _ _ (h.cut_mem b) (fun _ => h.cut_left) _ _ (fun _ => rfl)
  rw [← e, ← e, ← map_sub]
  rw [← LinearMap.comp_sub]
  rfl


end Opposed

namespace Colors

variable (C : Colors k V)

lemma trace_p (a) :
    LinearMap.trace ℂ V (C.p a) = Module.finrank ℂ (C.sector a) :=
  trace_project_id _ _ (C.p_mem a) (fun _ => C.fix)

lemma trace_scale (d : ℤ → ℂ) :
    LinearMap.trace ℂ V (C.scale d) =
    ∑ a ∈ Finset.Icc 0 (k:ℤ), d a * Module.finrank ℂ (C.sector a) := by
  simp [scale, C.trace_p]

lemma trace_swap_piece (f : Module.End ℂ V) (a b)
    (hf : ∀ x, x ∈ C.sector a → f x ∈ C.sector b) (h : a ≠ b) :
    LinearMap.trace ℂ V (f ∘ₗ C.p a) = 0 := by
  rw [show f ∘ₗ C.p a = C.p b ∘ₗ (f ∘ₗ C.p a) from
    LinearMap.ext fun _ => (C.fix (hf _ (C.p_mem _ _))).symm,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    show C.p a ∘ₗ C.p b = 0 from LinearMap.ext fun _ =>
      (C.orth _ _ _).trans (ite_eq_right h)]
  simp

omit [FiniteDimensional ℂ V] in
lemma trace_eq_of_sectors (f g : Module.End ℂ V)
    (h : ∀ a, LinearMap.trace ℂ V (f ∘ₗ C.p a) = LinearMap.trace ℂ V (g ∘ₗ C.p a)) :
    LinearMap.trace ℂ V f = LinearMap.trace ℂ V g := by
  have e (u : Module.End ℂ V) : u = ∑ a ∈ Finset.Icc 0 (k:ℤ), u ∘ₗ C.p a := by
    ext x
    simp [LinearMap.sum_apply, ← map_sum, C.total]
  rw [e f,e g,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun a _ => h a)

end Colors
end OAI.AlgebraicGeometry.Langlands.Betti
