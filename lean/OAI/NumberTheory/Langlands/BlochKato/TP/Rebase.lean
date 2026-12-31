module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Epoch
public import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Along

/-!
# Changing the quiet convention along budget changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Budget

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable (B : Budget R U)

theorem along_quiet {V : Type} [AddCommGroup V] [Lattice V] [Module ℝ V]
    (f : V →ₗ[ℝ] U) (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) :
    (B.along f hf).quiet = B.quiet := by
  ext e
  rw [mem_quiet, along_box, map_zero]
  rfl

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

open Shape

theorem quiet_iff_ray (hc : B.Closed) (e : B.Trunc) :
    e ∈ B.quiet ↔ (∀ a, e.val ∈ B.ray .unit a) ∧ (∀ r : ℝ, 0 < r → B.Below r e.val) := by
  constructor
  · intro he
    refine ⟨fun a => ?_,he.2⟩
    simpa only [cone, flat_family] using (flat_regular hc).quiet_cone he a (0:ℝ)
  · rintro ⟨he,h⟩
    specialize he 0
    rw [ray_zero] at he
    exact ⟨he.2,h⟩

theorem shift_quiet (hc : B.Closed) (b : U) : (B.shift hc b).quiet = B.quiet := by
  ext e
  refine (quiet_iff_ray _ (B.shift_closed hc b) e).trans (Iff.trans ?_ (B.quiet_iff_ray hc e).symm)
  simp only [B.shift_ray hc]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h a
    specialize h (a - b)
    rw [add_sub_cancel] at h
    exact h
  · exact fun h _ => h _

end Budget

namespace Color

variable (E : Point) {R : Type} [CommRing R] [Module E.R R] [Label.Stage E R]
variable {Q Q' : Subring R} [Safe E Q] [Safe E Q']

def rebase (h : Q = Q') (G : Type) [AddCommGroup G] :
    Color Q G ≃ₗ[E.R] Color Q' G := by
  subst Q'
  exact .refl _ _

variable {G : Type} [AddCommGroup G]

theorem rebase_of (h : Q = Q') (x : Label R G) :
    rebase E h G (of Q x) = of Q' x := by subst Q'; rfl

theorem rebase_mem_part (h : Q = Q') (x : Color Q G) (A : Subring R) :
    rebase E h G x ∈ part Q' A G ↔ x ∈ part Q A G := by subst Q'; rfl

theorem rebase_map (h : Q = Q') {H : Type} [AddCommGroup H] (f : G →+ H) (x : Color Q G) :
    rebase E h H (map Q f x) = map Q' f (rebase E h G x) := by subst Q'; rfl

end Color
end OAI.NumberTheory.Langlands.BlochKato.TP
