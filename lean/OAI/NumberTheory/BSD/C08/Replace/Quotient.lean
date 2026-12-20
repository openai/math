module

public import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C03.Transport.Recover
import OAI.NumberTheory.BSD.C03.Interval

/-!
# Limits of quotients with recovering kernel

In replacement we'll identify a sequence of quotient kernels as representing
the kernel of a surjection in the target, with convergence of quotient masses.
Then we can lift this quotient arrow.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function Filter Topology

namespace OAI.NumberTheory.BSD.AC.Transport.Link

variable {I : Type*} {u : Ultrafilter I}
variable {A : I → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {P : Transport u A B}
variable {X Y : ∀ i, (A i).Bundle} {x y : B.Bundle}
variable (l : P.Link X x)
variable (f : ∀ i, X i ⟶ᵦ Y i) (g : x ⟶ᵦ y)

theorem quotient_link
    (hf : ∀ i, Surjective (f i).obj) (hg : Surjective g.obj)
    (r : l.Recover (fun i => (f i).fiber.ker) g.fiber.ker) :
    ∃ m : P.Link Y y, l.relHom m f g := by
  let e i := (f i).quotIso (r.all i) (hf i) rfl
  let E := g.quotIso r.good hg rfl
  refine ⟨(l.quot r).move e E, ?_⟩
  have h := ((l.quot r).rel_move e E).hom.comp (l.rel_proj r)
  have h' := h.congr (f₁ := f) (fun i => (f i).descend_proj _ le_rfl)
  have he : E.hom ∘ᵦ x.proj _ r.good = g := g.descend_proj _ le_rfl
  rwa [he] at h'

private theorem price {C : AC} {X Y : C.Bundle} (f : X ⟶ᵦ Y) (h : Surjective f.obj) :
    X.price f.fiber.ker = X.mass - Y.mass := by
  rw [f.mass_eq, Obj.Hom.range_eq_top.mpr h, C.dlen_top]
  exact (add_sub_cancel_right _ _).symm

/-- Suppose the kernel has the right generic limit, and quotient masses converge.
Then the quotient arrow passes to the limit. -/
theorem quotient_link_of_mass
    (hf : ∀ i, Surjective (f i).obj) (hg : Surjective g.obj)
    (r : l.fiber.relCut (fun i => (f i).fiber.ker) g.fiber.ker)
    (h : Tendsto (fun i => (Y i).mass) u (𝓝 y.mass)) :
    ∃ m : P.Link Y y, l.relHom m f g := by
  refine l.quotient_link f g hf hg ⟨fun i => (f i).good_ker, r, g.good_ker, ?_⟩
  rw [price g hg]
  exact (l.tendsto_mass.sub h).congr (fun i => (price (f i) (hf i)).symm)

end OAI.NumberTheory.BSD.AC.Transport.Link
