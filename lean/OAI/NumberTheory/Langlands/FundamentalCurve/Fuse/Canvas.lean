module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Premium
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Product


/-!
# The premium argument against model grades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

open Jet Function

variable {S M Q : Type*} [Lattice S] [BoundedOrder S] [Lattice M] [IsModularLattice M] [Lattice Q]

/-- A cut modelled on all thin grades. Two flag endpoints control support. -/
structure Canvas (C : Scale S M) (j : M) (model : TimeGroup Unit → M)
    (flag : Flag Unit S) (ends : Profile Unit) : Prop where
  thin : Approx C j model flag
  start : flag.D 0
  stop : flag.D ends
  top : flag.F 0 = ⊤
  bot : flag.F ends = ⊥
  zero : C.s ⊥ = 0

lemma Canvas.premium {C : Scale S M} {j model flag ends}
    (h : Canvas C j model flag ends)
    (L : Subrank Q) (q : M → Q)
    (sup : ∀ U V, q (U ⊔ V) = q U ⊔ q V)
    (proj : ∀ U, L (q U) = C.r.gap U j)
    (V : M) (m r : ℝ)
    (charge : ∀ z ∈ tsupport ends, C.Charge (fun X => C.R X ⊓ V) m (m-r) (model z)) :
    Premium C.s L m r (fun X => q (C.R X)) (q V) := by
  have mono : Monotone q := fun X Y le => sup_eq_right.mp (by rw [← sup, sup_eq_right.mpr le])
  intro X Y le
  refine le_trans ?_ (L.mono (sup_le_sup le_rfl (le_inf (mono inf_le_left) (mono inf_le_right))))
  rw [← sup, proj]
  have hh := h.thin.product (m := m) (r := m-r) (H := fun X => C.R X ⊓ V)
    h.start h.stop (Profile.nonneg _) h.top h.bot
    (fun _ _ k => inf_le_inf (C.mono k) le_rfl) (fun _ => inf_le_left)
    (by simpa using charge) le
  rwa [h.zero, sub_zero] at hh

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
