module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Course API: construction and transfer

For designing geometric paths through a family stabilized by arbitrarily long
echo lengths, we state robustness in the absolute ultrapower style of
`Geometry.Gentle.Transfer`. We'll use this to transfer geometry through weakly
oscillatory vacuum approximations. See PRS I.E and III.A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Ultra Geometry Flight
open scoped Topology ContDiff

namespace Course

class API : Prop where
  /-- Any arena sheet is the canonical one. -/
  sheet_eq {g : Fabric} {b : Bool} {h : Sheet} {P ξ : ℝ} :
    h.Arena (shrink b g) P radius ξ → sheet g b = h

  /-- To identify a sheet in arenas it's enough to check a valid sheet located inside. -/
  sheet_eq_of_valid {g : Fabric} {n p : ℕ} (H : Basic n p g) {b : Bool} {h : Sheet} :
    h.Valid (shrink b g) → (∀ s x, h.r s x ≤ radius) → sheet g b = h

  poles_eq {g : Fabric} {n p : ℕ} (H : Basic n p g) {b : Bool} {q r : ℝ → V 3} :
    Poles g b p q r → src g b = q ∧ sink g b = r

  mono {g : Fabric} {n p m q : ℕ} :
    Course n p g → m ≤ n → 0 < q → p ∣ q → Course m q g
  bare_mono {g : Fabric} {n p m q : ℕ} :
    Bare n p g → m ≤ n → 0 < q → p ∣ q → Bare m q g

  robust {g : Fabric} {n p : ℕ} :
    Course n p g →
    ∃ ε > 0, ∀ g' : Fabric, cdGauge 5 (g' - g) ε → Echo p g' → Course n p g'
  bare_robust {g : Fabric} {n p : ℕ} :
    Bare n p g →
    ∃ ε > 0, ∀ g' : Fabric, cdGauge 5 (g' - g) ε → Echo p g' → Bare n p g'

  /-- Weak comparison transfers even across the chart transition.
  We do not require compatibility of ray corrections on the overlap. -/
  transfer {n : ℕ} {g : Fabric} {p : Hy ℕ} {f : Hy Fabric} (H : Course n 1 g)
      (ht : Ev (0 < p ∧ Echo p f ∧ IsCd 5 f ∧ ∀ b, Cyl.Base (face b f)))
      (hc : ∀ b, ∃ c : Hy Bichar.Corr,
        Ev (c.shift (Cyl.shift p) = c ∧ ∀ z, rad (sp z) < 0.14 → c.Regular 4 z) ∧
        ∀ k : Hy ℤ, Bichar.Weak uf (fun _ => Bichar.shift (Cyl.shift k) (shrink b f))
          (fun _ => c.shift (Cyl.shift k)) (shrink b g) {z | rad (sp z) < 0.14}) :
      Ev (Course n p f)

export API (sheet_eq mono robust transfer)

namespace Basic
export API (sheet_eq_of_valid poles_eq)
end Basic

namespace Bare
export API (bare_mono bare_robust)
end Bare

end Course

theorem Road.Good.reschedule [Course.API] {k : ℕ} {a : Road} (h : a.Good k)
    {S : Schedule} (hd : ∀ n, a.pitch n ∣ S.ticks n) :
    (a.reschedule S).Good k :=
  ⟨h.join, h.mem, h.cont, fun n t => (h.course n t).mono le_rfl (S.pos n) (hd n)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
