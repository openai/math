module

public import OAI.NumberTheory.BSD.C08.KernelDefs
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.C08.Diag.Profile
public import OAI.NumberTheory.BSD.C08.Diag.Cost
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Kernel diagonals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Kernel

open ShaFiniteness Stage Obj HeckeWeil.AR AC

variable {A : AC} [A.Tensor] {G : PhaseGroup}
variable (T : Kernel A G) (w : ℝ) (S : Kernel A G) (v : ℝ)

def diag (P : Profile G) : (T.tape w ⊗ᵦ S.tape v).Cut :=
  ⨅ F, ⨅ H, ⨅ (_ : P.Rect F H), Cut.cross (T.K w F) (S.K v H)

variable {T w S v} {P F H : Profile G}

theorem le_diag_iff {X : (T.tape w ⊗ᵦ S.tape v).Cut} :
    X ≤ T.diag w S v P ↔ ∀ F H, P.Rect F H → X ≤ Cut.cross (T.K w F) (S.K v H) := by
  simp only [diag, le_iInf_iff]

theorem diag_le (h : P.Rect F H) :
    T.diag w S v P ≤ Cut.cross (T.K w F) (S.K v H) :=
  le_diag_iff.mp le_rfl _ _ h

theorem diag_anti : Antitone (T.diag w S v) :=
  fun _ _ h => le_diag_iff.mpr fun _ _ r => diag_le (r.mono h le_rfl le_rfl)

section
variable (T w S v)

private theorem braid_le (P : Profile G) :
    ((T.tape w).fiber.braid (S.tape v).fiber).hom.map (T.diag w S v P) ≤
      S.diag v T w (star P) := by
  refine le_diag_iff.mpr fun F H r => ?_
  have r' : P.Rect H F := by simpa using r.star
  rw [← map_braid_cross]
  exact Hom.map_mono _ (diag_le r')

theorem diag_braid (P : Profile G) :
    ((T.tape w).fiber.braid (S.tape v).fiber).hom.map (T.diag w S v P) =
      S.diag v T w (star P) := by
  apply le_antisymm (braid_le ..)
  have e := ((T.tape w).fiber.braid (S.tape v).fiber).hom.map_mono
    (S.braid_le v T w (star P))
  rwa [← Hom.comp_map, braid_braid, Hom.id_map, star_star] at e

theorem len_diag_star (P : Profile G) :
    len (T.diag w S v (star P)) = len (S.diag v T w P) := by
  rw [← S.diag_braid]
  exact Hom.len_map_of_injective (Iso.bijective _).1 _

end

variable (T)

open Classical in
/-- Cost via two-vertex volume.

Width order for `loss P w v`: `w` is width at target (incoming mass
`P.mass`); `v` is width at source.
-/
def cost : Cost G where
  loss Q w v :=
    if Q.Lsc then
      max (w - Q.mass) 0 * max (v - Q.comass) 0 - len (T.diag v T w Q) / T.rho^2
    else 0

theorem loss_eq_diag (h : P.Lsc) (w v : ℝ) :
    T.cost.loss P w v =
      max (w - P.mass) 0 * max (v - P.comass) 0 - len (T.diag v T w P) / T.rho^2 := by
  simp [cost, h]

theorem loss_star (h : P.Lsc) (w v : ℝ) :
    T.cost.loss (star P) w v = T.cost.loss P v w := by
  rw [loss_eq_diag T h.star, loss_eq_diag T h, len_diag_star]
  simp only [Profile.mass_star, Profile.comass_star, mul_comm]

end OAI.NumberTheory.BSD.Kernel

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage Obj HeckeWeil.AR AC

namespace Profile.Inside

variable {G : PhaseGroup} {P Q : Profile G}

def threshold (i : Q.Inside P) : ℝ :=
  min i.rect.choose i.rect_cross.choose

theorem threshold_pos (i : Q.Inside P) : 0 < i.threshold :=
  lt_min i.rect.choose_spec.1 i.rect_cross.choose_spec.1

theorem threshold_rect (i : Q.Inside P) {F : Profile G} {z} (t : F.Thin z i.threshold) :
    P.Rect F (Q.tr z) :=
  i.rect.choose_spec.2 (t.mono (min_le_left ..))

end Profile.Inside

namespace Kernel

theorem diag_le_of_thin {A : AC} [A.Tensor] {G : PhaseGroup} {T S : Kernel A G}
    {w v : ℝ} {P Q F : Profile G} {z} (i : Q.Inside P) (t : F.Thin z i.threshold) :
    T.diag w S v P ≤ (T.K w F).cross (S.K v (Q.tr z)) :=
  diag_le (i.threshold_rect t)

end Kernel

end OAI.NumberTheory.BSD
