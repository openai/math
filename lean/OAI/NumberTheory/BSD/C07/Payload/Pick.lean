module

public import OAI.NumberTheory.BSD.C07.Pair.SplitAction
public import OAI.NumberTheory.BSD.C07.Payload.BoardMask

/-!
# Splitting to a single horizontal

A specialization of `Board.split` using one axis, and with
spectator and main widths named independently of the width vector.
This makes it easier to apply with changing widths.

* Splitting of a (masked) diagonal.
* Naturality in vertical and horizontal actions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open OrderDual

namespace OAI.NumberTheory.BSD.C07

open AC Bundle

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η]

namespace Board

variable (T : Board S E κ η) (j : η)

/-- Keep just one horizontal, giving it width x. -/
abbrev single (x : ℚ) : Board S E κ Unit := { T with c := fun _ => x }

def rest : {k // k ≠ j} → ℚ := fun k => T.c k

variable {x : ℚ} {r : {k // k ≠ j} → ℚ}

def pick (hx : T.c j = x) (hr : T.rest j = r) :
    T.obj ≅ᵦ (T.single x).obj ⊗ᵦ horizObj S.coord r := by
  subst x r
  exact T.split (axisSplit j)

theorem pick_refl : T.pick j rfl rfl = T.split (axisSplit j) := rfl

theorem pick_diag (hx : T.c j = x) (hr : T.rest j = r) (u τ l e) :
    (T.pick j hx hr).fiber.hom.comap
      ((horizObj S.coord r).fiber.tensRight.cut (ofDual ((T.single x).diag u () τ l e))) =
        ofDual (T.diag u j τ l e) := by
  subst x r
  rw [pick_refl, Obj.tensRight_cut, ← Obj.Cut.cross_bot]
  exact T.dmap_split_diag (axisSplit j) u () τ l e

theorem pick_mask (hx : T.c j = x) (hr : T.rest j = r)
    (M : Masks (T.X.R T.a) G) (s) :
    (T.pick j hx hr).fiber.hom ∘ₒ T.maskProj M s =
      (T.single x).maskProj M s ⊗ₕ (horizObj S.coord r).fiber.id ∘ₒ
        (T.pick j hx hr).fiber.hom := by
  subst x r
  exact T.split_vertical (axisSplit j) _


theorem pick_mask_diag (hx : T.c j = x) (hr : T.rest j = r)
    (M : Masks (T.X.R T.a) G) (s) (u τ l e) :
    (T.pick j hx hr).fiber.hom.map ((T.maskProj M s).comap (ofDual (T.diag u j τ l e))) =
      (horizObj S.coord r).fiber.tensRight.cut
        (((T.single x).maskProj M s).comap (ofDual ((T.single x).diag u () τ l e))) := by
  rw [← T.pick_diag j hx hr, ← Obj.Hom.comp_comap, pick_mask,
    Obj.Hom.comp_comap, AddFun.cut_comap]
  exact Obj.Hom.map_comap_of_surjective (T.pick j hx hr).fiber.surjective _

theorem pick_vert (hx : T.c j = x) (hr : T.rest j = r)
    (a : Herm κ ℚ) (f : T.vert ⟶ᵦ T.X.slot a T.B T.w) :
    ({T with a := a}.pick j hx hr).hom ∘ᵦ f ⊗ₕᵦ T.horiz.id =
      (f ⊗ₕᵦ (T.single x).horiz.id) ⊗ₕᵦ (horizObj S.coord r).id ∘ᵦ
        (T.pick j hx hr).hom := by
  subst x r
  refine split_nat_of_sq (T := T) (T' := {T with a := a}) (axisSplit j) _ _ _ _ ?_
  erw [Hom.comp_id, id_tens_id, Hom.id_comp]


theorem pick_right (hr : T.rest j = r) :
    (T.pick j rfl hr).hom =
      (T.single (T.c j)).obj.id ⊗ₕᵦ (horizCast S.coord (congrFun hr)).hom ∘ᵦ
        (T.split (axisSplit j)).hom := by
  subst r
  erw [horizCast_refl, Iso.refl_hom, id_tens_id, Hom.id_comp]
  rfl

open Horiz
variable [PlainAPI] [UnaryAPI] [OKAPI] [MarkAPI]

set_option backward.isDefEq.respectTransparency false in
theorem pick_op (T' : Board S E κ η)
    (hx : T.c j = x) {x'} (hx' : T'.c j = x')
    (hr : T.rest j = r) (hr' : T'.rest j = r)
    (f : T.vert ⟶ᵦ T'.vert) {z : Axis} (hz : z.div = true) (s) :
    (T'.pick j hx' hr').hom ∘ᵦ f ⊗ₕᵦ horizOp S.coord E z j T.c T'.c s =
      (f ⊗ₕᵦ horizOp S.coord E z () (fun _ => x) (fun _ => x') s)
        ⊗ₕᵦ (horizObj S.coord r).id ∘ᵦ (T.pick j hx hr).hom := by
  subst x x'
  subst hr'
  rw [T.pick_right j hr, ← Hom.comp_assoc, Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp]
  exact T.split_op (axisSplit j) T' E f hz () s (congrFun hr)

end Board
end OAI.NumberTheory.BSD.C07
