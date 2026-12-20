module
public import OAI.NumberTheory.BSD.C05.Var.Border.Cut
public import OAI.NumberTheory.BSD.C05.Var.Border.Paint
public import OAI.NumberTheory.BSD.C05.Var.Call.Canvas

/-!
# Specification of variation output

On the lattice of global cuts of the carrier we construct a Canvas with
Drop and Tilt laws, joining the initial data and appending evaluations.
This file records the interface only; the construction under the diagram
system hypotheses is elsewhere.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Setting

open Term Variation Paints

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
    {κ : Bool → Type} [∀ b, Fintype (κ b)] (S : Setting W κ)

local notation "Pal" => Paint.pair κ

/-- Canvas data relative to a setting. -/
structure Palette where
  dom : Set (Pal).Swatch
  dom_nhds : dom ∈ 𝓝[Set.Ici 0] 0

  r : (Pal).Swatch → S.Cut → ℝ
  r_bot {X} : X ∈ dom → r X ⊥ = 0
  r_mono {X} : X ∈ dom → Monotone (r X)
  r_split {X} : X ∈ dom → ∀ U V, r X (U ⊓ V) + r X (U ⊔ V) = r X U + r X V

  d : S.Cut → (Pal).Swatch
  deriv {X : (Pal).Swatch} : 0 ≤ X → ∀ U,
    HasDerivWithinAt (fun t => r (t • X) U) (X ⬝ₘ d U) (Set.Ici 0) (0 : ℝ)

  r_lane {X} : X ∈ dom → ∀ i, r X (S.piece {i}) = S.w i * factor (P := Pal) (S.g i) X
  fraction (i) {U} (h : U ≤ S.piece {i}) (j) (y : κ j → ℝ)
      {X Y} (hX : X ∈ dom) (hY : Y ∈ dom) (eq_ : Y = X + (Pal).probe j y) :
    r Y U / factor (P := Pal) (S.g i) Y ≤ r X U / factor (P := Pal) (S.g i) X

/-- Canvas on this setting. -/
abbrev Palette.canvas {S : Setting W κ} (p : S.Palette) : Canvas.{1} Pal where
  Cut := S.Cut
  Lane := S.Lane
  w := S.w
  w_pos := S.w_pos
  g := S.g
  piece := S.piece
  __ := p

/-- Variation output. Evaluation compatibility holds at **every**
lot supporting the cut. -/
structure Art extends S.Palette where
  drop : toPalette.canvas.Drop
  tilt : toPalette.canvas.Tilt
  center_eq (s : S.Lot) (U : S.Cut) (h : U.Here s) :
    s.center U.val = r 0 U
  intercept_eq (s : S.Lot) (U : S.Cut) (h : U.Here s) (b) (q) (t) :
    s.intercept U.val b q t = t * r 0 U + (d U b).quad q
  deriv_mass (s : S.Lot) (U : S.Cut) (h : U.Here s) (X : (Pal).Swatch) (hX : 0 ≤ X) :
    HasDerivWithinAt (fun t => s.mass U.val (s.B.A - t • s.B.C.push X))
      (X ⬝ₘ d U - (X ⬝ₘ s.B.D) * r 0 U) (Set.Ici 0) (0 : ℝ)
  ap_bead (s : S.Lot) {ι : Bool → Type} [∀ b, Finite (ι b)]
      (Z : DCols κ ι) (x : Vtx ι) (i : S.Lane) :
    s.μ * ((S.bead i).obj (s.ap Z x)).vol =
      S.w i * x.face.val.cap (x.width + Z.gram (S.g i))

namespace Palette
variable {S} (p : S.Palette)

theorem canvas_r : p.canvas.r = p.r := rfl
theorem canvas_d : p.canvas.d = p.d := rfl
theorem canvas_piece : p.canvas.piece = S.piece := rfl
theorem canvas_w : p.canvas.w = S.w := rfl
theorem canvas_g : p.canvas.g = S.g := rfl

end Palette
end OAI.NumberTheory.BSD.C05.Setting
