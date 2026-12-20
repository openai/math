module
public import OAI.NumberTheory.BSD.C10.Twins.Profile
public import OAI.NumberTheory.BSD.C10.Twins.Operators
public import OAI.NumberTheory.BSD.C10.Twins.Palette
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Vertical profile laws (and single-cube horizontal realization)

These are compatibility laws for the Q-degrees on all the cubes of a carrier.
The chart is asked for per axes/stage and probe.
The grids apply to binary products of cubes and with coefficients.
An empty axes list isn't evaluated here; profile data themselves are at nonempty axes only.

`blk` is the rectangle structure on cuts given by tensor and the block
identification. `bst` similarly for tensoring coefficients, using cuts
in coefficient stage L on the right.

See also `Good` (which adds horizontal compatibility).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

/-- Direct sum of cuts. -/
def cup (I : Idx) {ι : Type} [Finite ι] (E : ι → L.Obj) (U : ∀ i, (P.cube I (E i)).Cut) :
    (P.cube I (L.pi E)).Cut :=
  (P.piIso I E).symm.cut (Cut.pi U)

section

variable [M.TensorFlat] [M.TensorVol]

def blk (I J : Idx) (E T : L.Obj) :
    Rect (P.cube I E).Cut (P.cube J T).Cut (P.cube (I.sum J) (E ⊗ₒ T)).Cut :=
  rectOfIso (P.block I J E T).symm

variable [P.Good]

def bst (I : Idx) (E T : L.Obj) :
    Rect (P.cube I E).Cut T.Cut (P.cube I (E ⊗ₒ T)).Cut :=
  let h : BoundedLatticeHom T.Cut (P.F.obj T).Cut :=
    { toFun := P.F.cut
      map_sup' := P.F.cut_sup
      map_inf' := P.F.cut_inf
      map_top' := P.F.cut_top
      map_bot' := P.F.cut_bot }
  let r := rectOfIso (P.boost I E T).symm
  { left := r.left
    right := r.right.comp h
    box := fun a b => r.box a (P.F.cut b)
    box_eq_inf := fun a b => r.box_eq_inf a (P.F.cut b)
    len_box := fun a b => (r.len_box a (P.F.cut b)).trans
      (congrArg (len a * ·) (P.F.len_cut b))
    len_bot_left := Cut.len_bot
    len_bot_right := Cut.len_bot }

end

variable [M.Full] {P}
namespace Profile
variable (π : P.Profile)

structure Regular : Prop where
  box (I : Idx) [Nonempty I] (E : L.Obj) : BoxBase (π.D I E) (π.W I E)
  regularUSC (I : Idx) [Nonempty I] (E : L.Obj) (X : QHerm I) (hX : 0 ≤ X) :
    ((π.D I E).scalar X hX).RegularUSC
  nonpos (I : Idx) [Nonempty I] (E : L.Obj) (U) : (π.D I E).d U ≤ 0

variable [P.Good] [M.TensorFlat] [M.TensorVol] [L.Full]

structure Vertical : Prop extends π.Regular where
  chart_exists (I : Idx) [Nonempty I] (x : QCol I) :
    ∃ c : Chart (P.palette I),
      (∀ E, c.d E = (π.D I E).probe x) ∧
      ∀ E T : L.Obj, ∀ f : E ⟶ₒ T, c.Integral E T (P.map I f)
  reg_map (I : Idx) [Nonempty I] {E T : L.Obj} (f : E ⟶ₒ T) {U} :
    (π.D I E).reg U → (π.D I T).reg ((P.map I f).map U)
  reg_comap (I : Idx) [Nonempty I] {E T : L.Obj} (f : E ⟶ₒ T) {U} :
    (π.D I T).reg U → (π.D I E).reg ((P.map I f).comap U)
  reg_mapIso (I : Idx) [Nonempty I] {E T : L.Obj} (f : E ≅ₒ T) (U) :
    (π.D I T).reg ((P.mapIso I f).cut U) ↔ (π.D I E).reg U
  d_mapIso (I : Idx) [Nonempty I] {E T : L.Obj} (f : E ≅ₒ T) (U) :
    (π.D I T).d ((P.mapIso I f).cut U) = (π.D I E).d U
  reg_braid (I J : Idx) [Nonempty I] [Nonempty J] (e : I ≃ J)
      {E T : L.Obj} (f : E ≅ₒ T) (U) :
    (π.D J T).reg ((P.braid I J e f).cut U) ↔ (π.D I E).reg U
  d_braid (I J : Idx) [Nonempty I] [Nonempty J] (e : I ≃ J)
      {E T : L.Obj} (f : E ≅ₒ T) (y : QCol J) (U) :
    ((π.D J T).d ((P.braid I J e f).cut U)).eval y =
      ((π.D I E).d U).eval (y.submatrix e id)
  reg_pi (I : Idx) [Nonempty I] {ι : Type} [Finite ι] (E : ι → L.Obj) (U) :
    (π.D I (L.pi E)).reg (P.cup I E U) ↔ ∀ i, (π.D I (E i)).reg (U i)
  d_pi (I : Idx) [Nonempty I] {ι : Type} [Fintype ι] (E : ι → L.Obj) (U)
      (h : ∀ i, (π.D I (E i)).reg (U i)) :
    (π.D I (L.pi E)).d (P.cup I E U) = ∑ i, (π.D I (E i)).d (U i)
  grid (I J : Idx) [Nonempty I] [Nonempty J]
      (E T : L.Obj) (x : QCol I) (y : QCol J) :
    (P.blk I J E T).Grid ((π.D I E).probe x) ((π.D J T).probe y)
      ((π.D (I.sum J) (E ⊗ₒ T)).probe (Matrix.fromRows x y))
  grid_left (I J : Idx) [Nonempty I] [Nonempty J]
      (E T : L.Obj) (X : QHerm I) (hX hZ) :
    (P.blk I J E T).Grid ((π.D I E).scalar X hX) ((π.D J T).scalar 0 le_rfl)
      ((π.D (I.sum J) (E ⊗ₒ T)).scalar (X.block 0 0) hZ)
  grid_boost (I : Idx) [Nonempty I] (E T : L.Obj) (x : QCol I) :
    (P.bst I E T).Grid ((π.D I E).probe x) 0 ((π.D I (E ⊗ₒ T)).probe x)

namespace Vertical

@[implicit_reducible] def chartCopy {S : BSD.Palette M} (c : Chart S)
    (D : (x : S.Expr) → Degree (S.obj x).Cut) (h : c.d = D) : Chart S where
  d := D
  add := by rw [← h]; exact c.add
  diag := by rw [← h]; exact c.diag
  swap := by rw [← h]; exact c.swap
  assoc := by rw [← h]; exact c.assoc

variable {π} (h : π.Vertical)

/-- Chart at a probe. The degrees are definitionally probes of D. -/
@[implicit_reducible] def chart (I : Idx) [Nonempty I] (x : QCol I) : Chart (P.palette I) :=
  chartCopy (h.chart_exists I x).choose (fun E => (π.D I E).probe x)
    (funext (h.chart_exists I x).choose_spec.1)

theorem chart_integral (I : Idx) [Nonempty I] (x : QCol I) {E T : L.Obj} (f : E ⟶ₒ T) :
    (h.chart I x).Integral E T (P.map I f) := by
  have eq : h.chart I x = (h.chart_exists I x).choose :=
    Chart.ext _ _ fun e => ((h.chart_exists I x).choose_spec.1 e).symm
  rw [eq]
  exact (h.chart_exists I x).choose_spec.2 E T f

end Vertical
end Profile
end OAI.NumberTheory.BSD.C10.Carrier
