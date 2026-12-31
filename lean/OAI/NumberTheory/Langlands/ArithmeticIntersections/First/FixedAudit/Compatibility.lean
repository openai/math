module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.CoreCrop
public import OAI.NumberTheory.Langlands.EN.Joint
public import OAI.NumberTheory.Langlands.Arrows.AtlasPrism
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI

import OAI.NumberTheory.Langlands.EN.World.AtlasPack
import OAI.NumberTheory.Langlands.EN.World.Optimizer
import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Audit markers: compatibility of emitter score interpretation

For fixed restriction, bounded source scores on the slab read as actual generic
emitters. Here we confirm compatibility not just for cuts, but for
flags: height is the integral of level heights, and specialization in a
window agrees with specialization of the state.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FixedAudit

open Combinatorics.Langlands Geometry.Langlands
open EN Arrows _root_.MeasureTheory

variable [RecognitionAPI.{0}]

section

variable [EmAtlasTheorem] [AtlasTheorem]
  {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
  {P : ALab.Plan K} {hr : RatesOK W.gen P.N} (hp : ∀ v, 0 < W.wt v)
  (g : (emScene W.gen P hr).Indicators)
  (w : ∀ v, (emScene (W.loc v) P (hr.solar (W.sun v))).Windows)
  {A : ALab K} (f : P.Wire A)
  (x : Score2 (Sb (g.gen f.row)))

local notation "T" => W.atlas P hr hp
local notation "D₀" => Atlas.present (W.atlas P hr hp) g w

private theorem heats [EmJointTheorem] [FlagLayerTheorem.{0}] :
    let d := (D₀).d f.row
    Measurable (fun t => -d (x.ge t)) ∧
    W.height (g.genStateWire f x) = ↑(∫⁻ t, (-d (x.ge t)).toENNReal) := by
  let D := (D₀).degree f.row
  have h := (W.flat_atlas _ hr hp).present g w
  have n : D.Neutral := ⟨h.d_nonpos _, h.d_top _⟩
  have c : D.lovasz x = -W.height (g.genStateWire f x) := by
    rw [Scene.Indicators.genStateWire, WorldLaw.height_push]
    dsimp only [D]
    rw [World.degree_eq, World.lovasz_flagDegree]
  change Measurable (fun t => -D (x.ge t)) ∧
    (_ : EReal) = ↑(∫⁻ t, (-D (x.ge t)).toENNReal)
  simp_rw [← n.layer_eq]
  refine ⟨(D.measurable_layer x).neg, ?_⟩
  rw [Degree.lovasz, eIntegral_nonpos_eq (ae_of_all _ (n.layer_nonpos x))] at c
  simpa only [neg_neg] using (congrArg Neg.neg c).symm

private theorem posts [AtlasPrismTheorem] [Win.RoomAPI] (v : V)
    {a : ℝ} (ha : 0 ≤ a) (hx : x.InRange 0 a) :
    W.sun v (g.genStateWire f x) =
      (((w v).lens 0 a).readWire f ((D₀).post v f.row a x)).state := by
  let Q := (D₀).rooms ((T).station g w) v f.row
  rw [← W.decode_wire_send f Q x, AR.Room.prism_send _ ha hx,
    Scene.Windows.localStateWire_lift]

end

variable [Fire]
  {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
  {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
  (P : Plate N T C)
  {k : ℕ} {m : o.Axes} {W : o.Width}
  (x : Score2 (P.machine.Slab (T.K k) m W))
  (n : ℕ)

local notation "f" => wire (T.K k) m W
local notation "v_" v:max => B.place _ (FinPlace.toPlace v)
local notation "R" => P.machine.ar n

attribute [local instance] Rated.goodWorld

public theorem height_integral [EmJointTheorem] [FlagLayerTheorem.{0}] :
    let d := (R).d (f).row
    Measurable (fun t => -d (x.ge t)) ∧
    N.height (push (f).gate (First.face P x)) = ↑(∫⁻ t, (-d (x.ge t)).toENNReal) :=
  let r := P.console.rated
  heats (Rated.world T N n) (r.atlas T n).n_pos r.indicators
    (fun v => r.windows (v_ v)) f x

public theorem face_post [AtlasPrismTheorem] [Win.RoomAPI]
    (v : FinPlace (T.K n)) {a : ℝ} (ha : 0 ≤ a) (hx : x.InRange 0 a) :
    N.sun (v_ v) (push (f).gate (First.face P x)) =
      (((P.console.rated.windows (v_ v)).lens 0 a).readWire f
        ((R).post v (f).row a x)).state :=
  let r := P.console.rated
  posts (Rated.world T N n) (r.atlas T n).n_pos r.indicators
    (fun v => r.windows (v_ v)) f x v ha hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FixedAudit
