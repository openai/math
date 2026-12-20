module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Arbitrary meets and tensor products of cuts
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Cut Ob Arr

variable {C : Sheet} [C.Length] [C.Complete]
  {ι : Type*} {X Y : C.Ob} {U V : C.Cut} {x y : ι → C.Cut}

namespace Arr

theorem comap_meets (f : C.Arr) (U : C.Cut) (x : ι → C.Cut) :
    f.comap (meets U x) = meets (f.comap U) (fun i => f.comap (x i)) :=
  OAI.NumberTheory.BSD.RADCOM.map_meets f.continuous_comap.continuousOn (fun _ _ _ => f.comap_inf ..)

theorem Mono.map_meets {f : C.Arr} (h : f.Mono) (U : C.Cut) (x : ι → C.Cut) :
    f.map (meets U x) = meets (f.map U) (fun i => f.map (x i)) :=
  OAI.NumberTheory.BSD.RADCOM.map_meets f.continuous_map.continuousOn (fun _ _ _ => h.map_inf ..)

variable [Nonempty ι]

theorem comap_iInf (f : C.Arr) (x : ι → C.Cut) :
    f.comap (⨅ i, x i) = ⨅ i, f.comap (x i) := by
  inhabit ι
  rw [← meets_eq_iInf x default, ← meets_eq_iInf (fun i => f.comap (x i)) default, comap_meets]

theorem Mono.map_iInf {f : C.Arr} (h : f.Mono) (x : ι → C.Cut) :
    f.map (⨅ i, x i) = ⨅ i, f.map (x i) := by
  inhabit ι
  rw [← meets_eq_iInf x default, ← meets_eq_iInf (fun i => f.map (x i)) default, h.map_meets]

end Arr

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

namespace Cut
variable [C.FlatRects]

theorem meets_mul_cut (hu : U ≤ X.full) (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    meets U x * V = meets (U * V) (fun i => x i * V) :=
  map_meets (continuous_id.mul continuous_const).continuousOn
    (fun i _ h => inf_mul_cut (h.trans hu) (hx i) hv)

theorem mul_meets_cut (hu : U ≤ X.full) (hv : V ≤ Y.full) (hy : ∀ i, y i ≤ Y.full) :
    U * meets V y = meets (U * V) (fun i => U * y i) :=
  map_meets (continuous_const.mul continuous_id).continuousOn
    (fun i _ h => mul_inf_cut hu (h.trans hv) (hy i))

variable [Nonempty ι]

theorem iInf_mul_cut (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    (⨅ i, x i) * V = ⨅ i, x i * V :=
  map_iInf_bounded (continuous_id.mul continuous_const).continuousOn hx
    (fun i _ h => inf_mul_cut h (hx i) hv)

theorem mul_iInf_cut (hu : U ≤ X.full) (hy : ∀ i, y i ≤ Y.full) :
    U * (⨅ i, y i) = ⨅ i, U * y i :=
  map_iInf_bounded (continuous_const.mul continuous_id).continuousOn hy
    (fun i _ h => mul_inf_cut hu h (hy i))

end Cut

namespace Ob

omit [C.Complete] in
theorem _root_.Filter.Tendsto.obCross
    (X Y : C.Ob) {l : Filter ι} (hx : Filter.Tendsto x l (nhds U)) (hy : Filter.Tendsto y l (nhds V)) :
    Filter.Tendsto (fun i => X.cross Y (x i) (y i)) l (nhds (X.cross Y U V)) :=
  (hx.mul tendsto_const_nhds).sup_nhds (tendsto_const_nhds.mul hy)

omit [C.Complete] in
theorem _root_.Continuous.obCross
    (X Y : C.Ob) [TopologicalSpace ι] (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => X.cross Y (x i) (y i)) :=
  (hx.mul continuous_const).sup (continuous_const.mul hy)

variable [C.PureRects]

theorem cross_meets_left (hu : U ≤ X.full) (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (meets U x) V = meets (X.cross Y U V) (fun i => X.cross Y (x i) V) :=
  map_meets (continuous_id.obCross X Y continuous_const).continuousOn
    (fun i _ h => cross_inf_left (h.trans hu) (hx i) hv)

theorem cross_meets_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hy : ∀ i, y i ≤ Y.full) :
    X.cross Y U (meets V y) = meets (X.cross Y U V) (fun i => X.cross Y U (y i)) :=
  map_meets (continuous_const.obCross X Y continuous_id).continuousOn
    (fun i _ h => cross_inf_right hu (h.trans hv) (hy i))

variable [Nonempty ι]

theorem cross_iInf_left (hx : ∀ i, x i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (⨅ i, x i) V = ⨅ i, X.cross Y (x i) V :=
  map_iInf_bounded (continuous_id.obCross X Y continuous_const).continuousOn hx
    (fun i _ h => cross_inf_left h (hx i) hv)

theorem cross_iInf_right (hu : U ≤ X.full) (hy : ∀ i, y i ≤ Y.full) :
    X.cross Y U (⨅ i, y i) = ⨅ i, X.cross Y U (y i) :=
  map_iInf_bounded (continuous_const.obCross X Y continuous_id).continuousOn hy
    (fun i _ h => cross_inf_right hu h (hy i))

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
