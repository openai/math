module

public import OAI.NumberTheory.BSD.C10.Top.Layout
import OAI.NumberTheory.BSD.C10.Match.Boxes

/-!
# Layout intervals on words

Weave the ribbons in each sector, then use tensor of biproducts.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C11

variable {C M : Stage}
variable [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Full]
variable [M.Tensor] [M.TensorFlat] [M.TensorVol] [M.Full]
variable (c : Carrier C M) {D E : C.Obj} (x : Span (c.cube (.of Bool) D))
variable [cubeAPI : CubeAPI]
include cubeAPI

variable {I R P : Type} [Fintype I] [DecidableEq I]
local notation "iI" => Idx.of I

theorem Ribbon.slot_weave (s : Shape I) {Z : s.idx → C.Obj}
    (d : ∀ i, Ribbon D (Z i) P I) (i : s.idx) (p : P) :
    (Ribbon.weave s d).slot c (i,p) =
      ((Slot.iso (c.weaveHet iI s Z)).comp (Slot.single _ i)).comp ((d i).slot c p) := by
  have hi : Function.Injective (s.pick i) :=
    fun _ _ h => ((s.pick_inj ..).mp h).2
  rw [← c.ops.slot_weaveHet iI s i hi Z, Ribbon.slot, Ribbon.slot, c.ops.slot_comp]
  rfl

theorem Ribbon.interval_weave (s : Shape I) {Z : s.idx → C.Obj}
    (d : ∀ i, Ribbon D (Z i) P I) :
    (Ribbon.weave s d).interval c x =
      (Span.tensor (fun i => (d i).interval c x)).map (c.weaveHet iI s Z).hom := by
  unfold Ribbon.interval
  rw [Span.tensor_eq_box, Span.box_prod (Slot.joint_single (fun i => c.cube iI (Z i)))
    (fun i p => x.cyl ((d i).slot c p)), ← Span.cyl_iso, Span.cyl_box]
  apply congrArg Span.box
  funext ⟨i,p⟩
  rw [Ribbon.slot_weave, Span.cyl_comp, Span.cyl_comp]

variable [Finite R]

theorem Layout.interval_word (d : Layout D E R P I) (s : Shape I) :
    (d.word s).interval c x =
      (Span.tensor (fun _ : s.idx => d.interval c x)).map (c.weave iI s E).hom := by
  have hs : ∀ r, (c.weave iI s E).hom ∘ₒ
        (Direct.tensor (fun _ : s.idx => d.directCube c)).inj r =
      ((d.word s).directCube c).inj r ∘ₒ
        (c.weaveHet iI s (fun i => d.piece (r i))).hom :=
    fun r => (c.ops.weaveHet_natural iI s (fun i => d.inc (r i))).symm
  unfold Layout.interval
  rw [Span.tensor_direct, Span.map_direct _ _ _ _ _ hs]
  congr 1
  funext r
  exact Ribbon.interval_weave c x s (fun i => d.ribbon (r i))

end OAI.NumberTheory.BSD.C10
