module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.BoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.FortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Tie

/-!
# The cut boxes of the pilot mission

* `refBox`: used pre-run to position the Runway wedges.
* `runBox n`: used in-run with actual geometry. The optics of an individual
  such box delivers the expansion certificate for that mission. No stability
  of this certificate is required.

The ordinary `Box` stability transports *colors* to these missions, and
places the pre-positioned wedges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Middle SmoothBranching.Middle.Deck Set Filter
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

def refBox [BaseStation] [Deck] : Box := fortified ref ref.h Paint.refGate
def runBox [Chambers] [Deck] [Mids] [Fars] (n : ℕ) : Box :=
  fortified ref (Fars.h n) (Paint.runGate n)

variable [BaseStation] [Deck] [FortRef] [Paint.Reference]

lemma good_ref : refBox.Good :=
  (FortRef.good.regular _).good Paint.Reference.valid

lemma colors_ref [BoxTheory] [Twin.Both] : refBox.Colors :=
  good_ref.colors Twin.Both.colors

variable [Chambers] [Mids] [Fars] [FortRun] [Paint.Sequence]

lemma converges : Box.Converges atTop runBox refBox where
  same := .of_forall fun _ => ⟨rfl,rfl⟩
  mat x hx := (FortRun.tends x hx).tendsto.mono_left
    (prod_mono le_rfl nhdsWithin_le_nhds)
  label _ hx := FortRun.face hx.le
  ref_good := good_ref
  eventually_good := (FortRun.good.and Paint.Sequence.valid).mono
    fun _ h => (h.1.regular _).good h.2
  gate := Paint.Sequence.converges

lemma runs [BoxTheory] [Twin.Both] :
    ∀ᶠ n in atTop, (runBox n).Good ∧ (runBox n).Colors :=
  converges.eventually_good.and (converges.stable_colors colors_ref)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut
