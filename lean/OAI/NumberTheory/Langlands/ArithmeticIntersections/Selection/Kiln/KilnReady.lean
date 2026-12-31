module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.EN.ReplicationAPI
public import OAI.NumberTheory.Langlands.EN.SwapDefs
public import OAI.NumberTheory.Langlands.EN.EvalGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.WorldPool.PoolReplicates
import OAI.NumberTheory.Langlands.EN.Pixels.PixelsGood
import OAI.NumberTheory.Langlands.EN.PixelMap.Pasting.PixelsPaste
import OAI.NumberTheory.Langlands.PullControl
import OAI.NumberTheory.Langlands.EN.Geo.Embed.EmbedControl

/-!
# Kiln hypotheses giving selection conclusions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln

open EN

variable {K L : LabelKit} {R : Arith} (M : Kiln L R) (g : Grid K L)

/-- Prepared for selection. -/
class Ready : Prop where
  world {V : Type} (f : V → R.Place) (hc : Pairwise (fun v w => (f v).Coprime (f w))) :
    WorldLaw (M.ambient.world f)
  dilate_clean (A) (x : State M.gen A) : M.dye.clean x → ∀ r, 0 ≤ r → M.dye.clean (dilate r x)
  detect (v : R.Place) {A} {x y : State M.gen A} :
    (∀ t : ℝ, 0 < t → M.ambient.sun v (dilate t x) = M.ambient.sun v (dilate t y)) → x = y
  paste (v) : (M.tile v).Pasting
  controlGen : Control M.gen
  controlLoc (v) : Control (M.loc v)
  controlFiber {v : R.Place} (ω : v.Eval) : Control (M.fiber ω)
  swapGen : SwapSplit M.gen
  swapLoc (v) : SwapSplit (M.loc v)

attribute [instance] Ready.controlGen Ready.controlLoc Ready.controlFiber

variable [M.Ready]

theorem empty_world : WorldLaw (M.ambient.world Empty.elim) :=
  Ready.world _ fun i => i.elim

instance : IsCone M.gen := M.empty_world.cone

theorem cone : IsCone (M.sky g).gen :=
  M.dye.cone (Ready.dilate_clean)

theorem detect (v) {A} {x y : State (M.sky g).gen A}
    (h : ∀ t : ℝ, 0 < t → (M.sky g).sun v (dilate t x) = (M.sky g).sun v (dilate t y)) :
    x = y := by
  have := M.cone g
  let e : (M.sky g).gen.Embed (M.gen.pull (g.part 1)) := (M.dye.pool g).sub.embed
  rw [← e.inj, ← repeated_inj.eq_iff]
  apply Ready.detect v
  intro t ht
  have k (x : State (M.sky g).gen A) :
      repeated (e (dilate t x)) = dilate t (repeated (e x)) := by rw [e.map_dilate]; rfl
  rw [← k, ← k]
  exact congrArg (fun z : State ((M.sky g).loc v) A => z.1) (h t ht)

theorem controlGen : Control (M.sky g).gen :=
  (M.dye.pool g).sub.embed.control

theorem controlLoc (v) : Control ((M.sky g).loc v) :=
  ((M.tile v).pool g).sub.embed.control

theorem controlFiber {v : R.Place} (ω : v.Eval) : Control ((M.sky g).fiber ω) :=
  (((M.tile v).pixels g).embed ω).control

variable [ReplicationResults]

theorem mirror : (M.sky g).Mirror where
  replicates f := (M.worldPool g f).replicates Ready.swapGen
    (fun _ => Ready.swapLoc _) (fun e x => M.empty_world.height_push e x)

theorem evalGood (v : R.Place) :
    EvalGood ((M.sky g).loc v) v.law (M.sky g).fiber (M.sky g).reg (M.sky g).eval := by
  have := M.mirror g
  have : Split ((M.tile v).pool g).geo :=
    ((M.sky g).replicates (fun _ : Unit => v)).split (.loc ())
  have : Control ((M.tile v).pool g).geo := M.controlLoc g v
  have : ∀ ω, Control (((M.tile v).pixels g).fiber ω) := M.controlFiber g
  have hp := (M.tile v).pixels_pasting g (Ready.paste v)
  exact ((M.tile v).pixels g).evalGood hp.nearest hp.thick

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln
