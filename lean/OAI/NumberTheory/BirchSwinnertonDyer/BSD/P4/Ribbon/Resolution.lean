module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Resolutions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.ResolutionProof.ResolutionProof

/-!
# Existence of ribbon resolutions

See `Resolutions` for definitions. A basecamp bounds the number of axes;
operations and splittings supported in that block and tame as families.

* `Summit.resolve` for a positive sweep cube (triad diagram).
* `Valley.bridge` for a fenced fork (MV kernel comparison).
* `Cutover.line` for a single step.

`Summit.of_squeeze`: specializes to shrinking cubes.

Proof via darts (interval stars) and their section SES.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open Wide

variable {I : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ}

theorem Summit.resolve {ι : Type} [DecidableEq ι] {J : Finset ι}
    {X : I → Corners J → Ribbon} {f : I → ι → ℝ}
    (h : Summit C u s X f) :
    Nonempty (Resolution C u s X f) := by
  exact ResolutionProof.summit h

theorem Valley.bridge
    {X L R M : I → Ribbon} {x : I → ℝ} {g : I → Pole (Place ℚ)}
    (h : Valley C u s X L R M x g) :
    Nonempty (Bridge C u s X L R M x g) := by
  exact ResolutionProof.valley h

theorem Cutover.line
    {X Y : I → Ribbon} {x : I → ℝ}
    (h : Cutover C u s X Y x) :
    Nonempty (KerLine C u s X Y x) := by
  exact ResolutionProof.cutover h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
