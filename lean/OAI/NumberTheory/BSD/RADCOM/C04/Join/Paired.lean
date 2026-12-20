module

public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.FlagCone
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Data

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial
open Lift OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

variable {ι κ : Type} [FlagTheory.{1}] {l : Filter ι} {k : ι → κ} (T : Trial l k)
variable {L₀ R₀ : Type 1} [RankLat L₀] [RankLat R₀]

abbrev LeftCone (L₀ : Type 1) [RankLat L₀] :=
  RankCone l (fun i => T.L (k i)) L₀
abbrev RightCone (R₀ : Type 1) [RankLat R₀] :=
  RankCone l T.R' R₀ (fun i => (len (T.C i))⁻¹)

variable (c : T.LeftCone L₀) (d : T.RightCone R₀)

/-- First limit of a test. -/
def left (f : T.Test) : F L₀ := c.limF fun i => f (k i)

/-- Second limit after clipping. -/
def right (f : T.Test) (a b : ℝ) : F R₀ := d.limF (T.roll f a b)

/-- Agreement of a pairing with test limits in one trial. -/
structure Paired (p : Pairing L₀ R₀) : Prop where
  rel {f : T.Test} (h : T.Good f) : ∃ x', p.Rel (T.left c f) x'
  witness {x x'} (h : p.Rel x x') :
    ∃ (f : T.Test) (b : ℝ), 0 ≤ b ∧ T.bounds f (-b) b ∧
      T.left c f = x ∧ T.right d f (-b) b = x'
  witness_nonneg {x x'} (h : p.Rel x x') (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    ∃ (f : T.Test) (b : ℝ), 0 ≤ b ∧ T.bounds f 0 b ∧
      T.left c f = x ∧ T.right d f 0 b = x'
  one {f : T.Test} {a b : ℝ} (h : T.bounds f a b) :
    len (T.right d f a b ⊔ 0) ≤ len (T.left c f ⊔ 0)
  two {f : T.Test} {a b : ℝ} (h : T.bounds f a b) {x x'} (hx : p.Rel x x') :
    len (T.right d f a b ⊓ 0) + len (x' ⊔ 0) ≤ len (T.left c f ⊔ x)

end OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial
