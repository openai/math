module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.AxisTest
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map

/-!
# Transport of the ordinary rectangle test
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

variable {Λ L L' : Type*} [Lattice L] [Lattice L']
  {lo hi : L} {lo' hi' : L'} {a c k : ℝ}
  {r : L → ℝ} {r' : L' → ℝ} {f : L → L'}
  {Y Z : Λ → ℝ → L} {Y' Z' : Λ → ℝ → L'}
  (scale : ScaleOn lo hi r lo' hi' r' f k)
  (hy : ∀ g t, Y g t ∈ Icc lo hi) (hz : ∀ g t, Z g t ∈ Icc lo hi)
  (my : ∀ g t, f (Y g t) = Y' g t) (mz : ∀ g t, f (Z g t) = Z' g t)

include scale hy hz my mz

private lemma error (g : Λ) (t s y z) (u : ℝ) :
    (r' hi' - r' (axisTest Y' Z' g t s y z)) - (r' hi' - r' lo') * u =
      k * ((r hi - r (axisTest Y Z g t s y z)) - (r hi - r lo) * u) := by
  have mem i (_ : i ∈ s) : Y i (y i) ⊔ Z i (z i) ∈ Icc lo hi :=
    sup_mem_Icc (hy ..) (hz ..)
  have e : f (axisTest Y Z g t s y z) = axisTest Y' Z' g t s y z := by
    rw [axisTest,scale.fmeet (hy g t) mem,my,axisTest]
    exact fmeet_congr fun _ _ => by rw [scale.sup (hy ..) (hz ..),my,mz]
  have top := right_mem_Icc.mpr ((hy g t).1.trans (hy g t).2)
  have bot := left_mem_Icc.mpr top.1
  have test : axisTest Y Z g t s y z ∈ Icc lo hi := fmeet_mem_Icc (hy g t) mem
  rw [← e, ← scale.hi, ← scale.lo, scale.sub top bot, scale.sub top test]
  ring

theorem AxisDirect.map (h : AxisDirect lo hi r a c Y Z) :
    AxisDirect lo' hi' r' a c Y' Z' := by
  intro t s y z pack g hg
  rw [← sub_eq_zero,error scale hy hz my mz,h pack hg,sub_self,mul_zero]

theorem AxisDirect.pull (h : AxisDirect lo' hi' r' a c Y' Z') (pos : 0 < k) :
    AxisDirect lo hi r a c Y Z := by
  intro t s y z pack g hg
  have e := sub_eq_zero.mpr (h pack hg)
  rw [error scale hy hz my mz] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left pos.ne')

end OAI.NumberTheory.BSD.RADCOM.Cones.Single
