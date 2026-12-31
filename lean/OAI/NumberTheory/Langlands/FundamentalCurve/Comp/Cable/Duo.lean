module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.RankSubScore

/-! The range condition with a symmetric bound. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} {k : Keys t ι}
  {E U : B.R.Bundle}



lemma alive (e : Alive E) (u : Alive U) : Alive (E.tensor U) where
  neutral := e.neutral.tensor u.neutral
  pos := by rw [ext_rank]; exact mul_pos e.pos u.pos

structure Center (k : Keys t ι) (E : B.R.Bundle) (f : ι → Score E.Cut) (a : ℝ) : Prop where
  alive : Alive E
  free i : Free E (f i)
  ties {i j} : k.encounter i j → f i = f j
  spread i : (f i).InRange (-a) a

namespace Center
variable {f : ι → Score E.Cut} {a b : ℝ} (c : Center k E f a)
include c

lemma range (p : 0 ≤ b) (l : a ≤ b) : k.Range E f b (2*b) :=
  ⟨c.alive,c.free,c.ties,by positivity,fun i => (c.spread i).mono (neg_le_neg l) (by linarith)⟩

lemma shift (x) : Center k E (fun i => (f i).addConst x) (a+|x|) where
  alive := c.alive
  free i t := by rw [Score.ge_addConst]; exact c.free i _
  ties l := by rw [c.ties l]
  spread i := ((c.spread i).addConst x).mono (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])

lemma left (u : Alive U) : Center k (E.tensor U) (fun i => (f i).cyl _) a where
  alive := Cable.alive c.alive u
  free i y := by
    change (E.tensor U).Clear (ambL E U _)
    rw [ambL_eq]
    exact clear_rect (c.free i _) u.neutral.isRankSub_clear.top_mem
  ties l := by rw [c.ties l]
  spread i := (c.spread i).mapScore _

lemma right (u : Alive U) : Center k (U.tensor E) (fun i => (f i).lcyl _) a where
  alive := Cable.alive u c.alive
  free i y := by
    change (U.tensor E).Clear (ambR U E _)
    rw [ambR_eq]
    exact clear_rect u.neutral.isRankSub_clear.top_mem (c.free i _)
  ties l := by rw [c.ties l]
  spread i := (c.spread i).mapScore _

lemma tensor {g} (d : Center k U g b) :
    Center k (E.tensor U) (fun i => (f i).tensor (g i)) (a+b) where
  alive := Cable.alive c.alive d.alive
  free i := Score.Over.add (c.left d.alive).alive.neutral.isRankSub_clear
    ((c.left d.alive).free i) ((d.right c.alive).free i)
  ties l := by rw [c.ties l,d.ties l]
  spread i := by
    rw [neg_add]
    exact ((c.left d.alive).spread i).add ((d.right c.alive).spread i)

end Center

lemma sandwich (E U : B.R.Bundle) (f : Score E.Cut)
    {g : Score U.Cut} {a b} (h : g.InRange a b) (y) :
    ambL E U (f.ge (y-a)) ≤ (f.tensor g).ge y ∧
      (f.tensor g).ge y ≤ ambL E U (f.ge (y-b)) := by
  let P := Sb.pair E.gen U.gen
  have h₁ := P.tensor_mono (le_refl f) h.1 y
  have h₂ := P.tensor_mono (le_refl f) h.2 y
  rw [IndepPair.tensor_constant_right,Score.ge_addConst] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma split_input (E U : B.R.Bundle) (f : Score E.Cut) (g : Score U.Cut) (a b) :
    ((f.tensor g).scale a).addConst b = ((f.scale a).addConst b).tensor (g.scale a) := by
  unfold Score.tensor
  rw [IndepPair.tensor_addConst_left,IndepPair.tensor_scale]

lemma pack {A N : B.R.Bundle} (i : Socket A N U) (f : Score E.Cut)
    (g : Score A.Cut) :
    (i.pref E).L.mapScore (f.tensor g) = f.tensor (i.L.mapScore g) := by
  unfold Score.tensor IndepPair.tensor
  rw [RankHom.mapScore_add]
  congr 1
  · ext1; funext a
    change (i.pref E).L (ambL E A _) = ambL E U _
    rw [ambL_eq,ambL_eq,Socket.pref_L,map_top]
  · ext1; funext a
    change (i.pref E).L (ambR E A _) = ambR E U (i.L _)
    rw [ambR_eq,ambR_eq,Socket.pref_L]

def Still (i : Adaptor E E) (f : Score E.Cut) :=
  ∀ y, i.hom.push (f.ge y) = f.ge y

lemma Still.right {i : Adaptor E E} {f} (h : Still i f) (U : B.R.Bundle) :
    Still ((Adaptor.id U).tensor i) (f.lcyl U.gen) := by
  intro y
  change (aid _ ⊗ₐ i.hom).push (ambR U E _) = ambR U E _
  rw [ambR_eq,Sb.push_tensor,Mor.aid_push,h]

lemma Still.outer {i : Adaptor E E} {f} (h : Still i f) (U : B.R.Bundle) (g : Score U.Cut) :
    Still ((Adaptor.id U).tensor i) (g.tensor f) := by
  let j := (Adaptor.id U).tensor i
  suffices j.rankHom.mapScore (g.tensor f) = g.tensor f from
    fun y => congrArg (fun t => t.ge y) this
  rw [Score.tensor_def,RankHom.mapScore_add]
  congr 1
  · ext1; funext y
    change (aid _ ⊗ₐ i.hom).push (ambL U E _) = ambL U E _
    rw [ambL_eq,Sb.push_tensor,Mor.aid_push,Mor.push_top,i.hom_epic.range]
  · exact Score.ext (funext (h.right U))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
