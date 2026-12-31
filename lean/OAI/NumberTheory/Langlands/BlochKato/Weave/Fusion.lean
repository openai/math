module

public import OAI.NumberTheory.Langlands.BlochKato.Weave.Cell
public import OAI.NumberTheory.Langlands.BlochKato.Weave.Splice
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth.Metrics
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.BlochKato.Turn

/-!
# Fusion of cloth patterns on compatible frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands

open Set Age

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open Descent Stitch

lemma short_turn (b : Bool) {a : Age G} (h : Surface.Short a) :
    Surface.Short (turn b a) := by
  cases b
  · exact h
  · exact h.check

lemma turn_twice (b : Bool) (a : Age G) : turn b (turn b a) = a := by
  cases b <;> simp

lemma range_turn (b : Bool) (a : Age G) : range (turn b a).sig ⊆ range a.sig := by
  cases b
  · exact Subset.rfl
  · rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, (a.sig_check g).symm⟩

variable {ι E : Type} [CompleteLattice E]

def horizontal (i : Bool) (x : Cloth G E ι) (j : ι) : Age G :=
  turn (!i) (x.age j)

def depth (i : Bool) (x : Cloth G E ι) (j : ι) (u : x.I j) : Age G :=
  turn (!i) ((x.pin j).f u)

lemma depth_eq (i) (x : Cloth G E ι) (j u) :
    depth i x j u = (x.lift j - x.val j u) • horizontal i x j :=
  map_smul (turn (!i)) _ _

variable {i : Bool} {x y : Cloth G E ι}
variable [Ranked E] [CutOK E]

lemma depth_nn (a : x.Valid) (j u) : 0 ≤ depth i x j u :=
  turn_nonneg _ ((a.pin j).age_nonneg u)

lemma depth_c (a : x.Valid) (j u) : (depth i x j u).Compact :=
  turn_compact _ ((a.pin j).age_compact u)

variable [Fintype ι]

set_option backward.isDefEq.respectTransparency.types false in
omit [Ranked E] [CutOK E] in
lemma span_horizontal (i) (x : Cloth G E ι) (a) :
    x.span i a = ∑ j, a j • horizontal i x j := by
  unfold Cloth.span
  simp only [map_sum, map_smul, horizontal]

lemma depth_le (a : x.Valid) (j u) : depth i x j u ≤ x.span i x.width := by
  apply le_trans (turn_mono (!i) ((a.pin j).age_le u))
  apply turn_mono
  exact Finset.single_le_sum (f := fun k => (x.pin k).cap) (fun k _ => (a.pin k).nonneg)
    (Finset.mem_univ j)

structure Fusion (i : Bool) (x y : Cloth G E ι) where
  S : Splice (horizontal i x) (horizontal i y)
  xV : x.Valid
  yV : y.Valid
  framed j k s : (x.frame j).Framed (y.frame k s)

lemma fusion (a : x.Valid) (b : y.Valid)
    (fr : ∀ j k s, (x.frame j).Framed (y.frame k s))
    (e : x.age = y.age) (fin : ∀ j, (range (x.age j).sig).Finite) :
    Nonempty (Fusion i x y) := by
  have t : Nonempty (Splice (horizontal i x) (horizontal i y)) := by
    have h : horizontal i x = horizontal i y := by unfold horizontal; rw [e]
    rw [← h]
    apply splice (fun j => turn_nonneg _ (a.nn j)) (fun j => short_turn _ (a.short j))
      _ (fun j => (fin j).subset (range_turn ..))
    intro j k ne
    rw [← turn_inf, a.sep ne, map_zero]
  exact t.map (fun S => ⟨S, a, b, fr⟩)

namespace Fusion

variable (F : Fusion i x y)

def l := F.S.L.prev
def r := F.S.R.prev

abbrev Cell (j : F.S.κ) := x.I (F.l j) × y.I (F.r j)

def frame (j : F.S.κ) : CellFrame E (F.Cell j) := joint _ _ (F.framed (F.l j) (F.r j))

variable (g : TimeGroup G)

def mix (j : F.S.κ) (a b : ℝ) := F.S.L.w j g * a + F.S.R.w j g * b

lemma mix_icc {j : F.S.κ} {a b c d : ℝ} (ac : a ∈ Icc 0 c) (bd : b ∈ Icc 0 d) :
    F.mix g j a b ∈ Icc 0 (F.mix g j c d) :=
  ⟨add_nonneg (mul_nonneg (F.S.L.nn ..) ac.1) (mul_nonneg (F.S.R.nn ..) bd.1),
    add_le_add (mul_le_mul_of_nonneg_left ac.2 (F.S.L.nn ..))
      (mul_le_mul_of_nonneg_left bd.2 (F.S.R.nn ..))⟩

def blend (a b : ι → ℝ) (j : F.S.κ) := F.mix g j (a (F.l j)) (b (F.r j))

/-- Common refinement with summed depths on joint frame. -/
def cloth : Cloth G E F.S.κ where
  age j := turn (!i) (F.S.z j g)
  I := F.Cell
  frame := F.frame
  val j u := F.mix g j (x.val (F.l j) u.1) (y.val (F.r j) u.2)
  lift := F.blend g x.lift y.lift
  width := F.blend g x.width y.width

lemma diff (j : F.S.κ) (u : F.Cell j) :
    (F.cloth g).lift j - (F.cloth g).val j u =
      F.mix g j (x.lift (F.l j) - x.val (F.l j) u.1) (y.lift (F.r j) - y.val (F.r j) u.2) := by
  simp only [cloth, blend, mix, mul_sub]
  ring

lemma tone (j : F.S.κ) :
    (F.cloth g).temp j = (x.temp (F.l j)).scale (F.S.L.w j g) +
      (y.temp (F.r j)).scale (F.S.R.w j g) := by
  have hx : (F.frame j).push Prod.fst = x.frame (F.l j) := fst_joint ..
  have hy : (F.frame j).push Prod.snd = y.frame (F.r j) := snd_joint ..
  unfold Cloth.temp
  rw [← CellFrame.point_scale _ _ (F.S.L.nn ..), ← CellFrame.point_scale _ _ (F.S.R.nn ..),
    ← hx, ← hy, CellFrame.point_push, CellFrame.point_push, ← CellFrame.point_add]
  rfl

lemma valid : (F.cloth g).Valid where
  nn j := turn_nonneg _ ((F.S.gleams j).nn g)
  short j := short_turn _ (F.S.short j g)
  sep := by
    intro j k ne
    simp only [cloth, ← turn_inf, F.S.sep _ ne, map_zero]
  center j := by
    rw [F.tone, Score2.toScore_add, Score.mean_add (Score2.l2 _).l1 (Score2.l2 _).l1]
    simp [Score.mean_scale _ (F.S.L.nn ..), Score.mean_scale _ (F.S.R.nn ..),
      F.xV.center, F.yV.center]
  lift _ := F.mix_icc g (F.xV.lift _) (F.yV.lift _)
  bound _ _ := by erw [F.diff]; exact F.mix_icc g (F.xV.bound ..) (F.yV.bound ..)

lemma horiz (j) : horizontal i (F.cloth g) j = F.S.z j g := turn_twice ..

set_option backward.isDefEq.respectTransparency.types false in
lemma span (a b : ι → ℝ) :
    (F.cloth g).span i (F.blend g a b) = x.span i a + swing g (y.span i b) := by
  rw [span_horizontal, span_horizontal, span_horizontal, map_sum]
  simp only [F.horiz, blend, mix, l, r, add_smul, Finset.sum_add_distrib, map_smul]
  exact congrArg₂ (· + ·) (F.S.L.span a g) (F.S.R.span b g)

lemma depth_dom (j) (u : F.Cell j) :
    depth i (F.cloth g) j u ≤ depth i x (F.l j) u.1 + swing g (depth i y (F.r j) u.2) := by
  erw [depth_eq, depth_eq, depth_eq, F.diff, F.horiz, mix, map_smul, add_smul]
  apply add_le_add
  · rw [mul_comm, mul_smul]
    exact smul_le_smul_of_nonneg_left (F.S.L.part j g) (F.xV.bound ..).1
  · rw [mul_comm, mul_smul]
    exact smul_le_smul_of_nonneg_left (F.S.R.part j g) (F.yV.bound ..).1

set_option backward.isDefEq.respectTransparency.types false in
lemma depth_gleams (j) (u : F.Cell j) :
    Gleams (fun g => depth i (F.cloth g) j u) := by
  simp only [depth_eq, F.horiz]
  refine (F.S.gleams j).smul (fun g => ((F.valid g).bound ..).1) ?_
  simp only [F.diff, mix]
  exact ((F.S.L.continuous j).mul continuous_const).add
    ((F.S.R.continuous j).mul continuous_const)

end Fusion
end Weave

end OAI.NumberTheory.Langlands.BlochKato
