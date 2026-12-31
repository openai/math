module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Replay
public import OAI.NumberTheory.Langlands.BlochKato.HS.BoxMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Nearby lifts through a replay
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Replay
open _root_.Filter
open scoped Topology

variable {I X : Type*} {Y : I → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
  {U : UFrame I} {D : DegreePair X} {F : ∀ i, DegreePair (Y i)}
  (R : Replay U D F)

def d (i) (a b : Y i) := dist a b / R.r i

lemma d_nonneg (i) (a b : Y i) : 0 ≤ R.d i a b :=
  div_nonneg dist_nonneg (R.pos _).le

lemma d_comm (i) (a b) : R.d i a b = R.d i b a := by rw [d,d,dist_comm]

lemma d_triangle (i) (a b c) : R.d i a c ≤ R.d i a b + R.d i b c := by
  unfold d; rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (R.pos _).le

abbrev Near (x : X) (a : ∀ i, Y i) : Prop :=
  Tendsto (fun i => R.d i (a i) (R.play i x)) U.f (𝓝 0)

lemma near_play (x : X) : R.Near x (fun i => R.play i x) := by
  simp only [Near,d,dist_self,zero_div]
  exact tendsto_const_nhds

variable {R} {x y : X} {a b : ∀ i, Y i}

lemma Near.further (h : R.Near x a)
    (hb : Tendsto (fun i => R.d i (b i) (a i)) U.f (𝓝 0)) : R.Near x b := by
  have hl := hb.add h
  rw [zero_add] at hl
  exact squeeze_zero (fun i => R.d_nonneg ..) (fun i => R.d_triangle ..) hl

lemma Near.sep (ha : R.Near x a) (hb : R.Near y b) :
    Tendsto (fun i => R.d i (a i) (b i)) U.f (𝓝 (dist x y)) := by
  have hc : Tendsto (fun i => R.d i (R.play i x) (R.play i y)) U.f
      (𝓝 (dist x y)) := R.sep ..
  have hl := hc.sub (ha.add hb)
  have hu := hc.add (ha.add hb)
  rw [zero_add,sub_zero] at hl
  rw [zero_add,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i => ?_) (fun i => ?_)
  · linarith only [R.d_comm i (a i) (R.play i x),
      R.d_triangle i (R.play i x) (a i) (R.play i y),
      R.d_triangle i (a i) (b i) (R.play i y)]
  · linarith only [R.d_triangle i (a i) (R.play i x) (b i),
      R.d_triangle i (R.play i x) (R.play i y) (b i),
      R.d_comm i (R.play i y) (b i)]

variable [CAT0 X] [∀ i, CAT0 (Y i)]

lemma Near.interp (ha : R.Near x a) (hb : R.Near y b)
    {t : I → ℝ} {s} (ht : Tendsto t U.f (𝓝 s))
    (ht' : ∀ᶠ i in U.f, t i ∈ Set.Icc (0:ℝ) 1) :
    R.Near (interp x y s) (fun i => interp (a i) (b i) (t i)) := by
  let z := Langlands.interp x y s
  have hc := R.near_play z
  have hs := isClosed_Icc.mem_of_tendsto ht ht'
  have hs' : (1-s) * dist x z ^ 2 + s * dist y z ^ 2 - s * (1-s) * dist x y ^ 2 = 0 := by
    rw [dist_comm x z,dist_comm y z,
      dist_interp_left x y hs.1 hs.2, dist_interp_right x y hs.1 hs.2]
    ring
  have ht₁ := ht.const_sub 1
  have hl := ((ht₁.mul ((ha.sep hc).pow 2)).add (ht.mul ((hb.sep hc).pow 2))).sub
    ((ht.mul ht₁).mul ((ha.sep hb).pow 2))
  rw [hs'] at hl
  have h := hl.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => R.d_nonneg ..) ?_ h
  filter_upwards [ht'] with i hi
  apply Real.le_sqrt_of_sq_le
  simp only [d, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (dist_interp_sq_le _ _ _ hi.1 hi.2) (sq_nonneg _)

variable {n : ℕ}

def Match (R : Replay U D F) (v : Box n X) (w : ∀ i, Box n (Y i)) : Prop :=
  ∀ a, R.Near (v a) (fun i => w i a)

lemma Match.eval {v : Box n X} {w : ∀ i, Box n (Y i)}
    (h : R.Match v w) {p : I → Fin n → ℝ} {q} (ht : Tendsto p U.f (𝓝 q))
    (hc : ∀ᶠ i in U.f, InCube (p i)) :
    R.Near (v.eval q) (fun i => (w i).eval (p i)) := by
  induction n with
  | zero => simp only [Box.eval]; exact h _
  | succ n ih =>
    have hf (b) : R.Match (v.face b) (fun i => (w i).face b) := fun _ => h _
    rw [tendsto_pi_nhds] at ht
    have ht' : Tendsto (fun i j => p i (Fin.succ j)) U.f (𝓝 (fun j => q j.succ)) :=
      tendsto_pi_nhds.mpr fun j => ht j.succ
    have hi (b) := ih (hf b) ht' (hc.mono fun _ h' j => h' j.succ)
    simp only [Box.eval_succ]
    exact (hi false).interp (hi true) (ht 0) (hc.mono fun _ h' => h' 0)

end OAI.NumberTheory.Langlands.BlochKato.HS.Replay
