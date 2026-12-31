module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Wave
public import OAI.NumberTheory.Langlands.BlochKato.SR.Upper

/-! # Secants on horizontal and vertical lines -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study

open Analysis.Langlands
open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

structure Arg (S : Study R) where
  seq : S.I → ℝ
  dest : ℝ
  neg : dest < 0
  tend : Tendsto seq S.l (𝓝 dest)

def atArg (S : Study R) (x : ℝ) (hx : x < 0) : S.Arg :=
  ⟨fun _ => x, x, hx, tendsto_const_nhds⟩

variable {S : Study R}

structure Split (x y m : S.Arg) where
  t : S.I → ℝ
  tend : Tendsto t S.l (𝓝 ((m.dest-x.dest)/(y.dest-x.dest)))
  fits : ∀ᶠ n in S.l, 0 ≤ t n ∧ t n ≤ 1 ∧
    x.seq n ≤ y.seq n ∧
    (1-t n)*x.seq n + t n*y.seq n = m.seq n

variable {x y m : S.Arg}

lemma splits (hx : x.dest < m.dest) (hy : m.dest < y.dest) : Nonempty (Split x y m) := by
  refine ⟨fun n => (m.seq n-x.seq n)/(y.seq n-x.seq n),(m.tend.sub x.tend).div (y.tend.sub x.tend)
    (sub_ne_zero.mpr (hx.trans hy).ne'), ?_⟩
  filter_upwards [x.tend.eventually_lt m.tend hx, m.tend.eventually_lt y.tend hy] with n h k
  have pos := sub_pos.mpr (h.trans k)
  refine ⟨(div_pos (sub_pos.mpr h) pos).le, (div_le_one pos).mpr (by linarith),
    (h.trans k).le, ?_⟩
  field_simp
  ring

def pt (d : Bool) (x r : S.Arg) (n : S.I) :=
  (S.z n).ax ((cond d x r).seq n) ((cond d r x).seq n)

def W (d : Bool) (x r : S.Arg) (n : S.I) :=
  (S.z n).W (pt d x r n)

def play (d : Bool) (f : Age R.G) (x r : S.Arg) (n : S.I) :=
  (S.z n).pulse f (pt d x r n)

def lineE (d : Bool) (r : S.Arg) (n : S.I) :=
  cond d (S.z n).Eh (S.z n).Ev (r.seq n)

def Good (d : Bool) (r : S.Arg) : Prop :=
  ∃ C, ∀ᶠ n in S.l, lineE d r n ≤ C

def amp (d : Bool) (b : ℝ) := cond d (vol b) (vol b)⁻¹

def level (S : Study R) (d : Bool) := cond d S.H S.V

lemma pt_swap (d : Bool) (x r : S.Arg) : pt (!d) r x = pt d x r := by cases d <;> rfl

lemma play_swap (d : Bool) (f : Age R.G) (x r : S.Arg) :
    play (!d) f r x = play d f x r := by cases d <;> rfl

private lemma jump_bound {x y m : ℝ} {t : ℝ} (ht : t ≤ 1) (h : x ≤ y) :
    (1-t)*x + t*y - m ≤ y-m := by nlinarith

variable [Nonempty ι]

def single (d : Bool) (x : S.Arg) (n : S.I) :=
  cond d (S.z n).H (S.z n).V (x.seq n)

lemma single_tend (d : Bool) (x : S.Arg) : Tendsto (single d x) S.l (𝓝 (S.level d x.dest)) := by
  cases d
  · exact S.v_slide x.neg x.tend
  · exact S.h_slide x.neg x.tend

lemma level_cont (d : Bool) (x : S.Arg) : ContinuousAt (S.level d) x.dest := by
  cases d
  · exact S.cont_v x.neg
  · exact S.cont_h x.neg

lemma wobble_pt (d : Bool) (x r : S.Arg) :
    Tendsto (fun n => (S.z n).wobble (pt d x r n)) S.l (𝓝 0) :=
  S.wobble (cond d x r).neg (cond d r x).neg (cond d x r).tend (cond d r x).tend

lemma chord {f C} (F : Flex R f C) (d : Bool) (b : ℝ) (r : S.Arg) (sp : Split x y m) :
    Upper S.l (fun n =>
      |(1-sp.t n) * play d (f.slide b) x r n + sp.t n * play d (f.slide b) y r n -
        play d (f.slide b) m r n|)
      (2*C * (amp d b * (S.level d y.dest - S.level d m.dest))) := by
  have negligible : Tendsto (fun n =>
      (S.z n).cost b (pt d x r n) (pt d y r n) (pt d m r n) (sp.t n)) S.l (𝓝 0) := by
    unfold Shot.cost
    simpa using (((((sp.tend.const_sub 1).mul (wobble_pt d x r)).add
      (sp.tend.mul (wobble_pt d y r))).add ((wobble_pt d m r).const_mul 3)).const_mul
        (2*vol b + 2*(vol b)⁻¹))
  have lim := ((((single_tend d y).sub (single_tend d m)).const_mul (amp d b)).add
    negligible |>.const_mul (2*C))
  rw [add_zero] at lim
  apply (Upper.lim lim).cover
  filter_upwards [sp.fits] with n hn
  obtain ⟨ht,ht',xy,e⟩ := hn
  have span : Spans ((S.z n).st (pt d x r n)) ((S.z n).st (pt d y r n))
      ((S.z n).st (pt d m r n)) (sp.t n) := by
    refine ⟨ht,ht',?_⟩
    simp only [Shot.st,pt,(S.z n).ax_interp _ _ _ _ ht ht']
    have same : (1-sp.t n)*r.seq n + sp.t n*r.seq n = r.seq n := by ring
    cases d <;> simp only [Bool.cond_false,Bool.cond_true,e,same]
  refine ((S.z n).wave F b span).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) F.nn)
  apply add_le_add _ le_rfl
  simp only [Shot.jump,pt,Shot.loss_ax,Shot.vis_ax,single,amp]
  have same (a : ℝ) : (1-sp.t n)*a + sp.t n*a - a = 0 := by ring
  have nn : 0 ≤ vol b := (Real.exp_pos _).le
  cases d
  · simp only [Bool.cond_false,same,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (jump_bound ht' ((S.z n).mono_V xy)) (inv_nonneg.mpr nn)
  · simp only [Bool.cond_true,same,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (jump_bound ht' ((S.z n).mono_H xy)) nn

variable {r : S.Arg} {d : Bool}

lemma Good.walk (good : Good d r) (y : S.Arg) :
    ∃ C, ∀ x : S.Arg, x.dest < y.dest → ∀ u, 0 < u →
      Upper S.l (fun n => dist (W d y r n) (W d x r n))
        ((y.dest-x.dest)*u + C/u) := by
  obtain ⟨M,hM⟩ := good
  obtain ⟨v,hv,vn⟩ := exists_between y.neg
  let c := max 1 ((-v)^8)⁻¹
  have hc : 1 ≤ c := le_max_left ..
  have cw : 1 ≤ c * (-v)^8 :=
    calc
      _ = ((-v)^8)⁻¹ * (-v)^8 := by
        have := neg_pos.mpr vn
        exact (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  refine ⟨c*M,fun x hxy u hu => ?_⟩
  apply (Upper.lim (((y.tend.sub x.tend).mul_const u).add_const (c*M/u))).cover
  filter_upwards [x.tend.eventually_lt y.tend hxy, y.tend.eventually (ge_mem_nhds hv),
    x.tend.eventually (le_mem_nhds (sub_one_lt x.dest)),S.wide (x.dest-1),hM]
    with n le upper lower wide h
  have bd : ThetaBand (S.z n).B c (x.seq n) v :=
    .of_weight (wide.trans lower) vn.le hc cw
  have sub := bd.sub le_rfl upper
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h bd.nn) hu.le))
  cases d
  · exact (S.z n).walk_v _ le.le sub hu
  · exact (S.z n).walk_h _ le.le sub hu

lemma line_low (d : Bool) {a b c : ℝ} (le : a ≤ b) {n : S.I}
    (h : ThetaBand (S.z n).B c a b) :
    ∃ v ∈ Set.Icc a b, (b-a) * cond d (S.z n).Eh (S.z n).Ev v ≤ c * (S.z n).energy := by
  cases d
  · rw [← Shot.arθ_Ev]; exact h.low le (S.z n).continuous_Ev (S.z n).Ev_nn
  · rw [← Shot.arθ_Eh]; exact h.low le (S.z n).continuous_Eh (S.z n).Eh_nn

lemma good_dense (S : Study R) (d : Bool) {a b : ℝ} (ab : a < b) (bn : b < 0) :
    ∃ x : S.Arg, Good d x ∧ a ≤ x.dest ∧ x.dest ≤ b := by
  obtain ⟨c,hc⟩ := S.theta_band bn a
  obtain ⟨M,hM⟩ := S.adm.bounded
  let v n := Classical.epsilon fun v => v ∈ Set.Icc a b ∧
    (b-a) * cond d (S.z n).Eh (S.z n).Ev v ≤ c * (S.z n).energy
  have hv : ∀ᶠ n in S.l, v n ∈ Set.Icc a b ∧
      (b-a) * cond d (S.z n).Eh (S.z n).Ev (v n) ≤ c * (S.z n).energy :=
    hc.mono fun _ h => Classical.epsilon_spec (line_low d ab.le h)
  obtain ⟨t,ht,T⟩ := S.compact isCompact_Icc (hv.mono fun _ h => h.1)
  refine ⟨⟨v,t,ht.2.trans_lt bn,T⟩, ⟨c * M/(b-a),?_⟩,ht⟩
  filter_upwards [hc,hM,hv] with n h bound low
  exact (le_div_iff₀' (sub_pos.mpr ab)).mpr
    (low.2.trans (mul_le_mul_of_nonneg_left bound.energy h.nn))

end OAI.NumberTheory.Langlands.BlochKato.SR.Study
