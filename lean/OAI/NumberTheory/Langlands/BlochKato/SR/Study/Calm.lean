module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Study.WaveLine

/-!
# Diagonal vanishing

On a good line we control distance cost up to arbitrarily far left,
at arbitrarily small linear rate. Thus in any fixed spectral pairing,
secant error controls actual variation. By shifting the pairing along a
return sequence in the spectrum, we get zero limiting variation. Then
squeeze all other lines between nearby good ones by transverse secants.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study

open Analysis.Langlands
open Filter Real
open scoped Topology RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {S : Study R}
  {x y r m : S.Arg} {d : Bool}

lemma play_sub (d : Bool) (f : Age R.G) (x y r : S.Arg) (n : S.I) :
    play d f y r n - play d f x r n =
      ⟪R.M.vec f, W d y r n - W d x r n⟫ :=
  (inner_sub_right ..).symm

lemma play_bound (d : Bool) (f : Age R.G) (x y r : S.Arg) (n : S.I) :
    |play d f y r n - play d f x r n| ≤
      ‖R.M.vec f‖ * dist (W d y r n) (W d x r n) := by
  rw [play_sub,dist_eq_norm_sub]
  exact abs_real_inner_le_norm ..

lemma Split.other (sp : Split x y m) (lt : x.dest < y.dest) :
    Tendsto (fun n => 1-sp.t n) S.l (𝓝 ((y.dest-m.dest)/(y.dest-x.dest))) := by
  have nz := sub_pos.mpr lt
  convert sp.tend.const_sub 1 using 2
  field_simp
  ring

variable [Nonempty ι] {f : Age R.G} {C : ℝ}

private lemma interp_cost {x y m t : ℝ} (h : t ≤ 1) :
    |y-m| ≤ |(1-t)*x + t*y - m| + (1-t)*|y-x| := by
  have := abs_add_le ((1-t)*x + t*y - m) ((1-t)*(y-x))
  rw [show (1-t)*x + t*y - m + (1-t)*(y-x) = y-m by ring] at this
  simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)] using this

lemma Good.shifted (good : Good d r) (lt : m.dest < y.dest)
    (F : Flex R f C) (b : ℝ) :
    Upper S.l (fun n => |play d (f.slide b) y r n - play d (f.slide b) m r n|)
      (2*C * (amp d b * (S.level d y.dest - S.level d m.dest))) := by
  let gap := 2*C * (amp d b * (S.level d y.dest - S.level d m.dest))
  let N := ‖R.M.vec (f.slide b)‖
  obtain ⟨D,walk⟩ := good.walk y
  have lim₁ : Tendsto (fun u : ℝ => gap + (y.dest-m.dest) * (N*u)) (𝓝[>] 0) (𝓝 gap) := by
    have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((i.const_mul N).const_mul (y.dest-m.dest)).const_add gap
  refine Upper.approach lim₁ ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have far : Tendsto (fun a => y.dest - a) atBot atTop :=
    tendsto_atTop.2 fun q => (eventually_le_atBot (y.dest-q)).mono fun a ha => by linarith
  have lim₂ : Tendsto
      (fun a => gap + (y.dest-m.dest) * (N * (u + (D/u)/(y.dest-a)))) atBot
      (𝓝 (gap + (y.dest-m.dest)*(N*u))) := by
    simpa using ((((far.const_div_atTop (D/u)).const_add u).const_mul N).const_mul
      (y.dest-m.dest)).const_add gap
  refine Upper.approach lim₂ ?_
  filter_upwards [eventually_lt_atBot m.dest] with a ha
  let x := S.atArg a (ha.trans m.neg)
  obtain ⟨sp⟩ := splits (x := x) (m := m) (y := y) ha lt
  have xy : x.dest < y.dest := ha.trans lt
  have rewrite :
      (y.dest-m.dest) * (N * (u + (D/u)/(y.dest-a))) =
        ((y.dest-m.dest)/(y.dest-x.dest)) *
        (N * ((y.dest-x.dest)*u + D/u)) := by
    rw [show x.dest = a from rfl]
    have pos := sub_pos.mpr (ha.trans lt)
    have up : 0 < u := hu
    field_simp
  rw [rewrite]
  have fee := ((walk x xy u hu).scale (show 0 ≤ N from norm_nonneg _)).left_mul
    (sp.other xy) (sp.fits.mono fun _ h => sub_nonneg.mpr h.2.1)
  apply ((chord F d b r sp).add fee).cover
  filter_upwards [sp.fits] with n hn
  have pay := mul_le_mul_of_nonneg_left (play_bound d (f.slide b) x y r n)
    (sub_nonneg.mpr hn.2.1)
  apply le_trans _ (add_le_add le_rfl pay)
  exact interp_cost hn.2.1

omit [Nonempty ι] in
lemma returns (d : Bool) (f : Age R.G) :
    ∃ b : ℕ → ℝ, Tendsto (fun k => amp d (b k)) atTop (𝓝 0) ∧
      Tendsto (fun k => dist (R.M.vec f) (R.M.vec (f.slide (b k)))) atTop (𝓝 0) := by
  obtain ⟨b,hb,ret⟩ := R.valid.recurrent f
  have pos := tendsto_exp_atTop.comp (hb.atTop_div_const (by norm_num : (0:ℝ)<2))
  cases d
  · exact ⟨b, tendsto_inv_atTop_zero.comp pos,
      by simpa using (tendsto_const_nhds (x := R.M.vec f)).dist ret⟩
  · refine ⟨fun k => -b k, ?_, ?_⟩
    · simp only [amp, Bool.cond_true, vol, neg_div, Real.exp_neg]
      exact tendsto_inv_atTop_zero.comp pos
    · apply (tendsto_iff_dist_tendsto_zero.mp ret).congr
      intro k
      rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub, ← map_sub]
      have sub (x y : Age R.G) : (x-y).slide (b k) = x.slide (b k) - y.slide (b k) :=
        Age.left_sub ..
      exact (show _ = ‖R.M.vec ((f-f.slide (-b k)).slide (b k))‖ by
        rw [sub,slide_add,neg_add_cancel,slide_zero]).trans (slide_norm ..)

lemma Good.zero_lt (good : Good d r) (lt : x.dest < y.dest) (F : Flex R f C) :
    Tendsto (fun n => play d f y r n - play d f x r n) S.l (𝓝 0) := by
  obtain ⟨b,hb,ret⟩ := returns d f
  obtain ⟨D,w⟩ := good.walk y
  let cost := (y.dest-x.dest)*1 + D/1
  let err k := dist (R.M.vec f) (R.M.vec (f.slide (b k)))
  have lim : Tendsto (fun k =>
      2*C * (amp d (b k) * (S.level d y.dest - S.level d x.dest)) + err k * cost)
      atTop (𝓝 0) := by
    simpa using ((hb.mul_const (S.level d y.dest - S.level d x.dest)).const_mul (2*C)).add
      (ret.mul_const cost)
  apply Upper.abs_zero
  apply Upper.approach lim
  refine Eventually.of_forall fun k => ?_
  apply ((good.shifted lt F (b k)).add
    ((w x lt 1 one_pos).scale (show 0 ≤ err k from dist_nonneg))).cover
  refine Eventually.of_forall fun n => ?_
  rw [play_sub,play_sub]
  let w := W d y r n - W d x r n
  let a := ⟪R.M.vec f,w⟫
  let z := ⟪R.M.vec (f.slide (b k)),w⟫
  have tri : |a| ≤ |z| + |a-z| := by simpa using abs_add_le z (a-z)
  refine tri.trans (add_le_add le_rfl ?_)
  unfold a z err
  rw [← inner_sub_left,dist_eq_norm_sub,dist_eq_norm_sub]
  exact abs_real_inner_le_norm ..

lemma Good.zero (good : Good d r) (x y) (F : Flex R f C) :
    Tendsto (fun n => play d f y r n - play d f x r n) S.l (𝓝 0) := by
  obtain ⟨a,h⟩ := exists_lt (min x.dest y.dest)
  obtain ⟨hx,hy⟩ := lt_min_iff.mp h
  let m := S.atArg a (hx.trans x.neg)
  have tx := good.zero_lt (show m.dest < x.dest from hx) F
  have ty := good.zero_lt (show m.dest < y.dest from hy) F
  simpa using ty.sub tx

private lemma between_cost {w x y z a b t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |a-b| ≤ |(1-t)*w + t*x - a| + |(1-t)*y + t*z - b| +
      (|w-y| + |x-z|) := by
  have dif (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (p : ℝ) :
      |v*p| ≤ |p| := by
    rw [abs_mul, abs_of_nonneg hv]
    exact mul_le_of_le_one_left (abs_nonneg _) hv'
  have eq : a-b =
      (-((1-t)*w+t*x-a) + ((1-t)*y+t*z-b)) + ((1-t)*(w-y)+t*(x-z)) := by ring
  rw [eq]
  refine (abs_add_le ..).trans (add_le_add ?_ ((abs_add_le ..).trans
    (add_le_add (dif _ (by linarith) (by linarith) _) (dif t ht ht' _))))
  exact (abs_add_le ..).trans_eq (by rw [abs_neg])

lemma bracket {u v : S.Arg} (gu : Good d u) (gv : Good d v)
    (lo : u.dest < r.dest) (hi : r.dest < v.dest)
    (x y) (F : Flex R f C) :
    Upper S.l (fun n => |play d f y r n - play d f x r n|)
      (4*C * (S.level (!d) v.dest - S.level (!d) r.dest)) := by
  obtain ⟨sp⟩ := splits lo hi
  have hx := chord F (!d) 0 x sp
  have hy := chord F (!d) 0 y sp
  have one : amp (!d) 0 = 1 := by cases d <;> simp [amp,vol]
  simp_rw [one,one_mul,slide_zero,play_swap] at hx hy
  have free := Upper.lim (((gu.zero x y F).abs).add (gv.zero x y F).abs)
  have bound := ((hy.add hx).add free)
  simp only [abs_zero] at bound
  apply (bound.mono (by apply le_of_eq; ring)).cover
  exact sp.fits.mono fun n fit => between_cost fit.1 fit.2.1

lemma constant_line (d : Bool) (x y r : S.Arg) (F : Flex R f C) :
    Tendsto (fun n => play d f y r n - play d f x r n) S.l (𝓝 0) := by
  obtain ⟨b,hb⟩ := exists_lt r.dest
  obtain ⟨a,ha⟩ := exists_lt b
  obtain ⟨u,gu,-,ule⟩ := S.good_dense d ha (hb.trans r.neg)
  apply Upper.abs_zero
  intro ε hε
  have lim : Tendsto (fun s => 4*C * (S.level (!d) s - S.level (!d) r.dest))
      (𝓝 r.dest) (𝓝 0) := by
    simpa using ((level_cont (!d) r).tendsto.sub_const
      (S.level (!d) r.dest)).const_mul (4*C)
  obtain ⟨a',b',⟨ha',hb'⟩,ok⟩ := mem_nhds_iff_exists_Ioo_subset.mp (lim (Iio_mem_nhds hε))
  obtain ⟨t,rt,t'⟩ := exists_between (lt_min hb' r.neg)
  obtain ⟨s,rs,st⟩ := exists_between rt
  obtain ⟨tb,tn⟩ := lt_min_iff.mp t'
  obtain ⟨v,gv,sv,vt⟩ := S.good_dense d st tn
  have hi := rs.trans_le sv
  exact bracket gu gv (ule.trans_lt hb) hi x y F ε (ok ⟨ha'.trans hi,vt.trans_lt tb⟩)

/-- Diagonal spectral vanishing for tiles, in shot normalization. -/
theorem calm (S : Study R) {s t} (hs : s < 0) (ht : t < 0)
    {u v : S.I → ℝ} (hu : Tendsto u S.l (𝓝 s)) (hv : Tendsto v S.l (𝓝 t))
    (hf : R.Tile f) :
    Tendsto (fun n => (S.z n).pulse f ((S.z n).ax (u n) (v n))) S.l (𝓝 0) := by
  obtain ⟨_,F⟩ := hf.flex
  let x : S.Arg := ⟨u,s,hs,hu⟩
  let y : S.Arg := ⟨v,t,ht,hv⟩
  let o := S.atArg (-1) (by norm_num)
  have h := constant_line true o x y F
  have k := constant_line false o y o F
  change Tendsto (fun n => play true f o y n - play true f o o n) S.l (𝓝 0) at k
  have anchor (n) : play true f o o n = 0 := by
    change ⟪R.M.vec f, (S.z n).W ((S.z n).ax (-1) (-1))⟫ = 0
    simp [Shot.W]
  have both : Tendsto (play true f x y) S.l (𝓝 0) := by
    simpa [anchor] using h.add k
  exact both

end OAI.NumberTheory.Langlands.BlochKato.SR.Study
