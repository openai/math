module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Raise

/-!
# Transfer through the outer mean

For each book-generating sweep, a comparison on adjusted prices,
long at (i+1,v,j) versus short averaged at scale i.

At each outer sample we have an outer score at every inverse temperature,
the limit of sweep scores as marking length tends to infinity. Shortening
may worsen it (cost increases) by a controlled amount. This amount tends
to zero for long horizons as temperature tends to zero. Therefore readout
hypotheses bounding long from below and short from above imply corresponding
limits (or one-sided whole-sequence bounds) on outer scores. The outer Fatou
property gives the needed bound for averages on the short side.

Short horizon is fixed as temperature tends to zero. The uniform upper
bound hypothesis is transferred back to sweep scores for all sufficiently
low temperatures (then sufficiently large marking lengths), by the
all-ultrafilters principle. After comparison we send the short horizon to
infinity.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open OAI.NumberTheory.BSD.RADCOM.C02 OAI.NumberTheory.RankCircuits
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {P : Type} [Fintype P] {ν : P → ℝ} {R : Rhythm ν}
  {V : Venue R I D} {k : Contact D}
  {A E : Type 1} {T : Tour V A E}
variable {i : ℕ}

lemma avg_smul (x : ℝ) (f : ∀ v, R.Sample i v → ℝ) :
    avg R i (fun v j => x * f v j) = x * avg R i f := by
  simp only [avg, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [Mean.const_mul,mul_left_comm]

lemma avg_sub (f g : ∀ v, R.Sample i v → ℝ) :
    avg R i (fun v j => f v j - g v j) = avg R i f - avg R i g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib,sub_div]

variable [Nonempty P]

lemma avg_score (m : Calibration) (J : ℝ) (f : ∀ v, R.Sample i v → ℝ) :
    avg R i (fun v j => m.score J (f v j)) = m.score J (avg R i f) := by
  unfold Calibration.score
  rw [avg_smul,avg_sub,avg_smul,avg_const]

lemma avg_outer
    (u : ℕ → ℕ → ∀ v, R.Sample i v → ℝ)
    (f : ℕ → ∀ v, R.outer.Sample i v → ℝ)
    (b : ∀ v, R.outer.Sample i v → ℝ)
    (hu : ∀ n m v, Mean.Bounded (u n m v))
    (lim : ∀ n v (j : R.outer.Sample i v),
      Tendsto (fun a : ℕ × R.Sample i v => u n a.1 v a.2) j.1 (𝓝 (f n v j)))
    (bd : ∃ B, ∀ᶠ n in atTop, ∀ v j, f n v j ≤ B)
    (hb : ∀ v, Mean.Bounded (b v))
    (upper : ∀ v j ε, 0 < ε → ∀ᶠ n in atTop, f n v j ≤ b v j + ε)
    {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in far,
      avg R i (u n m) ≤ avg R.outer i b + ε := by
  obtain ⟨B,hB⟩ := bd
  have p v : ∀ᶠ n in atTop, ∀ᶠ m in far,
      (R.mean i v).avg (u n m v) ≤ (R.outer.mean i v).avg (b v) + ε := by
    refine (OuterMean.exists_fatou far (fun _ => R.mean i v)).choose_spec
      (fun n m => u n m v) (b v) (B+1) ?_ (hb v) ?_ _ (lt_add_of_pos_right _ he)

    · filter_upwards [hB] with n hn
      have : ∀ᶠ m in far, ∀ k, u n m v k ≤ B+1 :=
        OuterMean.fiber_uniform far fun j => (lim n v j).eventually
          (ge_mem_nhds ((hn v j).trans_lt (lt_add_one B)))
      exact this.mono fun m hm => ⟨hu n m v,hm⟩
    · intro j x hx
      obtain ⟨d,hd,h⟩ := exists_between (sub_pos.mpr hx)
      filter_upwards [upper v j d hd] with n hn
      exact (lim n v j).eventually (ge_mem_nhds (hn.trans_lt (by linarith)))
  filter_upwards [eventually_all.mpr p] with n hn
  filter_upwards [eventually_all.mpr hn] with m hm
  calc
    _ ≤ avg R.outer i (fun v j => b v j + ε) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) R.mass_pos.le
      rw [Mean.add,Mean.const]
      exact mul_le_mul_of_nonneg_left (hm v) (R.wt_pos v).le
    _ = _ := by rw [avg_add,avg_const]

lemma Calibration.mono (m : Calibration) {J} (hJ : 0 < J) (h : 0 ≤ m.factor J) :
    Monotone (m.score J) := by
  intro x y p; unfold score; gcongr

lemma Calibration.plus (m : Calibration) (J x y) :
    m.score J (x+y) = m.score J x + m.factor J * (J*y) := by unfold score; ring

variable [ScoreAPI] [WidthAPI] [GetsAPI] [Shear.Estimate]

namespace Rise

variable {g : Rise T k} {v : P} {j : R.outer.Sample i v}

def score (g : Rise T k) (e : E) (c : Calibration) (long : Bool)
    (t n m i : ℕ) (v : P) (l : R.Sample i v) : ℝ :=
  c.score (T.clock.J n) (((g.sweep m).band i).adj T long v l (.move e t n))

omit [WidthAPI] [GetsAPI] [Shear.Estimate] in
lemma score_step (g : Rise T k) (h : T.Ready) (e : E) (c : Calibration)
    (t n m i v l) (hc : 0 ≤ c.factor (T.clock.J n)) :
    g.score e c true t n m (i+1) v l ≤ avg R i (g.score e c false t n m i)
      + c.factor (T.clock.J n) * (T.clock.J n * T.penalty i e t n) := by
  unfold score
  rw [avg_score, ← c.plus]
  exact c.mono (T.clock.j_pos n) hc ((g.sweep m).adj h i v l _)

namespace Post

variable (p : g.Post i v j) (e : E) (c : Calibration)

def value (long : Bool) (t n : ℕ) :=
  c.score (T.clock.J n) ((T.ticket long i v (.move e t n)).adjusted p.hand)

omit [Nonempty P] [Shear.Estimate] in
lemma limit (h : T.Ready) (long : Bool) (t n : ℕ) :
    Tendsto (fun a : ℕ × R.Sample i v => g.score e c long t n a.1 i v a.2)
      j.1 (𝓝 (p.value e c long t n)) :=
  let h' := Hand.Mixes.adjusted p.mixes ((h.ticket long i v (.move e t n)).choose_spec)
  ((h'.const_mul _).sub_const _).const_mul _

omit [Nonempty P] in
lemma short (h : T.Ready) (t n : ℕ) (hc : 0 ≤ c.factor (T.clock.J n)) :
    p.value e c false t n ≤ p.wrap.ribbon.response (T.ride i v e)
      c (T.clock.J n) (T.clock.T t) := by
  obtain ⟨b,hb,h⟩ := h.valid e
  have hJ := T.clock.j_pos n
  have ht := T.clock.t_pos t
  exact c.mono hJ hc (p.wrap.adj (mul_pos ht hJ) hb ((h i v).ticket hJ ht)).1

omit [Nonempty P] in
lemma long (h : T.Ready) (t : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, p.wrap.ribbon.response (T.ride i v e)
      c (T.clock.J n) (T.clock.L t n) ≤ p.value e c true t n + ε := by
  obtain ⟨b,hb,h⟩ := h.valid e
  let r := T.ride i v e
  have hc := c.tends.comp T.clock.tendsto_j
  have loss : Tendsto (fun n => cutLoss r.L b (T.clock.L t n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (T.clock.tendsto_l t)
  filter_upwards [hc.eventually (le_mem_nhds one_pos),
    (hc.mul (loss.const_mul 4)).eventually (ge_mem_nhds (show 1 * (4 * 0) < ε by simpa))]
    with n hc hn
  have hJ := T.clock.j_pos n
  have ht := T.clock.l_pos t n
  refine (c.mono hJ hc (p.wrap.adj (mul_pos ht hJ) hb ((h i v).ticket hJ ht)).2).trans ?_
  rw [c.plus]
  apply add_le_add le_rfl

  rw [mul_left_comm (T.clock.J n),cutLoss,← div_div, mul_div_cancel₀ _ hJ.ne']
  exact hn

end Post

omit [Shear.Estimate] in
lemma outer_step (h : T.Ready) (i v) (j : R.outer.Sample (i+1) v)
    (p : g.Post _ _ j) (e : E) (c : Calibration) (t n : ℕ)
    (hc : 0 ≤ c.factor (T.clock.J n))
    {b : ℝ} (bd : ∀ᶠ m in far, avg R i (g.score e c false t n m i) ≤ b) :
    p.value e c true t n ≤ b + c.factor (T.clock.J n) * (T.clock.J n * T.penalty i e t n) := by
  apply le_of_tendsto (p.limit e c h true t n)
  filter_upwards [(fst_tendsto j).eventually bd] with a ha
  exact (g.score_step h e c t n a.1 i v a.2 hc).trans (add_le_add ha le_rfl)

lemma transfers (h : T.Ready) (p : ∀ i v j, g.Post i v j) :
    T.Transfers (fun i v j => (p i v j).wrap.ribbon) := by
  rintro e f ⟨hf,c,d,read,bd⟩ i v j
  change R.outer.avg i f - f ⟨i+1,v,j⟩ ≤ _
  suffices h : ∀ t, R.outer.avg i f - f ⟨i+1,v,j⟩ ≤ T.budget i e + d / T.clock.T t by
    rw [← add_zero (T.budget ..)]
    exact ge_of_tendsto
      ((tendsto_const_nhds.div_atTop T.clock.tendsto_t).const_add _)
      (Eventually.of_forall h)

  intro t
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  have hε : 0 < ε/4 := by positivity
  have lim : Tendsto (fun n => c.factor (T.clock.J n)) atTop (𝓝 1) :=
    c.tends.comp T.clock.tendsto_j
  have nn := lim.eventually (le_mem_nhds one_pos)
  let b (w) (l : R.outer.Sample i w) := d / T.clock.T t - f ⟨i,w,l⟩
  have av : avg R.outer i b = d / T.clock.T t - R.outer.avg i f := by
    rw [show b = fun w l => _ from rfl, avg_sub, avg_const]
    rfl
  have short : ∀ᶠ n in atTop, ∀ᶠ m in far,
      avg R i (g.score e c false t n m i) ≤ avg R.outer i b + ε/4 := by
    refine avg_outer _ _ b ?_ (fun n w l => (p i w l).limit e c h _ _ _) ?_ ?_ ?_ hε
    · intro n m w
      exact (((((g.sweep m).band i).adj_bounded h false w
        (.move e t n)).const_mul _).sub (.const _)).const_mul _
    · obtain ⟨B,q⟩ := bd t
      use B
      filter_upwards [q,nn] with n hn hc
      exact fun w l => ((p i w l).short e c h t n hc).trans (hn ..)
    · exact fun _ => (Mean.Bounded.const _).sub (hf.comp _)
    · intro w l δ hδ
      filter_upwards [(read i w l).short t _ hδ, nn] with n hn hc
      apply ((p i w l).short e c h t n hc).trans
      unfold b
      linarith only [hn]

  have cost := lim.mul (h.pay i e t)
  rw [one_mul] at cost
  obtain ⟨n,hc,hs,hy,hz,hx⟩ :=
    (nn.and (short.and (((p _ v j).long e c h t hε).and
      (((read _ v j).long t _ hε).and (cost.eventually
        (ge_mem_nhds (lt_add_of_pos_right _ hε))))))).exists
  have step := outer_step h i v j (p _ _ _) e c t n hc hs
  rw [av] at step
  linarith only [hy,hz,hx,step]

end Rise

theorem transfer [DigitMove] [FanBound] [SliceAPI] : Transfer := by
  intro P _ _ ν R I τ D V hc A E T h k
  obtain ⟨g⟩ := Rise.make hc h k
  let p i v j := (g.post i v j).some
  exact ⟨g.book,_,g.sharp,fun i v j => (p i v j).agrees,Rise.transfers h p⟩

end OAI.NumberTheory.BSD.RADCOM.Stamp
