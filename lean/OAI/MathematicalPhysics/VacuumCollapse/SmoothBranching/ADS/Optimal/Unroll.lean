module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Window

/-!
# Long evolution: continuation principle

Propagation and improvement are inputs to `UnrollAPI`; here we prove the
open-closed part, obtaining actual smooth solutions through target time.
Apply the retarded-gauge continuation criterion (`Channel`) with sliding
Sobolev windows. Their bootstrap bounds give low-norm control. Smooth
persistence *for each fixed setup*, from `Trial.estimate`, then gives
compactness; no uniformity of those higher bounds is needed.

This uses the same continuation theory as for evolving with a pump,
but here on empty background, with seed through time 400 (so all
artificial history and initial forcing stay fixed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Unroll

set_option autoImplicit false
noncomputable section

section
open scoped RealArith
open Set Action Action.Map CEFE
open scoped ContDiff FastInstances FastInstances.Normed NoPump

-- Empty background: any period works.

local instance : RM.Period := ⟨1, le_rfl⟩

variable {d : ℕ} {ε β T t : ℝ} {s f : Script}

/-! ## The load -/

def meter (d : ℕ) (ε β : ℝ) : Load :=
  fun t f => max (boxes d (fun _ => ε) 10 t (weyl (toRaw f)))
    (boxes (d+1) (envelope ε β) 0 t (paper f))

lemma env_cont : Continuous (envelope ε β) :=
  continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_id'.neg))

lemma env_pos (he : 0 < ε) (hb : 0 < β) (t) : 0 < envelope ε β t :=
  add_pos he (mul_pos hb (Real.exp_pos _))

lemma smooth_wave (cf : Cm ESU ∞ f) : Cm ESU ∞ (weyl (toRaw f)) :=
  (Along.fixed (K := univ) cf).to_raw.snd.snd.cm ()

lemma smooth_zero : Cm ESU ∞ pump := cm_const

lemma regular [Adapter.SplitAPI] (he : 0 < ε) (hb : 0 < β) :
    (meter d ε β).Regular 400 where
  mono := by
    intro t u ht hu f g cf cg e
    apply max_le_max
    · exact boxes_mono continuous_const (fun _ => he) (by rarith [ht]) hu
        (smooth_wave cf) (smooth_wave cg)
        (fun _ hp => congrArg (fun r : Raw => r.r)
          (toRaw_congr cf cg (Adapter.slab_thick _) e hp))
    · exact boxes_mono env_cont (env_pos he hb) (by rarith [ht]) hu
        (paper_smooth smooth_zero cf) (paper_smooth smooth_zero cg)
        (paper_congr smooth_zero cf cg e)
  cont := by
    intro Y _ t ht hs f hf
    exact (boxes_cont continuous_const (fun _ => he) ht (fun y => by rarith [hs y])
      hf.to_raw.snd.snd).max (boxes_cont env_cont (env_pos he hb) ht
        (fun y => by rarith [hs y]) (hf.to_paper smooth_zero))

lemma meter_le (he : 0 < ε) (hb : 0 < β) (ht : 400 ≤ t) (cf : Cm ESU ∞ f) {c} :
    meter d ε β t f ≤ c ↔ Bounded d ε β c t f := by
  rw [meter, max_le_iff, boxes_le_iff continuous_const (fun _ => he)
    (by rarith [ht]) (smooth_wave cf), boxes_le_iff env_cont (env_pos he hb)
    (by rarith [ht]) (paper_smooth smooth_zero cf)]
  constructor

  · exact fun h => ⟨fun u hu => h.1 u hu.1 hu.2, fun u hu => h.2 u hu.1 hu.2⟩
  · exact fun h => ⟨fun u hu ht => h.curvature u ⟨hu, ht⟩, fun u hu ht => h.history u ⟨hu, ht⟩⟩

/-! ## High persistence -/

lemma vanishing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P a b : ℝ} {k : ℕ} {u v : ESU → E} (h : 0 ≤ P) (he : EqOn u v (iSlab (Icc a b))) :
    Height.cost k (Icc a b) (u-v) ≤ P :=
  (cost_congr (fun _ hp => sub_eq_zero.mpr (he hp))).trans_le (cost_zero.trans_le h)

variable [RM.Primitive] [Height.System]

structure Safe (s : Script) (t : ℝ) (f : Script) : Prop extends Through s t f where
  band (p : ESU) : p ∈ through t → ‖(f p).a‖ ≤ Height.band

section
variable [StillAPI]

omit [Height.System] in
lemma paired [Recovery] (hf : Through s t f) : Energy.BoundPair t f 0 :=
  ⟨fun p hp => ⟨hf.good p hp, background_zero.good p⟩,
    Recovery.phase_variation_of_book background_zero hf.toBook,
    (Recovery.gauged_iff (hf.smooth.sub smooth_zero)).mp hf.gauged⟩

omit [RM.Primitive] [Height.System] in
lemma book_zero [EdgeAPI] : Book 1 t 0 :=
  ⟨smooth_zero, eqOn_refl .., fun p _ => background_zero.good p,
    fun p _ _ => by change Edge p (0 - 0); rw [sub_zero]; exact EdgeAPI.edge_zero _,
    fun p _ => congrFun residual_zero p⟩

variable [Height.API] [EdgeAPI] [Adapter.SplitAPI] [RM.LocalPWAPI] [Recovery]

lemma higher_step (hs : Seed s) {k : ℕ} (hk : 12 ≤ k) (T A : ℝ) :
    ∃ B, ∀ t f, Safe s t f → t ≤ T →
      Map.cost k 1 t (paper f) ≤ A →
      Map.cost (k+1) 1 t (paper f) ≤ B := by
  let P := Map.cost (k+1) 1 400 (paper s)
  have nn : 0 ≤ P := cost_nonneg
  obtain ⟨C, -, hC⟩ := Energy.Trial.estimate hk (d := 1) zero_lt_one le_rfl
    (l := 1) (s₀ := 400) (by norm_num) T A
  refine ⟨C*P, ?_⟩
  intro t f hf ht ha
  have lo : 1 < t := by rarith [hf.length]
  have fits (p) (hp : p ∈ iSlab (Icc 1 t)) := hf.band p ⟨hp.1.2, hp.2⟩
  have fits₀ (p) : ‖((0 : Script) p).a‖ ≤ Height.band := by
    change ‖(0 : Frm TAlg)‖ ≤ _
    rw [norm_zero]
    exact Height.API.band_pos.le
  have good p (hp : p ∈ iSlab (Icc 1 t)) :=
    Height.API.book background_zero hf.toBook lo p hp (fits p hp) (fun _ => wall_zero p)
  have good₀ p (hp : p ∈ iSlab (Icc 1 t)) :=
    Height.API.book background_zero book_zero lo p hp (fits₀ p) (fun _ => wall_zero p)
  have sub : iSlab (Icc (400-1) t) ⊆ iSlab (Icc 1 t) :=
    fun _ hp => ⟨⟨by rarith [hp.1.1], hp.1.2⟩, hp.2⟩
  exact hC {
    t := t
    time := hf.length
    duration := by rarith [ht]
    f := f
    g := 0
    smooth_f := hf.smooth
    smooth_g := smooth_zero
    fits_f := fits
    fits_g := fun p _ => fits₀ p
    pair := paired hf.toThrough
    align := fun p hp => (good p (sub hp)).1
    wall := fun p hp => Height.API.pec_sub (good p (sub hp)).2.1 (good₀ p (sub hp)).2.1
    bg := cost_zero.trans_le (cost_nonneg.trans ha)
    low := ha
    price := P
    pre := (cost_congr (fun _ hp =>
      paper_congr smooth_zero hf.smooth hs.smooth hf.agrees ⟨hp.1.2, hp.2⟩)).le
    res := vanishing nn fun p hp => (hf.actual p hp).trans (congrFun residual_zero p).symm
    reco := vanishing nn fun p hp =>
      (good p (sub hp)).2.2.1.trans (good₀ p (sub hp)).2.2.1.symm
    dir := vanishing nn fun p hp =>
      (good p (sub hp)).2.2.2.trans (good₀ p (sub hp)).2.2.2.symm
  }

lemma higher (hs : Seed s) (T A : ℝ) (k : ℕ) :
    ∃ B, ∀ t f, Safe s t f → t ≤ T →
      Map.cost 12 1 t (paper f) ≤ A →
      Map.cost k (-1) t (paper f) ≤ B := by
  have ex : ∃ B, ∀ t f, Safe s t f → t ≤ T →
      Map.cost 12 1 t (paper f) ≤ A → Map.cost k 1 t (paper f) ≤ B := by
    induction k with
    | zero => exact ⟨A, fun _ _ _ _ h => (cost_order (Nat.zero_le _)).trans h⟩
    | succ k ih =>
      by_cases hk : 12 ≤ k
      · obtain ⟨B, hB⟩ := ih
        obtain ⟨C, hC⟩ := higher_step hs hk T B
        exact ⟨C, fun t f hf ht h => hC t f hf ht (hB t f hf ht h)⟩
      · exact ⟨A, fun _ _ _ _ h => (cost_order (by omega : k+1 ≤ 12)).trans h⟩
  obtain ⟨B, hB⟩ := ex
  refine ⟨Map.cost k (-1) 1 (paper s) + B, fun t f hf ht h => ?_⟩
  apply (cost_split (cm_paper hf.smooth) 1).trans
  exact add_le_add (cost_congr (fun _ hp =>
    paper_congr smooth_zero hf.smooth hs.smooth hf.agrees
      ⟨hp.1.2.trans (by norm_num), hp.2⟩)).le (hB t f hf ht h)

end

/-! ## Getting safety and the initial low bound -/

variable [StillAPI] [MaxwellAPI] [Height.API] [RM.LocalPWAPI]

lemma low (hd : 12 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ ∀ T : ℝ, ∃ A, ∀ {ε β s t f},
      ε ∈ Ioo 0 r → β ∈ Ioo 0 r → Through s t f → t ≤ T →
      Bounded d ε β 1 t f →
        Safe s t f ∧
        (∀ p ∈ through t, Thread (f p).solder 0) ∧
        Map.cost 12 1 t (paper f) ≤ A := by
  obtain ⟨ρ, hρ, g⟩ := thread_radius
  let R := min ρ Height.band
  have hR := lt_min hρ Height.API.band_pos
  obtain ⟨c, hc, sup⟩ := boxes_sup (E := State) 0
  let r := R / (2*(c+1))
  have hr : 0 < r := div_pos hR (by positivity)
  have budget : c * (r+r) ≤ R := by
    rw [← two_mul, ← mul_assoc, mul_comm c]
    exact le_trans (mul_le_mul_of_nonneg_right (show 2*c ≤ 2*(c+1) by rarith) hr.le)
      (mul_div_cancel₀ R (by positivity)).le
  refine ⟨r, hr, fun T => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt T
  refine ⟨(n+1:ℝ) * (r+r), ?_⟩
  intro ε β s t f he hb hf ht hbdd
  have boxes : Boxed (d+1) (fun _ => r+r) 0 t (paper f) := by
    intro x hx hxt
    apply (hbdd.history x ⟨hx, hxt⟩).trans
    rw [one_mul]

    exact add_le_add he.2.le ((mul_le_of_le_one_right hb.1.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans hb.2.le)
  have wide : 0+1 ≤ t := by rarith [hf.length]
  have cm := cm_paper hf.smooth
  have safe (p) (hp : p ∈ through t) : ‖(f p).a‖ ≤ R := by
    rcases le_total 0 p.1 with h | h
    · have small : ‖paper f p‖ ≤ R :=
        (sup wide cm (by omega) boxes [] le_rfl p ⟨⟨h,hp.1⟩,hp.2⟩).trans budget
      rw [paper_eq] at small
      exact (norm_fst_le _).trans ((norm_fst_le (graph f p)).trans small)
    · rw [hf.before ⟨h, hp.2⟩]
      exact (norm_zero (E := Frm TAlg)).trans_le hR.le
  refine ⟨⟨hf, fun p hp => (safe p hp).trans (min_le_right ..)⟩,
    fun p hp => g _ ((safe p hp).trans (min_le_left ..)), ?_⟩
  exact (cost_order (by omega : 12 ≤ d+1)).trans ((cost_mono cm zero_le_one le_rfl).trans
    (boxes.mass cm wide n (by rarith [ht,hn])))

/-! ## Continuation -/

def channel (d : ℕ) (ε β T : ℝ) (s : Script) : Channel Unit :=
  ⟨1, 400, fun _ => s, fun _ => T, meter d ε β⟩

public theorem provide [HalfTheory] [Recovery] [Adapter.SplitAPI] [EdgeAPI] [Restart] :
    UnrollAPI where
  criterion := by
    refine ⟨12, fun d hd => ?_⟩
    obtain ⟨r, hr, h⟩ := low hd
    refine ⟨r, hr, ?_⟩
    intro ε β T s he hb hT hs hi hstrict
    let C := channel d ε β T s
    obtain ⟨A, hA⟩ := h T

    have info {x t f} (hf : C.Run x t f) :
        Through s t f ∧ Bounded d ε β 1 t f :=
      ⟨⟨⟨hf.toBook, hf.gauged⟩, hf.time.1, hf.agrees⟩,
        (meter_le he.1 hb.1 hf.time.1 hf.smooth).mp hf.bound⟩

    have sound : C.Sound :=
      { nonneg := by show 0 ≤ (400:ℝ); norm_num
        begun := by show 1 < (400:ℝ); norm_num
        top := fun _ => hT
        cont := continuous_const
        joint := Along.fixed hs.smooth
        book := fun _ => hs.toBook
        gauged := fun _ => hs.gauged
        regular := regular he.1 hb.1
        background := ⟨smooth_zero, background_zero.good, background_zero.c_zero⟩
        wall := fun _ => Filter.Eventually.of_forall fun _ p _ _ => wall_zero p
        thread := fun hf => (hA he hb (info hf).1 hf.time.2 (info hf).2).2.1
        high := fun k => by
          obtain ⟨B, hB⟩ := higher hs T A k
          refine ⟨B, fun _ t f hf => ?_⟩
          obtain ⟨a,-,b⟩ := hA he hb (info hf).1 hf.time.2 (info hf).2
          exact hB t f a hf.time.2 b }
    have finish : C.OpenRun () := by
      apply sound.finish ((meter_le he.1 hb.1 le_rfl hs.smooth).mpr hi)
      intro t f hf
      have j := hstrict t hf.time.2 f (info hf).1 (info hf).2
      exact ((meter_le he.1 hb.1 hf.time.1 hf.smooth).mpr j).trans_lt (by norm_num)
    obtain ⟨f, hf, -⟩ := finish
    exact ⟨f, info hf⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Unroll.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Unroll
