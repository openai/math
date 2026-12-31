module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Trial
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Launch.Launched
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Upper rate estimate

Use the relative chain trial with the profiles and book from `Launch.Launched`.
Set the error scale via the assumed wave upper bound.
-/

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open Analysis.Langlands LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open scoped unitInterval

variable {F : Frame G} {E : Profile G → ℝ≥0∞} {c : Profile G} {w : ℝ}
variable {φ ψ : TimeGroup G → ℝ} {A B : ℝ}

private structure Tall (c : Profile G) : Prop where
  cc : Continuous c
  one : ∀ x ∈ slab G, 1 ≤ c x
  wt_le : ∀ x ∈ slab G, wt x ≤ c x
  y : ∀ x ∈ slab G, ∀ r ∈ slab G, wt r ≤ c (r*x)

private theorem exists_tall : ∃ c : Profile G, Tall c := by
  obtain ⟨M,k⟩ := exists_wtBound (G := G)
  have wk x hx := (le_add_of_nonneg_left (norm_nonneg _)).trans (k.bound x hx)
  let K := slab G ∪ ((fun z : TimeGroup G × TimeGroup G => z.2*z.1) '' (slab G ×ˢ slab G))
  have cpt : IsCompact K := compact_slab.union
    ((compact_slab.prod compact_slab).image (continuous_snd.mul continuous_fst))
  obtain ⟨f,hf,supp,-,nf,one⟩ := exists_smooth_tsupport cpt (s := univ) univ_mem
  let p : Profile G := ⟨f, .of_continuous hf.continuous supp, fun x => (nf x).1⟩
  let c := M.toNNReal • p
  have eq x (hx : x ∈ K) : M ≤ c x := by
    have e : p x = 1 := one.self_of_nhdsSet hx
    simp [c,e,Real.coe_toNNReal _ (zero_le_one.trans k.one_le)]
  exact ⟨c, continuous_const.mul hf.continuous,
    fun x hx => k.one_le.trans (eq x (.inl hx)),
    fun x hx => (wk x hx).trans (eq x (.inl hx)),
    fun x hx r hr => (wk r hr).trans (eq _ (.inr ⟨(x,r),⟨hx,hr⟩,rfl⟩))⟩

omit [CompactSpace G] [IsMatrixLie G] [BorelSpace G] in
private theorem Tall.dom (cT : Tall c) (p : Input A φ) (x) :
    φ x ≤ c x ∧ wt x * φ x ≤ c x := by
  by_cases z : φ x = 0
  · simp [z]
  have k := p.supp z
  have wx : 0 ≤ wt x := inv_nonneg.mpr (scale_pos _).le
  exact ⟨(p.bounds x).2.trans (cT.one x k),
    (mul_le_of_le_one_right wx (p.bounds x).2).trans (cT.wt_le x k)⟩

omit [CompactSpace G] [BorelSpace G] in
private theorem Tall.shape (cT : Tall c) (p : Input A φ) (q : Input B ψ) :
    ShapeBound c (initial φ ψ) where
  cont := initial_cont p.smooth q.smooth
  nonneg := initial_nonneg φ ψ
  cap := by
    rintro (_|_)
    · intro x y
      apply mul_le_mul_of_nonneg_left _ (scale_pos x).le
      change max (φ x + ψ (y*x⁻¹) - 1) 0 ≤ _
      exact max_le (by linarith [(q.bounds (y*x⁻¹)).2,(cT.dom p x).1]) (c.nonneg x)
    · intro y x
      let r := y*x⁻¹
      change scale x * max (φ x + ψ r - 1) 0 ≤ _
      have ph := (p.bounds x).2
      have ps := (q.bounds r).2
      rcases lt_or_ge 0 (φ x + ψ r - 1) with l|l
      · have high := cT.y x (p.supp (by rw [mem_support]; linarith)) r
          (q.supp (by rw [mem_support]; linarith))
        rw [show r*x=y by simp [r]] at high
        have e : scale x = scale y * wt r := by
          simp [wt,r,scale_mul]
          field_simp [scale_ne_zero]
        exact (mul_le_of_le_one_right (scale_pos x).le (max_le (by linarith) zero_le_one)).trans
          (e.trans_le (mul_le_mul_of_nonneg_left high (scale_pos y).le))
      · rw [max_eq_right l,mul_zero]
        exact mul_nonneg (scale_pos y).le (c.nonneg y)

private theorem bill_int (p : Input A φ) (q : Input B ψ)
    (hh : ShapeBound c (initial φ ψ)) :
    Integrable (F.bill .y (initial φ ψ)) (joint G) := by
  apply (F.bill_y_initial_con p.smooth q.smooth).integrable_of_hasCompactSupport
  have s := c.hasCompactSupport.isCompact
  apply HasCompactSupport.of_support_subset_isCompact (s.prod s)
  rintro ⟨x,y⟩ hz
  have hp : 0 < initial φ ψ (x,y) := by
    apply lt_of_le_of_ne (hh.nonneg _)
    intro e
    exact hz (by rw [Frame.bill, ← e]; simp)
  constructor
  · exact subset_tsupport _ (fun e => by
      have a : initial φ ψ (x,y) ≤ _ := hh.cap .x x y
      rw [e,mul_zero] at a
      exact hp.not_ge a)
  · exact subset_tsupport _ (fun e => by
      have a : initial φ ψ (x,y) ≤ _ := hh.cap .y y x
      rw [e,mul_zero] at a
      exact hp.not_ge a)

omit [CompactSpace G] [BorelSpace G] in
private theorem dir_vanish (F : Frame G) {a : Profile G} (ha : Smooth a)
    {x} (hx : a x = 0) : F.dir a x = 0 := by
  have z := differential.min_zero ha (fun y => hx.trans_le (a.nonneg y))
  simp [Frame.dir,F.left_eq ha,z]

private theorem dir_int (F : Frame G) {a : Profile G} (ha : Smooth a) :
    Integrable (F.dir a) (kappa G) := by
  have cd : Continuous (F.dir a) :=
    (continuous_scale.div_const _).mul
      (continuous_finsetSum _ (fun j _ => (F.left_con ha j).pow _))
  exact cd.integrable_of_hasCompactSupport (.of_support_subset_isCompact
    a.hasCompactSupport.isCompact
    (fun _ h => subset_tsupport _ (fun e => h (dir_vanish F ha e))))

private def ratesum (F : Frame G) := (∑ j, ‖F.V j‖^2) / 2

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsMatrixLie G] in
private theorem ratesum_nonneg (F : Frame G) : 0 ≤ ratesum F := by unfold ratesum; positivity

private theorem dir_bound (F : Frame G) (cT : Tall c) {g : Profile G} (hg : Smooth g)
    (d : ∀ x, ‖leftD g x‖ ≤ A) (s : support g ⊆ slab G) :
    (∫ x, F.dir g x ∂kappa G) ≤ ratesum F * A^2 * c.moment := by
  have i : Integrable (fun x => scale x*c x) (kappa G) := by
    convert (c.weight 1).integrable using 1
    ext x; simp [scale]
  change _ ≤ _ * (∫ x, scale x*c x ∂kappa G)
  rw [← integral_const_mul]
  apply integral_mono (dir_int F hg) (i.const_mul _)
  intro x
  have e := mul_nonneg (ratesum_nonneg F) (sq_nonneg A)
  by_cases z : g x = 0
  · exact (dir_vanish F hg z).trans_le
      (mul_nonneg e (mul_nonneg (scale_pos x).le (c.nonneg x)))
  calc
    F.dir g x ≤ scale x / 2 * (A^2 * ∑ j, ‖F.V j‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (scale_pos x).le (by norm_num))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_pow,F.left_eq hg]
      exact sq_le_sq.mpr (((ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul_of_nonneg_right (d x) (norm_nonneg _))).trans (le_abs_self _))
    _ = ratesum F * A^2 * scale x := by unfold ratesum; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (scale_pos x).le (cT.one x (s z))) e

private def allowance (F : Frame G) (w : ℝ) (c : Profile G) :=
  ratesum F * c.moment + (w*c.moment + 1)

/-- Both g and f profiles will fit the larger derivative scale B' for
the wave error. -/
private def Works (F : Frame G) (E : Profile G → ℝ≥0∞) (w : ℝ) (c : Profile G)
    (A B' : ℝ) : Prop :=
  ∀ a : Profile G, Smooth a → a ≤ c → (∀ x, ‖leftD a x‖ ≤ B') →
    charge E w a ≤ (∫ x, F.dir a x ∂kappa G) + (w*c.moment+1)*A^2

private theorem eventually_works (W : WaveBounds F E) (c : Profile G) (hw : 0 ≤ w)
    (M k : ℝ) (m : 1 ≤ M) (l : 1 ≤ k) :
    ∀ᶠ A in atTop, Works F E w c A (M*(k*A)) := by
  obtain ⟨err,lim,b⟩ := W.upper c
  have p := one_le_mul_of_one_le_of_one_le m l
  have s : 0 < M*k := zero_lt_one.trans_le p
  have e : ∀ᶠ A in atTop, err (M*k*A) / (M*k*A)^2 ≤ 1 / (M*k)^2 :=
    (lim.comp (tendsto_id.const_mul_atTop s)).eventually (ge_mem_nhds (by positivity))
  filter_upwards [e,eventually_ge_atTop 1] with A h ha
  rw [← mul_assoc]
  intro a sm low d
  have u : 1 ≤ M*k*A := one_le_mul_of_one_le_of_one_le p ha
  have em : err (M*k*A) ≤ A^2 := by
    calc
      _ ≤ 1 / (M*k)^2 * (M*k*A)^2 := (div_le_iff₀ (pow_pos (zero_lt_one.trans_le u) _)).mp h
      _ = A^2 := by rw [mul_pow (M*k), ← mul_assoc, one_div,
        inv_mul_cancel₀ (pow_pos s _).ne',one_mul]
  have j : (w-a.mass)*a.moment ≤ w*c.moment*A^2 :=
    (mul_le_mul (sub_le_self _ a.mass_nonneg) (Profile.moment_le_moment low) a.moment_nonneg hw)
    |>.trans (le_mul_of_one_le_right (mul_nonneg hw c.moment_nonneg) (one_le_pow₀ ha))
  unfold charge
  linarith only [b _ u a sm low d, j, em]

private theorem trial (cT : Tall c) (hc : c.mass < w) (p : Input A φ) (q : Input B ψ)
    (n : ℕ) {M} (m : WtBound G M) (a : 1 ≤ A) (ab : A ≤ B)
    (works : Works F E w c A (M*B)) :
    Nonempty (Trial F E c w (initial φ ψ) n (allowance F w c * A^2)) := by
  obtain ⟨T⟩ := Launch.exists_launch p q n
  have gdom (t : I) (x) : T.g t x ≤ c x :=
    (T.L.raw_le p t.property.1 x).trans (cT.dom p x).1
  have fdom (t : I) (x) : T.f t x ≤ c x :=
    (mul_le_mul_of_nonneg_left (T.L.raw_le q (sub_nonneg.mpr t.property.2) x)
      (inv_nonneg.mpr (scale_pos x).le)).trans (cT.dom q x).2
  have sig (u : TimeGroup G → ℝ) (su : Smooth u) (nu : ∀ x, 0 ≤ u x)
      (dom : ∀ x, u x ≤ c x) : IsSignal u :=
    c.isSignal.of_norm_le_norm su.continuous.measurable fun x => by
      rw [Real.norm_of_nonneg (nu x),Profile.norm_apply]; exact dom x
  let g t : Profile G := ⟨T.g t,sig _ (T.smooth_g t) (T.g_nonneg t) (gdom t),T.g_nonneg t⟩
  let f t : Profile G := ⟨T.f t,sig _ (T.smooth_f t) (T.f_nonneg t) (fdom t),T.f_nonneg t⟩
  have fits (u : Profile G) (su : Smooth u) (uc : u ≤ c) : Fits w u :=
    ⟨su,(Profile.mass_le_mass uc).trans_lt hc⟩
  refine ⟨{
    δ := T.δ
    pos := T.L.pos
    g := g
    f := f
    fitsG := fun t => fits _ (T.smooth_g t) (gdom t)
    fitsF := fun t => fits _ (T.smooth_f t) (fdom t)
    boundG := gdom
    boundF := fdom
    down := fun _ _ h => T.g_down h
    up := fun _ _ h => T.f_up h
    start := Profile.ext T.f_start
    stop := Profile.ext T.g_stop
    inner := T.inner
    chargeG := ?_
    chargeF := ?_
    int := fun t => dir_int F (a := f t) (T.smooth_f t)
    book := T.book F
    step := T.step F
    refund := ?_ }⟩
  · intro t
    have d (x) : ‖leftD (g t) x‖ ≤ A := T.L.norm_raw p _ x
    have le : A ≤ M*B := ab.trans
      (le_mul_of_one_le_left (zero_le_one.trans (a.trans ab)) m.one_le)
    apply (works (g t) (T.smooth_g t) (gdom t) (fun x => (d x).trans le)).trans
    have h := dir_bound F cT (g := g t) (T.smooth_g t) d (T.L.raw_supp p t.property.1)
    unfold allowance
    linarith only [h]
  · intro t
    apply (works (f t) (T.smooth_f t) (fdom t)
      (T.L.norm_weighted q (a.trans ab) m (sub_nonneg.mpr t.property.2))).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (ratesum_nonneg F) c.moment_nonneg)) (sq_nonneg _))
  · intro x r
    apply (T.refund F x r).trans
    exact add_le_add le_rfl (mul_le_mul
      (mul_le_mul_of_nonneg_left (cT.dom p x).1 (by norm_num)) (cT.dom q r).2
      (mul_nonneg (inv_nonneg.mpr (scale_pos r).le) (q.bounds r).1)
      (mul_nonneg (by norm_num) (c.nonneg x)))

public theorem hasUpper (W : WaveBounds F E) : HasUpper F E := by
  obtain ⟨c,cT⟩ := exists_tall (G := G)
  refine ⟨c,cT.cc,?_⟩
  obtain ⟨M,m⟩ := exists_wtBound (G := G)
  filter_upwards [eventually_gt_atTop c.mass] with w hc R
  have hw : 0 ≤ w := c.mass_nonneg.trans hc.le
  have an : 0 ≤ allowance F w c :=
    add_nonneg (mul_nonneg (ratesum_nonneg F) c.moment_nonneg)
      (add_nonneg (mul_nonneg hw c.moment_nonneg) zero_le_one)
  refine ⟨(c.mass+c.moment)*allowance F w c + 3*c.mass*c.mass,fun k hk => ?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_works W c hw M k m.one_le hk] with A ha works
  intro φ ψ p q
  have hh := cT.shape p q
  refine ⟨F.initial_valid p.smooth q.smooth hh,_, Approx.const (bill_int p q hh),?_⟩
  intro _ _
  refine .of_forall fun n => ?_
  obtain ⟨T⟩ := trial cT hc p q n m ha
    (le_mul_of_one_le_left (zero_le_one.trans ha) hk) works
  apply T.estimate cT.cc hh hc R (mul_nonneg an (sq_nonneg _))
  rw [add_mul ((c.mass+c.moment)*_), mul_assoc (c.mass+c.moment)]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by have := c.mass_nonneg; positivity)
    (one_le_pow₀ ha))

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
