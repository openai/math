module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.MomentAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RfAmplitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI

/-!
# Short averages and readings (Rf9)

* `Short.Quality.shift`: if a field is changed by a slowly varying
  increment, the first and second short moments remain stable.
* Sobolev, continuity and peak estimates for `Slot.read` and the
  observation linear forms (`Slot.observe`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open Micro Ultra Set MeasureTheory
open Freq (N)
open scoped FastInstances

variable [Freq]
local notation "Z" => V 4
local notation "D" => Icc (0 : ℝ) 1

namespace Short

/-! ## Scalar integral estimates -/

omit [Freq] in
theorem integral_pick {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∃ t ∈ D, ‖∫ s in (0 : ℝ)..1, f s‖ ≤ 2 * ‖f t‖ := by
  by_contra! h
  have g := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := 1)
    (C := ‖∫ s in (0 : ℝ)..1, f s‖ / 2) (by
      rw [uIoc_of_le zero_le_one]
      exact fun t ht => (le_div_iff₀' (by norm_num)).mpr (h t ⟨ht.1.le, ht.2⟩).le)
  rw [sub_zero, abs_one, mul_one] at g
  linarith only [h 0 ⟨le_rfl, zero_le_one⟩, norm_nonneg (f 0), g]

theorem integral_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {r : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ D) → ‖f t‖ ≺ₛ r) :
    ‖∫ s in (0 : ℝ)..1, f s‖ ≺ₛ r := by
  obtain ⟨t, ht⟩ := ev_exists.mp (filter_all _i => integral_pick f)
  obtain ⟨m, b⟩ := ev_and.mp ht
  fgrow [b, h t m]

/-! ## Stability algebra -/

abbrev Couple := Hy (Bool → ℝ → ℝ)

def Parallel (F : Couple) : Prop :=
  ((∫ s in (0 : ℝ)..1, F true s) - (∫ s in (0 : ℝ)..1, F false s)) ≺ₛ 1

structure Mild (F : Couple) : Prop where
  cont (b) : Ev (ContinuousOn (F b) D)
  bound (b) (t : Hy ℝ) : Ev (t ∈ D) → F b t ≲ₛ 1

def Shift (F F' : Couple) : Prop :=
  ∃ a : Hy ℝ, a ≲ₛ 1 ∧ ∀ b, ∀ t : Hy ℝ, Ev (t ∈ D) → F' b t - (F b t + a) ≺ₛ 1

section

variable {F G H F' G' : Couple}

theorem Mild.mul (hf : Mild F) (hg : Mild G) : Mild (fun b t => F b t * G b t) :=
  ⟨fun b => filter_all _i => (¡(hf.cont b)).mul ¡(hg.cont b),
    fun b t ht => by fgrow [hf.bound b t ht, hg.bound b t ht]⟩

theorem Mild.one : Mild (fun _ _ => 1) :=
  ⟨fun _ => filter_all _i => continuousOn_const, fun _ _ _ => .refl _⟩

theorem Parallel.one : Parallel (fun _ _ => 1) := by unfold Parallel; fgrow []

private theorem Mild.int (hf : Mild F) (b : Bool) :
    Ev (IntervalIntegrable (F b) volume (0 : ℝ) 1) :=
  (hf.cont b).mono fun c => ContinuousOn.intervalIntegrable (by simpa using c)

theorem Parallel.approx (hf : Parallel F) (hg : Parallel G)
    (mf : Mild F) (mg : Mild G) (mh : Mild H) {a : Hy ℝ} (ha : a ≲ₛ 1)
    (h : ∀ b, ∀ t : Hy ℝ, Ev (t ∈ D) → H b t - F b t - a * G b t ≺ₛ 1) :
    Parallel H := by
  have err (b) : (∫ s in (0 : ℝ)..1, H b s) - (∫ s in (0 : ℝ)..1, F b s) -
      a * (∫ s in (0 : ℝ)..1, G b s) ≺ₛ 1 := by
    have e := integral_small (f := fun t => H b t - F b t - a * G b t) (r := 1)
      (fun t ht => by simp only [Real.norm_eq_abs]; fgrow [h b t ht])
    have eq : Ev ((∫ s in (0 : ℝ)..1, H b s - F b s - a * G b s) =
        (∫ s in (0 : ℝ)..1, H b s) - (∫ s in (0 : ℝ)..1, F b s) -
        a * (∫ s in (0 : ℝ)..1, G b s)) := by
      filter_upwards [mf.int b, mg.int b, mh.int b] with _ i j k
      rw [intervalIntegral.integral_sub (k.sub i) (j.const_mul _),
        intervalIntegral.integral_sub k i, intervalIntegral.integral_const_mul]
    simp only [Real.norm_eq_abs] at e
    fgrow [e, eq]
  unfold Parallel at *
  have aux (x y z u v w c : Hy ℝ) (p : x - y - c*z ≺ₛ 1) (q : u - v - c*w ≺ₛ 1)
      (r : y - v ≺ₛ 1) (s : z - w ≺ₛ 1) (t : c ≲ₛ 1) : x - u ≺ₛ 1 := by
    have eq : Ev (x - u = (x-y-c*z)-(u-v-c*w)+(y-v)+c*(z-w)) := filter_all _i => by ring
    fgrow [p,q,r,s,t,eq]
  exact aux _ _ _ _ _ _ _ (err true) (err false) hf hg ha

theorem Shift.single (h : Shift F F') (mf : Mild F) (mf' : Mild F')
    (pf : Parallel F) : Parallel F' := by
  obtain ⟨a, ha, d⟩ := h
  exact pf.approx .one mf .one mf' ha fun b t ht => by
    simpa only [mul_one, sub_add_eq_sub_sub] using d b t ht

theorem Shift.left (h : Shift F F') (mf : Mild F) (mf' : Mild F')
    (mg : Mild G) (pg : Parallel G) (p : Parallel (fun b t => F b t * G b t)) :
    Parallel (fun b t => F' b t * G b t) := by
  obtain ⟨a, ha, d⟩ := h
  refine p.approx pg (mf.mul mg) mg (mf'.mul mg) ha fun b t ht => ?_
  have e : (F' b t - (F b t + a)) * G b t ≺ₛ 1 := by fgrow [d b t ht, mg.bound b t ht]
  simpa only [sub_add_eq_sub_sub, sub_mul] using e

theorem Shift.pair (h : Shift F F') (i : Shift G G')
    (mf : Mild F) (mf' : Mild F') (mg : Mild G) (mg' : Mild G')
    (pf : Parallel F) (pg : Parallel G)
    (p : Parallel (fun b t => F b t * G b t)) :
    Parallel (fun b t => F' b t * G' b t) := by
  have p₁ := h.left mf mf' mg pg p
  have p₂ : Parallel (fun b t => G b t * F' b t) := by simpa only [mul_comm] using p₁
  simpa only [mul_comm] using i.left mg mg' mf' (h.single mf mf' pf) p₂

end

/-! ## Slowly varying shifts of signal families -/

def SlowDiff (f f' : Hy (Z → ℝ)) : Prop :=
  ∀ x y : Hy Z, Ev (x ∈ domain) → Ev (y ∈ domain) → ‖x - y‖ ≺ₛ 1 →
    (f' x - f x) - (f' y - f y) ≺ₛ 1

omit [Freq] in
theorem legal.base {z v : Z} (h : legal z v) : z ∈ domain := by
  simpa only [zero_smul, add_zero] using h 0 ⟨le_rfl, zero_le_one⟩

variable {σ σ' : Hy ℝ} {z z' v d : Hy Z} {f f' : Hy (Z → ℝ)}

def line (z z' v : Z) (f : Z → ℝ) (b : Bool) (t : ℝ) : ℝ :=
  f ((cond b z' z) + t • v)

theorem Test.single (h : Test σ z z' v d) : Test σ z z' v 0 :=
  ⟨h.long, h.len, filter_all _i => by
    rw [norm_zero, mul_zero]
    exact (mul_nonneg (¡Freq.huge.pos).le (norm_nonneg _)).trans ¡h.len,
    h.near, h.here, h.there, by simpa using h.here, by simpa using h.there⟩

theorem Test.second (h : Test σ z z' v d) : Test σ (z + d) (z' + d) v 0 :=
  ⟨h.long, h.len, h.single.offset,
    filter_all _i => by rw [add_sub_add_right_eq_sub]; exact ¡h.near,
    h.here', h.there', by simpa using h.here', by simpa using h.there'⟩

theorem Test.mono (h : Test σ z z' v d) (g : Ev (σ ≤ σ')) : Test σ' z z' v d :=
  { h with len := filter_all _i => (¡h.len).trans ¡g,
           offset := filter_all _i => (¡h.offset).trans ¡g }

theorem Test.onLine (h : Test σ z z' v d) (b) : Ev (legal (cond b z' z) v) := by
  cases b
  · exact h.here
  · exact h.there

theorem Signal.line (sf : Signal f) (h : Test σ z z' v d) : Mild (line z z' v f) where
  cont b := filter_all _i => (¡sf.cont).comp (continuousOn_const.add
    (continuousOn_id.smul continuousOn_const)) (fun _ => (¡(h.onLine b)) _)
  bound b t ht := sf.bound _ (filter_all _i => (¡(h.onLine b)) t ¡ht)

theorem SlowDiff.line (s : SlowDiff f f') (sf : Signal f) (sf' : Signal f')
    (h : Test σ z z' v d) (small : ‖v‖ ≺ₛ 1) :
    Shift (line z z' v f) (line z z' v f') := by
  have hz := h.here.mono legal.base
  refine ⟨f' z - f z, by fgrow [sf.bound _ hz, sf'.bound _ hz], fun b t ht => ?_⟩
  simp only [Short.line, sub_add_eq_sub_sub]
  refine s _ _ (filter_all _i => (¡(h.onLine b)) t ¡ht) hz ?_
  have e : Ev (‖cond b z' z + t • v - z‖ ≤ N ^ (-0.05 : ℝ) + ‖v‖) := by
    filter_upwards [h.near, ht, Freq.huge.pos] with _ near m p
    rw [add_sub_right_comm]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · cases b
      · simpa using (norm_nonneg _).trans near
      · exact near
    · rw [norm_smul_of_nonneg m.1]
      exact mul_le_of_le_one_left (norm_nonneg _) m.2
  fgrow [e, Freq.large, Freq.huge.pos, small]

theorem Parallel.pair_iff (g : Hy (Z → ℝ)) :
    Parallel (fun b t => line z z' v f b t * line (z+d) (z'+d) v g b t) ↔
    avg (fun x => f x * g (x+d)) z' v - avg (fun x => f x * g (x+d)) z v ≺ₛ 1 := by
  simp only [Parallel, line, Bool.cond_true, Bool.cond_false, avg, add_right_comm]

theorem Quality.shift {I : Type} {f g : Hy (I → Z → ℝ)}
    (h : Quality σ f) (hg : ∀ i : I, Signal (g i)) (hs : ∀ i : I, SlowDiff (f i) (g i))
    (le : Ev (σ' ≤ σ)) (small : σ' ≺ₛ N) : Quality σ' g := by
  have sm {z z' v d : Hy Z} (t : Test σ' z z' v d) : ‖v‖ ≺ₛ 1 := by
    fgrow [t.len, Freq.huge.pos, small]
  refine ⟨hg, ?_, ?_⟩
  · intro i z z' v t
    exact ((hs i).line (h.signal i) (hg i) t (sm t)).single
      ((h.signal i).line t) ((hg i).line t) (h.single i (t.mono le))
  · intro i j z z' v d t
    have u := t.mono le
    exact (Parallel.pair_iff _).mp
      (((hs i).line (h.signal i) (hg i) t (sm t)).pair
        ((hs j).line (h.signal j) (hg j) t.second (sm t))
        ((h.signal i).line t) ((hg i).line t)
        ((h.signal j).line t.second) ((hg j).line t.second)
        (h.single i u.single) (h.single j u.second)
        ((Parallel.pair_iff _).mpr (h.pair i j u)))

end Short

/-! ## Sobolev estimates for reading slots at a spacetime point -/

variable {I J : Type} {X : Indices}

theorem eval_cost {s : ℝ} (hs : 1.5 < s)
    {x : Hy (FSeq 3 I)} {A : Hy ℝ} (h : OBall subpow (vsob s) x A)
    (y : Hy (V 3)) (i : Hy I) : ‖vsynth x y i‖ ≲ₛ A := by
  obtain ⟨r, hr, p⟩ := h
  have f : Fits ((sob s)⁻¹ : Wt (Λ 3)) 1 := fits_one_sob (by linarith only [hs])
  let C := wnorm ((sob s)⁻¹ : Wt (Λ 3)) 1
  have g : Ev (‖vsynth x y i‖ ≤ C * r) := by
    filter_upwards [hr] with _ hb
    have b := hb.pr i
    have summ := b.fits.summable f
    rw [vsynth_apply, synth_eq summ]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · simpa only [norm_mul, norm_osc, one_mul] using summ.norm
    · simpa only [norm_mul, norm_osc, Pi.one_apply, norm_one, one_mul] using f.self.tsum_mul_le b
  fgrow [g,p]

theorem read_interpolate {s t θ : ℝ} {x : Hy (FSeq 3 I)} {A B : Hy ℝ}
    (h : OBall subpow (vsob s) x A) (g : OBall subpow (vsob t) x B)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    OBall subpow (vsob ((1-θ)*s + θ*t)) x (|A| ^ (1-θ) * |B| ^ θ) := by
  obtain ⟨a, ha, p⟩ := h
  obtain ⟨b, hb, q⟩ := g
  refine ⟨a ^ (1-θ) * b ^ θ, filter_all _i => by
    rw [← mix_vsob]; exact (¡ha).interp ¡hb hθ, ?_⟩
  have u {x y : Hy ℝ} (h : x ≲ₛ y) {c : ℝ} (hc : 0 ≤ c) : x ^ c ≲ₛ |y| ^ c :=
    (show x ≲ₛ |y| by fgrow [h]).rpow (Budget.subpow_powers _ _) (.const c)
      (filter_all _i => hc) (filter_all _i => abs_nonneg _)
  exact (u p (sub_nonneg.mpr hθ.2)).mul (u q hθ.1)

def turn (x : V 3) : FOp 3 I I :=
  diagOp (fun k => osc k.1 x)

omit [Freq] in
theorem turn_vsynth (x : V 3) (u : FSeq 3 I) :
    vsynth (turn x u) 0 = vsynth u x := by
  funext i
  change synth (fun k => osc k x * pr i u k) 0 = synth (pr i u) x
  rw [← synth_add, zero_add]

omit [Freq] in
theorem osc_diff (x y : V 3) (p : Λ 3) :
    ‖osc p x - osc p y‖ ≤ 3 * ‖x - y‖ * brk (freq p) := by
  refine (norm_cis_sub_le ..).trans ?_
  rw [← dotProduct_sub, dotProduct, mul_assoc, mul_comm ‖x-y‖]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, brk (freq p) * ‖x - y‖ := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (abs_le_brk ..) (norm_le_pi_norm (x - y) i)
        (abs_nonneg _) (brk_nonneg _))
    _ = _ := by simp

theorem turn_bound (x : Hy (V 3)) (s : ℝ) :
    OBd subpow (vsob s) (vsob s) (turn (I := I) x) 1 := by
  exact ⟨1, filter_all _i => bd_diagOp zero_le_one (fun _ => by simp), .refl _⟩

theorem turn_diff (x y : Hy (V 3)) (s : ℝ) :
    OBd subpow (vsob (s+1)) (vsob s) (turn (I := I) x - turn y) ‖x-y‖ := by
  refine ⟨3 * ‖x-y‖, ?_, by fgrow []⟩
  exact filter_all _i => by
    change Bd _ _ (turn x - turn y) _
    rw [turn, turn, ← map_sub]
    refine bd_diagOp (by positivity) fun k => ?_
    simp only [Pi.sub_apply, vsob_apply, sob_apply, Real.rpow_add (brk_pos _), Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (osc_diff ..)
      (Real.rpow_nonneg (brk_nonneg _) s)).trans (by apply le_of_eq; ring)

theorem time_gap (x y : Hy Z) : x 0 - y 0 ≲ₛ ‖x - y‖ := by
  have h : Ev (|x 0 - y 0| ≤ ‖x - y‖) := filter_all _i => norm_le_pi_norm (x - y) 0
  fgrow [h]

theorem sp_gap (x y : Hy Z) : ‖sp x - sp y‖ ≲ₛ ‖x - y‖ :=
  Budget.Bound.of_le (filter_all _i => norm_nonneg _) (filter_all _i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm (x - y) j.succ))

variable [Later] [QTAPI] [Fintype I] [Fintype J] {m : ℝ} {S : Hy (Slot I J)}

variable {a : Paint} [a.Law]

theorem SmoothSlot.read_cost (h : SmoothSlot a m S)
    {s : ℝ} (hs : 1.5 < s) {x : Hy (FSeq 3 I)} {A : Hy ℝ}
    (hx : OBall subpow (vsob (s+m)) x A) (t : Hy ℝ) (y : Hy (V 3)) (i : Hy J) :
    ‖S.read t x y i‖ ≲ₛ A := by
  simpa only [Slot.read, one_mul] using eval_cost hs
    ((((h.ink t).ord.mono_budget sharp_le).bd s).ap hx) y i

theorem SmoothSlot.step (h : SmoothSlot a m S) (t u : Hy ℝ) (s : ℝ) :
    OBd subpow (vsob (s+m)) (vsob s) (S.op t - S.op u) (t - u) :=
  ((h.smooth 1).lip s t u).mono sharp_le

theorem SmoothSlot.step_read (h : SmoothSlot a m S)
    {x y : Hy Z} {u v : Hy (FSeq 3 I)} {A : Hy ℝ}
    (hu : OBall subpow (vsob (1.505+m)) u A)
    (hv : OBall subpow (vsob (1.505+m)) v A)
    (huv : OBall subpow (vsob (0.505+m)) (u-v) (A*‖x-y‖)) (i : Hy J) :
    ‖S.read (x 0) u (sp x) i - S.read (y 0) v (sp y) i‖ ≲ₛ
        A * ‖x-y‖ ^ (0.004 : ℝ) := by
  have op (z : Hy Z) := ((h.ink (z 0)).ord.mono_budget sharp_le).bd
  have bx := ((op x 1.505).ap hu).trans (show 1 * A ≲ₛ A by fgrow [])
  have by' := ((op y 1.505).ap hv).trans (show 1 * A ≲ₛ A by fgrow [])
  let w : Hy (FSeq 3 J) := turn (sp x) (S.op (x 0) u) - turn (sp y) (S.op (y 0) v)
  have hi : OBall subpow (vsob 1.505) w A :=
    (((turn_bound ..).ap bx).sub ((turn_bound ..).ap by')).trans (by fgrow [])
  have diff : OBall subpow (vsob 0.505) (S.op (x 0) u - S.op (y 0) v) (A*‖x-y‖) := by
    have p := (op x 0.505).ap huv
    have q := (h.step (x 0) (y 0) 0.505).ap
      (hv.vsob_weak (by linarith only))
    exact ((p.trans (by fgrow [])).add (q.trans (by fgrow [time_gap x y]))).congr
      (filter_all _i => by beta_reduce; rw [map_sub, LinearMap.sub_apply, sub_add_sub_cancel])
  have lo : OBall subpow (vsob 0.505) w (A*‖x-y‖) := by
    have p := (turn_bound (sp x) _).ap diff
    have q := (turn_diff (sp x) (sp y) 0.505).ap (by'.vsob_weak (by norm_num))
    exact ((p.trans (by fgrow [])).add (q.trans (by fgrow [sp_gap x y]))).congr
      (filter_all _i => by beta_reduce; rw [map_sub, LinearMap.sub_apply, sub_add_sub_cancel])
  have g := eval_cost (by norm_num)
    (read_interpolate hi lo (θ := 0.004) ⟨by norm_num, by norm_num⟩) 0 i
  simp only [w, map_sub, Pi.sub_apply, turn_vsynth] at g
  exact g.trans (by fgrow [])

def Slot.atPt (S : Slot I J) (u : ℝ → FSeq 3 I) (x : Z) :=
  S.read (x 0) (u (x 0)) (sp x)

theorem SmoothSlot.cont (h : SmoothSlot a m S) {u : Hy (ℝ → FSeq 3 I)} {A : Hy ℝ}
    (hi : ∀ t : Hy ℝ, Ev (t ∈ D) → OBall subpow (vsob (1.505+m)) (u t) A)
    (lo : ∀ t t' : Hy ℝ, Ev (t ∈ D) → Ev (t' ∈ D) →
      OBall subpow (vsob (0.505+m)) (u t - u t') (A * (t-t'))) :
    Ev (ContinuousOn (S.atPt u) Short.domain) := by
  have bound : Ev (∀ i, ∀ x ∈ Short.domain, ∀ y ∈ Short.domain,
      ‖S.atPt u x i - S.atPt u y i‖ ≤ N * |A| * ‖x-y‖ ^ (0.004 : ℝ)) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have g := h.step_read (x := x) (y := y) (hi (x 0) hx) (hi (y 0) hy)
      ((lo (x 0) (y 0) hx hy).trans (by fgrow [time_gap x y])) i
    simp only [Slot.atPt]
    fgrow [g, Freq.large, Freq.huge.pos]
  filter_upwards [bound] with _ b
  refine continuousOn_pi.mpr fun i x hx =>
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.mono (fun y hy => b i y hy x hx)) ?_)
  have c : Continuous (fun y : Z => N * |A| * ‖y-x‖ ^ (0.004 : ℝ)) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ => Or.inr (by norm_num)))
  simpa only [sub_self, norm_zero, Real.zero_rpow (show (0.004 : ℝ) ≠ 0 by norm_num), mul_zero]
    using (c.continuousOn x hx).tendsto

omit [Freq] [Later] [QTAPI] [Fintype I] [Fintype J] in
def Slot.observe (S : Slot I J) (N m : ℝ) (i : J) (x : Z) : FSeq 3 I →ₗ[ℝ] ℝ where
  toFun a := N ^ (-m) * (S.read (x 0) a (sp x) i).re
  map_add' _ _ := by rw [read, read, read, map_add, map_add, Pi.add_apply, Pi.add_apply,
    Complex.add_re, mul_add]
  map_smul' c a := by
    rw [read, read, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
      Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_left_comm _ _ _

def Slot.watch (S : Slot I J) (N m : ℝ) (i : J) (u : ℝ → FSeq 3 I) (x : Z) : ℝ :=
  S.observe N m i x (u (x 0))

omit [Freq] [Later] [QTAPI] [Fintype I] [Fintype J] in
theorem Slot.watch_def (S : Slot I J) (N m : ℝ) (i : J) (u : ℝ → FSeq 3 I) (x : Z) :
    S.watch N m i u x = N ^ (-m) * (S.atPt u x i).re :=
  rfl

omit [Freq] [Later] [QTAPI] [Fintype I] in
theorem Sys.readout_eq (s : Sys I X) (N : ℝ) (u : ℝ → FSeq 3 I) :
    s.readout N u = Sum.elim (fun i => s.L.watch N (-1) i u)
      (fun i => s.U₀.watch N 0 i u) := by
  funext i x
  cases i <;> simp [readout, Slot.watch_def, Slot.atPt]

omit [Later] [QTAPI] [Fintype I] [Fintype J] in
theorem observe_price {x : Hy Z} {u : Hy (FSeq 3 I)} {i : Hy J} {A : Hy ℝ}
    (h : ‖S.read (x 0) u (sp x) i‖ ≲ₛ A) (m : ℝ) :
    S.observe N m i x u ≲ₛ N ^ (-m) * A :=
  .mul (.refl _) ((show (S.read (x 0) u (sp x) i).re ≲ₛ ‖S.read (x 0) u (sp x) i‖ by
    have g : Ev (|(S.read (x 0) u (sp x) i).re| ≤ ‖S.read (x 0) u (sp x) i‖) :=
      filter_all _i => Complex.abs_re_le_norm _
    fgrow [g]).trans h)

omit [Later] in
theorem InkOp.peak_synthesis {T : Hy (FOp 3 I J)} (h : InkOp a subpow m T) {p : Hy ℝ}
    (hp : Dyad p) {u : Hy (FSeq 3 I)} {A : Hy ℝ}
    (hs : Ev (Supported (ann 3 p) u)) (hu : Peak subpow u A) (y : Hy (V 3)) (i : Hy J) :
    ‖vsynth (T u) y i‖ ≲ₛ p ^ m * A := by
  have ann : Annular subpow p {k : Λ 3 | brk (freq k) ∈ Icc (p/3) (3*p)} :=
    fun k hk => brk_same_of_ann _ (by norm_num : (0:ℝ) < 3) (i := (k, ())) hk
  have peak (x : Hy (V 3)) : ‖vsynth u x‖ ≲ₛ A := by
    -- Finite product bound via constant jets.
    have b : AllJetAt subpow A (fun _ : ℝ => vsynth u x) 0 :=
      .pi fun j => .const (hu.at_x _ _)
    exact b.val
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _)))
    (h.sup_band hp.one_le ann hs peak y)

theorem SmoothSlot.observe_peak (h : SmoothSlot a m S) {p : Hy ℝ}
    (hp : Dyad p) {u : Hy (FSeq 3 I)} {A : Hy ℝ} (hu : Peak subpow (lpBand p u) A)
    (i : Hy J) (x : Hy Z) :
    S.observe N m i x (lpBand p u) ≲ₛ N ^ (-m) * (p ^ m * A) :=
  observe_price (InkOp.peak_synthesis ((h.ink _).mono_budget sharp_le) hp
    (hp.one_le.mono fun hp => supported_lpBand hp _) hu _ _) _

omit [Later] [QTAPI] [Fintype I] in
theorem linear_dyads {u : Hy (FSeq 3 I)} {A : Hy ℝ} (hc : Ev (Capped N u))
    {L : Hy (FSeq 3 I →ₗ[ℝ] ℝ)} (g : ∀ p : Hy ℝ, Dyad p → L (lpBand p u) ≲ₛ A) :
    L u ≲ₛ A := by
  have b : |∑ p ∈ dyads N, L (lpBand p u)| ≲ₛ ↑(dyads N).card * A :=
    GRel.norm_hsum_const (R := subpow.Bound) (s := dyads N)
      (f := fun p => L (lpBand p u)) (fun p hp => (g p hp).abs)
  have e : Ev (L u = ∑ p ∈ dyads N, L (lpBand p u)) :=
    filter_all _i => by rw [← map_sum, ¡(cap_sum_eq hc)]
  fgrow [b, e, dyads_card]

theorem SlotGood.read_cost (h : SlotGood m S)
    {s : ℝ} (hs : 1.5 < s) {x : Hy (FSeq 3 I)} {A : Hy ℝ}
    (hx : OBall subpow (vsob (s+m)) x A) (t : Hy ℝ) (y : Hy (V 3)) (i : Hy J) :
    ‖S.read t x y i‖ ≲ₛ A :=
  h.weak.read_cost hs hx t y i

theorem SlotGood.step (h : SlotGood m S) (t u : Hy ℝ) (s : ℝ) :
    OBd subpow (vsob (s+m)) (vsob s) (S.op t - S.op u) (t - u) :=
  h.weak.step t u s

theorem SlotGood.step_read (h : SlotGood m S)
    {x y : Hy Z} {u v : Hy (FSeq 3 I)} {A : Hy ℝ}
    (hu : OBall subpow (vsob (1.505+m)) u A)
    (hv : OBall subpow (vsob (1.505+m)) v A)
    (huv : OBall subpow (vsob (0.505+m)) (u-v) (A*‖x-y‖)) (i : Hy J) :
    ‖S.read (x 0) u (sp x) i - S.read (y 0) v (sp y) i‖ ≲ₛ
        A * ‖x-y‖ ^ (0.004 : ℝ) :=
  h.weak.step_read hu hv huv i

theorem SlotGood.cont (h : SlotGood m S) {u : Hy (ℝ → FSeq 3 I)} {A : Hy ℝ}
    (hi : ∀ t : Hy ℝ, Ev (t ∈ D) → OBall subpow (vsob (1.505+m)) (u t) A)
    (lo : ∀ t t' : Hy ℝ, Ev (t ∈ D) → Ev (t' ∈ D) →
      OBall subpow (vsob (0.505+m)) (u t - u t') (A * (t-t'))) :
    Ev (ContinuousOn (S.atPt u) Short.domain) :=
  h.weak.cont hi lo

omit [Later] in
theorem peak_synthesis {T : Hy (FOp 3 I J)} (h : StdOp subpow m T) {p : Hy ℝ}
    (hp : Dyad p) {u : Hy (FSeq 3 I)} {A : Hy ℝ}
    (hs : Ev (Supported (ann 3 p) u)) (hu : Peak subpow u A) (y : Hy (V 3)) (i : Hy J) :
    ‖vsynth (T u) y i‖ ≲ₛ p ^ m * A :=
  InkOp.peak_synthesis (a := Paint.std) h hp hs hu y i

theorem SlotGood.observe_peak (h : SlotGood m S) {p : Hy ℝ}
    (hp : Dyad p) {u : Hy (FSeq 3 I)} {A : Hy ℝ} (hu : Peak subpow (lpBand p u) A)
    (i : Hy J) (x : Hy Z) :
    S.observe N m i x (lpBand p u) ≲ₛ N ^ (-m) * (p ^ m * A) :=
  h.weak.observe_peak hp hu i x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
