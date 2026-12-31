module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Euclid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trail criteria for basins

We give the realizability and basin-building proofs:
`PathTheory`, `Theory`, their grid variants and `Mouth.swell_basin`.

## Turning trails into smooth paths

A Lipschitz leg admits a continuous representative. Slow down and
hold constant at both ends; then apply Steklov averaging at a small
but readable time scale. This is enough for a differentiable path
with representative velocity (and the endpoint representatives
can be prescribed exactly).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

section
open scoped Real
open Ultra ZoomCalc

namespace Steklov
section
open intervalIntegral

private def ave (g : ℝ → V 4) (δ t : ℝ) : V 4 :=
  δ⁻¹ • ∫ s in t..t+δ, g s

variable {g : ℝ → V 4} {δ : ℝ}

private theorem has (c : Continuous g) (t : ℝ) :
    HasDerivAt (ave g δ) (δ⁻¹ • (g (t+δ)-g t)) t := by
  let p (t : ℝ) := ∫ s in 0..t, g s
  have d (t : ℝ) : HasDerivAt p (g t) t :=
    integral_hasDerivAt_right (c.intervalIntegrable ..) (c.stronglyMeasurableAtFilter ..) c.continuousAt
  have e : ave g δ = fun t => δ⁻¹ • (p (t+δ)-p t) := by
    funext t
    unfold ave p
    congr 1
    exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _))
  rw [e]
  have h := (d _).scomp t ((hasDerivAt_id' t).add_const δ)
  rw [one_smul] at h
  exact (h.sub (d t)).const_smul δ⁻¹

private theorem cd (c : Continuous g) : ContDiff ℝ 1 (ave g δ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (has c t).differentiableAt, ?_⟩
  rw [funext fun t => (has (δ:=δ) c t).deriv]
  exact (continuous_const (y:=δ⁻¹)).smul ((c.comp (continuous_id.add continuous_const)).sub c)

private theorem err (c : Continuous g) (p : 0 < δ) {x : V 4} {t b : ℝ}
    (h : ∀ s ∈ Set.Icc t (t+δ), ‖g s - x‖ ≤ b) : ‖ave g δ t - x‖ ≤ b := by
  have e : ave g δ t - x = δ⁻¹ • ∫ s in t..t+δ, g s - x := by
    rw [integral_sub (c.intervalIntegrable ..) intervalIntegrable_const, integral_const,
      add_sub_cancel_left, smul_sub, inv_smul_smul₀ p.ne']
    rfl
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_comm δ]
  have le : t ≤ t+δ := le_add_of_nonneg_right p.le
  exact (norm_integral_le_of_norm_le_const (C:=b) (by
    rw [Set.uIoc_of_le le]
    exact fun s hs => h _ ⟨hs.1.le, hs.2⟩)).trans (by rw [add_sub_cancel_left, abs_of_pos p])

private theorem const (c : Continuous g) (p : 0 < δ) {x : V 4} {t : ℝ}
    (h : ∀ s ∈ Set.Icc t (t+δ), g s = x) :
    ave g δ t = x ∧ deriv (ave g δ) t = 0 := by
  have l := le_add_of_nonneg_right (a:=t) p.le
  rw [(has c _).deriv, h _ ⟨l, le_rfl⟩, h _ ⟨le_rfl, l⟩, sub_self, smul_zero]

  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp
    (err c p (fun _ hs => by rw [h _ hs, sub_self, norm_zero]))), rfl⟩

end

end Steklov

variable [Zoom]

theorem between {a b : K} {u v w : Hy ℝ} (p : Reads a u) (q : Reads b v)
    (h : Ev (w ∈ Set.Icc u v)) : ∃ x ∈ Set.Icc a b, Reads x w := by
  have m : Moderate w := (p.abs.max q.abs).moderate.of_bound (.of_abs_le (h.mono fun h => by
    apply le_trans _ (le_abs_self _)
    exact abs_le.mpr ⟨(neg_le.mp ((neg_le_abs u).trans (le_max_left ..))).trans h.1,
      h.2.trans ((le_abs_self v).trans (le_max_right ..))⟩))
  obtain ⟨x, r⟩ := m.exists_value
  exact ⟨x, ⟨p.le r (h.mono fun H => H.1), r.le q (h.mono fun H => H.2)⟩, r⟩

theorem size_smul (a : K) (x : KV 4) : Cart.size (a • x) = |a| * Cart.size x :=
  ((Reads.rep a).smul (.rep x)).size.uniq
    (((Reads.rep a).abs.mul (Reads.rep x).size).congr (.of_forall (norm_smul (rep a) (rep x)).symm))

namespace Steklov

variable {g : Hy (ℝ → V 4)} {f : K → KV 4} {δ : K} {d : Hy ℝ}

private theorem tracks [TransferTheory] (c : Ev (Continuous g))
    (m : ModelsOn f g Set.univ) (lip : ∀ t s, Cart.size (f s - f t) ≤ 2 * |s-t|)
    (r : Reads δ d) (p : 0 < δ) :
    ModelsOn (fun t => δ⁻¹ • (f (t+δ)-f t)) (deriv (ave g d)) Set.univ ∧

    ∃ F : K → KV 4, ModelsOn F (ave g d) Set.univ ∧
      ∀ t, Cart.size (F t - f t) ≤ 3 * δ := by
  have rd := (Reads.ofNat 3).mul r
  have D : ModelsOn (fun t => δ⁻¹ • (f (t+δ)-f t)) (deriv (ave g d)) Set.univ := by
    intro t _ u ru
    exact ((r.inv p.ne').smul ((m trivial (ru.add r)).sub (m trivial ru))).congr
      (c.mono fun c' => (has c' u).deriv.symm)
  have err' {t : K} {u : Hy ℝ} (ru : Reads t u) : Ev (‖ave g d u - g u‖ ≤ 3*d) := by
    have h : Ev (∀ s ∈ Set.Icc u (u+d), ‖g s-g u‖ ≤ 3*d) := by
      refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
      obtain ⟨s, ⟨l, k⟩, rv⟩ := between ru (ru.add r) hv
      have le := lip t s
      rw [abs_of_nonneg (sub_nonneg.mpr l)] at le
      exact (((m trivial rv).sub (m trivial ru)).size.ev_lt rd (by linarith only [k, p, le])).mono
        fun h => h.le
    exact ((c.and (Reads.zero.ev_lt r p)).and h).mono fun h => err h.1.1 h.1.2 h.2
  have F := models_shadowZ_of_first (A := K) (B := KV 4) (g := ave g d) (U := Set.univ) (by
    intro t _ u ru
    refine ⟨?_, c.mono (fun h => (has h _).differentiableAt), ?_⟩

    · exact (rd.add (m trivial ru).size).moderate.of_bound (.of_abs_le ((err' ru).mono fun h => by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact (norm_le_norm_sub_add _ (g u)).trans
          ((add_le_add_left h _).trans (le_abs_self _))))
    · exact ((D trivial ru).size.congr (c.mono fun h => by
        change ‖deriv (ave g d) u‖ = _
        rw [(has h _).hasFDerivAt.fderiv, (has h _).deriv]
        simp)).moderate)
  exact ⟨D, _, F, fun t =>
    ((F trivial (.rep t)).sub (m trivial (.rep t))).size.le rd (err' (.rep t))⟩

end Steklov

def warm (x : KV 4) : K := |AxK.srad x - 3| + |x 3|

theorem reads_warm [AxK.Theory] {x : KV 4} {X : Hy (V 4)} (r : Reads x X) :
    Reads (warm x) (heat X) :=
  ((AxK.model_srad trivial r).sub (.ofNat 3)).abs.add (r.apply 3).abs

theorem warm_near [AxK.Theory] (x y : KV 4) : warm y ≤ warm x + 4 * Cart.size (x-y) := by
  have b (x y : V 4) : heat y ≤ heat x + 4 * ‖x-y‖ := by
    have p := abs_le.mp (abs_height_sub x y)
    have q := abs_le.mp (show abs (|Ax.srad x-3|-|Ax.srad y-3|) ≤ rad (x-y) from
      (abs_abs_sub_abs_le_abs_sub ..).trans (by rw [sub_sub_sub_cancel_right]; exact abs_srad_sub x y))
    unfold heat
    linarith only [p, q, rad_le_norm (x-y)]
  exact (reads_warm (.rep y)).le ((reads_warm (.rep x)).add
    ((Reads.ofNat 4).mul ((Reads.rep x).sub (.rep y)).size)) (.of_forall (b _ _))

namespace Smooth

variable {h ε : K} {U : Set (KV 4)} {x y z : KV 4}
variable {X Y Z : Hy (V 4)} {C D : ℝ}

structure OK (h ε : K) (U : Set (KV 4)) (x v : KV 4) : Prop where
  fast : Cart.size v ≤ 2
  slow : warm x ≤ 1.9 * K.sqrt h → Cart.size v ≤ 2 * K.sqrt (K.sqrt h)
  near : ∃ z ∈ U, Cart.size (x-z) ≤ ε

/-- A raw path, reading and velocity. -/
def Pack (h ε : K) (U : Set (KV 4)) (X Y : Hy (V 4)) (C : ℝ) : Prop :=
  ∃ (f v : K → KV 4) (F : Hy (ℝ → V 4)),
    Ev (Link X Y C F) ∧ ModelsOn f F Set.univ ∧ ModelsOn v (deriv F) Set.univ ∧
    ∀ t, OK h ε U (f t) (v t)

private theorem trans (r : Reads y Y) (a : Pack h ε U X Y C) (b : Pack h ε U Y Z D) :
    Pack h ε U X Z (C+D) := by
  obtain ⟨f, v, F, lf, mf, mv, hf⟩ := a
  obtain ⟨g, w, G, lg, mg, mw, hg⟩ := b
  have m : ModelsOn (fun t => f t - y + g (t-K.real C)) (splice Y C F G) Set.univ :=
    fun _ _ _ p => ((mf trivial p).sub r).add (mg trivial (p.sub (.real C)))
  have d : ModelsOn (fun t => v t + w (t-K.real C)) (deriv (splice Y C F G)) Set.univ :=
    fun _ _ _ p => ((mv trivial p).add (mw trivial (p.sub (.real C)))).congr
      ((lf.and lg).mono fun h => (h.1.splice_deriv h.2 _).symm)
  refine ⟨_, _, _, (lf.and lg).mono (fun h => h.1.chain h.2), m, d, fun t => ?_⟩
  have u := Reads.rep t

  rcases ev_or.mp (.of_forall (le_total (rep t) C)) with p | p
  · have e := ((lf.and lg).and p).mono (q := fun [_] =>
      splice Y C F G (rep t) = F (rep t) ∧ deriv (splice Y C F G) (rep t) = deriv F (rep t))
      (fun h => h.1.1.splice_l h.1.2 h.2)
    exact (congrArg₂ (OK h ε U)
      (((m trivial u).congr (ev_and.mp e).1).uniq (mf trivial u))
      (((d trivial u).congr (ev_and.mp e).2).uniq (mv trivial u))).mpr (hf _)
  · have e := ((lf.and lg).and p).mono (q := fun [_] =>
      splice Y C F G (rep t) = G (rep t-C) ∧ deriv (splice Y C F G) (rep t) = deriv G (rep t-C))
      (fun h => h.1.1.splice_r h.1.2 h.2)
    exact (congrArg₂ (OK h ε U)
      (((m trivial u).congr (ev_and.mp e).1).uniq (mg trivial (u.sub (.real C))))
      (((d trivial u).congr (ev_and.mp e).2).uniq (mw trivial (u.sub (.real C))))).mpr (hg _)

/-- Get a continuous model with exact endpoints. -/
private theorem pad [FilterTheory] {f : K → KV 4} (l : LiftsOn f (Set.Icc 0 1))
    (p : Reads (f 0) X) (q : Reads (f 1) Y) :
    ∃ G : Hy (ℝ → V 4), ModelsOn f G (Set.Icc 0 1) ∧ Ev (Continuous G ∧ G 0 = X ∧ G 1 = Y) := by
  obtain ⟨F, m, c⟩ := l.exists_continuous
  refine ⟨fun t => F t + (1-t) • (X-F 0) + t • (Y-F 1), ?_, c.mono fun h => ?_⟩
  · intro t ht u r
    have a := p.sub (m ⟨le_rfl, zero_le_one⟩ Reads.zero)
    have b := q.sub (m ⟨zero_le_one, le_rfl⟩ Reads.one)
    have h := ((m ht r).add ((Reads.one.sub r).smul a)).add (r.smul b)
    rw [sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero] at h
    exact h
  · refine ⟨(h.1.add ((continuous_const.sub continuous_id).smul continuous_const)).add
      (continuous_id.smul continuous_const), ?_, ?_⟩ <;> simp

private def key {k : Type} [Field k] [LinearOrder k] (c t : k) : k :=
  min (max (2*t/c - 1/2) 0) 1

private theorem key_lip {c : K} (p : 0 < c) (s t : K) :
    c * |key c s - key c t| ≤ 2 * |s-t| := by
  rw [← le_div_iff₀' p]
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_right, ← sub_div, ← mul_sub, abs_div, abs_mul,
      abs_of_pos p, abs_of_pos (by norm_num : (0:K)<2)]
  · rw [sub_self, abs_zero]; positivity

private theorem key_mem (c t : K) : key c t ∈ Set.Icc 0 1 :=
  ⟨le_min (le_max_right ..) zero_le_one, min_le_right ..⟩

omit [Zoom] in
private theorem key_cont (C : ℝ) : Continuous (key C) :=
  (((((continuous_const.mul continuous_id).div_const C).sub continuous_const).max
    continuous_const).min continuous_const)

open Steklov

omit [Zoom] in
private theorem link {G : ℝ → V 4} (c : Continuous G)
    (p : 0 < C) {δ : ℝ} (d : 0 < δ) (le : δ < C/4) :
    Link (G 0) (G 1) C (ave (G ∘ key C) δ) := by
  have H := c.comp (key_cont C)
  refine ⟨p, cd H, fun {t} h => const H d ?_, fun {t} h => const H d ?_⟩
  · intro s hs
    have k : key C s = 0 := by
      rw [key, max_eq_right (sub_nonpos.mpr ((div_le_iff₀ p).mpr (by linarith only [le, h, hs.2]))),
        min_eq_left zero_le_one]
    exact congrArg G k

  · intro s hs
    have k : key C s = 1 :=
      min_eq_right (le_max_of_le_left (le_sub_iff_add_le.mpr
        ((le_div_iff₀ p).mpr (by linarith only [p, h, hs.1]))))
    exact congrArg G k

private theorem leg [AxK.Theory] [FilterTheory] [TransferTheory]
    (ph : 0 < h) (pe : 0 < ε)
    (px : Reads x X) (py : Reads y Y) (l : Leg h U x y C) :
    Pack h ε U X Y C := by
  obtain ⟨pc, f, rfl, rfl, maps, lifts, both⟩ := l
  obtain ⟨G, m, u⟩ := pad lifts px py
  let c := K.real C
  have p : 0 < c := (map_zero K.real) ▸ K.real_strictMono pc
  let g := f ∘ key c
  have lip (t s : K) : Cart.size (g s - g t) ≤ 2*|s-t| :=
    (both _ (key_mem c t) _ (key_mem c s)).1.trans (key_lip p _ _)
  have mg : ModelsOn g (G ∘ key C) Set.univ := by
    intro t _ v r
    exact m (key_mem _ _) (((((Reads.ofNat 2).mul r).div (.real C) p.ne').sub
      (Reads.one.div (.ofNat 2) (by norm_num))).max Reads.zero |>.min Reads.one)
  have sp := K.sqrt_pos.mpr ph
  obtain ⟨δ, d, r⟩ := exists_between (show 0 < min (ε/3) (min (c/4) (min (K.sqrt h/200) (c*h/2))) by
    positivity)
  obtain ⟨de, dc, ds, dh⟩ := (show δ < ε/3 ∧ δ < c/4 ∧ δ < K.sqrt h/200 ∧ δ < c*h/2 by
    simpa only [lt_min_iff] using r)

  obtain ⟨v, F, mF, e⟩ := tracks (u.mono fun x => x.1.comp (key_cont C)) mg lip (Reads.rep δ) d
  refine ⟨F, _, _, ?_, mF, v, fun t => ?_⟩
  · have b := (Reads.zero.ev_lt (.rep δ) d).and
      ((Reads.rep δ).ev_lt ((Reads.real C).div (.ofNat 4) (by norm_num)) dc)
    exact (u.and b).mono fun h => by
      have v := link h.1.1 pc h.2.1 h.2.2
      rw [h.1.2.1, h.1.2.2] at v
      exact v
  have k := key_lip p (t+δ) t
  rw [add_sub_cancel_left, abs_of_pos d] at k
  constructor
  · rw [size_smul, abs_of_pos (inv_pos.mpr d), inv_mul_le_iff₀ d, mul_comm δ]
    exact (lip t (t+δ)).trans (by rw [add_sub_cancel_left, abs_of_pos d])
  · intro hF
    have hot : Hot h (g t) := by
      change warm (g t) ≤ _
      linarith only [sp, hF, e t, ds, warm_near (F t) (g t)]
    rw [size_smul, abs_of_pos (inv_pos.mpr d), inv_mul_le_iff₀ d, ← mul_assoc, mul_comm δ]
    exact ((both _ (key_mem c t) _ (key_mem c (t+δ))).2 hot
      ((mul_le_mul_iff_right₀ p).mp (k.trans (by linarith only [dh])))).trans
        (mul_le_mul_of_nonneg_right k (K.sqrt_nonneg _))
  · exact ⟨g t, maps (key_mem c t), (e t).trans (by linarith only [de])⟩

variable [AxK.Theory] [FilterTheory] [TransferTheory]

theorem pack (ph : 0 < h) (pe : 0 < ε)
    (px : Reads x X) (py : Reads y Y) (l : Trail h U x y C) :
    Pack h ε U X Y C := by
  induction l generalizing X Y with
  | single l => exact leg ph pe px py l
  | @trans _ y _ _ _ _ _ a b =>
      exact trans (.rep y) (a px (.rep y)) (b (.rep y) py)

end Smooth

end

section
open Ultra ZoomCalc
variable [AxK.Theory] [FilterTheory] [TransferTheory]

theorem pathTheory : PathTheory where
  trail_path _ {h ε U x y C} trail ph pe := by
    obtain ⟨f, v, F, l, m, d, ok⟩ := Smooth.pack ph pe (.rep x) (.rep y) trail
    let c := K.real C
    have p : 0 < c := (map_zero K.real) ▸ K.real_strictMono trail.pos
    have mf : ModelsOn (fun t => f (c*t)) (fun t => F (C*t)) Set.univ :=
      fun _ _ _ r => m trivial ((Reads.real C).mul r)
    refine ⟨_, fun t => c • v (c*t), ?_, ?_, ⟨_, mf⟩, ⟨fun t => C • deriv F (C*t), ?_⟩, fun t => ?_⟩
    · rw [mul_zero]
      exact ((m trivial Reads.zero).congr (l.mono fun h => (h.before le_rfl).1)).uniq (.rep x)
    · rw [mul_one]
      exact ((m trivial (.real C)).congr (l.mono fun h => (h.after le_rfl).1)).uniq (.rep y)

    · exact fun _ _ _ r => (Reads.real C).smul (d trivial ((Reads.real C).mul r))
    refine ⟨mf.hasDifZ_of_first .univ Reads.one ?_, ?_⟩
    · intro u ru
      have a : Ev (HasDerivAt (fun t => F (C*t)) (C • deriv F (C*u)) u) :=
        l.mono fun h => by
          have e := (h.has _).scomp u ((hasDerivAt_id' u).const_mul C)
          rw [mul_one] at e
          exact e
      exact ⟨a.mono fun e => e.differentiableAt,
        ((Reads.real C).smul (d trivial ((Reads.real C).mul ru))).congr
          (a.mono fun e => e.deriv.symm)⟩
    · rw [size_smul, abs_of_pos p]
      obtain ⟨a, b, g⟩ := ok (c*t)
      have le : c*2 ≤ 100*K.real C := by change _ ≤ 100*c; linarith only [p]
      refine ⟨(mul_le_mul_of_nonneg_left a p.le).trans le, fun h => ?_, g⟩
      exact (mul_le_mul_of_nonneg_left (b h) p.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right le (K.sqrt_nonneg _))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Canals.pathTheory

variable [Zoom]

omit [FilterTheory] [TransferTheory] in
private theorem cruise {h ε : K} {U : Set (KV 4)} {x v : KV 4} {X V' : Hy (V 4)} {hr : Hy ℝ}
    (ok : Smooth.OK h ε U x v) (px : Reads x X) (pv : Reads v V') (r : Reads h hr)
    (p : 0 < h) :
    Ev (Cruise hr 50 X V') := by
  have m := (Reads.ofNat 2).mul pv.size
  refine ((m.ev_lt (.ofNat 50) (by linarith only [ok.fast])).mono (q := fun [_] => rad V' ≤ 50)
    fun g => (rad_le_norm _).trans g.le).and (ev_imp.mpr fun g => ?_)
  have l := (reads_warm px).le r.sqrt g
  have s := K.sqrt_pos.mpr p
  have k := ok.slow (by linarith only [l, s])
  exact (m.ev_lt ((Reads.ofNat 50).mul r.sqrt.sqrt)
    (by linarith only [k, K.sqrt_pos.mpr s])).mono fun a => (rad_le_norm _).trans a.le

omit [Zoom] [FilterTheory] [TransferTheory] [AxK.Theory] in
private theorem ride_of_run {h : ℝ} {x y : V 4} {C : ℝ} {W : Set (V 4)} {f : ℝ → V 4}
    (l : Link x y C f) (g : ∀ t ∈ Set.Icc 0 C, f t ∈ W ∧ Cruise h 50 (f t) (deriv f t)) :
    Ride h 50 W x y C f := by
  refine ⟨l, fun t => ?_⟩
  rcases le_total t 0 with p|p

  · have r := g 0 ⟨le_rfl, l.dur.le⟩
    rw [(l.before p).1, (l.before p).2]
    rw [(l.before le_rfl).1, (l.before le_rfl).2] at r
    exact r
  rcases le_total C t with q|q
  · have r := g C ⟨l.dur.le, le_rfl⟩
    rw [(l.after q).1, (l.after q).2]
    rw [(l.after le_rfl).1, (l.after le_rfl).2] at r
    exact r
  exact g _ ⟨p, q⟩

theorem Trail.ride {h ε : K} {x y : KV 4} {C : ℝ} {U : Set (KV 4)}
    {X Y : Hy (V 4)} {hr : Hy ℝ} {W : Hy (Set (V 4))}
    (l : Trail h U x y C) (ph : 0 < h) (pe : 0 < ε)
    (px : Reads x X) (py : Reads y Y) (r : Reads h hr)
    (sub : ∀ z ∈ U, cube z ε ⊆ kernel W) :
    Ev (∃ f, Ride hr 50 W X Y C f) := by
  obtain ⟨f, v, F, L, m, d, ok⟩ := Smooth.pack ph pe px py l
  have run : Ev (∀ t ∈ Set.Icc 0 C, F t ∈ W ∧ Cruise hr 50 (F t) (deriv F t)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun a => ?_
    obtain ⟨t, -, b⟩ := between Reads.zero (.real C) a
    obtain ⟨z, g, k⟩ := (ok t).near
    exact (sub z g k (m trivial b)).and (cruise (ok t) (m trivial b) (d trivial b) r ph)
  exact (L.and run).mono fun h => ⟨_, ride_of_run h.1 h.2⟩

end

/-! ## Cubes and kernels -/

section
open Ultra ZoomCalc Ell
open scoped Real

variable [Zoom]
variable {x y z : KV 4} {X Y Z : Hy (V 4)}
variable {a b c : K} {A B : Hy ℝ} {S W : Hy (Set (V 4))}

theorem size_null : Cart.size (0 : KV 4) = 0 :=
  Reads.zero.size.uniq (Reads.zero.congr (.of_forall (norm_zero.symm)))

theorem size_add (x y : KV 4) : Cart.size (x+y) ≤ Cart.size x + Cart.size y :=
  ((Reads.rep x).add (.rep y)).size.le ((Reads.rep x).size.add (Reads.rep y).size)
    (.of_forall (norm_add_le ..))

theorem size_triangle (x y z : KV 4) :
    Cart.size (x-z) ≤ Cart.size (x-y) + Cart.size (y-z) :=
  sub_add_sub_cancel x y z ▸ size_add (x-y) (y-z)

theorem cube_center (p : 0 ≤ a) : x ∈ cube x a :=
  show Cart.size (x-x) ≤ a by rw [sub_self, size_null]; exact p

theorem cube_symm (p : x ∈ cube y a) : y ∈ cube x a := by
  have e := size_smul (-1) (x-y)
  rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at e
  exact e.trans_le p

theorem cube_trans (p : x ∈ cube y a) (q : y ∈ cube z b) (l : a+b ≤ c) : x ∈ cube z c :=
  (size_triangle x y z).trans ((add_le_add p q).trans l)

theorem cube_mono (l : a ≤ b) : cube x a ⊆ cube x b :=
  fun _ p => le_trans p l

theorem bounded (r : Reads a A) (p : Ev (‖X‖ ≤ A)) : ∃ x : KV 4, Reads x X := by
  have m (i) : Moderate (X i) := r.moderate.of_bound
    (.of_abs_le (p.mono fun h => (coord_le_norm _ i).trans (h.trans (le_abs_self _))))
  exact ⟨_, fun i => (m i).reads⟩

theorem enter_cube (rx : Reads x X) (r : Reads a A) (p : Ev (‖Y-X‖ ≤ A)) :
    ∃ y ∈ cube x a, Reads y Y := by
  obtain ⟨d, q⟩ := bounded r p
  have v := (q.add rx).congr (.of_forall (sub_add_cancel Y X))
  exact ⟨_, (v.sub rx).size.le r p, v⟩

theorem kernel_room (r : Reads a A) (p : cube x a ⊆ kernel S) :
    x ∈ kernel (room A S) :=
  fun _ rx => ev_forall.mpr fun _ => ev_imp.mpr fun h => by
    obtain ⟨y, m, v⟩ := enter_cube rx r (h.mono fun h => (norm_le_rad _).trans h)
    exact p m v

theorem room_kernel (r : Reads a A) (p : x ∈ hull (room A S)) (l : 2*b < a) :
    cube x b ⊆ kernel S := by
  rintro y hy Y ry
  obtain ⟨X, rx, h⟩ := p
  have le := ((Reads.ofNat 2).mul (ry.sub rx).size).ev_lt r
    ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans_lt l)
  exact (h.and le).mono fun k => k.1 Y ((rad_le_norm _).trans k.2.le)

theorem bounded_toe (u : Ev (Ax.srad X ≤ 4)) : ∃ x : KV 4, Reads x (toe X) := by
  apply bounded (Reads.ofNat 4)
  exact u.mono fun g => (norm_le_rad _).trans ((show rad (toe X) = Ax.srad X by
    rw [← sq_eq_sq₀ (rad_nonneg _) (Ax.srad_nonneg _), rad_sq4, toe_srad,
      show toe X 0 = 0 from rfl, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]).trans_le g)

private theorem stack_at [AxK.Theory] (s : Ev (Region S)) (w : Ev (Symm W))
    (h : ∀ x ∈ hull S, |x 3| < 1/2 ∧ stack x ⊆ kernel W) :
    Ev (S ⊆ terminus W) := by
  refine ev_forall.mpr fun X => ev_imp.mpr fun hx => ?_
  have b : Ev (Ax.srad X ≤ 4) := (s.and hx).mono fun k => (k.1.radial _ k.2).2
  obtain ⟨x, rx⟩ := bounded_toe b
  obtain ⟨ht, fill⟩ := h x ⟨_, rx, (s.and hx).mono fun k => (region_symm k.1).toe_mem.mpr k.2⟩
  refine ev_and.mpr ⟨?_, ev_forall.mpr fun Y => ev_imp.mpr fun e => ev_imp.mpr fun p => ?_⟩
  · exact ((rx.apply 3).abs.ev_lt (Reads.one.div (.ofNat 2) (by norm_num)) ht).mono
      fun h => (toe_height _).symm.trans_le h.le

  · obtain ⟨y, ry⟩ := bounded_toe (X := Y) ((e.and b).mono fun k => k.1.trans_le k.2)
    have st : y ∈ stack x :=
      ⟨((AxK.model_srad trivial ry).congr
        (e.mono fun eq => (toe_srad _).trans (eq.trans (toe_srad _).symm))).uniq
        (AxK.model_srad trivial rx), (ry.apply 3).abs.le (rx.apply 3).abs (p.mono fun h =>
          (toe_height _).trans_le (h.trans_eq (toe_height _).symm))⟩
    exact (w.and (fill st ry)).mono fun k => k.1.toe_mem.mp k.2

theorem eq_rep (eq : x 3 = 0) : ∃ X : Hy (V 4), Reads x X ∧ Ev (X 3 = 0) := by
  refine ⟨Function.update (rep x) 3 0, fun i => ?_, .of_forall (Function.update_self ..)⟩
  by_cases p : i = 3
  · subst i
    rw [eq]
    exact Reads.zero.congr (.of_forall (Function.update_self 3 (0:ℝ) (rep x)).symm)
  · exact ((Reads.rep x).apply i).congr (.of_forall (Function.update_of_ne p ..).symm)

end

/-! ## Dawn basins -/

section
open Ultra ZoomCalc Ell
open scoped Real

variable [Zoom] {h θ : K} {hr θr : Hy ℝ} {x : KV 4} {S B T : Hy (Set (V 4))}

theorem Scales.ev (t : Scales h θ hr θr) : Ev (Tiny hr θr) :=
  (((Reads.zero.ev_lt t.reads_h t.h_pos).and (Reads.zero.ev_lt t.reads_θ t.θ_pos)).and
    (t.small.and t.tiny)).mono fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩

/-- Dawn calibration. -/
structure DawnScales (h θ : K) (hr θr : Hy ℝ) : Prop extends Scales h θ hr θr where
  infinitesimal : ∀ r : ℝ, 0 < r → h < K.real r

namespace Grid

def step (θ : ℝ) := √θ / 100

def cut (hr θr : ℝ) (S B : Set (V 4)) (q : ℝ) :=
  carved hr (step θr) (q * step θr) S B

/-- Margin obtainable even for an arbitrarily small (standard)
increment in the voxel width parameter. -/
def gap (θ : K) := K.sqrt θ * K.sqrt (K.sqrt θ)

omit [Zoom] in
private theorem fit {θ q : ℝ} (p : 0 < θ) (u : q ∈ Set.Icc 0.7 0.8) :
    Sizes (step θ) (q * step θ) :=

  have s : 0 < step θ := by unfold step; positivity
  ⟨s, mul_le_mul_of_nonneg_right u.1 s.le, mul_le_mul_of_nonneg_right u.2 s.le⟩

variable (t : DawnScales h θ hr θr) {q q' : ℝ}
include t

theorem reads_step : Reads (K.sqrt θ / 100) (step θr) :=
  t.reads_θ.sqrt.div (.ofNat 100) (by norm_num)

theorem step_pos : 0 < K.sqrt θ / 100 := by
  have p := K.sqrt_pos.mpr t.θ_pos
  positivity

private theorem gap_lt {r : ℝ} (p : 0 < r) :
    2 * gap θ < K.real r * (K.sqrt θ / 100) := by
  have h := t.reads_θ.le t.reads_h (t.ev.mono fun z => z.le_h)
  have hs := h.trans_lt (t.infinitesimal (((r/200)^2)^2) (by positivity))
  have g := K.real_strictMono p
  rw [map_zero] at g
  rw [map_pow, map_pow, map_div₀, map_ofNat] at hs
  have a := K.sqrt_pos.mpr t.θ_pos
  have u : K.sqrt (K.sqrt θ) < K.real r / 200 := by
    rw [← sq_lt_sq₀ (K.sqrt_nonneg _) (by positivity), K.sq_sqrt a.le,
      ← sq_lt_sq₀ a.le (sq_nonneg _), K.sq_sqrt t.θ_pos.le]
    exact hs
  unfold gap
  linarith only [mul_lt_mul_of_pos_left u a]

theorem properties (u : q ∈ Set.Icc 0.7 0.8) (s : Ev (Region S)) (b : Ev (Symm B)) :
    Ev (Basin hr θr (cut hr θr S B q) (terminus (cut hr θr S B q ∩ B))) ∧
    Ev (cut hr θr S B q ⊆ S) := by
  refine ev_and.mp ((t.ev.and (s.and b)).mono ?_)
  rintro _ ⟨z, s, b⟩
  have k := fit z.pos u
  refine ⟨basin z k ?_ ?_ s b, carved_subset k (region_symm s) b⟩
  · unfold step brake
    have le : θr ≤ √hr := z.le_h.trans (Real.le_sqrt_of_sq_le (pow_le_of_le_one z.hpos.le z.hle (by decide)))
    linarith only [Real.sqrt_le_sqrt le, Real.sqrt_nonneg θr]
  · have le : √θr ≤ 1/10^6 :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, z.le_h.trans (z.hsmall.trans (by norm_num))⟩)
    unfold step
    have a := mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg θr)
    rw [← sq, Real.sq_sqrt z.pos.le] at a
    linarith only [a, z.pos]

theorem cut_gap (p : q < q') (m : Ev (S ⊆ T))
    (hx : x ∈ hull (cut hr θr S B q)) :
    cube x (gap θ) ⊆ kernel (cut hr θr T B q') := by
  refine room_kernel ((Reads.real (q'-q)).mul (reads_step t)) ?_ (gap_lt t (sub_pos.mpr p))
  exact hull_mono (m.mono fun g _ h => grid_gap h (core_mono g)
    (by rw [sub_mul, sub_add_cancel])) hx

private theorem pays (C : ℝ) : Ev (C ≤ duration hr) := by
  let M := (C^2) ^ (10:ℕ)
  have l := t.reads_h.ev_lt (.real _) (t.infinitesimal _ (Real.exp_pos (-M)))
  exact (t.ev.and l).mono fun h => Real.le_sqrt_of_sq_le (by
    have q : M ≤ |Real.log hr| :=
      (le_neg.mpr ((Real.log_lt_iff_lt_exp h.1.hpos).mpr h.2).le).trans (neg_le_abs _)
    have a := Real.rpow_le_rpow (by unfold M; positivity) q (by norm_num : (0:ℝ) ≤ 0.1)
    dsimp only [M] at a
    rw [← Real.rpow_natCast_mul (sq_nonneg _), show ((10:ℕ):ℝ) * 0.1 = 1 by norm_num,
      Real.rpow_one] at a
    exact a)

theorem cut_capture [AxK.Theory] [FilterTheory] [TransferTheory]
    (u : q ∈ Set.Icc 0.7 0.8) (hx : RouteOK h θ S B x) :
    cube x (gap θ) ⊆ kernel (cut hr θr S B q) := by
  obtain ⟨z, eq, endzone, C, l⟩ := hx
  obtain ⟨Z, rz, height⟩ := eq_rep eq
  have r := (Reads.ofNat 10).mul (reads_step t)
  have p := K.sqrt_pos.mpr t.θ_pos
  have e := kernel_room r ((cube_mono (by linarith only [p])).trans endzone) rz

  have a := l.ride (W := room (10 * step θr) S) t.h_pos (step_pos t) (.rep x) rz t.reads_h
    (fun _ m _ near => kernel_room r (fun _ g => m (cube_trans g near (by linarith only [p]))))
  have center : Ev (rep x ∈ core hr (step θr) S B) :=
    ((e.and height).and ((pays t C).and a)).mono fun k =>
      let ⟨f, ride⟩ := k.2.2
      ⟨_, k.1.1, k.1.2, _, k.2.1, _, _, ride, 0, (ride.before le_rfl).1⟩
  exact room_kernel ((Reads.real 0.1).mul (reads_step t))
    ⟨_, .rep x, (t.ev.and center).mono fun k => capture (fit k.1.pos u) le_rfl k.2⟩
    (gap_lt t (by norm_num))

end Grid

end

section
open ZoomCalc

theorem theory [AxK.Theory] [FilterTheory] [TransferTheory] : Theory where
  voxel s h v b :=
    have t := DawnScales.mk s h
    have u : (0.7:ℝ) ∈ Set.Icc 0.7 0.8 := ⟨le_rfl, by norm_num⟩
    have p := Grid.properties t u v b
    ⟨_, p.1, p.2, fun _ x => Grid.cut_capture t u x⟩
  at_terminus := stack_at

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Canals.theory

end

/-! ## Clearance from a cone

For renewal we instead have a cone starting at any reservoir point,
with a trail after that first step. We can then use an arbitrarily
small readable Euclidean thickening of the raw reservoir as our basin.
The subtle part is launching routes: the cone is on the outer shadow,
and we need a raw clearance estimate even at launch times reading as
zero. For this we exploit the ball geometry of the thickening.
-/

open Ultra ZoomCalc Ell
open scoped Real

variable [Zoom] {x y z : KV 4} {X Y : Hy (V 4)}
variable {ε θ h : K} {er θr hr : Hy ℝ} {S : Hy (Set (V 4))}

theorem hull_swell (r : Reads ε er) (p : 0 < ε) : hull S ⊆ kernel (swell er S) := by
  rintro x ⟨X, rx, m⟩ Y ry
  have v := ((Reads.ofNat 2).mul (rx.sub ry).size).ev_lt r (by rw [sub_self, size_null, mul_zero]; exact p)
  exact (m.and v).mono fun g => ⟨_, g.1, (rad_le_norm _).trans_lt g.2⟩

theorem swell_hull (r : Reads ε er) (p : x ∈ hull (swell er S)) :
    ∃ y ∈ hull S, y ∈ cube x ε := by
  obtain ⟨X, rx, m⟩ := p
  obtain ⟨Y, g⟩ := ev_exists.mp m
  obtain ⟨y, k, v⟩ := enter_cube rx r (g.mono fun h => (norm_le_rad _).trans h.2.le)
  exact ⟨y, ⟨_, v, (ev_and.mp g).1⟩, k⟩

namespace Mouth

private theorem dot (rx : Reads x X) (ry : Reads y Y) :
    Reads (x ⬝ᵥ y) (X ⬝ᵥ Y) :=
  Reads.sum (fun i _ => (rx.apply i).mul (ry.apply i))

omit [Zoom] in
private theorem expand {k : Type} [Field k] (w v : Fin 4 → k) (t : k) :
    (w + t • v) ⬝ᵥ (w + t • v) = w ⬝ᵥ w + t*(2*(w ⬝ᵥ v)+t*(v ⬝ᵥ v)) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v w]
  ring

omit [Zoom] in
private theorem raw {u y D : V 4} {t : ℝ} (p : 0 ≤ t)
    (h : rad (u-y) < rad (u-(y+t • D))) :
    (u-(y+t • D)) ⬝ᵥ D ≤ 0 := by
  let w := u-(y+t • D)
  have g := (sq_lt_sq₀ (rad_nonneg _) (rad_nonneg _)).mpr h
  rw [rad_sq, rad_sq, show u-y = w+t • D by dsimp [w]; abel, expand] at g
  by_contra! b
  change 0 < w ⬝ᵥ D at b
  have a : 0 ≤ D ⬝ᵥ D := rad_sq D ▸ sq_nonneg _
  exact not_lt.mpr (le_add_of_nonneg_right (by positivity)) g

private def Q (x : KV 4) := x ⬝ᵥ x

private theorem minimal (w v : KV 4)
    (m : ∀ s ∈ Set.Ioc (0:K) 1, Q w ≤ Q (w+s • v)) :
    0 ≤ w ⬝ᵥ v := by
  by_contra! p
  obtain ⟨s, sp, b⟩ := exists_between (show 0 < min 1 (-(w ⬝ᵥ v)/(|v ⬝ᵥ v|+1)) by
    have g := neg_pos.mpr p; positivity)
  have a := m s ⟨sp, (lt_min_iff.mp b).1.le⟩
  rw [Q, Q, expand, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left sp] at a
  linarith only [p, a, (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp b).2,
    mul_le_mul_of_nonneg_left ((le_abs_self (v ⬝ᵥ v)).trans (le_add_of_nonneg_right zero_le_one)) sp.le]

private theorem obstacle {u D : KV 4} {t : K} (e : 0 < ε) (p : t ∈ Set.Icc (0:K) 1)
    (m : u ∈ hull S) (small : Q (u-y) ≤ ε^2)
    (far : ∀ v ∈ hull S, ε^2 ≤ Q (v-(y+t • D)))
    (angle : (u-(y+t • D)) ⬝ᵥ D ≤ 0)
    (cone : ∀ s ∈ Set.Ioc (0:K) 1, u + s • (D-(u-y)) ∈ hull S) :
    False := by
  rcases p.1.eq_or_lt with a|a
  · rw [← a, zero_smul, add_zero] at angle far

    have g := minimal (u-y) (D-(u-y)) fun s hs => small.trans (by
      rw [sub_add_eq_add_sub]
      exact far _ (cone _ hs))
    rw [dotProduct_sub] at g
    exact (sq_pos_of_pos e).not_ge ((far _ m).trans ((sub_nonneg.mp g).trans angle))
  · have b := far _ (cone t ⟨a, p.2⟩)
    rw [show u + t • (D-(u-y)) - (y+t • D) = (1-t) • (u-y) by
          rw [smul_sub, sub_smul, one_smul]; abel, Q, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at b
    have k : (1-t)^2 < 1 := pow_lt_one₀ (sub_nonneg.mpr p.2) (sub_lt_self _ a) (by decide)
    exact (mul_lt_of_lt_one_left (sq_pos_of_pos e) k).not_ge
      (b.trans (mul_le_mul_of_nonneg_left small (sq_nonneg _)))

/-- The cone direction remains valid when launching in the
raw thickening, even at driving times reading as zero. -/
private theorem stays {d : KV 4} {D : Hy (V 4)} {T : Hy ℝ}
    (ry : Reads y Y) (m : Ev (Y ∈ swell er S))
    (re : Reads ε er) (e : 0 < ε)
    (rd : Reads d D) (p : Ev (T ∈ Set.Icc (0:ℝ) 1))
    (cone : ∀ u ∈ hull S, u ∈ cube y ε →
      ∀ s ∈ Set.Ioc (0:K) 1, u + s • (d-(u-y)) ∈ hull S) :
    Ev (Y + T • D ∈ swell er S) := by
  obtain ⟨t, k, rt⟩ := between Reads.zero Reads.one p
  have rz := ry.add (rt.smul rd)
  obtain ⟨U, g⟩ := ev_exists.mp m
  obtain ⟨u, b, ru⟩ := enter_cube ry re (g.mono fun h => (norm_le_rad _).trans h.2.le)
  have mu : u ∈ hull S := ⟨_, ru, (ev_and.mp g).1⟩
  by_contra f
  have far : Ev (∀ v ∈ S, er ≤ rad (v-(Y+T • D))) :=
    (ev_not.mpr f).mono fun a v h => le_of_not_gt fun z => a ⟨v, h, z⟩
  have ep := Reads.zero.ev_lt re e
  refine obstacle e k mu ((dot (ru.sub ry) (ru.sub ry)).le (re.pow 2) ?_) ?_ ?_ (cone _ mu b)
  · exact g.mono fun h => (rad_sq _).symm.trans_le
      (pow_le_pow_left₀ (rad_nonneg _) h.2.le 2)

  · rintro v ⟨V', r, a⟩
    exact (re.pow 2).le (dot (r.sub rz) (r.sub rz)) (((ep.and far).and a).mono fun h =>
      (pow_le_pow_left₀ h.1.1.le (h.1.2 _ h.2) 2).trans_eq (rad_sq _))
  · exact (dot (ru.sub rz) rd).le Reads.zero (((p.and g).and far).mono fun h =>
      raw h.1.1.1 (h.1.2.2.trans_le (h.2 _ h.1.2.1)))

omit [Zoom] in
private theorem via {X P : V 4} {W : Set (V 4)} {θ : ℝ}
    (h : ∀ Y ∈ W, rad (Y-X) ≤ 2*θ → ∀ T ∈ Set.Icc (0:ℝ) 1,
      ∀ D, rad (D-P) ≤ 2*θ → Y + T • D ∈ W) :
    Launch θ W X P := by
  rintro Y m k T p Z g
  rw [mul_comm 2 T, mul_assoc] at g
  rcases p.1.eq_or_lt with z|z
  · rw [← z, zero_mul, zero_smul, add_zero] at g
    rwa [sub_eq_zero.mp (rad_eq_zero.mp (le_antisymm g (rad_nonneg _)))]
  · let D := T⁻¹ • (Z-Y)
    have eq : Z = Y + T • D := by rw [smul_inv_smul₀ z.ne', add_sub_cancel]
    rw [eq, add_sub_add_left_eq_sub, ← smul_sub, rad_smul, abs_of_pos z] at g
    exact eq.symm ▸ h Y m k T p D ((mul_le_mul_iff_right₀ z).mp g)

private theorem launch {x₀ c : KV 4} {P : Hy (V 4)} {ρ : K}
    (rx : Reads x X) (near : x₀ ∈ cube x ε)
    (re : Reads ε er) (e : 0 < ε) (rθ : Reads θ θr)
    (dir : Reads (x₀+c-x) P)
    (k₁ : ε + 2*θ + ε ≤ ρ)
    (k₂ : ε + 2*θ + ε ≤ ρ^2)
    (cone : ∀ u ∈ hull S, Cart.size (u-x₀) ≤ ρ →
      ∀ s ∈ Set.Ioc (0:K) 1, cube (u + s • c) (s * ρ^2) ⊆ hull S) :
    Ev (Launch θr (swell er S) X P) := by
  have a := (Reads.ofNat 2).mul rθ
  refine Ev.mono ?_ (fun h => via h)
  refine ev_forall.mpr fun Y => ev_imp.mpr fun m => ev_imp.mpr fun b =>
    ev_forall.mpr fun T => ev_imp.mpr fun p =>
      ev_forall.mpr fun D => ev_imp.mpr fun q => ?_
  obtain ⟨y, g, ry⟩ := enter_cube rx a (b.mono fun b => (norm_le_rad _).trans b)
  obtain ⟨d, f, rd⟩ := enter_cube dir a (q.mono fun q => (norm_le_rad _).trans q)
  refine stays ry m re e rd p fun u h i s pos =>
    cone _ h (cube_trans (cube_trans i g le_rfl) (cube_symm near) k₁) _ pos ?_
  change Cart.size (_ - _) ≤ _
  rw [add_sub_add_left_eq_sub, ← smul_sub, size_smul, abs_of_pos pos.1]
  apply mul_le_mul_of_nonneg_left _ pos.1.le

  rw [show d - (u-y) - c = x₀-x + (d-(x₀+c-x)) + (y-u) by abel]
  exact (size_add _ _).trans ((add_le_add ((size_add _ _).trans (add_le_add near f))
    (cube_symm i)).trans k₂)

def span (θ : K) := K.sqrt (K.sqrt (K.sqrt θ))

private theorem bounds (t : Scales h θ hr θr) :
    4*θ ≤ span θ ∧ 4*θ ≤ span θ^2 ∧ 11*θ ≤ K.sqrt θ ∧
    2*(θ + span θ) < K.sqrt (K.sqrt h) := by
  have p := t.θ_pos
  have q := t.h_pos
  have k : h ≤ 1/1000 := t.reads_h.le (Reads.one.div (.ofNat 1000) (by norm_num))
    (t.ev.mono fun t => t.hsmall.trans (by norm_num))
  have l := t.reads_θ.le t.reads_h (t.ev.mono fun t => t.le_h)
  have s : span θ ^ 2 = _ := K.sq_sqrt (K.sqrt_nonneg _)
  have r : span θ ≤ h := by
    refine le_of_pow_le_pow_left₀ (n:=8) (by decide) q.le ?_
    rw [show span θ ^ 8 = ((span θ^2)^2)^2 by ring, s,
      K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt p.le]
    exact (t.reads_θ.le (t.reads_h.pow 10) t.small).trans
      (pow_le_pow_of_le_one q.le (k.trans (by norm_num)) (by decide))

  have bump (a : K) (pos : 0 < a) (u : a ≤ 1/1000) :
      11*a ≤ K.sqrt a ∧ K.sqrt a ≤ K.sqrt (K.sqrt a) := by
    have v : 11*a ≤ K.sqrt a := by
      rw [← sq_le_sq₀ (by positivity) (K.sqrt_nonneg _), K.sq_sqrt pos.le]
      linarith only [mul_le_mul_of_nonneg_left u pos.le, pos]
    refine ⟨v, ?_⟩
    rw [← sq_le_sq₀ (K.sqrt_nonneg _) (K.sqrt_nonneg _), K.sq_sqrt pos.le,
      K.sq_sqrt (K.sqrt_nonneg _)]
    linarith only [v, pos]
  obtain ⟨a, b⟩ := bump _ p (l.trans k)
  have v : 4*θ ≤ span θ^2 := s.symm ▸ (by linarith only [p, a, b])
  refine ⟨v.trans (pow_le_of_le_one (K.sqrt_nonneg _) ((r.trans k).trans (by norm_num))
    (by decide)), v, a, ?_⟩
  obtain ⟨f, g⟩ := bump _ q k
  linarith only [l, r, q, f, g]

private theorem launches [AxK.Theory] [FilterTheory] [TransferTheory]
    {B : Hy (Set (V 4))}
    (t : Scales h θ hr θr) (re : Reads ε er) (e : 0 < ε) (small : ε ≤ θ)
    (cone : Cone h θ S B)
    (rx : Reads x X) (m : x ∈ hull (swell er S)) :
    Ev (X ∈ ready hr θr (swell er S) B) := by
  obtain ⟨x₀, m₀, near⟩ := swell_hull re m
  obtain ⟨c, k, curve, z, eq, endzone, C, Cb, path⟩ := cone x₀ m₀
  obtain ⟨b₁, b₂, b₃, b₄⟩ := bounds t
  obtain ⟨P, dir⟩ := exists_reads (x₀+c-x)
  have jump := launch (ρ := span θ) rx near re e t.reads_θ dir
    (by linarith only [b₁, small]) (by linarith only [b₂, small]) curve
  have speed : Ev (rad P ≤ brake hr) := by
    have g : Cart.size (x₀+c-x) ≤ θ + span θ := by
      rw [add_sub_right_comm]
      exact (size_add _ _).trans (add_le_add (le_trans near small) k)
    have a := ((Reads.ofNat 2).mul dir.size).ev_lt t.reads_h.sqrt.sqrt
      ((mul_le_mul_of_nonneg_left g (by norm_num)).trans_lt b₄)
    exact a.mono fun v => (rad_le_norm _).trans v.le
  obtain ⟨Z, rz, height⟩ := eq_rep eq
  have start : Reads (x₀+c) (X+P) := by
    have a := rx.add dir
    rw [add_sub_cancel] at a
    exact a

  have r := (Reads.ofNat 10).mul t.reads_θ
  have endpoint := kernel_room r
    ((cube_mono (by linarith only [b₃, t.θ_pos])).trans endzone) rz
  have ride := path.ride (W := room _ (swell er S)) t.h_pos t.θ_pos start rz t.reads_h
    (fun _ m _ n => kernel_room r fun _ g =>
      hull_swell re e (m (cube_trans g n (by linarith only [b₃]))))
  refine ((speed.and jump).and (((endpoint.and height).and ride).and t.ev)).mono ?_
  rintro _ ⟨⟨s, l⟩, ⟨⟨g, h⟩, f, a⟩, u⟩
  refine ⟨_, s, l, _, ?_, h, C, by linarith only [u.duration_big, Cb], f, a.mono (by norm_num) a.range⟩
  rw [room_inter]
  exact ⟨a.range ⟨_, (a.after le_rfl).1⟩, g⟩

theorem swell_basin [AxK.Theory] [FilterTheory] [TransferTheory]
    {B : Hy (Set (V 4))}
    (t : Scales h θ hr θr) (re : Reads ε er) (e : 0 < ε) (small : ε ≤ θ)
    (w : Ev (Region (swell er S))) (b : Ev (Symm B)) (cone : Cone h θ S B) :
    Ev (Basin hr θr (swell er S) (terminus (swell er S ∩ B))) := by
  have all : Ev (swell er S ⊆ ready hr θr (swell er S) B) := by
    refine ev_forall.mpr fun X => ev_imp.mpr fun m => ?_
    obtain ⟨x, r⟩ := bounded_toe ((w.and m).mono fun g => (g.1.radial _ g.2).2)

    have a := launches t re e small cone r
      ⟨_, r, (w.and m).mono fun g => (region_symm g.1).toe_mem.mpr g.2⟩
    exact ((w.and b).and a).mono fun g =>
      (symm_ready (region_symm g.1.1) g.1.2).toe_mem.mp g.2
  exact ((t.ev.and all).and (w.and b)).mono fun g => basin_ready g.1.1 g.2.1 g.2.2 g.1.2

end Mouth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
