module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Short boxes with triangular coupling

Also installation of power estimates when the clock is sufficiently short.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Price

section
namespace ShortWave

open Fourth Filter Topology Wave
open scoped ContDiff

variable {ι : Type} [Fintype ι]

def disp (t : ℝ) (u : Field ι) := slice u t
def velo (t : ℝ) (u : Field ι) := slice (pd 0 u) t

def proj (w : Bool) : (Twin.Idx ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => .proj (w, i)

theorem velo_row {u : Twin.Field ι ℂ} (w : Bool) {t : ℝ} {y : X 3}
    (hu : CAt 1 u (X.cons t y)) :
    velo t (Twin.row w u) y = proj w (velo t u y) :=
  pds_clm (proj (ι := ι) w) [0] hu

omit [Fintype ι] in
theorem Tight.row {u : Twin.Field ι ℂ} {b q} (hu : Tight b q u) (w : Bool) :
    Tight b q (Twin.row w u) :=
  fun _ hp hq => congrArg (proj (ι := ι) w) (hu _ hp hq)

/-- Solve twice, using the first wave in the source of the second. -/
theorem coupledSolve {b : Box} {M : ℝ} {A : Twin ι} {f : Twin.Field ι ℂ}
    {g : X 3 → Twin.Idx ι → ℂ} {t : ℝ} (h : Good b M A.diag)
    (hc : ∃ s, IsOpen s ∧ b.zone ⊆ s ∧ COn ⊤ A.off s)
    (ht : t ∈ b.I) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {q} (hq : 0 ≤ q) (hq' : q ≤ b.r / 2) (tf : Tight b q f)
    (tg : ∀ y, q < dist y b.x → g y = 0) :
    ∃ u : Twin.Field ι ℂ, ContDiff ℝ ∞ u ∧ Tight b (q + 2*b.r/100) u ∧
      disp t u = g ∧ velo t u = 0 ∧ Set.EqOn (A.act u) f b.slab ∧
      (t = b.lo → g = 0 → ∀ t', (∀ y, y 0 < t' → f y = 0) →
        ∀ y ∈ b.slab, y 0 < t' → u y = 0) := by
  let d (w : Bool) : Data ι := fun y => (proj w (g y), 0)
  have hd (w) : ContDiff ℝ ∞ (d w) :=
    ((proj (ι := ι) w).contDiff.comp hg).prodMk contDiff_const
  have td (w) : TightAt b q (d w) := by
    intro y hy
    simp only [d, tg y hy, map_zero]
    rfl
  let u := solve b A.diag t (d false) (Twin.row false f)
  have rb := h.rpos
  obtain ⟨(su : Solves _ _ _ _ _ u), hu, _, tu, eu⟩ :=
    solve_spec h ht (hd false)
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ => CAt.row hf.contDiffAt _⟩
      hq (by price only [hq', rb]) (td _) (tf.row false)
  let F := Twin.row true f + fun y => (A.off y).acc u y
  let v := solve b A.diag t (d true) F
  obtain ⟨s, ho, hi, hc⟩ := hc
  have hc' : COn ⊤ F s :=
    fun y hy => (CAt.row hf.contDiffAt _).add ((hc y hy).acc (by simpa using hu.contDiffAt))
  have clear (y) (jets : ∀ w, pds w u y = 0) (fy : f y = 0) : F y = 0 := by
    have ha : P A.off u y = 0 := P_zero (fun w _ => jets w)
    rw [P, sub_eq_zero, jets] at ha
    change Twin.row true f y + (A.off y).acc u y = _
    rw [← ha, add_zero]
    exact congrArg (proj true) fy
  have tf' : Tight b (q+b.r/100) F := by
    intro y hy hi
    exact clear y
      (fun w => tu.zero_pds h.len hy hi w (CAt.lower hu.contDiffAt le_top))
      (tf y hy (by price only [hi, rb]))

  obtain ⟨(sv : Solves _ _ _ _ _ v), hv, _, tv, ev⟩ :=
    solve_spec h ht (hd true) ⟨s, ho, hi, hc'⟩
      (by positivity) (by price only [hq', rb])
      (fun y hy => td _ y (by price only [hy, rb])) tf'
  have hj : ContDiff ℝ ∞ (Twin.join u v) :=
    contDiff_iff_contDiffAt.mpr fun _ => CAt.twinJoin hu.contDiffAt hv.contDiffAt
  refine ⟨Twin.join u v, hj, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hd
    exact Twin.pack_ext (tu p hp (by price only [hd, rb]))
      (tv p hp (by price only [hd]))
  · funext y
    exact Twin.pack_ext (congrArg Prod.fst (congrFun su.data y))
      (congrArg Prod.fst (congrFun sv.data y))
  · funext y
    have hr (w) := (velo_row w (t := t) (y := y) (CAt.lower hj.contDiffAt le_top)).symm
    exact Twin.pack_ext ((hr false).trans (congrArg Prod.snd (congrFun su.data y)))
      ((hr true).trans (congrArg Prod.snd (congrFun sv.data y)))
  · intro p hp
    refine Twin.pack_ext (eu hp) ?_
    exact sub_eq_iff_eq_add.mpr (ev hp)
  · rintro rfl rfl t' hf
    have dz (w) : d w = 0 := rfl
    rw [dz] at su sv
    have vu := su.retarded h t' (fun y _ hy => congrArg (proj false) (hf y hy))
    suffices hf' : ∀ y ∈ b.zone, y 0 < t' → F y = 0 from
      fun y hy ht => Twin.pack_ext (vu y hy ht) (sv.retarded h t' hf' y hy ht)
    intro y hy ht
    have jets (w) : pds w u y = 0 := by
      rw [← pds_zero (F := ι → ℂ) (x := y) w]
      apply Box.jets h.len hy.1 w (CAt.lower hu.contDiffAt le_top) contDiffAt_const
      filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually (gt_mem_nhds ht)]
        with z hz hi
      exact vu z hi hz
    exact clear y jets (hf y ht)

variable {K : Scale} {σ : ℝ} {b : ℋ Box} {A : ℋ (Twin ι)}
  {t : ℋ ℝ} {u f : ℋ (Twin.Field ι ℂ)}

/-- Short-box estimate with coupling. -/
theorem PowerBox.coupled (h : PowerBox K σ b A.diag)
    {n : ℕ} {x c a : ℝ} (hx : σ ≤ x) (ha : 0 ≤ a)
    (ht : Ev (t ∈ b.I))
    (hs : ∀ p : ℋ (X 4), Ev (p ∈ b.slab) → UCAt ⊤ u p)
    (tight : Ev (Tight b (9*b.r/10) u))
    (he : Ev (Set.EqOn (A.act u) f b.zone))
    (hd : (View.all K (X 3)).Band n x c (disp t u))
    (hv : (View.all K (X 3)).Band n x c (velo t u))
    (hf : (View.of K b.zone).Band n x c f)
    (hc : (View.of K b.zone).Band n x a A.off) :
    (View.of K b.slab).Band n x (c + a + 2*n*σ + 30*x) u := by
  have sm w (p : ℋ (X 4)) (hp : Ev (p ∈ b.slab)) : UCAt ⊤ (Twin.row w u) p :=
    fun n hn => (hs p hp n hn).mono fun h => h.row _
  have td (w) : (View.all K (X 3)).Band n x c (traces (Twin.row w u) t) := by
    have hd' : (View.all K (X 3)).Band n x c (disp t (Twin.row w u)) :=
      View.Band.pi (fun i => hd.eval (w, i))
    have hv' : (View.all K (X 3)).Band n x c (fun y => proj w (velo t u y)) :=
      View.Band.pi (fun i => hv.eval (w, i))
    apply hd'.prod
    apply hv'.congr
    simp only [funext_iff, Ev.forall_iff]
    intro y i
    have hh := hs (X.cons t y) (ht.mono fun h => (Box.cons_slab _).mpr h) 1 le_top
    evt [hh]
    exact congrFun (velo_row _ hh).symm _
  have hp := h.nonneg
  have u0 := h.raw_estimate hx ht (sm false) (tight.mono (·.row _)) (Ev.all (by intro; rfl))
    (he.mono fun e _ p => congrArg (proj false) (e p)) (td false) (hf.row false)

  have sub : (View.of K b.zone).Sub (View.of K b.slab) :=
    fun _ h => ⟨Ev.mono h fun h => h.1, .refl⟩
  have e : Ev (Set.EqOn (P A.diag (Twin.row true u))
      (Twin.row true f + fun y => (A.off y).acc (Twin.row false u) y) b.zone) := by
    evt [he]
    intro y hy
    exact sub_eq_iff_eq_add.mp (congrArg (proj true) (he hy))
  have u1 := h.raw_estimate hx ht (sm true) (tight.mono (·.row _)) (Ev.all (by intro; rfl)) e
    ((td true).grow (by price only [hx, ha, hp]))
    (((hf.row true).grow (by price only [hx, ha, hp])).add ((u0.restrict sub).acc hc))
  exact ((u0.grow (by price only [hx, ha, hp])).twinJoin
    (u1.grow (by price only [hx, ha, hp]))).congr (Ev.all (by intro; apply Twin.join_row))

theorem PowerBox.unq (h : PowerBox K σ b A.diag)
    (coupled : ∃ x, (View.of K b.zone).Cap x A.off)
    (smooth : ∀ p : ℋ (X 4), Ev (p ∈ b.slab) → UCAt ⊤ u p)
    (support : Ev (Tight b (9*b.r/10) u))
    (initial : Ev (∀ p ∈ b.zone, p 0 = b.lo → u =ᶠ[𝓝 p] 0))
    (null : (View.of K b.zone).Null (A.act u)) :
    (View.of K b.slab).Null u := by
  obtain ⟨M, _, _, hg⟩ := h.short
  have ht : Ev (b.lo ∈ b.I) := hg.mono fun h => ⟨le_rfl, h.len.le⟩
  have ini : Ev (∀ y, disp b.lo u y = 0 ∧ velo b.lo u y = 0) := by
    refine Ev.forall_iff.mpr fun y => ?_
    let p : ℋ (X 4) := X.cons b.lo y
    have hp : Ev (p ∈ b.slab) := ht.mono fun h => (Box.cons_slab _).mpr h
    have hs := smooth p hp 1 le_top
    evt [hg, hp, support, initial, hs]
    by_cases i : dist (X.tail p) b.x ≤ b.r
    · have hh := initial p ⟨hp, i⟩ rfl
      exact ⟨hh.eq_of_nhds, (pds_congr [0] hh).trans (pds_zero _)⟩
    · have hi : 9*b.r/10 < dist (X.tail p) b.x := by price only [i, hg.rpos]
      exact ⟨support p hp hi, support.zero_pds hg.len hp hi [0] hs⟩
  obtain ⟨x, a, hc⟩ := coupled
  let z := max x σ
  have hb (c : ℝ) : (View.of K b.slab).Band 0 z c u :=
    (h.coupled (A := A) (n := 0) (c := c - max a 0 - 30*z) (le_max_right x σ)
      (le_max_right a 0) ht smooth support (Ev.all (by intro _ y _; rfl))
      (View.Band.zero.congr (ini.mono fun h => funext fun _ => (h _).1.symm))
      (View.Band.zero.congr (ini.mono fun h => funext fun _ => (h _).2.symm)) null.band
      ((hc.widen (le_max_left ..)).grow (le_max_left ..))).grow (by
        simp only [Nat.cast_zero, z]; exact le_of_eq (by ring))
  intro n c
  exact ((hb (c - n * max z 0)) n).grow (by simp)

end ShortWave
end

namespace Fourth
open scoped Dominance

open ShortWave
open Ep (K)

variable [Epoch] {R : Region} {c : Clock} {b : ℋ ShortWave.Box}

omit [Epoch] in
theorem dsplit (x y : X 4) :
    dist x y = max |x 0 - y 0| (dist (X.tail x) (X.tail y)) := by
  rw [dist_eq_norm, ← X.cons_tail (x-y), X.norm_cons,
    dist_eq_norm, Real.norm_eq_abs]
  rfl

omit [Epoch] in
theorem dcons (x : X 4) (t : ℝ) (y : X 3) :
    dist x (X.cons t y) = max |x 0 - t| (dist (X.tail x) y) := by
  rw [dsplit, X.tail_cons]; rfl

/-- Install the power estimates. Inverse time unit D. Work on
boxes of spatial radius ∼ √d (d = 1/D), time length O(d).
Use D^(1/5000) for M, which buys the low-order weather costs.
Here weather is available in the larger safety margin ∝ δ. -/
theorem Clock.Good.install (h : c.Good R)
    (hb : Ev (b.dt ∈ Set.Ioc 0 (100*c.d) ∧
      b.r ∈ Set.Icc (0.01*√c.d) (10*√c.d) ∧
      R.safeAt (0.4*c.δ) (X.cons b.lo b.x))) (k : Shape) :
    PowerBox K R.soft b (k.wave R.frozen R.host) := by
  let M : ℋ ℝ := c.D.val ^ (1/5000 : ℝ)
  let s : ℋ (Set (X 4)) := Metric.ball (X.cons b.lo b.x) (500*√c.d)
  have hd : Ev (0 < √c.d ∧ c.d ≤ √c.d ∧ 10*√c.d ≤ 1 ∧ 10000*√c.d ≤ c.δ) := by
    apply Ev.and (Ev.all (Real.sqrt_pos.mpr c.pos))
    unfold Clock.d
    exact Ev.and (by dominance only) (Ev.and (by dominance only) (h.spare_sqrt _))
  have hi : Ev (b.zone ⊆ s) := by
    evt [hb, hd]
    intro p hp
    rw [show s = _ from rfl, Metric.mem_ball, dcons]
    have hu : b.lo ≤ p 0 ∧ p 0 ≤ b.hi := hp.1
    have ht : b.hi - b.lo ≤ _ := hb.1.2
    price! only [hu, ht, hd, hp.2, hb.2.1.2]
  have weather (p : ℋ (X 4)) (hp : Ev (p ∈ s)) : Weather R c.S p := by
    apply h.scope.weather
    evt [hp, hb, hd]
    exact hb.2.2.shift (by price! only [Metric.mem_ball.mp hp, hd])
  have sm : Ev (COn ⊤ (k.wave R.frozen R.host) s) :=
    Ev.forall_imp.mpr fun p hp => ((weather p hp).wave k).tame.smooth
  have wz (p : ℋ (X 4)) (hp : Ev (p ∈ b.zone)) : Weather R c.S p :=
    weather p ((hi.and hp).mono fun ⟨h, hp⟩ => h hp)
  have np := R.soft_pos.le
  let d := View.of K b.zone
  refine ⟨np, ?short, ?principal,
    (View.band_zero_bare (d := d) np).mpr fun p hp => ((wz p hp).wave k).tame.sym⟩
  case principal =>
    have hpr (w : List (Fin 4)) (hw : w.length ≤ 3) :
        d.Band 0 R.soft 0 (pds w (k.wave R.frozen R.host).prin) :=
      (View.band_zero_bare (d := d) np).mpr fun p hp => (((wz p hp).principal k).high w hw).sym
    apply View.Band.intro (hpr [] (by decide)).uc
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      simpa using (hpr [] (by decide)).bd
    | append_singleton w i =>
      simp only [pds_append, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      simpa using (hpr [i] (by simp)).jet w
  have big : Ev (10 ≤ M) := by dsimp only [M]; dominance only []
  have len : Ev (100*c.d*M^1000 ≤ (1/100)*√c.d) := by
    unfold Clock.d
    dsimp only [M]
    dominance only []
  have short : Ev (b.dt*M^1000 ≤ (1/100)*√c.d) := by
    evt [len, hb]
    exact (mul_le_mul_of_nonneg_right hb.1.2 (by positivity)).trans len
  refine ⟨M, by dsimp only [M]; dominance only [h.sub], ?_, ?_⟩
  · intro v hv
    have e : Ev ((1/100)*√c.d < v) := by unfold Clock.d; dominance only [hv]
    exact (short.and e).mono fun ⟨a, e⟩ => a.trans_lt e
  let W : ℋ (Wave.LinearEq k.Idx) := k.wave R.frozen R.host
  have SM : Ev (c.S.val ≤ M) := by dsimp only [M]; dominance only [h.domS]
  have buy {E : Type} [NormedAddCommGroup E] {v : ℋ E}
      (hv : c.S.g.Dom v 1) : Ev (‖v‖ ≤ M) := by
    have h1 : Ev (‖v‖ ≤ c.S.val) := by dominance only [hv]
    exact (h1.and SM).mono fun ⟨h, k⟩ => h.trans k
  have low : Ev (∀ p ∈ b.zone, ‖W p‖ ≤ M) := by
    refine Ev.forall_imp.mpr fun p hp => ?_
    exact buy ((wz p hp).wave k).low.val
  have lip : Ev (∀ p ∈ b.zone, ∀ i, ‖pd i W.prin p‖ ≤ M) := by
    refine Ev.forall_imp.mpr fun p hp => Filter.eventually_all.mpr fun i => ?_
    exact buy (((wz p hp).principal k).low.bound_one [i] (by change (1 : ℕ∞) ≤ 3; decide))
  have ell : Ev (∀ p ∈ b.zone, (W p).p.Good ∧ ∀ ξ, ‖ξ‖^2 ≤ M * (W p).p.quad ξ) := by
    refine Ev.forall_imp.mpr fun p hp => ?_
    obtain ⟨r, hr, he⟩ := (wz p hp).elliptic k
    have hl : Ev (r ≤ c.S.val) := by dominance only [hr]
    evt [hl, he, SM]
    refine ⟨he.2.1, fun ξ => ?_⟩
    have e : ‖ξ‖^2 ≤ r * (W p).p.quad ξ := he.2.2 ξ
    exact e.trans (mul_le_mul_of_nonneg_right (hl.trans SM)
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans e) he.1))
  evt [low, lip, ell, hb, short, big, hi, sm, hd]
  have hdt := sub_pos.mp hb.1.1
  refine ⟨hdt, ?_, ?_, big, ?_, ⟨s, Metric.isOpen_ball, hi, sm⟩,
    fun p hp => (ell p hp).1, fun p hp => (ell p hp).2, low, lip⟩ <;>
    price! only [short, hb.2.1, hd]

end Fourth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
