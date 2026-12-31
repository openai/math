module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Eject
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# Tube cutoff in the polar pairing

Use tube excision to compare the reading of the singular field (plus
the smooth drive response) to integrating along all outgoing emissions.
The wave operator gives a commutator on the shrinking tube, which we
must bound as a tester pairing.

* First, bound this error term. Even at the node itself the tester can
  blow up, so we show Vapor estimates suitable for the zoom argument.
* The zone equation holds on a neighborhood of the important part
  of the emitting arc. We choose a further cutoff so that a change
  of variables reduces testing to line integration.
* We give general conditions on the pulse and geometry (`Cart`)
  and on the tester (`Audience`) and pass to the shrinking-tube
  limit.
* Use these results for the actual direct and unstable testers.
  This includes integrating the pole itself on the receiving ray.
  Main result `Cart.matched`, assuming suitable window, tube, and
  control near self (from zoom).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Polar Laser.GlobalK SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances
  SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

attribute [local irreducible] ContDiffWithinAt

open SmoothBranching.Distr

variable {K : Key}

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jet budget after rescaling at a point. -/
def Paid (e A : Hy ℝ) (f : Hy (V 4 → F)) (x : Hy (V 4)) :=
  AllJetAt .base A (fun q => f (x + e • q)) 0

lemma deriv_shift (f : V 4 → F) (x : V 4) (e : ℝ) :
    fderiv ℝ (fun q => f (x + e • q)) = fun q => e • fderiv ℝ f (x + e • q) := by
  ext q
  rw [fderiv_comp_smul (f := fun q => f (x+q)), fderiv_comp_add_left]

namespace Paid

variable {e A B : Hy ℝ} {f g : Hy (V 4 → F)} {x : Hy (V 4)}

lemma of_jet (h : ∀ n : ℕ, JetAt .base n (A/e^n) f x) :
    Paid e A f x := by
  intro n
  induction n generalizing F A
  all_goals
    have cd (n : ℕ) : Ev (ContDiffAt ℝ n (fun q => f (x + e • q)) 0) := by
      filter_upwards [(h n).cd] with _ s
      exact (show ContDiffAt ℝ n f (x + e • 0) by simpa).comp
        (f := fun q => x + e • q) 0
        (contDiffAt_const.add ((contDiffAt_const (c := e)).smul contDiffAt_id))
    have v : ‖f (x + e • 0)‖ ≲[Budget.base] A := by simpa only [smul_zero, add_zero, pow_zero,
          div_one] using (h 0).val
  case zero =>
    exact ⟨cd _, by simpa only [jnorm_zero]⟩
  case succ n ih _ _ =>
    have hl : ∀ m : ℕ, JetAt .base m (A / e / e^m) (fderiv ℝ f) x := by
      intro m
      simpa only [div_div, pow_succ'] using (h (m+1)).fderiv
    have a := ((ih hl).const_smul (c := e) (.refl _)).mono (B := A) (by ugrow [])
    refine .of_bound (v.max a.bound) ?_
    filter_upwards [cd (n+1)] with _ c
    exact ⟨c, by rw [jnorm_succ', deriv_shift]⟩

lemma jet (h : Paid e A f x) :
    AllJetAt .base A (fun q => f (x + e • q)) 0 := h

lemma val (h : Paid e A f x) : ‖f x‖ ≲ A := by
  simpa only [smul_zero, add_zero, Budget.bound_base] using h.jet.val

lemma mono (h : Paid e A f x) (m : A ≲ B) : Paid e B f x :=
  h.jet.mono (Budget.bound_base.mpr m)

lemma congr (h : Paid e A f x) (eq : Ev (g =ᶠ[𝓝 x] f)) : Paid e A g x :=
  h.jet.congr (eq.mono fun eq => by
    have c : Tendsto (fun q => x + e • q) (𝓝 0) (𝓝 x) := by
      simpa using tendsto_const_nhds (x := x) |>.add
        (tendsto_id (α := V 4) (x := 𝓝 0) |>.const_smul e)
    exact c.eventually eq)

lemma zero : Paid e A (fun _ => (0:F)) x := AllJetAt.zero

lemma add (h : Paid e A f x) (m : Paid e A g x) : Paid e A (fun q => f q + g q) x :=
  h.jet.add m.jet

lemma sub (h : Paid e A f x) (m : Paid e A g x) : Paid e A (fun q => f q - g q) x :=
  h.jet.sub m.jet

lemma smul {s : Hy (V 4 → ℝ)} (h : Paid e 1 s x) (m : Paid e A f x) :
    Paid e A (fun q => s q • f q) x :=
  (h.jet.smul m.jet).mono (by ugrow [])

lemma tame (h : AllJetAt .base 1 f x) (p : Ev (0 < e)) (m : e ≲ 1) :
    Paid e 1 f x :=
  of_jet fun n => (h n).mono (by ugrow [p.mono fun h => pow_pos h n, m.pow n])

lemma fderiv_paid (p : Ev (0 < e)) (h : Paid e A f x) :
    Paid e (A/e) (fderiv ℝ f) x := by
  have t := h.jet.fderiv.const_smul (c := e⁻¹) (.refl _)
  refine (t.mono (B := A/e) (by ugrow [])).congr ?_
  filter_upwards [p] with _ h
  rw [deriv_shift]
  exact .of_forall fun _ => (inv_smul_smul₀ h.ne' _).symm

lemma partials (p : Ev (0 < e)) (h : Paid e A f x) (i : Fin 4) :
    Paid e (A/e) (pd i f) x :=
  (h.fderiv_paid p).jet.map (ContinuousLinearMap.apply ℝ F (Pi.single i 1 : V 4))

lemma grad (p : Ev (0 < e)) (h : Paid e A f x) :
    Paid e (A/e) (SmoothBranching.grad f) x :=
  AllJetAt.pi fun i => (h.partials p i).jet

lemma op (p : Ev (0 < e)) (m : e ≲ 1)
    {f : Hy MeanFn} (h : Paid e A f x) (l : Paid e 1 K.lc x) :
    Paid e (A/e/e) (K.L f) x := by
  have g : Paid e (A/e/e) (j2 f) x :=
    ((h.mono (B := A/e/e) (by ugrow [p, m])).jet.prodMk
      (((h.grad p).mono (by ugrow [p, m])).jet)).prodMk
      (.pi fun i => .pi fun j => ((h.partials p j).partials p i).jet)
  exact (l.jet.bilinear (LC.residL SymIx ℝ) g.jet).mono (B := A/e/e) (by simp; exact .refl _)

lemma fixed {X : Hy (V 4)} (h : Paid e A f x) (M : ℝ) {q : Hy (V 4)}
    (hx : Ev (x = X + (M*e) • q)) :
    AllJetAt .base A (fun r => f (X + (M*e) • r)) q := by
  let L : V 4 →L[ℝ] V 4 := M • ContinuousLinearMap.id _ _
  have id := (AllJetAt.id (b := .base) (x := 0) (E := V 4) (by ugrow [])).map L
  have c : AllJetAt .base 1 (fun r => M • (-q+r)) q :=
    AllJetAt.comp_add_left (-q) (id.congr_point (.of_forall (by intro; simp)))
  refine (c.comp_left (h.jet.congr_point (.of_forall (by intro; simp)))).congr ?_
  filter_upwards [hx] with _ he
  exact .of_forall fun r => congrArg f (by rw [he]; module)

end Paid
end

variable {i : Fin K.count}

lemma clock_spindle (g : K.Core) {t : ℝ} (ht : |t| < K.fleet.maxT) :
    spindle K.fleet.g (K.fleet.node i) (K.fleet.clock i t) = K.fleet.center i t :=
  congrArg _ (g.geometry.axis i t ht).proper_stamp

lemma offset_bound (g : K.Core) : ∃ A : ℝ, ∀ x ∈ hub K i,
    ‖awry K.fleet.g (K.fleet.node i) x‖ ≤ A * rz (K.fleet.toChart i x) := by
  have s : LocallyLipschitzOn (closure (dia K.fleet.L)) (K.fleet.chart i) := by
    intro y hy
    obtain ⟨A, T, t, l⟩ := ((g.geometry.chart_cd i (inner_dia (base_len g) hy)).of_le
      (show (1:ℕ∞ω) ≤ ∞ by decide)).exists_lipschitzOnWith
    exact ⟨A, T, nhdsWithin_le_nhds t, l⟩
  obtain ⟨A, l⟩ := s.exists_lipschitzOnWith_of_compact (compact_dia _)
  use A
  rintro _ ⟨y, m, rfl⟩
  have h := dia_mono (base_len g).le m
  rw [awry, Fleet.chart_time, clock_spindle g (dia_time h), ← Fleet.chart_center,
    g.geometry.left_inv i h, ← dist_eq_norm]
  have n : tx (y 0) 0 ∈ dia K.fleet.L := by simpa [dia] using dia_time m
  refine (l.dist_le_mul _ (subset_closure m) _ (subset_closure n)).trans
    (mul_le_mul_of_nonneg_left ?_ A.coe_nonneg)
  rw [dist_eq_norm, ← tx_sp (y - _), norm_tx]
  simpa [rz, sp_sub] using norm_le_rad (sp y)

variable {D : Tube} {C : Set (V 4)}

def wrapR (K : Key) (i : Fin K.count) (D : Tube) (ε : ℝ) :=
  D.rho K.fleet.g (K.fleet.node i) ε

structure Shade (K : Key) (i : Fin K.count) (C : Set (V 4)) (D : Tube) : Prop where
  core : K.Core
  hub : C ⊆ hub K i
  fits : D.Fits K.fleet.g (K.fleet.node i)
  cover (x) : x ∈ C → ∀ᶠ t in 𝓝 (x 0), D.χ t = 1

lemma Shade.transition (h : Shade K i C D) : ∃ b > 0, ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ C,
    ¬ wrapR K i D ε =ᶠ[𝓝 x] 0 → b * ε ≤ rz (K.fleet.toChart i x) := by
  obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.mp D.one
  obtain ⟨A, u⟩ := offset_bound (i := i) h.core
  obtain ⟨B, l⟩ := exists_gt (max 0 A)
  obtain ⟨p, g⟩ := max_lt_iff.mp l
  refine ⟨r/B, div_pos pos p, fun {ε} ep x m n => ?_⟩
  by_contra! lt
  let a := awry K.fleet.g (K.fleet.node i)
  have t : x 0 ∈ tsupport D.χ :=
    subset_closure (show D.χ (x 0) ≠ 0 by rw [(h.cover x m).self_of_nhds]; norm_num)
  have c : ContinuousAt a x := (h.fits.awry_sm t).cd.continuousAt
  have d : ε⁻¹ • a x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos ep, inv_mul_lt_iff₀ ep]
    rw [div_mul_eq_mul_div, mul_comm r, lt_div_iff₀' p] at lt
    exact (u x (h.hub m)).trans_lt ((mul_le_mul_of_nonneg_right g.le
      (rad_nonneg _)).trans_lt lt)
  apply n
  filter_upwards [(continuous_apply 0).continuousAt.eventually (h.cover x m),
    (c.const_smul ε⁻¹) (Metric.isOpen_ball.mem_nhds d)] with y hy q
  have eq : D.φ (ε⁻¹ • a y) = 1 := ball q
  rw [wrapR, Tube.rho, Tube.mask, hy, eq, mul_one, sub_self]
  rfl

lemma Shade.hidden (h : Shade K i C D) {ε : ℝ} (pos : 0 < ε) {x}
    (m : x ∈ C ∩ tip K i) : wrapR K i D ε =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, p, b⟩ := h.transition
  by_contra n
  exact (mul_pos p pos).not_ge ((b pos x m.1 n).trans (by simp [rz, m.2.2]))

variable {p G : MeanFn} {Z : Label → ℝ}

lemma Shade.paid (h : Shade K i C D) (sh : Shard K i C Z p G)
    {e : Hy ℝ} (pos : Ev (0 < e)) {x : Hy (V 4)} (hx : Ev (x ∈ C))
    (n : Ev (¬ wrapR K i D e =ᶠ[𝓝 x] 0)) :
    Paid e (√e)⁻¹ p x := by
  let y : Hy (V 4) := K.fleet.toChart i x
  have g := h.core
  obtain ⟨b, bp, tr⟩ := h.transition
  have low : Ev (b*e ≤ rz y) := by
    filter_upwards [pos, hx, n] with _ pe m n using tr pe x m n
  have q : Ev (punct K.fleet.L y) := by
    filter_upwards [pos, hx, low] with _ pe m l
      using ⟨g.geometry.toChart_mem (base_len g).le (sh.sub m),
        (mul_pos bp pe).trans_le l⟩
  have s := sh.shape _ (base_len g)
  apply Paid.of_jet
  intro k
  let r : ℝ := -(k : ℝ) - 1/2
  have u : JetAt .base k ((√e)⁻¹ / e ^ k) (p ∘ K.fleet.chart i) y := by
    constructor
    · filter_upwards [s.smooth, q] with _ s m using (s _ m).of_le
        (WithTop.coe_le_coe.mpr le_top)
    · apply Budget.bound_base.mpr
      apply (s.symbol (show (0:ℝ) < 1/2 by norm_num) k q).trans
      refine ⟨b^r, Real.rpow_pos_of_pos bp _, ?_⟩
      filter_upwards [q, low, pos] with _ q l pe
      rw [abs_of_nonneg (Real.rpow_nonneg q.2.le _)]
      have le : r ≤ 0 := sub_nonpos.mpr ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans
        (by norm_num))
      apply (Real.rpow_le_rpow_of_nonpos (mul_pos bp pe) l le).trans
      rw [Real.mul_rpow bp.le pe.le, abs_of_pos (by positivity)]
      exact le_of_eq (congrArg (b^r * ·) (by
        rw [Real.rpow_sub pe, Real.rpow_neg pe.le, Real.rpow_natCast,
          Real.sqrt_eq_rpow]; ring))
  have c : AllJetAt .base 1 (K.fleet.toChart i) x :=
    .of_compact sh.compact (fun _ m => g.geometry.toChart_cd i (hub_main g (sh.sub m))) hx
  refine ((c k).comp_left u (.const k)).congr ?_
  filter_upwards [hx] with _ m
  filter_upwards [(hub_open g).mem_nhds (sh.sub m)] with _ m
  rw [Function.comp_apply, g.geometry.right_inv (hub_main g m)]

lemma Shade.region (h : Shade K i C D) {ε : ℝ} (pos : 0 < ε) {x}
    (g : ¬ wrapR K i D ε =ᶠ[𝓝 x] 1) :
    x 0 ∈ tsupport D.χ ∧ ‖awry K.fleet.g (K.fleet.node i) x‖ ≤ ε := by
  have t : x 0 ∈ tsupport D.χ := by_contra fun n => g (D.outside n)
  refine ⟨t, ?_⟩
  by_contra! l
  exact g (((h.fits.awry_sm t).cd.continuousAt.norm.eventually (lt_mem_nhds l)).mono
    fun _ q => by_contra fun n => q.not_gt (D.region pos n).2)

lemma Shade.wrap_paid (h : Shade K i C D) {S} (c : IsCompact S)
    {e : Hy ℝ} (pos : Ev (0 < e)) (m : e ≲ 1) {x : Hy (V 4)} (hx : Ev (x ∈ S)) :
    Paid e 1 (wrapR K i D e) x := by
  by_cases z : Ev (wrapR K i D e =ᶠ[𝓝 x] 1)
  · exact (show Paid e 1 (fun _ => (1:ℝ)) x from AllJetAt.const (by ugrow [])).congr z
  let f := awry K.fleet.g (K.fleet.node i)
  have w : Ev (x 0 ∈ tsupport D.χ ∧ ‖f x‖ ≤ e) := by
    filter_upwards [ev_not.mpr z, pos] with _ g p using h.region p g
  have d : AllJetAt .base 1 f x := by
    have cc := c.inter_right ((isClosed_tsupport D.χ).preimage (continuous_apply 0))
    exact .of_compact cc (fun _ m => (h.fits.awry_sm m.2).cd) (hx.and w.left)
  have a : Paid e e f x := by
    refine Paid.of_jet ?_
    rintro (_|n)
    · exact ⟨(d 0).cd, by
        simp only [jnorm_zero, pow_zero, div_one]; ugrow [w.right, pos]⟩
    · refine (d _).mono ?_
      simp only [pow_succ]
      ugrow [m.pow n, pos.mono fun h => pow_pos h n, pos]
  have q : Paid e 1 (fun y => y 0) x :=
    .tame (.of_compact c (fun _ _ => contDiffAt_apply ..) hx) pos m
  have j : Paid e 1 (fun y => (y 0, e⁻¹ • f y)) x :=
    q.jet.prodMk ((a.jet.const_smul (c := e⁻¹) (.refl _)).mono (by ugrow [pos]))
  refine j.jet.comp_left (g := Function.uncurry D.mask) ?_
  refine .of_compact (D.test.compact.prod (isCompact_closedBall 0 1))
    (fun _ _ => D.mask_cd.contDiffAt) ?_
  filter_upwards [pos, w] with _ p w
  rw [smul_zero, add_zero]
  exact ⟨w.1, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos p, inv_mul_le_iff₀ p, mul_one]
    exact w.2)⟩

def screened (K : Key) (i : Fin K.count) (D : Tube) (p : MeanFn) (ε : ℝ) : MeanFn :=
  fun x => wrapR K i D ε x • p x

/-- Screened emission (on zone). -/
def shower (K : Key) (i : Fin K.count) (D : Tube) (p G : MeanFn) (ε : ℝ) : MeanFn :=
  fun x => wrapR K i D ε x • (G x + K.L p x)

/-- Error of passing the tube cutoff through the equation. -/
def mist (K : Key) (i : Fin K.count) (D : Tube) (p G : MeanFn) (ε : ℝ) : MeanFn :=
  G + K.L (screened K i D p ε) - shower K i D p G ε

lemma k_supp (K : Key) (p : MeanFn) : tsupport (K.L p) ⊆ tsupport p := by
  refine closure_minimal (fun x n => ?_) (isClosed_tsupport _)
  by_contra m
  exact n (op_vacuum (notMem_tsupport_iff_eventuallyEq.mp m) _)

lemma k_cd (g : K.Core) {x} (m : x ∈ K.zone)
    (c : ContDiffAt ℝ ∞ p x) : ContDiffAt ℝ ∞ (K.L p) x :=
  cd₂ (fun l a => l.resid a) ((((LC.residL SymIx ℝ).contDiff.comp
    contDiff_fst).clm_apply contDiff_snd)) (key_lc_cd g m) (j2_cd c le_rfl)

lemma k_cd' (g : K.Core) {x} (s : tsupport p ⊆ hub K i)
    (c : ContDiffAt ℝ ∞ p x) : ContDiffAt ℝ ∞ (K.L p) x := by
  by_cases m : x ∈ tsupport (K.L p)
  · exact k_cd g (g.geometry.diamond i (hub_main g (s (k_supp K p m)))) c
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp m)

namespace Shade

variable (h : Shade K i C D) (sh : Shard K i C Z p G)
include h sh

lemma screen_test {ε} (pos : 0 < ε) :
    Test (screened K i D p ε) C ∧ Test (K.L (screened K i D p ε)) C := by
  have c : ContDiff ℝ ∞ (screened K i D p ε) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases m : x ∈ C ∩ tip K i
    · apply (contDiffAt_const (c := (0 : Ten ℝ))).congr_of_eventuallyEq
      filter_upwards [h.hidden pos m] with _ e
      rw [screened, e]; exact zero_smul _ _
    · exact (h.fits.sm ε x).cd.smul (sh.cd x m)
  have s : tsupport (screened K i D p ε) ⊆ C :=
    (tsupport_smul_subset_right _ _).trans sh.pole
  have z := (k_supp K _).trans s
  exact ⟨⟨c, sh.compact.of_isClosed_subset (isClosed_tsupport _) s, s⟩,
    ⟨contDiff_iff_contDiffAt.mpr (fun _ => k_cd' h.core (s.trans h.hub) c.contDiffAt),
     sh.compact.of_isClosed_subset (isClosed_tsupport _) z, z⟩⟩

lemma shower_test {ε} (pos : 0 < ε) : Test (shower K i D p G ε) (tsupport G ∪ C) := by
  have s : tsupport (shower K i D p G ε) ⊆ tsupport G ∪ C :=
    (tsupport_smul_subset_right _ _).trans ((tsupport_add ..).trans
      (union_subset_union (Subset.refl _) ((k_supp ..).trans sh.pole)))
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    (sh.test.compact.union sh.compact).of_isClosed_subset (isClosed_tsupport _) s, s⟩
  by_cases m : x ∈ C ∩ tip K i
  · apply (contDiffAt_const (c := (0 : Ten ℝ))).congr_of_eventuallyEq
    filter_upwards [h.hidden pos m] with _ e
    rw [shower, e]; exact zero_smul _ _
  exact (h.fits.sm ε x).cd.smul (sh.test.cd.contDiffAt.add
    (k_cd' h.core (sh.pole.trans h.hub) (sh.cd x m)))

lemma shower_eq {ε} (pos : 0 < ε) {x} (m : x ∈ K.zone) :
    shower K i D p G ε x = wrapR K i D ε x • K.emission i Z x := by
  unfold shower
  by_cases n : x ∈ C ∩ tip K i
  · rw [(h.hidden pos n).self_of_nhds, Pi.zero_apply, zero_smul, zero_smul]
  · rw [sh.eqn m n]

lemma mist_test {ε} (pos : 0 < ε) : Test (mist K i D p G ε) (tsupport G ∪ C) :=
  Test.sub (Test.add ⟨sh.test.cd, sh.test.compact, subset_union_left⟩
    ((h.screen_test sh pos).2.mono subset_union_right)) (h.shower_test sh pos)

lemma mist_paid {e : Hy ℝ} (near : Near (𝓝[>] 0) e) (x : Hy (V 4)) :
    Paid e (fee e)⁻¹ (mist K i D p G e) x := by
  have pos : Ev (0 < e) := near.ev self_mem_nhdsWithin
  have m : e ≲ 1 := by ugrow [near_zero_iff.mp (near.tendsto.mono_right nhdsWithin_le_nhds)]
  by_cases z : Ev (x ∈ tsupport G ∪ C)
  swap
  · apply Paid.zero.congr
    filter_upwards [ev_not.mpr z, pos] with _ n pos
      using notMem_tsupport_iff_eventuallyEq.mp fun g => n ((h.mist_test sh pos).support g)
  have c := sh.test.compact.union sh.compact
  have s : Paid e (fee e)⁻¹ G x :=
    (Paid.tame (.of_compact c (fun _ _ => sh.test.cd.contDiffAt) z) pos m).mono (by
      unfold fee
      ugrow [m, pos, pos.mono fun h => Real.sq_sqrt h.le])
  have a := h.wrap_paid c pos m z
  by_cases n : Ev (wrapR K i D e =ᶠ[𝓝 x] 0)
  · apply s.congr
    filter_upwards [n] with _ n
    have q : screened K i D p e =ᶠ[𝓝 x] 0 :=
      n.mono fun _ m => by rw [screened, m]; exact zero_smul _ _
    have v := notMem_tsupport_iff_eventuallyEq.mp
      (mt (@k_supp K _ x) (notMem_tsupport_iff_eventuallyEq.mpr q))
    filter_upwards [v, n] with _ y z
    rw [mist, Pi.sub_apply, Pi.add_apply, y, shower, z, Pi.zero_apply, Pi.zero_apply,
      zero_smul, sub_zero, add_zero]
  suffices u : Paid e (fee e)⁻¹ (K.L p) x ∧
      Paid e (fee e)⁻¹ (K.L (screened K i D p e)) x from
    (s.add u.2).sub (a.smul (s.add u.1))
  by_cases hx : Ev (x ∈ C)
  · have l : Paid e 1 K.lc x :=
      Paid.tame (.of_compact sh.compact (fun _ q => key_lc_cd h.core
        (h.core.geometry.diamond i (hub_main h.core (h.hub q)))) hx) pos m
    have j := h.paid sh pos hx (ev_not.mpr n)
    have q : (√e)⁻¹ / e / e ≲ (fee e)⁻¹ := by unfold fee; ugrow []
    exact ⟨(j.op pos m l).mono q, ((a.smul j).op pos m l).mono q⟩
  · refine ⟨Paid.zero.congr ((ev_not.mpr hx).mono fun g =>
      notMem_tsupport_iff_eventuallyEq.mp fun n => g (sh.pole (k_supp K p n))),
      Paid.zero.congr ?_⟩
    filter_upwards [ev_not.mpr hx, pos] with _ g pos
      using notMem_tsupport_iff_eventuallyEq.mp fun n => g ((h.screen_test sh pos).2.support n)

lemma vapor : Vapor (tsupport D.χ) K.fleet.g (K.fleet.node i) (mist K i D p G) := by
  refine ⟨D.test.compact, mem_of_superset self_mem_nhdsWithin (fun ε pos =>
    (h.mist_test sh pos).mono (subset_univ _)), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε pos x hx
    refine h.region pos fun e => (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [e.eventuallyEq_nhds] with y q
    have same : screened K i D p ε =ᶠ[𝓝 y] p :=
      q.mono fun _ e => by rw [screened, e]; exact one_smul _ _
    rw [mist, Pi.sub_apply, shower, q.self_of_nhds, Pi.one_apply, one_smul,
      Pi.add_apply, Key.L, j2_congr same, ← Key.L, sub_self]; rfl
  let f (z : ℝ × V 4) := fee z.1 * ‖mist K i D p G z.1 z.2‖
  obtain ⟨B, p, _, ⟨t, m, sub⟩, a⟩ := uniformizeBound_near
    (l := comap Prod.fst (𝓝[>] 0)) (fun _ => True) f (fun _ => 1)
    (fun z n _ => by
      have near := n.map (tendsto_comap)
      have v := (h.mist_paid sh (e := z.1) near z.2).val
      unfold f
      ugrow [v])
  refine ⟨B, p, ?_⟩
  filter_upwards [m] with ε e x
  simpa using (le_abs_self _).trans (ev_const.mp a (ε, x) (sub e) trivial)

lemma vapor_jets : VaporJets (mist K i D p G) := by
  intro ε near x M q
  apply CB.of_jet
  · refine ⟨_, univ_mem, ?_⟩
    filter_upwards [near.ev self_mem_nhdsWithin] with _ p y _
    exact .of_forall fun z => ((contDiffAt_const (c := fee ε)).smul
      ((h.mist_test sh p).cd.contDiffAt.comp z (f := fun r => x + (M*ε) • r)
        (contDiffAt_const.add ((contDiffAt_const (c := M*ε)).smul contDiffAt_id))))
  · exact .of_forall fun _ y _ => (((h.mist_paid sh near (x + (M*ε) • y)).fixed M
      (.of_forall rfl)).const_smul (.refl _)).mono (by ugrow [])

end Shade

/-! ## Comparison along the emitting lanes

`Piers` fixes a compact emitting window and a common segment
length reaching into the exterior. `Cart` packs a pulse onto it.
-/

open MeasureTheory SmoothBranching.Bichar
open scoped SmoothBranching.Distr.FastFD

attribute [local instance] calculus_thm parameters_thm

abbrev aim (K : Key) (i : Fin K.count) := K.fleet.sky i

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

def sail (b : Scope e n) (K : Key) (i : Fin K.count) (l : Label) :=
  b.path (aim K i l)

def tie (b : Scope e n) (K : Key) (i : Fin K.count) (l : Label) :=
  b.weight (aim K i l)

structure Piers [Tracks] [Cal.SiteCore] (b : Scope e n) (K : Key) (N : ℕ)
    (i : Fin K.count) (J : Set Label) (m : ℝ) : Prop where
  terrain : Terrain b
  ins : Installed b K N
  compact : IsCompact J
  labels : J ⊆ K.fleet.labels
  sky {l} : l ∈ J → Sm (aim K i) l
  trip {l} : l ∈ J → Trip b (aim K i l) m

section
variable [Tracks] [Cal.SiteCore] {N : ℕ} {J : Set Label} {m : ℝ}

namespace Piers

variable (a : Piers b K N i J m) {l : Label} {x : V 4}
include a

lemma sail_sm (hl : l ∈ J) : RaySm (Icc 0 m) (sail b K i) l :=
  fun t ht => (a.terrain.pathSm (a.trip hl) t ht).comp
    (x := (l, t)) (f := fun q => (aim K i q.1, q.2)) ((continuousAt_fst.eventually (a.sky hl)).mono
      fun q h => (h.comp q contDiffAt_fst).prodMk contDiffAt_snd)

lemma tie_sm (hl : l ∈ J) : RaySm (Icc 0 m) (tie b K i) l :=
  fun t ht => (a.terrain.weightSm (a.trip hl) t ht).comp
    (x := (l, t)) (f := fun q => (aim K i q.1, q.2)) ((continuousAt_fst.eventually (a.sky hl)).mono
      fun q h => (h.comp q contDiffAt_fst).prodMk contDiffAt_snd)

lemma stamp (hl : l ∈ J) : ContinuousAt (fun q => (aim K i q).t) l :=
  (continuous_apply (0 : Fin 4)).continuousAt.comp (a.sky hl).cd.continuousAt.fst

lemma place (l : Label) (t : ℝ) :
    K.fleet.place i l ((aim K i l).t + t) = sail b K i l t := by
  unfold sail Scope.path
  rw [← a.ins.g]
  rfl

lemma on (hl : l ∈ J) {t} (ht : t ∈ Ioc 0 m) :
    K.fleet.On i .out l (sail b K i l t) := by
  rw [← a.place]
  refine Fleet.Pass.on ⟨a.labels hl, ?_, by simpa [Half.sign] using ht.1⟩
  rw [a.ins.g]
  exact ((a.trip hl).throughAt (Ioc_subset_Icc_self ht)).mono fun y m =>
    (show rad (sp y) < _ from warm_room m).trans (by rw [a.ins.radius]; norm_num)

lemma continuous :
    ContinuousOn (Function.uncurry (sail b K i)) (J ×ˢ Icc 0 m) :=
  fun q h => (a.sail_sm h.1 q.2 h.2).cd.continuousAt.continuousWithinAt

lemma inj : InjOn (Function.uncurry (sail b K i)) (J ×ˢ Ioc 0 m) := by
  rintro ⟨l, s⟩ ⟨hl, hs⟩ ⟨l', t⟩ ⟨hl', ht⟩ e
  change sail b K i l s = sail b K i l' t at e
  obtain rfl := (a.ins.core.geometry.unique (a.on hl hs).echo (e ▸ (a.on hl' ht).echo)).2.2.2
  exact Prod.ext rfl (add_left_cancel (congrFun e 0 : (aim K i l).t + s = (aim K i l).t + t))

/-- Except strictly into the exterior, any emission coming by boat
comes before the segment endpoint (even locally). -/
lemma recent (hx : x ∈ b.heart) :
    ∀ᶠ y in 𝓝 x, ∀ l ∈ J, K.fleet.On i .out l y → y 0 < (aim K i l).t + m := by
  refine a.compact.eventually_forall_of_forall_eventually fun l hl => ?_
  by_cases cl : (l, x) ∈ closure {z | K.fleet.On i .out z.1 z.2}
  swap
  · filter_upwards [continuous_swap.continuousAt.eventually
      (isClosed_closure.isOpen_compl.eventually_mem cl)] with y h k
    exact (h (subset_closure k)).elim
  suffices x 0 < (aim K i l).t + m by
    have c : ContinuousAt (fun q => (aim K i q.2).t + m) (x, l) :=
      ((a.stamp hl).comp (x := (x,l)) (f := Prod.snd) continuousAt_snd).add continuousAt_const
    exact (((continuous_apply (0 : Fin 4)).continuousAt.comp continuousAt_fst).eventually_lt
      c this).mono fun _ h _ => h
  have f := a.ins.core.geometry.subset (subset_closure (a.ins.heart hx))
  rcases a.ins.core.geometry.on_limit f (a.labels hl) cl with h|e
  · have eq : ((aim K i l).atTime b.g (x 0)).1 = x := by rw [← a.ins.g]; exact h.eq
    have late : (aim K i l).LivesTo b.g (x 0) := by rw [← a.ins.g]; exact h.through.lives
    exact lt_of_not_ge fun ge => (a.terrain.once (a.trip hl).warm.livesTo late
      (a.trip hl).outside ge).not_ge (eq.symm ▸ hx.1)
  · rw [e]; exact lt_add_of_pos_right _ (a.trip hl).pos

lemma packing : ∃ P : Label × ℝ → V 4, MeasurePreserving P volume volume ∧
    MeasurableEmbedding P ∧ ∀ q, q.1 ∈ J → P q = q.1.pack ((aim K i q.1).t + q.2) := by
  classical
  let d := J.piecewise (fun l => (aim K i l).t) (fun _ => 0)
  have c : Measurable d := ContinuousOn.measurable_piecewise
    (fun _ hl => (a.stamp hl).continuousWithinAt) continuousOn_const a.compact.measurableSet
  have μ : MeasurePreserving (fun q : Label × ℝ => (q.1, d q.1 + q.2)) volume volume :=
    (MeasurePreserving.id (volume (α := Label))).skew_product (g := fun l t => d l + t)
      ((c.comp measurable_fst).add measurable_snd)
      (.of_forall fun _ => (measurePreserving_add_left ..).map_eq)
  refine ⟨_, pack_volume.comp μ, pack.continuous.measurable.measurableEmbedding
    pack.injective |>.comp (μ.measurable.measurableEmbedding ?_), ?_⟩
  · rintro ⟨_, _⟩ ⟨_, _⟩ h; cases Prod.mk.inj h; subst_vars; congr 1; exact add_left_cancel ‹_›
  · intro q h
    dsimp [d]
    rw [piecewise_eq_of_mem _ _ _ h]
    rfl

end Piers

structure Cart (b : Scope e n) (K : Key) (N : ℕ) (i : Fin K.count) (J : Set Label) (m : ℝ)
    (D : Tube) (C : Set (V 4)) (Z : Label → ℝ) (p G : MeanFn) : Prop
    extends Piers b K N i J m where
  shade : Shade K i C D
  hidden {l} : l ∈ J → ∀ {ε}, 0 < ε → wrapR K i D ε =ᶠ[𝓝 (sail b K i l 0)] 0
  off {l s x} : K.fleet.On i s l x → D.Off K.fleet.g (K.fleet.node i) x
  sh : Shard K i C Z p G
  test : Test Z J

namespace Cart

variable (a : Cart b K N i J m D C Z p G)
include a

/-- Spacetime cutoff, and corresponding change-of-variables chart. -/
lemma family {ε} (pos : 0 < ε) :
    ∃ θ : V 4 → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ x ∈ tsupport G ∪ C, x ∈ b.closedInside → θ x = 1) ∧
    (∀ l ∈ J, ∀ t ∈ Icc 0 m, sail b K i l t ∈ b.closedInside →
      θ =ᶠ[𝓝 (sail b K i l t)] 1) ∧
    ∃ S P, Family b Z (aim K i) m (θ * wrapR K i D ε)
      (fun x => θ x • shower K i D p G ε x) J S P (K.fleet.map i) := by
  let W := Function.uncurry (sail b K i)
  let I := J ×ˢ Icc 0 m
  have wi : IsCompact I := a.compact.prod isCompact_Icc
  have w : W '' I ∪ (tsupport G ∪ C) ⊆ b.punctured := by
    have hub : hub K i ⊆ b.punctured :=
      fun _ h => (a.ins.diamond i (hub_main a.ins.core h)).1.2
    refine union_subset ?_ (union_subset
      (a.sh.test.support.trans (union_subset hub a.ins.punctured)) (a.sh.sub.trans hub))
    rintro _ ⟨⟨_, _⟩, ⟨hl, ht⟩, rfl⟩
    exact ((a.trip hl).throughAt ht).mem _ right_mem_uIcc |>.1
  obtain ⟨θ, cut, _, one⟩ := cutoff01 (((wi.image_of_continuousOn a.continuous).union
    (a.sh.test.compact.union a.sh.compact)).inter_right a.terrain.geom.closedInside_closed)
    (fun x hx => have m : x ∈ b.heart := ⟨hx.2, w hx.1⟩
                 inter_mem (a.ins.core.geometry.openD.mem_nhds (a.ins.heart m)) (a.recent m))
  obtain ⟨P, mp, emb, eq⟩ := a.packing
  let S := (I ∩ W ⁻¹' tsupport θ) ∩ Prod.snd ⁻¹' Ioi 0
  have zone {q} (h : q ∈ S) : W q ∈ K.zone := (cut.support h.1.2).1
  have seg : S ⊆ J ×ˢ Ioc 0 m :=
    fun _ h => ⟨h.1.1.1, h.2, h.1.1.2.2⟩
  refine ⟨θ, cut.cd, fun x g b => (one x ⟨.inr g, b⟩).self_of_nhds, fun l hl t ht b =>
    one _ ⟨.inl ⟨(l,t), ⟨hl, ht⟩, rfl⟩, b⟩, S, P, ?_⟩
  refine ⟨a.compact, a.test.cd, subset_closure.trans a.test.support, fun _ => a.sky,
    fun _ => a.trip, fun _ h => h.1.1,
    (a.continuous.preimage_isClosed_of_isClosed wi.isClosed
      (isClosed_tsupport _)).measurableSet.inter (measurable_snd measurableSet_Ioi),
    mp, emb, ?_, ?_, a.inj.mono seg, ?_, ?_, ?_⟩
  · intro q h
    obtain ⟨l, t⟩ := seg h
    rw [eq q l]
    exact (a.ins.core.geometry.smoothD.map (a.on l t) (zone h)).differentiableAt (by simp)
  · intro q h
    rw [eq q (seg h).1, Fleet.map_pack, a.place]; rfl
  · intro q h
    have det : (fderiv ℝ (K.fleet.map i) (P q)).det = (jacmat (K.fleet.map i) (P q)).det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
      congr 1
    obtain ⟨l, t⟩ := seg h
    have key := emission_coef a.ins.core a.ins.g a.ins.base (zone h) (a.on l t) Z
    dsimp only
    rw [det, eq q l, show (aim K i q.1).t + q.2 = W q 0 from rfl,
      show b.path (aim K i q.1) q.2 = W q from rfl,
      a.shade.shower_eq a.sh pos (zone h), ← mul_smul (θ _), smul_comm, key, smul_comm]
    rfl
  · rintro ⟨l, t⟩ ⟨hl, ht⟩ ne
    obtain ⟨u, v⟩ := mul_ne_zero_iff.mp ne
    refine ⟨⟨⟨hl, ht⟩, subset_tsupport _ u⟩, ht.1.lt_of_ne ?_⟩
    rintro rfl
    exact v (a.hidden hl pos).self_of_nhds
  · intro x ne
    obtain ⟨u, v⟩ := smul_ne_zero_iff.mp ne
    obtain ⟨z, h⟩ := cut.support (subset_tsupport _ u)
    rw [a.shade.shower_eq a.sh pos z] at v
    obtain ⟨l, k, on⟩ := emission_ne (smul_ne_zero_iff.mp v).2
    have hl := a.test.support (subset_tsupport _ k)
    let t := x 0 - (aim K i l).t
    have pos : 0 < t := sub_pos.mpr (ahead on.toPass)
    have lt : t < m := sub_lt_iff_lt_add'.mpr (h l hl on)
    have same : W (l,t) = x := (a.place l t).symm.trans (by rw [add_sub_cancel, on.eq])
    exact ⟨_, ⟨⟨⟨hl, pos.le, lt.le⟩,
      (show W (l,t) ∈ _ from same.symm ▸ subset_tsupport _ u)⟩, pos⟩, same⟩

end Cart
end

def cargo (b : Scope e n) (K : Key) (i : Fin K.count) (m : ℝ) (D : Tube)
    (u : Sq MeanFn) (l : Label) (ε : ℝ) :=
  Distr.line (Icc 0 m) (fun x => wrapR K i D ε x • u x) (sail b K i l) (tie b K i l)

attribute [local irreducible] Distr.line

variable {u : Sq MeanFn}

/-- If the uncut tester sees the whole segment regularly, what does it hear? -/
def Receives (b : Scope e n) (K : Key) (i : Fin K.count) (m : ℝ)
    (u : Sq MeanFn) (l : Label) (v : ℝ) : Prop :=
  Shoots (Icc 0 m) u (sail b K i l) ∧
  Distr.line (Icc 0 m) u (sail b K i l) (tie b K i l) = v

/-- It may not see the launch point regularly; instead the tester
might vanish for all positive times on the segment. -/
def Mute (b : Scope e n) (K : Key) (i : Fin K.count) (m : ℝ)
    (u : Sq MeanFn) (l : Label) :=
  ∀ t ∈ Ioc 0 m, u =ᵈ[sail b K i l t] 0

lemma pair_sum {g f : MeanFn}
    (h : ∀ x, Distr.Weak u x) (hg : Test g univ) (hf : Test f univ) :
    dotPair u (g + f) = dotPair u g + dotPair u f := by
  simp only [dotPair_eq, Pi.add_apply, map_add]
  exact Distr.pair_add (fun x _ => h x) hg.dual hf.dual

lemma same_mul_zero {x} {g : V 4 → ℝ} (z : u =ᵈ[x] 0) (s : Sm g x) :
    (fun y => g y • u y) =ᵈ[x] 0 := by simpa using! same_mul z s

/-- Tester assumptions in a pairing. `v` is the desired (uncut)
kernel on the patch; `r` the pole contribution. In the regular case
`mode` (all segments regular), domination is automatic. -/
structure Audience (b : Scope e n) (K : Key) (i : Fin K.count) (J : Set Label) (m : ℝ)
    (D : Tube) (p : MeanFn) (u : Sq MeanFn) (L : Ground (Ten ℝ) → ℝ)
    (r : ℝ) (v : Label → ℝ) : Prop where
  rep : b.Represents u L
  suppress : Suppresses u K.fleet.g (K.fleet.node i) (tsupport D.χ)
  read : Tendsto (fun ε => dotPair u (K.L (screened K i D p ε))) (𝓝[>] 0) (𝓝 r)
  hears {l} : l ∈ J →
    Receives b K i m u l (v l) ∨ (Mute b K i m u l ∧ v l = 0)
  mode :
    (∀ l ∈ J, Receives b K i m u l (v l)) ∨
    (∃ B, 0 ≤ B ∧ ∀ l ∈ J, ¬ Mute b K i m u l →
      ∀ ε : ℝ, 0 < ε → ‖cargo b K i m D u l ε‖ ≤ B)

variable [Tracks] [Cal.SiteCore] {N : ℕ} {J : Set Label} {m : ℝ}
variable {L : Ground (Ten ℝ) → ℝ} {r : ℝ} {v : Label → ℝ} {l : Label} {ε : ℝ}

namespace Audience
open SmoothBranching.Ultra.Extensions

variable (h : Audience b K i J m D p u L r v) (a : Cart b K N i J m D C Z p G)
include h a

lemma shoots (hl : l ∈ J) (pos : 0 < ε) :
    Shoots (Icc 0 m) (fun x => wrapR K i D ε x • u x) (sail b K i l) := by
  have s := a.shade.fits.sm ε
  rcases h.hears hl with recd|⟨mute, _⟩
  · exact shoots_mul recd.1 (fun _ _ => s _)
  refine ⟨isCompact_Icc, fun _ => (a.sail_sm hl).sm,
    fun _ _ => weak_mul (h.rep.weak _) (s _), fun t ht ξ ne _ => ?_⟩
  rcases ht.1.eq_or_lt with rfl|p
  · exact clear_zero (a.hidden hl pos) ξ ne
  · exact (clear_same_zero (mute t ⟨p, ht.2⟩) h.rep.rf_of_clean _ ne).smul (s _)

lemma silent (hl : l ∈ J) (pos : 0 < ε) (mute : Mute b K i m u l) :
    cargo b K i m D u l ε = 0 := by
  refine line_zero (h.shoots a hl pos) (fun _ => (a.tie_sm hl).sm) ?_
  intro t ht
  rcases ht.1.eq_or_lt with rfl|p
  · exact .of_eq ((a.hidden hl pos).mono fun _ e _ => by rw [e]; exact zero_smul ..)
  · exact same_mul_zero (mute t ⟨p, ht.2⟩) (a.shade.fits.sm ε _)

lemma continuous (pos : 0 < ε) :
    ContinuousOn (fun l => cargo b K i m D u l ε) J :=
  fun _ hl => ((h.shoots a hl pos).line_tends (a.sail_sm hl)
    (a.tie_sm hl)).contDiffAt.continuousAt.continuousWithinAt

omit h in
lemma regular (hl : l ∈ J) {w} (ok : Receives b K i m u l w) :
    Tendsto (fun q => cargo b K i m D u q.2 q.1) (𝓝[>] 0 ×ˢ 𝓝 l) (𝓝 w) := by
  rw [← ok.2]
  have pos := (a.trip hl).pos
  exact cutLine_tends pos ok.1 (a.sail_sm hl) (a.tie_sm hl)
    (fun _ ne => ok.1.rf _ (left_mem_Icc.mpr pos.le) _ ne
      (.inr (by rw [frontier_Icc pos.le]; exact .inl rfl)))
    a.shade.fits (fun _ ht => a.off (a.on hl ht))

attribute [local irreducible] cargo

lemma cargo_tends (hl : l ∈ J) :
    Tendsto (cargo b K i m D u l) (𝓝[>] 0) (𝓝 (v l)) := by
  rcases h.hears hl with ok|⟨mute, eq⟩
  · have lim : Tendsto (fun ε => (ε,l)) (𝓝[>] (0:ℝ)) (𝓝[>] 0 ×ˢ 𝓝 l) :=
      tendsto_id.prodMk tendsto_const_nhds
    exact (regular a hl ok).comp lim
  rw [eq]
  exact tendsto_const_nhds.congr'
    (mem_of_superset self_mem_nhdsWithin (fun ε p => (h.silent a hl p mute).symm))

lemma bound :
    ∃ B, ∀ᶠ ε in 𝓝[>] 0, ∀ l ∈ J, ‖cargo b K i m D u l ε‖ ≤ B := by
  rcases h.mode with recd|⟨B, pos, k⟩
  swap
  · refine ⟨B, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε p l hl
    by_cases m : Mute b K i m u l
    · rwa [h.silent a hl p m, norm_zero]
    · exact k l hl m ε p
  obtain ⟨B, _, _, ⟨_, n, s⟩, e⟩ :=
    uniformizeBound_near (l := comap Prod.fst (𝓝[>] 0)) (fun q => q.2 ∈ J)
      (fun q => cargo b K i m D u q.2 q.1) (fun _ => 1) fun q g k => by
        obtain ⟨l, hl, near⟩ := a.compact.exists_near k
        exact bound_near (((g.map tendsto_comap).prod_filter near).map
          (regular a hl (recd l hl)))
  refine ⟨B, ?_⟩
  filter_upwards [n] with ε p l hl
  simpa using ev_const.mp e (ε,l) (s p) hl

lemma converge : Tendsto (fun ε => ∫ l in J, Z l * cargo b K i m D u l ε)
    (𝓝[>] 0) (𝓝 (∫ l in J, Z l * v l)) := by
  obtain ⟨B, b⟩ := h.bound a
  have c := a.test.cd.continuous.continuousOn (s := J)
  have m : ∀ᵐ l ∂(volume.restrict J), l ∈ J := ae_restrict_mem a.compact.measurableSet
  refine tendsto_integral_filter_of_dominated_convergence (fun l => ‖Z l‖ * B) ?_ ?_
    ((c.norm.mul continuousOn_const).integrableOn_compact a.compact)
    (m.mono fun l hl => tendsto_const_nhds.mul (h.cargo_tends a hl))
  · filter_upwards [self_mem_nhdsWithin] with ε p using
      (c.mul (h.continuous a p)).aestronglyMeasurable a.compact.measurableSet
  · exact b.mono fun ε e => m.mono fun l hl =>
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (e l hl) (norm_nonneg _))

lemma tally (pos : 0 < ε) :
    L (wrap G) + dotPair u (K.L (screened K i D p ε)) =
    (∫ l in J, Z l * cargo b K i m D u l ε) + dotPair u (mist K i D p G ε) := by
  obtain ⟨θ, cd, one, whole, _, _, f⟩ := a.family pos
  let ρ := wrapR K i D ε
  let g := θ * ρ
  have sm (x) : Sm θ x := .of_forall fun _ => cd.contDiffAt
  have sm' (x) : Sm ρ x := a.shade.fits.sm ε x
  have shoot l (hl : l ∈ J) : Shoots (Icc 0 m) (fun x => g x • u x) (sail b K i l) := by
    simp only [g, Pi.mul_apply, mul_smul]
    exact shoots_mul (h.shoots a hl pos) (fun _ _ => sm _)
  let R := shower K i D p G ε
  let H : MeanFn := fun x => θ x • R x
  have cost : dotPair u H = ∫ l in J, Z l * cargo b K i m D u l ε := by
    refine (f.cv a.terrain shoot).trans ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    swap
    · intro l ne
      rw [not_ne_iff.mp (mt (@f.support l) ne), zero_mul]
    refine integral_congr_ae (.of_forall fun l => ?_)
    by_cases z : Z l = 0
    · simp only [z, zero_mul]
    have hl := f.support z
    apply congrArg (Z l * ·)
    unfold cargo
    refine (shoot l hl).line_same (h.shoots a hl pos) (fun _ => (a.tie_sm hl).sm) fun t ht => ?_
    by_cases c : sail b K i l t ∈ b.closedInside
    · exact .of_eq ((whole l hl t ht c).mono fun _ e _ => by rw [show g _ = _ from
        (congrArg (· * ρ _) e).trans (one_mul _)])
    · have van := h.rep.exterior c
      exact (same_mul_zero van ((sm _).smul (sm' _))).trans (same_mul_zero van (sm' _)).symm
  let W := K.L (screened K i D p ε)
  let T := H + mist K i D p G ε
  have w : Test W univ := (a.shade.screen_test a.sh pos).2.mono (subset_univ _)
  have rain := a.shade.shower_test a.sh pos
  have z := (a.shade.mist_test a.sh pos).mono (subset_univ _)
  have y : Test H univ := (rain.smul_left (fun _ _ => sm _)).mono (subset_univ _)
  have restore : dotPair u (T - W) = L (wrap G) := by
    refine h.rep.pair ((y.add z).sub w) (a.sh.brief a.ins) fun x hx => ?_
    have eq : H x = R x := by
      by_cases r : R x = 0
      · exact (congrArg (θ x • ·) r).trans ((smul_zero _).trans r.symm)
      · rw [show H x = θ x • R x from rfl, one x (rain.support (subset_tsupport _ r)) hx, one_smul]
    rw [wrap_eq _ ((a.terrain.hut.radius hx).trans (by norm_num))]
    change _ = H x + (G x + W x - R x) - W x
    rw [eq, add_sub_cancel, add_sub_cancel_right]
  rw [← restore, ← cost, ← pair_sum h.rep.weak y z, ← pair_sum h.rep.weak ((y.add z).sub w) w]
  change dotPair u (T - W + W) = _
  rw [sub_add_cancel]

/-- Polar pairing. The pole may be singular on the axis;
regularizing the tester alone would not justify the wave identity.
Pass through tube-cutoff identities. -/
theorem pairing : L (wrap G) + r = ∫ l, Z l * v l := by
  have err := h.suppress (a.shade.vapor a.sh) (a.shade.vapor_jets a.sh) (Subset.refl _)
  have rhs := (h.converge a).add err
  rw [add_zero, setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (f := fun l => Z l * v l)]
    at rhs
  · exact tendsto_nhds_unique (l := 𝓝[>] (0:ℝ)) ((tendsto_const_nhds.add h.read).congr'
      (mem_of_superset self_mem_nhdsWithin (fun _ => h.tally a))) rhs
  · intro l ne
    have z : Z l = 0 := by_contra fun q => ne (a.test.support (subset_tsupport _ q))
    rw [z, zero_mul]
end Audience

/-! ## The incoming contribution -/

variable {j : Fin K.count} {k : ℕ}

abbrev echo (K : Key) (j : Fin K.count) (l : Label) (k : ℕ) :=
  (aim K j l).shift (k * K.fleet.P)

abbrev before (K : Key) (i : Fin K.count) :=
  K.fleet.seam i .back

omit [Tracks] [Cal.SiteCore] in
lemma echo_self : echo K i l 0 = aim K i l := by simp [echo, Sky.shift]

def listen (b : Scope e n) (z : Sky) (p : MeanFn) (t : ℝ) :=
  p (z.atTime b.g t).1 ⬝ᵥ b.receiveCoef z t

namespace Cart

variable (a : Cart b K N i J m D C Z p G)
include a

lemma ls : K.L = lapp b.lc := by
  have : K.lc = b.lc := by
    ext x : 1
    rw [Key.lc, Key.state, a.ins.param, a.ins.base, ← Ground.uncurry_j2]
    rfl
  funext y x
  rw [Key.L, this]; rfl

lemma flash (pos : 0 < ε) :
    Test (screened K i D p ε) (b.warm \ b.τ.setup.locus) :=
  (a.shade.screen_test a.sh pos).1.mono fun _ z =>
    have y := a.ins.diamond i (hub_main a.ins.core (a.sh.sub z))
    ⟨a.terrain.geom.heart_warm y.1, y.2⟩

lemma office {t} (hl : l ∈ J) (ht : t < (echo K j l k).t)
    (hit : ((echo K j l k).atTime b.g t).1 ∈ C) :
    j = i ∧ k = 0 ∧ before K i < t := by
  let r := t - k * K.fleet.P
  have past := a.ins.core.geometry.past j (a.labels hl) (show r < _ from
    sub_lt_iff_lt_add.mpr ht)
  have sg : Bichar.shift (k * K.fleet.P) b.g = b.g := by
    rw [a.ins.period, ← mul_assoc]
    simpa using a.terrain.shift_g ((k : ℤ) * N)
  have hit' : K.fleet.place j l r + K.fleet.step k ∈ hub K i := by
    apply a.sh.sub
    rw [show t = r + k * K.fleet.P by rw [sub_add_cancel], echo, Sky.atTime_shift, sg,
      ← a.ins.g] at hit
    simpa only [Fleet.step, Int.cast_natCast] using! hit
  have core := a.ins.core.geometry
  obtain ⟨rfl, z⟩ := core.own (past.on.add k) (hub_main a.ins.core hit')
  obtain rfl : k = 0 := by exact_mod_cast z
  simp only [Nat.cast_zero, Fleet.step_zero, add_zero] at hit'
  have g := core.hole_iff past.on
  have e := core.seam_past_cut j .back
  simp [Half.sign] at g e
  have lt : before K j < r := e.trans_le (not_lt.mp (fun h => g.mpr h (small_hole hit')))
  exact ⟨rfl,rfl, by simpa [r] using lt⟩

lemma before_lt (hl : l ∈ J) : before K i < (aim K i l).t := by
  simpa [Half.sign] using! (a.ins.core.geometry.seam_pass i .back (a.labels hl)).side

lemma place_back (l : Label) (t) :
    ((aim K i l).atTime b.g t).1 = K.fleet.place i l t := by rw [← a.ins.g]; rfl

lemma edible (hl : l ∈ J) (recv : aim K i l ∈ b.recv) :
    IntervalIntegrable (listen b (aim K i l) p) volume (before K i) (aim K i l).t := by
  let z := aim K i l
  have le := (a.before_lt hl).le
  have c : ContinuousOn (b.receiveCoef z) (uIcc (before K i) z.t) := by
    rw [uIcc_of_le le]
    intro t ht
    exact ((a.terrain.recvSm (a.terrain.incoming recv ht.2)).cd.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  suffices h : IntervalIntegrable
      (∑ j, fun t => p (K.fleet.place i l t) j * b.receiveCoef z t j)
      volume (before K i) z.t by
    unfold listen
    simpa only [a.place_back, dotProduct, Finset.sum_fn] using h
  have w := a.sh.line_integrable a.ins.core (a.labels hl) le
  refine IntervalIntegrable.sum _ fun j _ => ?_
  let d : Ten ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have k : IntervalIntegrable (fun t => p (K.fleet.place i l t) j) volume (before K i) z.t :=
    ⟨d.integrable_comp w.1, d.integrable_comp w.2⟩
  exact k.smul_continuousOn ((continuous_apply j).comp_continuousOn c)

lemma formula (l : Label) :
    (fun t => Sky.rhs K.fleet.g (Sky.variation K.base p)
      ((aim K i l).atTime K.fleet.g t)) = listen b (aim K i l) p := by
  rw [a.ins.g, a.ins.base]
  exact funext fun _ => (receiveCoef_read _).symm

lemma eats (hl : l ∈ J) (recv : aim K i l ∈ b.recv) : K.Edible i p l := by
  unfold Key.Edible Sky.Edible
  exact (a.formula l).symm ▸ a.edible hl recv

lemma short (hl : l ∈ J) :
    K.readShort i p l =
      ∫ t in Ioo (before K i) (aim K i l).t, listen b (aim K i l) p t := by
  rw [← a.formula, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (a.before_lt hl).le]
  rfl

lemma knock {t} (hl : l ∈ J) (ht : t < (echo K j l k).t) (pos : 0 < ε)
    (hit : listen b (echo K j l k) (screened K i D p ε) t ≠ 0) :
    j = i ∧ k = 0 ∧ before K i < t :=
  a.office hl ht ((a.shade.screen_test a.sh pos).1.support (subset_tsupport _
    (fun z => hit (by rw [listen,z,zero_dotProduct]))))

lemma self (hl : l ∈ J) (recv : aim K i l ∈ b.recv) :
    Tendsto (fun ε => b.incoming (aim K i l) (screened K i D p ε))
      (𝓝[>] 0) (𝓝 (K.readShort i p l)) := by
  let z := aim K i l
  let I := Ioo (before K i) z.t
  let f := listen b z p
  let g ε := listen b z (screened K i D p ε)
  rw [a.short hl]
  suffices Tendsto (fun ε => ∫ t in I, g ε t) (𝓝[>] 0) (𝓝 (∫ t in I, f t)) by
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with ε pos
    change _ = ∫ t in Iic z.t, g ε t
    symm
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iio
      Ioo_subset_Iio_self ?_
    rintro t ⟨ht, n⟩
    have k := a.knock (ε := ε) (t := t) (j := i) (k := 0) hl
    rw [echo_self] at k
    exact by_contra fun hit => n ⟨(k ht pos hit).2.2, ht⟩
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (a.before_lt hl).le).mp
    (a.edible hl recv)
  have factor (ε t) : g ε t = wrapR K i D ε (K.fleet.place i l t) * f t := by
    rw [← a.place_back]
    exact smul_dotProduct ..
  have sail t (ht : t ∈ I) := a.ins.core.geometry.past _ (a.labels hl) ht.2
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (.of_forall fun ε => ?_) (.of_forall fun ε => .of_forall fun t => ?_) h.norm ?_
  · rw [funext (factor ε)]
    refine AEStronglyMeasurable.mul (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      h.aestronglyMeasurable
    intro t ht
    exact ((a.shade.fits.sm ε _).cd.continuousAt.comp
      (a.ins.core.geometry.place_deriv (sail _ ht)).continuousAt).continuousWithinAt
  · rw [factor, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨(neg_nonpos.mpr zero_le_one).trans (D.bound_rho _).1, (D.bound_rho _).2⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply tendsto_const_nhds.congr'
    have o := a.off (sail t ht).on
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually
      (a.shade.fits.away o)] with ε e
    change wrapR K i D ε _ = _ at e
    rw [factor, e, one_mul]

lemma reads (hl : l ∈ J) (recv : echo K j l k ∈ b.recv) :
    Tendsto (fun ε => dotPair (b.testerR (echo K j l k)) (K.L (screened K i D p ε)))
      (𝓝[>] 0) (𝓝 (if j = i ∧ k = 0 then K.readShort i p l else 0)) := by
  suffices Tendsto (fun ε => b.incoming (echo K j l k) (screened K i D p ε))
      (𝓝[>] 0) (𝓝 (if j = i ∧ k = 0 then K.readShort i p l else 0)) by
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε pos
    rw [a.ls, a.terrain.testing.R_pulse recv (a.flash pos)]
  split
  next e =>
    obtain ⟨rfl,rfl⟩ := e
    rw [echo_self] at recv ⊢
    exact a.self hl recv
  next off =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε pos
    symm
    rw [Scope.incoming, integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    by_contra ne
    obtain ⟨rfl,rfl,_⟩ := a.knock hl ht pos ne
    exact off ⟨rfl,rfl⟩

end Cart

/-! ## Receiver tests -/

/-- Patch requirements from the sender, relative to an outer patch A. -/
structure Plot (b : Scope e n) (K : Key) (i : Fin K.count) (J A : Set Label)
    (m : ℝ) (D : Tube) : Prop where
  patch : Patch b K A
  inner : J ⊆ A
  axis : ∀ t ∈ tsupport D.χ, ∃ l ∈ A,
    spindle K.fleet.g (K.fleet.node i) t = (aim K i l).1
  suppress {l : Label} : l ∈ J → Suppresses (b.testerR (aim K i l))
    K.fleet.g (K.fleet.node i) (tsupport D.χ)
  bound : ∃ B, ∀ l ∈ J, ∀ l' ∈ J, Free b.shell b.O (aim K i l) (aim K i l') →
    ∀ ε : ℝ, 0 < ε → ‖cargo b K i m D (b.testerR (aim K i l')) l ε‖ ≤ B

namespace Terrain

variable (t : Terrain b) {x y : Sky}
include t

omit t [Tracks] [Cal.SiteCore] in
lemma launch_smooth (trip : Trip b x m) (s : Shoots (Icc 0 m) u (b.path x)) :
    Distr.Smooth u x.1 := by
  have p := trip.pos.le
  rw [← path_zero (b := b)]
  exact Clear.smooth (fun _ ne => s.rf _ (left_mem_Icc.mpr p) _ ne
    (.inr (by rw [frontier_Icc p]; exact .inl rfl))) (s.weak _ (left_mem_Icc.mpr p))

lemma launchB (hx : x ∈ b.O) (v) : Distr.Smooth (b.testerB v) x.1 := by
  obtain ⟨_, r⟩ := t.trip hx
  exact launch_smooth r (t.reply.B_line hx r v).1
lemma hearsR (recv : y ∈ b.recv) (r : Trip b x m)
    (away : Free b.shell b.O x y ∨ y.t < x.t) :
    Shoots (Icc 0 m) (b.testerR y) (b.path x) ∧
    Distr.line (Icc 0 m) (b.testerR y) (b.path x) (b.weight x) = kernel b x y := by
  rcases away with f|d
  · exact ⟨t.shoots f r, (t.kernel_eq f r).symm⟩
  have z : ∀ s ∈ Icc 0 m, b.testerR y =ᵈ[b.path x s] 0 :=
    fun _ hs => t.testing.R_future recv (d.trans_le (le_add_of_nonneg_right hs.1))
  have rep := t.testing.R recv
  have h : Shoots (Icc 0 m) (b.testerR y) (b.path x) :=
    ⟨isCompact_Icc, fun _ => (t.pathSm r).sm, fun _ _ => rep.weak _,
      fun _ hs _ ne _ => clear_same_zero (z _ hs) rep.rf_of_clean _ ne⟩
  exact ⟨h, (line_zero h (fun _ => (t.weightSm r).sm) z).trans (kernel_zero d.le).symm⟩

end Terrain

namespace Cart

variable {A : Set Label} (a : Cart b K N i J m D C Z p G)
  (w : Plot b K i J A m D)
include a w

lemma recv (j k) (hl : l ∈ J) : echo K j l k ∈ b.recv := by
  rw [echo, a.ins.period, ← mul_assoc]
  have h := a.terrain.geom.O_recv (w.patch.ordinary j (w.inner hl))
  simpa using a.terrain.geom.recv.shift h ((k : ℤ) * N)

lemma short' (hl : l ∈ A) : |l.1| < K.fleet.maxT := by
  have g := a.ins.core.geometry
  exact ((g.short (w.patch.labels hl)).trans (by linarith only [g.L_pos])).trans
    (base_len a.ins.core)

lemma away (hl : l ∈ J) {y} (hy : y ∈ A) (n : ¬(j = i ∧ k = 0)) :
    Free b.shell b.O (aim K i y) (echo K j l k) ∨
    (echo K j l k).t < (aim K i y).t := by
  rcases lt_trichotomy (aim K i y).t (echo K j l k).t with lt|e|gt
  · exact .inl (w.patch.free i j k hy (w.inner hl) lt)
  · obtain ⟨n₁, n₂⟩ := a.ins.core.geometry.clocks_unique
      (i := j) (j := i) (k := k) (l := 0)
      (a.short' w (w.inner hl)) (a.short' w hy) (by simpa [Fleet.step] using! e.symm)
    exact (n ⟨n₁, by exact_mod_cast n₂⟩).elim
  · exact .inr gt

lemma suppressR (j k) (hl : l ∈ J) : Suppresses (b.testerR (echo K j l k))
    K.fleet.g (K.fleet.node i) (tsupport D.χ) := by
  by_cases n : j = i ∧ k = 0
  · obtain ⟨rfl,rfl⟩ := n
    rw [echo_self]
    exact w.suppress hl
  refine suppresses_smooth fun t ht => ⟨a.shade.fits _ ht, ?_⟩
  obtain ⟨y, hy, eq⟩ := w.axis t ht
  rw [eq]
  obtain ⟨_, r⟩ := a.terrain.trip (w.patch.ordinary i hy)
  exact Terrain.launch_smooth r (a.terrain.hearsR (a.recv w j k hl) r (a.away w hl hy n)).1

lemma audienceR (j k) (hl : l ∈ J) :
    Audience b K i J m D p (b.testerR (echo K j l k))
      (fun f => b.read (b.ret f) (echo K j l k))
      (if j = i ∧ k = 0 then K.readShort i p l else 0)
      (fun y => kernel b (aim K i y) (echo K j l k)) := by
  have r := a.recv w j k hl
  have split y (hy : y ∈ J) : Free b.shell b.O (aim K i y) (echo K j l k) ∨
      (Mute b K i m (b.testerR (echo K j l k)) y ∧ kernel b (aim K i y) (echo K j l k) = 0) := by
    rcases lt_or_ge (aim K i y).t (echo K j l k).t with lt|ge
    · exact .inl (w.patch.free _ _ _ (w.inner hy) (w.inner hl) lt)
    · exact .inr ⟨fun _ ht => a.terrain.testing.R_future r
        (ge.trans_lt (lt_add_of_pos_right _ ht.1)), kernel_zero ge⟩
  refine ⟨a.terrain.testing.R r, a.suppressR w j k hl, a.reads hl r, fun hy =>
    (split _ hy).imp_left (fun f => a.terrain.hearsR r (a.trip hy) (.inl f)), ?_⟩
  by_cases n : j = i ∧ k = 0
  · obtain ⟨B, h⟩ := w.bound
    refine .inr ⟨max B 0, le_max_right .., fun y hy m ε pos => ?_⟩
    have f := (split y hy).resolve_right (fun e => m e.1)
    obtain ⟨rfl,rfl⟩ := n
    rw [echo_self] at f ⊢
    exact le_max_of_le_left (h y hy l hl f ε pos)
  exact .inl fun _ hy => a.terrain.hearsR r (a.trip hy) (a.away w hl (w.inner hy) n)

lemma audienceB (v) :
    Audience b K i J m D p (b.testerB v) (fun f => b.B f ⬝ᵥ v) 0
      (fun y => b.S (aim K i y) ⬝ᵥ v) := by
  have recd l (hy : l ∈ J) := a.terrain.reply.B_line (w.patch.ordinary _ (w.inner hy)) (a.trip hy) v
  refine ⟨a.terrain.testing.B v, ?_, ?_, fun h => .inl (recd _ h), .inl recd⟩
  · refine suppresses_smooth fun t ht => ⟨a.shade.fits _ ht, ?_⟩
    obtain ⟨y, hy, eq⟩ := w.axis t ht
    rw [eq]
    exact a.terrain.launchB (w.patch.ordinary _ hy) _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε pos
    rw [a.ls, a.terrain.testing.B_pulse v (a.flash pos)]

/-- Additional passive receiver, assumed to miss the singular hole. -/
lemma audience_more {z : Sky} (r : z ∈ b.recv)
    (miss : ∀ s ≤ z.t, (z.atTime b.g s).1 ∉ K.fleet.hole i)
    (free : ∀ l ∈ A, Free b.shell b.O (aim K i l) z ∨ z.t < (aim K i l).t) :
    Audience b K i J m D p (b.testerR z) (fun f => b.read (b.ret f) z)
      0 (fun y => kernel b (aim K i y) z) := by
  have hears y (hy : y ∈ J) := a.terrain.hearsR r (a.trip hy) (free _ (w.inner hy))
  refine ⟨a.terrain.testing.R r, ?_, ?_, fun h => .inl (hears _ h), .inl hears⟩
  · refine suppresses_smooth fun t ht => ⟨a.shade.fits _ ht, ?_⟩
    obtain ⟨y, hy, eq⟩ := w.axis t ht
    rw [eq]
    obtain ⟨_, t⟩ := a.terrain.trip (w.patch.ordinary i hy)
    exact Terrain.launch_smooth t (a.terrain.hearsR r t (free _ hy)).1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε pos
    rw [a.ls, a.terrain.testing.R_pulse r (a.flash pos)]
    symm
    unfold Scope.incoming
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have hh := (a.shade.screen_test a.sh pos).1.support.trans (a.sh.sub.trans small_hole)
    rw [image_eq_zero_of_notMem_tsupport (fun m => miss t ht (hh m)), zero_dotProduct]

theorem matched : Match b K i b.responses (kernel b) J A Z p G where
  more z r miss free := by
    simpa only [add_zero] using (a.audience_more w (z := z) r miss free).pairing a
  edible _ hl := a.eats hl (by rw [← echo_self]; exact a.recv w i 0 hl)
  readings j _ hl k := (a.audienceR w j k hl).pairing a
  unstable := by
    change _ = ∫ l, Z l • b.S (aim K i l)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J)]
    swap
    · intro l n
      rw [image_eq_zero_of_notMem_tsupport (mt (@a.test.support l) n), zero_smul]
    have h : ContinuousOn (fun l => Z l • b.S (aim K i l)) J :=
      fun l hl => (a.test.cd.continuous.continuousAt.smul
        ((a.terrain.reply.S_sm (w.patch.ordinary _ (w.inner hl))).cd.continuousAt.comp
         (a.sky hl).cd.continuousAt)).continuousWithinAt
    ext j
    have e := (a.audienceB w (Pi.single j 1)).pairing a
    simp only [dotProduct_single_one, add_zero] at e
    rw [e, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J)]
    · exact ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
        (h.integrableOn_compact (μ := volume) a.compact))
    · intro l n
      rw [image_eq_zero_of_notMem_tsupport (mt (@a.test.support l) n), zero_mul]

end Cart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
