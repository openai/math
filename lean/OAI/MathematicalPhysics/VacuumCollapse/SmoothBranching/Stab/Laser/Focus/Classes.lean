module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Listening

/-!
# Acceptable classes

[V] L5.1, L5.3 to the end of L5 (the reduction once w has been mollified).
And application of the diffraction construction of L6. Uses the energy,
resolvent and dip estimates of Solver and Listening, and the coefficient
bounds and residual identities of Fast.

* `Venue.by_tax`, `Venue.tax_replace`, `Venue.classA`: for right-hand side
  ≪ 1/a in D norm, we need to deal with the tax on the returned field
  (or on its replacement with X error ≪ a³). This is immediate if we
  have the negative estimate of class A, in particular on odd terms.
* `Venue.classB`: ≪ 1/a² in D, ≪ a² in negative norm, repeating
  parity. Proof works instead with the toll and the divergence-form
  error. The chief term is a harmonic times the returned field of
  the *slow* operator. Using the dip estimate we get a small time
  primitive, giving class A.
* `Cast`: certifying parity, using the time-jet criterion of Listening.
* Negative estimate for rotations of small fields.
* `Passage`, `Venue.tax`: use diffraction to deal with tax on the
  replacement. Interaction with the odd coefficients costs two further
  inversions (class B), interaction with the even coefficients costs
  one (class A).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Grow Ultra.JGrow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Real
variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
local notation "U" => (I → ℝ)
variable {C : Context P I} {W : Scale} {x : Hy X}
local notation "R" => rr W.K x

open Yard

variable {Y : Yard W} {α : Hy ℝ} {D : Rig W C}
variable {f u v : Hy (X → I → ℝ)}

section
variable {b : Budget} {w m r : Hy ℝ} {p q : Hy E} {z : Hy F}

omit [NormedSpace ℝ E] in
lemma o_eq (e : Ev (p = q)) (h : w * ‖q‖ ≺₀[b] m) : w * ‖p‖ ≺₀[b] m := by
  vgrow [e, h]

omit [NormedSpace ℝ E] in
lemma o_add (h : w * ‖p‖ ≺₀[b] m) (k : w * ‖q‖ ≺₀[b] m) :
    w * ‖p + q‖ ≺₀[b] m := by vgrow [h, k]

omit [NormedSpace ℝ E] in
lemma o_sub (h : w * ‖p‖ ≺₀[b] m) (k : w * ‖q‖ ≺₀[b] m) :
    w * ‖p - q‖ ≺₀[b] m := by vgrow [h, k]

lemma o_smul (h : w * r * ‖p‖ ≺₀[b] m) : w * ‖r • p‖ ≺₀[b] m := by vgrow [h]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma o_bil {L : E →L[ℝ] F →L[ℝ] G}
    (h : w * ‖p‖ * ‖z‖ ≺₀[b] m) :
    w * ‖L p z‖ ≺₀[b] m := by vgrow [h]

lemma o_mv {l : Hy (Square I)} {v : Hy (I → ℝ)}
    (h : w * ‖l‖ * ‖v‖ ≺₀[b] m) :
    w * ‖l *ᵥ v‖ ≺₀[b] m := by
  simp only [FCalc.r_mv]; exact o_bil h

lemma o_res {l : Hy (LC I ℝ)} {v : Hy (Jet2 (I → ℝ))}
    (h : w * ‖l‖ * ‖v‖ ≺₀[b] m) :
    w * ‖l.resid v‖ ≺₀[b] m := by
  simp only [FCalc.r_res]; exact o_bil h
end

lemma Short.time {f g : Hy (X → E)} {A : Hy ℝ}
    (hg : Loc Global ∞ g)
    (h : RingMajor W fun x M =>
      (rr W.K x ^ 2 * ‖g x‖ ≺₀[W.sub] M * A) ∧
      rr W.K x ^ 3 * ‖f x - pd 0 g x‖ ≺₀[W.sub] M * A) :
    Short W f A := by
  refine ⟨_, (hg.map upstream).one, ?_⟩
  ring_maj [h] with x M k
  have e := (hg.diff x).mono fun p => congrArg (f x - ·) (flux_upstream p)
  exact ⟨by vgrow [k], by vgrow [k, e]⟩

lemma Yard.Alternates.short (par : Y.Alternates f) (cen : Y.Center)
    (hf : Y.Forward f) (le : dn W f ≺₀[W.sub] W.a⁻¹) :
    Short W f (W.a ^ 3) := by
  obtain ⟨g, hg, k, e⟩ := par.primitive (A := W.a ^ 4) (live cen hf)
    (inside hf.home) (by ugrow [W.a_poly])
  apply Short.time hg
  ring_maj [e, hg.d_major W] with x M p q
  ugrow [p, q, k, le, W.a_pow, W.a_sub]

lemma Yard.Returns.core {L : Hy (X → LC I ℝ)} (hu : Y.Returns L f u)
    (hx : Y.Core x) : Ev (wc L u x = f x) := by
  filter_upwards [hu.eqn, hx, Y.pos] with i eq sz pos
  refine eq x ((le_abs_self _).trans ((norm_le_pi_norm x 0).trans ?_))
  linarith only [sz, pos]

variable [DecidableEq I]

namespace Venue
variable (m : Venue Y D α)
include m

lemma by_tax (hu : Y.Returns (D.quick α) f u) (le : dn W f ≺₀[W.sub] W.a⁻¹)
    (paid : Y.Good D.actual (fun x => D.tax α x *ᵥ u x)) :
    Y.Good D.actual f := by
  have poly : dn W f ≲[W.poly] 1 := by ugrow [le, W.a_poly, W.sub_le]
  apply ((Good.energy hu.loc hu.bound poly).add paid).improve
  ring_maj [hu.bound] with x M en hx
  have p := m.point hx.here
  have e : Ev (f x - (wc D.actual u x + D.tax α x *ᵥ u x) =
      advect (D.bend α x) (grad u x)) := by
    filter_upwards [hu.core hx, p.advective] with i e g
    rw [← e, ← sub_sub, g, add_sub_cancel_right]
  rw [← Budget.little_base]
  apply o_eq e
  apply o_bil
  ugrow [p.lower_cost.1, en, le]

lemma tax_replace (close : RingMajor W fun x M => Y.Core x →
      rr W.K x * ‖u x - v x‖ ≺₀[W.sub] M * W.a ^ 3)
    (paid : Y.Good D.actual (fun x => D.tax α x *ᵥ v x)) :
    Y.Good D.actual (fun x => D.tax α x *ᵥ u x) := by
  apply paid.improve
  ring_maj [close] with x M k hx
  simp only [← Matrix.mulVec_sub]
  rw [← Budget.little_base]
  apply o_mv
  ugrow [(m.point hx.here).lower_cost.2.1, k hx, W.a_pow]

variable [RadarAPI]

theorem classA (hf : Y.Forward f) (le : dn W f ≺₀[W.sub] W.a⁻¹)
    (sh : Short W f (W.a ^ 3)) : Y.Good D.actual f := by
  obtain ⟨u, hu⟩ := m.quick hf
  apply m.by_tax hu le
  apply Good.tiny
  ring_maj [hu.loc.x_major W] with x M k hx
  rw [← Budget.little_base]
  apply o_mv
  ugrow [(m.point hx.here).lower_cost.2.1, k, hu.test sh, W.a_pow]

theorem odd (hf : Y.Forward f) (par : Y.Alternates f)
    (le : dn W f ≺₀[W.sub] W.a⁻¹) : Y.Good D.actual f :=
  m.classA hf le (par.short m.center hf le)

/-! ### Class B -/

private lemma divergence (hu : Y.Returns (D.quick α) f u)
    (le : dn W f ≺₀[W.sub] (W.a ^ 2)⁻¹) (low : xn W u ≺₀[W.sub] W.a ^ 2) :
    Y.Good D.actual (flux (fun y => transfer (D.bend α y) (u y))) := by
  have j : Y.Forward (fun y => transfer (D.bend α y) (u y)) :=
    hu.loc.bil transfer fun _ hx => (m.point (hu.loc.home.loc hx)).bend_sm
  have l := j.flux_lower (m := ∞) le_rfl
  apply m.classA l
  · apply dn_little
    ring_maj [hu.bound, hu.loc.x_major W] with x M en k
    by_cases hx : Y.Here x
    · have p := m.point hx
      have e : Ev (flux (fun y => transfer (D.bend α y) (u y)) x =
          advect (D.bend α x) (grad u x) + D.tax α x *ᵥ u x - D.toll α x *ᵥ u x) :=
        filter_all _ => eq_sub_of_add_eq
          (((¡p.conservative) u ¡(hu.loc.diff x)).symm.trans ((¡p.advective) u))
      refine o_eq e (o_sub (o_add (o_bil ?_) (o_mv ?_)) (o_mv ?_))
      · ugrow [en, p.lower_cost.1, le]
      · ugrow [k, p.lower_cost.2.1, low, W.a_pow]
      · ugrow [k, p.lower_cost.2.2, low, W.a_pow]
    · vgrow [l.home.off hx]
  · apply Short.of_flux j.one
    ring_maj [hu.loc.x_major W] with x M k
    by_cases hx : Y.Here x
    · apply o_bil; ugrow [k, low, (m.point hx).lower_cost.1]
    · vgrow [j.home.off hx]

lemma mixed (hf : Y.Forward f) (h : RingMajor W fun x M =>
    rr W.K x ^ 3 * ‖f x‖ ≺₀[W.sub] M * (rr W.K x + W.a ^ 3)) :
    Y.Good D.actual f := by
  let g : Hy (X → I → ℝ) := fun x => (W.a ^ 3 / (rr W.K x + W.a ^ 3)) • f x
  have p : RingMajor W fun x M => rr W.K x ^ 3 * ‖g x‖ ≺₀[W.sub] M * W.a ^ 3 := by
    ring_maj [h] with x M k
    unfold g
    vgrow [k, rr_size W x, W.a_pos]
  have t : Y.Good D.actual g := by
    refine m.classA (hf.smul ?_) (dn_little ?_) (Short.direct p)
    · intro x _
      filter_upwards [W.K_pos, W.a_pos] with i k a
      exact contDiffAt_const.div ((rr_info _).1.contDiffAt.add contDiffAt_const)
        (add_pos (rr_pos k x) (pow_pos a _)).ne'
    · ring_maj [p] with x M l
      ugrow [l, rr_size W x, W.a_pow, W.K_pos]
  apply t.improve
  ring_maj [h] with x M k _
  have e : Ev (f x - g x = (rr W.K x / (rr W.K x + W.a ^ 3)) • f x) := by
    filter_upwards [W.K_pos, W.a_pos] with i p a
    apply sub_eq_iff_eq_add.mpr
    unfold g
    rw [← add_smul, ← add_div,
      div_self (add_pos (rr_pos p x) (pow_pos a _)).ne', one_smul]
  vgrow [e, k, rr_size W x, W.a_pos]

private lemma song_error (hv : Y.Forward v) (low : xn W v ≺₀[W.sub] W.a ^ 2) :
    Y.Good D.actual (fun x => (D.toll α x - D.song x) *ᵥ v x) := by
  apply m.mixed
  · refine hv.bil (u := fun x => D.toll α x - D.song x) FCalc.mulVec ?_
    intro x hx
    have p := m.point (hv.home.loc hx)
    exact filter_all _ => (¡p.toll_sm).sub ¡p.song_sm
  · ring_maj [hv.x_major W] with x M k
    by_cases hx : Y.Here x
    · have p := m.point hx
      unfold Rig.toll
      apply o_mv; ugrow [k, p.song_error, low, hx.halo.cash W]
    · fvgrow [hv.home.off hx]

end Venue

lemma pd_time {x : X} {f : X → E} (hf : DifferentiableAt ℝ f x) :
    pd 0 f x = fderiv ℝ (fun t => f (tx (x 0 + t) (sp x))) 0 1 := by
  let l := ContinuousLinearMap.toSpanSingleton ℝ (tx 1 0 : X)
  have g : (fun t => f (tx (x 0 + t) (sp x))) = f ∘ (fun t => x + l t) := by
    funext t
    change _ = f (x + t • tx 1 0)
    rw [← tx_smul, mul_one, smul_zero]
    have e := tx_add (x 0) t (sp x) 0
    rw [tx_sp, add_zero] at e
    rw [e]
  rw [g, fderiv_comp 0 (by simpa only [map_zero, add_zero]) (by fun_prop)]
  rw [map_zero, add_zero, fderiv_const_add, l.fderiv, ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ f x ((1:ℝ) • tx 1 0)
  rw [one_smul, tx_one]
  rfl

lemma Rig.pair_cost (D : Rig W C) (hx : Halo x) :
    (‖D.pair x‖ ≲[W.sub] W.a * W.K / R) ∧
      ‖pd 0 D.pair x‖ ≲[W.sub] W.a * W.K / R := by
  obtain ⟨_, t⟩ := D.tuned hx
  constructor
  · simpa only [add_zero, tx_sp] using t.pair_time.val
  · vgrow [t.pair_time.fderiv.val,
      t.pair_sm.mono fun p => pd_time (p.differentiableAt (by decide))]

lemma Loc.smul_left {n : ℕ∞ω} {Q : Hy X → Prop} {f : Hy (X → E)} {c : Hy (X → ℝ)}
    (hc : Loc Q n c) (hs : ∀ x : Hy X, Active c x → Ev (ContDiffAt ℝ n f x)) :
    Loc Q n (fun x => c x • f x) :=
  hc.bil (ContinuousLinearMap.lsmul ℝ ℝ).flip hs

lemma Yard.patch_wide (Y : Yard W) : Loc Y.Wide ∞ Y.patch :=
  { Y.patch_local with loc := patch_sub }

lemma pd_size (f : Hy (X → E)) (x : Hy X) (i : Fin 4) :
    ‖pd i f x‖ ≲ ‖grad f x‖ := by
  vgrow [show Ev (pd i f x = grad f x i) from .of_forall rfl]

def screen (Y : Yard W) (D : Rig W C) : Hy (X → Square I × Square I) :=
  fun x => Y.patch x • D.pair x

lemma screen_loc (Y : Yard W) (D : Rig W C) :
    Loc Y.Wide ∞ (screen Y D) := by
  apply Y.patch_wide.smul_left
  intro x hx
  obtain ⟨_, t⟩ := D.tuned (patch_sub hx).here.halo
  exact t.pair_sm

lemma screen_cost (D : Rig W C) (hx : Y.Here x) :
    (‖screen Y D x‖ ≲[W.sub] W.a * W.K / R) ∧
      ‖pd 0 (screen Y D) x‖ ≲[W.sub] W.a * W.K / R := by
  obtain ⟨_, t⟩ := D.tuned hx.halo
  have e : Ev (pd 0 (screen Y D) x = pd 0 Y.patch x • D.pair x +
      Y.patch x • pd 0 D.pair x) :=
    filter_all _ => pd_smul ¡(Y.patch_local.diff x)
      ((¡t.pair_sm).differentiableAt (by decide))
  unfold screen at *
  have k := sj_size (Y.patch_sj x)
  vgrow [k.1, k.2.1, D.pair_cost hx.halo, e, pd_size Y.patch x 0]

lemma Loc.chime_loc {Q : Hy X → Prop} {f : Hy (X → E)} (hf : Loc Q ∞ f) (K r : Hy ℝ) :
    Loc Q ∞ (chime K r f) := by
  simp only [funext (chime_eq _ _ _)]
  apply hf.smul
  exact fun _ _ => .of_forall (by fun_prop)

lemma size_chime (f : Hy (X → E)) (K r : Hy ℝ) (x : Hy X) :
    ‖chime K r f x‖ ≲ ‖f x‖ := by
  simp only [chime_eq]
  vgrow [show Ev (|Real.cos (r - K * x 0)| ≤ 1) from .of_forall (Real.abs_cos_le_one _)]

namespace Venue

variable [RadarAPI] (m : Venue Y D α)
include m

private lemma notes (hv : Y.Forward v) (low : xn W v ≺₀[W.sub] W.a ^ 2)
    (gap : Y.Dip v) (L : (Square I × Square I) →L[ℝ] U →L[ℝ] U)
    {r : ℝ} (hr : Phase r) :
    Y.Good D.actual (fun x => L (screen Y D x) (chime W.K r v x)) := by
  have sc := screen_loc Y D
  apply m.classA ((hv.chime_loc W.K r).both sc L)
  · apply dn_little
    ring_maj [hv.x_major W] with x M k
    apply o_bil
    by_cases hx : Y.Wide x
    · ugrow [screen_cost D hx.here, k, size_chime v W.K r x, low, W.a_pow]
    · vgrow [sc.off hx]
  · obtain ⟨g, hg, p, e⟩ := gap r hr
    apply Short.time (hg.both sc L)
    ring_maj [hg.x_major W, e] with x M k err
    have b : Ev (L (screen Y D x) (chime W.K r v x) -
        pd 0 (fun y => L (screen Y D y) (g y)) x =
        L (screen Y D x) (chime W.K r v x - pd 0 g x) -
        L (pd 0 (screen Y D) x) (g x)) := by
      filter_upwards [hg.diff x, sc.diff x] with i h t
      rw [pd_bilinear L t h, map_sub, sub_sub, add_comm]
    by_cases hx : Y.Wide x
    · have c := screen_cost D hx.here
      have h := hx.here.halo.cash W
      refine ⟨o_bil ?_, o_eq b (o_sub (o_bil ?_) (o_bil ?_))⟩
      · ugrow [c.1, k, p, low]
      · ugrow [c.1, h, err hx, W.a_poly, W.sub_le]
      · ugrow [c.2, h, k, p, low]
    · have z := sc.off hx
      refine ⟨o_bil ?_, o_eq b (o_sub (o_bil ?_) (o_bil ?_))⟩
      · vgrow [z]
      · ugrow [z.mono (fun h => norm_eq_zero.mpr h)]
      · vgrow [(sc.pd 0).off hx]

private lemma song (hv : Y.Forward v) (low : xn W v ≺₀[W.sub] W.a ^ 2)
    (gap : Y.Dip v) :
    Y.Good D.actual (fun x => D.song x *ᵥ v x) := by
  have a := m.notes hv low gap (FCalc.mulVec.comp (ContinuousLinearMap.fst ..))
    (Or.inl rfl)
  have b := m.notes hv low gap (FCalc.mulVec.comp (ContinuousLinearMap.snd ..))
    (Or.inr rfl)
  apply (a.add b).congr
  intro x hx
  filter_upwards [hx.one] with i e
  rw [screen, e, one_smul]
  change (D.pair x).1 *ᵥ _ + (D.pair x).2 *ᵥ _ = _
  simp only [chime_eq, zero_sub, Real.cos_neg, Real.cos_pi_div_two_sub, Rig.song, wavelet,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]

theorem classB (hf : Y.Forward f) (par : Y.Repeats f)
    (le : dn W f ≺₀[W.sub] (W.a ^ 2)⁻¹)
    (sh : Short W f (W.a ^ 2)) :
    Y.Good D.actual f := by
  obtain ⟨u, v, hu, hv, cmp⟩ := m.pair hf le
  have poly : dn W f ≲[W.poly] 1 := by ugrow [le, W.a_poly, W.sub_le]
  have low := hv.test sh
  have toll : Y.Good D.actual (fun x => D.toll α x *ᵥ v x) :=
    ((m.song_error hv.loc low).add (m.song hv.loc low (m.dip hf par poly hv))).congr
      (fun _ _ => .of_forall (by intro; rw [Matrix.sub_mulVec, sub_add_cancel]))
  have paid : Y.Good D.actual (fun x => D.toll α x *ᵥ u x) := by
    apply toll.improve
    ring_maj [(hu.loc.sub hv.loc).x_major W] with x M k hx
    simp only [← Matrix.mulVec_sub]
    rw [← Budget.little_base]
    apply o_mv
    ugrow [(m.point hx.here).lower_cost.2.2, k, cmp, W.a_pow]
  have q := (m.divergence hu le (hu.test sh)).add paid
  apply ((Good.energy hu.loc hu.bound poly).add q).congr
  intro x hx
  filter_upwards [hu.core hx, (m.point hx.here).conservative, hu.loc.diff x] with i e b p
  rw [← b u p, e, add_sub_cancel]

end Venue

/-! ### Certifying parity -/

namespace Yard

variable {q r : ℝ} {A : Hy ℝ}
variable {f g : Hy (X → E)}

/-- Wide-set certificate for the half-period parity of a residual (or factor).
The actual trace is smooth. On extracting the temporal oscillation the
profile must have a polynomial bound in time jets at scale h. -/
def Cast (Y : Yard W) (q : ℝ) (f : Hy (X → E)) : Prop :=
  ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧
  ∃ p : Hy (ℝ → X → E), ∀ x : Hy X, Y.Wide x →
    Ev (ContDiffAt ℝ ∞ f x ∧ f x = p (W.K * x 0) x ∧ ∀ u, p (u + π) x = q • p u x) ∧
    Film W x p A

namespace Cast

lemma sm (hf : Y.Cast q f) (hx : Y.Wide x) : Ev (ContDiffAt ℝ ∞ f x) := by
  obtain ⟨_, _, _, h⟩ := hf
  exact (h x hx).1.mono fun p => p.1

lemma congr (hf : Y.Cast q f) (h : ∀ x : Hy X, Y.Wide x → Ev (f x = g x)) :
    Y.Cast q g := by
  obtain ⟨A, k, p, m⟩ := hf
  refine ⟨A, k, p, fun x hx => ⟨?_, (m x hx).2⟩⟩
  have e : Ev (f =ᶠ[𝓝 x] g) := wide_germ (fun y => f y = g y) h hx
  filter_upwards [(m x hx).1, e] with i s t
  exact ⟨s.1.congr_of_eventuallyEq t.symm, t.self_of_nhds.symm.trans s.2.1, s.2.2⟩

lemma sub (hf : Y.Cast q f) (hg : Y.Cast q g) :
    Y.Cast q (fun x => f x - g x) := by
  obtain ⟨A, k, p, m⟩ := hf
  obtain ⟨B, l, w, n⟩ := hg
  refine ⟨|A|+|B|, by ugrow [k, l], fun u x => p u x - w u x, fun x hx => ⟨?_, fun u => ?_⟩⟩
  · filter_upwards [(m x hx).1, (n x hx).1] with i s t
    exact ⟨s.1.sub t.1, by rw [s.2.1, t.2.1], fun _ => by rw [s.2.2, t.2.2, smul_sub]⟩
  · jgrow [(m x hx).2 u, (n x hx).2 u]

lemma bil {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {v : Hy (X → F)}
    (hf : Y.Cast q f) (hv : Y.Cast r v) (L : E →L[ℝ] F →L[ℝ] G) :
    Y.Cast (q * r) (fun x => L (f x) (v x)) := by
  obtain ⟨A, k, p, m⟩ := hf
  obtain ⟨B, l, w, n⟩ := hv
  refine ⟨A * B, by ugrow [k, l], fun u x => L (p u x) (w u x), fun x hx => ⟨?_, fun u => ?_⟩⟩
  · filter_upwards [(m x hx).1, (n x hx).1] with i s t
    exact ⟨(L.contDiff.contDiffAt.comp _ s.1).clm_apply t.1, by rw [s.2.1, t.2.1], fun _ => by
      rw [s.2.2, t.2.2]; simp [mul_smul, smul_comm r q]⟩
  · jgrow [(m x hx).2 u, (n x hx).2 u]

lemma smul {c : Hy (X → ℝ)} (hc : Y.Cast 1 c) (hf : Y.Cast q f) :
    Y.Cast q (fun x => c x • f x) := by
  simpa only [one_mul] using! hc.bil hf (ContinuousLinearMap.lsmul ℝ ℝ)

lemma still (poly : A ≲[W.poly] 1)
    (h : ∀ x : Hy X, Y.Wide x →
      Ev (ContDiffAt ℝ ∞ f x) ∧ Magnify W.sub (Focus.h W) 0 x A f) :
    Y.Cast 1 f :=
  ⟨A, poly, fun _ => f, fun x hx =>
    ⟨(h x hx).1.mono (fun s => ⟨s, rfl, fun _ => (one_smul _ _).symm⟩), fun _ => (h x hx).2⟩⟩

lemma frame (ρ : Hy ℝ) (poly : A ≲[W.poly] 1) {p : Hy (ℝ → X → E)}
    (test : ∀ x : Hy X, Y.Wide x →
      Ev (∀ u, p (u + π) x = q • p u x) ∧
      ∃ r s : Hy ℝ, ∃ μ : Hy (X → ℝ),
        (Stage.OK (W := W) ⟨x, r, s, μ⟩ ρ) ∧ (h W ≲[W.sub] s) ∧
        ∀ θ : Hy ℝ, Stage.Pan (W := W) ⟨x, r, s, μ⟩ θ A p) :
    Y.Cast q (p 0) := by
  refine ⟨A, poly, fun u x => p (u - W.K * x 0) x, fun x hx => ?_⟩
  obtain ⟨shift, r, s, μ, v, g, w⟩ := test x hx
  refine ⟨?_, fun u => ?_⟩
  · filter_upwards [shift, (w 0).cd v] with i a b
    exact ⟨b, by rw [sub_self], fun u => by rw [add_sub_right_comm, a]⟩
  · have t := Stage.Pan.time (θ := u) v (w _) g
    have j : SmoothJetAt W.sub 1 (fun y : X => y 0) 0 := by jgrow [sj_id_zero X]
    apply (j.comp_left t).congr
    filter_upwards with i
    refine .of_forall fun z => ?_
    have e := tx_sp (zoom (h W) 0 x z)
    rw [zero_zoom, sp_zoom, zero_smul, add_zero] at e
    dsimp only
    rw [zero_zoom, e]

private lemma globalize (hf : Y.Cast q f) :
    ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧
    ∃ p : Hy (ℝ → X → E), ∀ x : Hy X,
      Film W x p A ∧
      Ev (Y.patch x • f x = p (W.K * x 0) x ∧ ∀ u, p (u + π) x = q • p u x) := by
  obtain ⟨A, k, p, m⟩ := hf
  refine ⟨A, k, fun u x => Y.patch x • p u x, fun x => ?_⟩
  by_cases hx : Active Y.patch x
  · obtain ⟨s, t⟩ := m x (patch_sub hx)
    dsimp only at s ⊢
    refine ⟨fun u => ?_, s.mono fun i =>
      ⟨by rw [i.2.1], fun u => by rw [i.2.2, smul_comm]⟩⟩
    have g : Magnify W.sub (h W) 0 x 1 Y.patch :=
      Magnify.of_sj (Y.patch_sj x) (by ugrow [h_size W]) (by ugrow [])
    jgrow [g, t u]
  · constructor
    · intro u
      apply Magnify.local_eq (u := fun _ => 0) JAt.zero
      filter_upwards [quiet hx] with i e
      filter_upwards [e] with y t
      dsimp only [Pi.zero_apply] at t ⊢
      rw [t, zero_smul]
    · filter_upwards [hush hx] with i e
      simp [e]

lemma odd [CompleteSpace E] (hf : Y.Cast (-1) f) :
    Y.Alternates (fun x => Y.patch x • f x) := by
  obtain ⟨_, k, _, m⟩ := hf.globalize
  exact Yard.alternates k (fun x _ => (m x).1)
    (fun x _ u => (m x).2.mono fun s => (s.2 u).trans (neg_one_smul ..))
    (fun x _ => (m x).2.mono fun s => s.1)

lemma even [CompleteSpace E] (hf : Y.Cast 1 f) :
    Y.Repeats (fun x => Y.patch x • f x) := by
  obtain ⟨_, k, _, m⟩ := hf.globalize
  exact Yard.repeats k (fun x _ => (m x).1)
    (fun x _ u => (m x).2.mono fun s => (s.2 u).trans (one_smul ..))
    (fun x _ => (m x).2.mono fun s => s.1)

lemma forward (hf : Y.Cast q f)
    (past : ∀ x : Hy X, Y.Wide x → Ev (Y.time x < 0 → f x = 0)) :
    Y.Forward (fun x => Y.patch x • f x) :=
  patched le_rfl (fun _ => hf.sm) fun x hx k =>
    filter_all _ => le_of_not_gt fun t => (¡k) ((¡(past x hx)) t)
end Cast

lemma dn_patch (h : RingMajor W fun x M => Y.Wide x →
      rr W.K x ^ 2 * ‖f x‖ ≺₀[W.sub] M * A) :
    dn W (fun x => Y.patch x • f x) ≺₀[W.sub] A := by
  apply dn_little
  ring_maj [h] with x M k
  by_cases hx : Active Y.patch x
  · vgrow [k (patch_sub hx), (Y.patch_sj x).val]
  · vgrow [hush hx]

omit [DecidableEq I] in
lemma Good.unpatch {f : Hy (X → I → ℝ)} {L : Hy (X → LC I ℝ)}
    (g : Y.Good L (fun x => Y.patch x • f x)) : Y.Good L f := by
  apply g.congr
  intro x hx
  filter_upwards [hx.one] with i p; rw [p, one_smul]

end Yard

namespace Venue

variable [RadarAPI] (m : Venue Y D α)
include m

lemma cast_odd (hf : Y.Cast (-1) f)
    (past : ∀ x : Hy X, Y.Wide x → Ev (Y.time x < 0 → f x = 0))
    (h : RingMajor W fun x M => Y.Wide x →
      rr W.K x ^ 2 * ‖f x‖ ≺₀[W.sub] M * W.a⁻¹) :
    Y.Good D.actual f :=
  (m.odd (hf.forward past) hf.odd (dn_patch h)).unpatch

lemma cast_even (hf : Y.Cast 1 f)
    (past : ∀ x : Hy X, Y.Wide x → Ev (Y.time x < 0 → f x = 0))
    (h : RingMajor W fun x M => Y.Wide x →
      rr W.K x ^ 2 * ‖f x‖ ≺₀[W.sub] M * (W.a ^ 2)⁻¹)
    (sh : Short W (fun x => Y.patch x • f x) (W.a ^ 2)) :
    Y.Good D.actual f :=
  (m.classB (hf.forward past) hf.even (dn_patch h) sh).unpatch

end Venue

/-! ### Angular negative estimates -/

namespace Short

variable {f : Hy (X → E)} {A : Hy ℝ}

lemma deriv (hf : Loc Global 1 f)
    (h : RingMajor W fun x M => rr W.K x ^ 2 * ‖f x‖ ≺₀[W.sub] M * A)
    (i : Fin 4) : Short W (pd i f) A := by
  let L := ContinuousLinearMap.single ℝ (fun _ => E) i
  refine (Short.of_flux (hf.map L) ?_).congr ?_
  · ring_maj [h] with x M k; vgrow [k]
  · filter_upwards [hf.sm] with n s
    funext x
    simp only [flux_eq, pd_clm_comp L (s.differentiable (by decide) x)]
    simp [L, Pi.single_apply]

lemma spatial (x : Hy X) (W : Scale) (i : Fin 3) : x i.succ ≲ rr W.K x := by
  change sp x i ≲ _
  vgrow [size_radius x, rr_size W x, W.K_pos]

lemma rot_diff (f : X → E) (i j : Fin 3) (hf : Differentiable ℝ f) :
    (fun x => pd j.succ (fun y => y i.succ • f y) x +
      pd i.succ (fun y => -(y j.succ • f y)) x) = rot i j f := by
  funext x
  change pd _ ((fun y : X => y i.succ) • f) x +
    pd _ (-((fun y : X => y j.succ) • f)) x = _
  rw [pd_neg, pd_smul (differentiable_apply _ x) (hf x),
    pd_smul (differentiable_apply _ x) (hf x), pd_proj, pd_proj, rot,
    if_congr (eq_comm (a := j.succ)) rfl rfl]
  abel

lemma angular (hf : Loc Global 1 f)
    (h : RingMajor W fun x M => rr W.K x ^ 3 * ‖f x‖ ≺₀[W.sub] M * A)
    (i j : Fin 3) : Short W (rot i j f) A := by
  have loc (i : Fin 3) : Loc Global 1 (fun y => y i.succ • f y) :=
    hf.smul (fun _ _ => .of_forall (contDiff_apply ..).contDiffAt)
  refine ((deriv (loc i) ?_ j.succ).add (deriv (loc j).neg ?_ i.succ)).congr ?_
  · ring_maj [h] with x M k; vgrow [k, spatial x W i]
  · ring_maj [h] with x M k; vgrow [k, spatial x W j]
  · exact hf.sm.mono fun s => rot_diff _ _ _ (s.differentiable (by decide))

lemma sum {ι : Type} {p : Hy (ι → X → E)} (s : Finset ι)
    (hp : ∀ i : ι, Short W (p i) A) :
    Short W (fun x => ∑ i ∈ s, p i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply direct
    ring_maj [] with x M
    simp only [norm_zero]
    ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

lemma spherical {c : Hy (X → ℝ)} {p : Hy (Fin 3 → Fin 3 → X → E)}
    (hc : Loc Global 1 c)
    (symm : Ev (∀ i j, rot i j c = 0))
    (bound : ∀ x : Hy X, rr W.K x ^ 3 * c x ≲[W.sub] A)
    (sm : ∀ i j : Fin 3, ∀ x : Hy X, Active c x → Ev (ContDiffAt ℝ 1 (p i j) x))
    (mag : RingMajor W fun x M => Active c x →
      (∀ i j : Fin 3, ‖p i j x‖ ≺₀[W.sub] M) ∧
      ‖f x - ∑ i, ∑ j, rot i j (p i j) x‖ ≺₀[W.sub] M) :
    Short W (fun x => c x • f x) A := by
  have t (i j : Fin 3) : Short W (fun x => c x • rot i j (p i j) x) A := by
    refine (angular (hc.smul_left (sm i j)) ?_ i j).congr ?_
    · ring_maj [mag] with x M k
      by_cases hx : Active c x
      · vgrow [(k hx).1 i j, bound x]
      · vgrow [hush hx]
    · suffices Ev (∀ x, rot i j (fun y => c y • p i j y) x =
          c x • rot i j (p i j) x) from this.mono fun e => funext e
      refine ev_forall.mpr fun x => ?_
      by_cases hx : Active c x
      · filter_upwards [symm, hc.diff x, sm i j x hx] with n g r s
        rw [rot_smul i j r (s.differentiableAt (by decide)), g, Pi.zero_apply, zero_smul, zero_add]
      · filter_upwards [quiet hx, hush hx] with n q z
        have e : (fun y => c y • p i j y) =ᶠ[𝓝 x] (fun _ => 0) := by
          filter_upwards [q] with y h; dsimp [Pi.zero_apply] at *; rw [h, zero_smul]
        rw [rot_congr i j e, z]
        simp [rot, pd]
  have a : Short W (fun x => c x • ∑ i, ∑ j, rot i j (p i j) x) A := by
    simp only [Finset.smul_sum]
    exact sum _ fun i => sum _ (t i)
  have b : Short W (fun x => c x • (f x - ∑ i, ∑ j, rot i j (p i j) x)) A := by
    apply direct
    ring_maj [mag] with x M k
    by_cases hx : Active c x
    · vgrow [(k hx).2, bound x]
    · vgrow [hush hx]
  simpa only [← smul_add, sub_add_cancel] using b.add a

end Short

/-! ### Radial cutoffs -/

structure Round (f : X → ℝ) : Prop where
  sm : ContDiff ℝ ∞ f
  rot_zero (i j : Fin 3) : rot i j f = 0

namespace Round
variable {f g : X → ℝ}

lemma diff (hf : Round f) (x : X) : DifferentiableAt ℝ f x :=
  hf.sm.differentiable (by decide) x

lemma mul (hf : Round f) (hg : Round g) : Round (fun x => f x * g x) := by
  refine ⟨hf.sm.mul hg.sm, fun i j => funext fun x => ?_⟩
  change rot i j (fun y => f y • g y) x = 0
  rw [rot_smul i j (hf.diff x) (hg.diff x), hf.rot_zero, hg.rot_zero]
  simp

lemma comp (hf : Round f) {k : ℝ → ℝ} (h : ∀ x, ContDiffAt ℝ ∞ k (f x)) :
    Round (fun x => k (f x)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => (h x).comp _ hf.sm.contDiffAt,
    fun i j => funext fun x => ?_⟩
  change rot i j (k ∘ f) x = 0
  rw [rot_comp i j ((h x).differentiableAt (by decide)) (hf.diff x),
    hf.rot_zero, Pi.zero_apply, map_zero]

lemma rr_round (K : ℝ) : Round (rr K) := ⟨(rr_info K).1, (rr_info K).2.2⟩

lemma weight {K : ℝ} (k : 0 < K) (c : ℝ) (n : ℕ) :
    Round (fun x => c / rr K x ^ n) :=
  (rr_round K).comp (k := fun t => c / t ^ n) fun x => contDiffAt_const.div
    (contDiffAt_id.pow n) (pow_ne_zero n (rr_pos k x).ne')

lemma disk_round (d : ℝ) : Round (disk d) := by
  have m : Round (mid d) :=
    ⟨mid_cd _, fun i j => funext fun x => by simp [rot, dx_mid]⟩
  have s : Round (shell d) := ⟨(shell_info _).1, (shell_info _).2.2⟩
  exact m.mul (s.comp (k := fun t => 1 - t) (by intro; fun_prop))

end Round

def booth (d : ℝ) (x : X) := Real.smoothTransition (4 - 10 * radius x / d)

section
variable {d : ℝ} {x : X}

lemma booth_one (hd : 0 < d) (hx : radius x ≤ d / 4) :
    booth d x = 1 :=
  Real.smoothTransition.one_of_one_le
    (le_sub_comm.mpr ((div_le_iff₀ hd).mpr (by linarith)))

lemma booth_active (hd : 0 < d) (hx : x ∈ tsupport (booth d)) :
    radius x < d / 2 := by
  by_contra! h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have l : d * (2 / 5) < radius x := by linarith
  filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds l)] with y hy
  exact Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ hd).mpr (by linarith)))

lemma booth_round (d : ℝ) : Round (booth d) := by
  let f := fun r => 4 - 10 * r / d
  have s : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have k := radial_cut (Real.smoothTransition.contDiff.comp s) ?_
  · exact ⟨k.1, k.2.2⟩
  · have l : 1 < f 0 := by unfold f; norm_num
    filter_upwards [s.continuous.continuousAt.eventually (lt_mem_nhds l)] with r hr
    exact (Real.smoothTransition.one_of_one_le hr.le).trans
      (Real.smoothTransition.one_of_one_le l.le).symm

end

lemma booth_size (d : Hy ℝ) (x : Hy X) : booth d x ≲ 1 := by
  have p : Ev (0 ≤ booth d x ∧ booth d x ≤ 1) := .of_forall
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  ugrow [p]

lemma booth_cast (Y : Yard W) (d : Hy ℝ) : Y.Cast 1 (booth d) := by
  apply Cast.still (A := 1) (by ugrow [])
  intro x _
  refine ⟨.of_forall (booth_round _).sm.contDiffAt, ?_⟩
  unfold Magnify booth radius
  simp only [sp_zoom, zero_smul, add_zero]
  exact JAt.const (W.sub.of_bound
    (show ‖booth d x‖ ≲ 1 by ugrow [booth_size d x]))

omit [DecidableEq I] in
lemma Beam.Lift.pre (hv : Beam.Lift W Y.δ v) :
    Y.Cast (-1) (fun x => scaleJ (W.K ^ 2)⁻¹ (j2 v x)) := by
  obtain ⟨A, k, c, l⟩ := hv
  let p : Hy (ℝ → X → I → ℝ) := fun θ x => wavelet (c x) (θ + W.K * x 0 + 0)
  refine (Cast.frame (W.K ^ 2) k (p := fun θ x => scaleJ (W.K ^ 2)⁻¹ (j2 (p θ) x)) ?_).congr ?_
  · intro x hx
    let o : Stage W := ⟨x, W.K⁻¹ ^ 2, h W, fun x => x 0⟩
    have vo : o.OK (W.K ^ 2) := Stage.valid_time x (by ugrow [h_size W]) (by ugrow [W.props]) (by ugrow [])
    refine ⟨?_, _, _, _, vo, by ugrow [], fun θ => ?_⟩
    · filter_upwards with i θ
      have e : p (θ + π) = -p θ := by
        funext y; simp only [p, Pi.neg_apply, add_zero]
        rw [add_right_comm, wavelet_add_pi]
      rw [e, j2_neg, ← scaleJ_smul, neg_one_smul]
    · exact (Stage.Pan.wave (l := o) θ 0 (l x hx).1).jet vo
  · intro x hx
    have e : Ev (v =ᶠ[𝓝 x] p 0) := by
      refine wide_germ (fun y => v y = p 0 y) (fun y hy => ?_) hx
      simpa only [p, zero_add, add_zero] using (l y hy).2
    filter_upwards [e] with i g; rw [j2_congr g]

lemma Yard.Cast.up {q : ℝ} {g : Hy (X → Jet2 E)} (hg : Y.Cast q g) :
    Y.Cast q (fun x => scaleJ W.K (g x)) := by
  obtain ⟨A, k, p, m⟩ := hg
  refine ⟨A * W.K ^ 2, by ugrow [k, W.K_poly], fun u x => scaleJ W.K (p u x),
    fun x hx => ⟨?_, fun u => ?_⟩⟩
  · filter_upwards [(m x hx).1] with i s
    dsimp only at *
    refine ⟨?_, by rw [s.2.1], fun u => by rw [s.2.2, scaleJ_smul]⟩
    obtain ⟨t, _⟩ := s
    unfold scaleJ; fun_prop
  · unfold scaleJ
    jgrow [(m x hx).2 u, W.props]

omit [DecidableEq I] in
lemma Beam.Lift.scaled (hv : Beam.Lift W Y.δ v) :
    Y.Cast (-1) (fun x => scaleJ W.K⁻¹ (j2 v x)) := by
  apply (Beam.Lift.pre (Y := Y) hv).up.congr
  intro x _
  filter_upwards [W.K_pos] with i k
  rw [← scaleJ_mul, show W.K * (W.K ^ 2)⁻¹ = W.K⁻¹ by field_simp]

omit [DecidableEq I] in
lemma Beam.Lift.cast (hv : Beam.Lift W Y.δ v) :
    Y.Cast (-1) (j2 v) := by
  apply (Beam.Lift.scaled (Y := Y) hv).up.congr
  intro x _
  filter_upwards [W.K_pos] with i k
  rw [← scaleJ_mul, mul_inv_cancel₀ k.ne', scaleJ_one]

lemma via_rr (Y : Yard W) {A : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (poly : A ≲[W.poly] 1)
    (sm : Ev (∀ t, 0 < t → ContDiffAt ℝ ∞ f t))
    (le : ∀ x : Hy X, Y.Wide x → f (rr W.K x) ≲[W.sub] A) :
    Y.Cast 1 (fun x => f (rr W.K x)) := by
  apply Cast.still poly
  intro x hx
  constructor
  · filter_upwards [sm, W.K_pos] with i s k
    exact (s _ (rr_pos k x)).comp _ (rr_info _).1.contDiffAt
  · unfold Magnify rr radius
    simp only [sp_zoom, zero_smul, add_zero]
    exact JAt.const (show ‖f (rr W.K x)‖ ≲[W.sub] A by ugrow [le x hx])

omit [DecidableEq I] in
lemma Beam.Lift.jet (hv : Beam.Lift W Y.δ v) :
    Y.Cast (-1) (Beam.wavJet W v) := by
  have p : Y.Cast 1 (fun x => rr W.K x / W.a) :=
    via_rr Y (f := fun t => t / W.a) (A := W.a⁻¹) (by ugrow [W.a_poly])
      (.of_forall (by intros; fun_prop))
      (fun x hx => by ugrow [hx.here.halo.cash W])
  exact p.smul (Beam.Lift.scaled hv)

def fee (W : Scale) : Hy (X → ℝ) := fun x => W.a * W.K / rr W.K x
def rent (W : Scale) : Hy (X → ℝ) := fun x => W.a ^ 2 * W.K / rr W.K x ^ 2

lemma fee_cast (Y : Yard W) : Y.Cast 1 (fee W) :=
  via_rr Y (f := fun t => W.a * W.K / t) (A := W.K ^ 2) (by ugrow [W.K_poly])
    (.of_forall (by intros _ t k; fun_prop (disch := positivity)))
    (fun x hx => by ugrow [hx.here.halo.cash W])

lemma rent_cast (Y : Yard W) : Y.Cast 1 (rent W) :=
  via_rr Y (f := fun t => W.a ^ 2 * W.K / t ^ 2) (A := W.K ^ 3) (by ugrow [W.K_poly])
    (.of_forall (by intros _ t k; fun_prop (disch := positivity)))
    (fun x hx => by ugrow [hx.here.halo.cash W])

namespace Venue
variable (m : Venue Y D α)
include m

lemma odd_cast : Y.Cast (-1) (D.oddCoeff 0) := by
  apply Cast.frame W.K (A := 1) (by ugrow [])
  intro x hx
  obtain ⟨_, t⟩ := D.tuned (m.point hx.here).halo
  refine ⟨?_, _, _, _, t.valid, ?_, t.odd_est⟩
  · filter_upwards [D.parity t.halo] with i s u
    rw [neg_one_smul, (s 0 u).1]
  · change h W ≲[W.sub] 1; ugrow [h_size W]

lemma even_cast : Y.Cast 1 (D.evenCoeff α 0) := by
  apply Cast.frame W.K (A := W.a) (by ugrow [W.a_poly])
  intro x hx
  obtain ⟨_, t⟩ := D.tuned hx.here.halo
  refine ⟨?_, _, _, _, t.valid, ?_, t.even_est (m.point hx.here)⟩
  · filter_upwards [D.parity t.halo] with i s u
    rw [one_smul, (s α u).2]
  · change h W ≲[W.sub] 1; ugrow [h_size W]

lemma slow_cast : Y.Cast 1 (D.slow α) := by
  apply Cast.still (A := W.K) (by ugrow [W.K_poly])
  intro x hx
  have p := m.point hx.here
  refine ⟨p.slow_sm, ?_⟩
  have k : Soft W x W.K (fun y => (D.metric y, (D.slow α y).2)) := by
    jgrow [p.metric_clear, p.slow_low, p.stock]
  exact Magnify.shrink k (.of_forall one_ne_zero) (rr_ne W x)
    (by ugrow [h_size W]) (by ugrow [])

end Venue

/-! ### High-pass input and reduction to diffraction -/

def Saving (W : Scale) (s : Hy ℝ) : Prop :=
  Ev (0 < s) ∧ s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s ^ 100

structure Passage (Y : Yard W) (D : Rig W C) (α s : Hy ℝ)
    (w v : Hy (X → I → ℝ)) : Prop where
  venue : Venue Y D α
  gain : Saving W s
  src : Beam.Input W (D.beam α) Y.δ s Y.time w
  out : Beam.Output W (D.beam α) Y.δ s Y.time w v

variable {s : Hy ℝ} {w : Hy (X → I → ℝ)}

namespace Passage
variable (p : Passage Y D α s w v)
include p

lemma past (hx : Y.Wide x) :
    Ev (Y.time x < 0 → w x = 0 ∧ j2 v x = 0 ∧ Beam.wavJet W v x = 0) := by
  have k : Ev (∀ᶠ y in 𝓝 x, Y.time y ≤ 0 → v y = 0) :=
    wide_germ _ (fun y hy => (p.out.past y hy).mono fun h => h.2) hx
  filter_upwards [k, p.src.past, (Y.clock x hx.here).1] with i h a c ht
  have e : v =ᶠ[𝓝 x] 0 :=
    (c.continuousAt.eventually (ge_mem_nhds ht)).mp h
  have z := (j2_congr e).trans j2_zero
  exact ⟨a x ht.le, z, by rw [Beam.wavJet, z, scaleJ_zero, smul_zero]⟩

lemma seam_pos : Ev (0 < Beam.seam W s) := by
  unfold Beam.seam; ugrow [p.gain.1, W.a_pos]

lemma apply_actual : Y.Good D.actual (wc D.actual v) := by
  apply Good.local_wave
  · exact fun x hx => (p.out.past x hx).mono fun h => h.1.of_le (by decide)
  · exact fun x hx ne => filter_all _ => le_of_not_gt fun t =>
      (¡ne) ((¡(p.out.past x hx)).2 t.le)
  · ring_maj [p.out.jets] with x M k hx
    have e : Ev ((Beam.wavJet W v x).1.1 = (rr W.K x / W.a) • v x) :=
      .of_forall rfl
    vgrow [k hx.wide, e, hx.here.rr_poly, W.a_poly, W.sub_le]

lemma source_cast : Y.Cast 1 w := by
  obtain ⟨_, k, j⟩ := p.src.crude
  refine Cast.still k fun x _ => ⟨p.src.sm.mono (fun g => g.1.contDiffAt), ?_⟩
  have n : Ev (h W ≠ 0) := (h_size W).1.mono fun k => k.ne'
  exact (j x).shrink n n (by ugrow []) (by ugrow [])

local notation "jet" => Beam.wavJet W v
local notation "mix" => Beam.interaction W (D.beam α) v
local notation "seam" => Beam.seam W s
local notation "door" => booth seam

lemma mix_cast : Y.Cast 1 mix := by
  have k := p.venue.odd_cast.bil (p.out.lift.jet (Y := Y)) FCalc.resid
  rw [neg_mul_neg, one_mul] at k
  exact k

lemma mix_size : RingMajor W fun x M => Y.Wide x → ‖mix x‖ ≺₀[W.sub] M := by
  ring_maj [p.out.jets] with x M k hx
  unfold Beam.interaction
  fvgrow [k hx, (p.venue.point hx.here).at_beam.hnorm.2]

private lemma mix_short :
    Short W (fun x => Y.patch x • door x • rent W x • mix x) (W.a ^ 2) := by
  obtain ⟨b, t, j⟩ := p.out.inner
  let d : Hy (X → ℝ) := fun x => door x * (W.a ^ 2 / rr W.K x ^ 3)
  let c : Hy (X → ℝ) := fun x => Y.patch x * d x
  have r : Ev (Round d) := W.K_pos.mono fun k =>
    (booth_round _).mul (Round.weight k _ _)
  have rc : Ev (Round c) := r.mono fun k => (Round.disk_round _).mul k
  have loc : Loc Y.Wide ∞ c := Y.patch_wide.smul_left (f := d)
    (fun _ _ => r.mono fun k => k.sm.contDiffAt)
  have sub (x : Hy X) (hx : Active c x) :
      Ev (‖x‖ < Y.δ ∧ radius x < seam / 2) := by
    filter_upwards [loc.loc hx, hx, p.seam_pos] with i e k a
    exact ⟨e, booth_active a
      (tsupport_mul_subset_left (tsupport_mul_subset_right k))⟩
  refine (Short.spherical (f := fun x => (W.K * rr W.K x) • mix x) loc.loose.one
    (rc.mono fun k => k.rot_zero) ?_ (fun i l x h => t i l x (sub x h)) ?_).congr ?_
  · intro x
    unfold c d
    ugrow [booth_size seam x, (Y.patch_sj x).val]
  · ring_maj [j] with x M k hx
    exact k (sub x hx)
  · filter_upwards [W.K_pos] with i k
    funext x
    simp only [c, d, rent, smul_smul]
    congr 1
    have n := (rr_pos k x).ne'
    field_simp

variable [RadarAPI]

private lemma mixed_good : Y.Good D.actual (fun x => rent W x • mix x) := by
  have k := (booth_cast Y seam).smul ((rent_cast Y).smul p.mix_cast)
  refine (p.venue.cast_even k ?_ ?_ p.mix_short).improve ?_
  · intro x hx
    filter_upwards [p.past hx] with i e t
    simp only [Beam.interaction, (e t).2.2, FCalc.r_res, map_zero, smul_zero]
  · ring_maj [p.mix_size] with x M l hx
    unfold rent
    vgrow [l hx, W.a_pow, booth_size seam x]
  · ring_maj [p.out.outer] with x M l hx
    rcases ev_or.mp (show Ev (radius x ≤ seam / 4 ∨ seam / 4 ≤ radius x)
      from .of_forall (le_total ..)) with near | far
    · have e : Ev (rent W x • mix x - door x • rent W x • mix x = 0) := by
        filter_upwards [near, p.seam_pos] with i e d
        rw [booth_one d e, one_smul, sub_self]
      vgrow [e]
    · unfold rent
      vgrow [l (ev_and.mpr ⟨hx.wide, far⟩), booth_size seam x, W.a_pow]

private lemma pure_good : Y.Good D.actual
    (fun x => rent W x • (D.evenCoeff α 0 x).resid (jet x)) := by
  apply p.venue.cast_odd
  · have k := p.venue.even_cast.bil (p.out.lift.jet (Y := Y)) FCalc.resid
    rw [one_mul] at k
    exact (rent_cast Y).smul k
  · intro x hx
    filter_upwards [p.past hx] with i e t
    rw [(e t).2.2, FCalc.r_res, map_zero, smul_zero]
  · ring_maj [p.out.jets] with x M l hx
    obtain ⟨_, t⟩ := D.tuned hx.here.halo
    unfold rent
    apply o_smul; apply o_res
    ugrow [l hx, (t.even_est (p.venue.point hx.here) 0).at_center, W.a_pow]

lemma slow_good : Y.Good D.actual (wc (D.slow α) v) := by
  apply (p.apply_actual.sub (p.mixed_good.add p.pure_good)).congr
  intro x hx
  filter_upwards [(p.venue.point hx.here).wavetable v] with i t
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, t]
  simp only [Rig.table, FCalc.r_res, map_add, add_apply, smul_add]
  rfl

omit [RadarAPI] in
lemma echo (hx : Y.Wide x) :
    Ev (fee W x • ((D.echo 0 x).c *ᵥ w x) =
      (W.a * W.K) • (D.beam α).forcing W.K w x) := by
  by_cases k : Active w x
  · have far : Ev (2 * core W ≤ radius x) := by
      ugrow [(p.src.supp x k).2, core_size W, h_size W]
    filter_upwards [Rig.echo_beam (D := D) (α := α) hx.here.halo far w, rr_ne W x]
      with i e n
    rw [e, smul_smul, fee, div_mul_cancel₀ _ n]
  · filter_upwards [hush k] with i z
    simp [Beam.forcing, z]

local notation "fo" => D.oddCoeff 0

private lemma wave_error :
    Y.Good D.actual (fun x => wc (D.slow α) v x - fee W x • ((fo x).c *ᵥ w x)) := by
  apply p.venue.cast_odd
  · have k := p.venue.slow_cast.bil (p.out.lift.cast (Y := Y)) FCalc.resid
    let L : LC I ℝ →L[ℝ] U →L[ℝ] U :=
      FCalc.mulVec.comp ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..))
    have l := p.venue.odd_cast.bil p.source_cast L
    rw [one_mul] at k
    rw [mul_one] at l
    exact k.sub ((fee_cast Y).smul l)
  · intro x hx
    filter_upwards [p.past hx] with i e t
    rw [wc, (e t).1, (e t).2.1, FCalc.r_res, map_zero, Matrix.mulVec_zero, smul_zero, sub_self]
  · ring_maj [p.out.wave, p.src.bounds] with x M k b hx
    obtain ⟨_, t⟩ := D.tuned hx.here.halo
    have e : Ev (wc (D.slow α) v x - fee W x • ((fo x).c *ᵥ w x) =
        ((D.beam α).Q x).resid (j2 v x) -
          (W.a * W.K) • (D.beam α).forcing W.K w x -
          fee W x • ((fo x - D.echo 0 x).c *ᵥ w x)) := by
      filter_upwards [p.echo hx] with i eq
      rw [← eq]
      change _ = wc (D.slow α) v x - _ -
        fee W x • (((fo x).c - (D.echo 0 x).c) *ᵥ w x)
      rw [Matrix.sub_mulVec, smul_sub]
      abel
    unfold fee at *
    refine o_eq e (o_sub (by ugrow [k hx]) (o_smul (o_mv ?_)))
    fvgrow [b.1, b.2.2.2, (t.echo_gap 0).at_center,
      hx.here.halo.cash W, p.gain.2.1]

theorem tax : Y.Good D.actual (fun x => D.tax α x *ᵥ w x) := by
  have q : Y.Good D.actual (fun x => fee W x • ((fo x).c *ᵥ w x)) :=
    (p.slow_good.sub p.wave_error).congr fun _ _ => .of_forall (sub_sub_cancel ..)
  apply q.improve
  ring_maj [p.src.bounds] with x M b hx
  obtain ⟨_, t⟩ := D.tuned hx.here.halo
  have e : Ev (D.tax α x *ᵥ w x - fee W x • ((fo x).c *ᵥ w x) =
      fee W x • ((D.evenCoeff α 0 x).c *ᵥ w x)) := by
    filter_upwards [W.K_pos] with i k
    rw [D.tax_eq α x k.ne', Matrix.smul_mulVec, fee, ← smul_sub, ← Matrix.sub_mulVec]
    change _ • ((((fo x).c + _) - _) *ᵥ _) = _
    rw [add_sub_cancel_left]
  unfold fee at *
  rw [← Budget.little_base]
  refine o_eq e (o_smul (o_mv ?_))
  ugrow [b.1, b.2.2.2, (t.even_c (p.venue.point hx.here) 0).at_center,
    hx.here.halo.cash W, p.gain.2.1]

end Passage

theorem Venue.tax [RadarAPI] [Diffraction] (m : Venue Y D α)
    (gain : Saving W s) (src : Beam.Input W (D.beam α) Y.δ s Y.time w) :
    Y.Good D.actual (fun x => D.tax α x *ᵥ w x) := by
  have patch : Beam.Patch W (D.beam α) Y.δ s Y.time :=
    ⟨Y.facts, gain, fun _ h => (m.point h).at_beam, Y.clock⟩
  obtain ⟨v, out⟩ := Diffraction.through patch src
  exact (Passage.mk m gain src out).tax

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
