module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH.RigNHingeGuard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ZoomAt

/-!
# Impact of a lens on the reverse leg

Compare a weak placement to its background, on a port near the
hinge ray. See `Weak`, `Guard`.

* The view at scale `ε`: we use elementary calculus of models with
  chosen origins in source and target, to absorb impulses and
  propagate through inverse functions. Unlike centered boosted jets
  (`Weak.Boost`), values matter and convergence is of germs.
* Model of the full reverse ray: limiting kick postcomposed with the
  background linear model. Model of the endpoint projection: just
  background (no limiting change). Thus position inversion persists.
* Model of the leg gradient: linear plus precisely the impulse on the
  spatial block. This controls value comparisons and Hessians, including
  at all offsets.
* Application to stiffness and boosted band estimates.
* Detuning: interpolate the hypothetical final endpoint along the
  center in the background. Two leg defects vanish at the true endpoint,
  so their values on returning to the initial position come from a C¹
  path difference. Thus the diagonal gap there is asymptotic to pace
  times detuning, and residual is also of detuning size. This transfers
  to the actual metric up to errors smaller than the wavelength by
  criticality of the profile at center. Use the residual to locate the
  critical point and the gap to read the test asymptotics. At test
  zeros, the critical point sits over the center even in the ε-view;
  this identifies the Hessian precisely for pinching.
* Actual bridge, windows and provider of `BH.API`.

For these estimates `Test` packages the placement and lens hypotheses.
`Trial` additionally includes guard bounds. Unless specified, "gap"
refers to leg gap, not the rate gap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Function Metric Ultra
open scoped Topology ContDiff

section

open scoped FastInstances.Normed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Scope (ε : Hy ℝ) : Prop where
  small : Near (𝓝 0) ε
  pos : Ev (0 < ε)

def view (ε : ℝ) (x : E) (y : F) (f : E → F) (z : E) :=
  ε⁻¹ • (f (x + ε • z) - y)

structure Model (J : ℕ) (ε : Hy ℝ) (x : Hy E) (y : Hy F)
    (f : Hy (E → F)) (D : E → F) : Prop extends Scope ε where
  tends : TendsCAt J uf (fun _ => view ε x y f) D 0

variable {J : ℕ} {ε : Hy ℝ} {x : Hy E} {y : Hy F} {f : Hy (E → F)} {D : E → F}

lemma Scope.ne (h : Scope ε) : Ev (ε ≠ 0) := h.pos.mono fun h => h.ne'

lemma Scope.shift (h : Scope ε) {x₀ : E} (hx : Near (𝓝 x₀) x) {z : E} {v : Hy E}
    (hv : Near (𝓝 z) v) : Near (𝓝 x₀) (x + ε • v) := by
  simpa only [zero_smul, add_zero] using hx.add (h.small.smul hv)

namespace Model

lemma linear [CompleteSpace F] {x₀ : E} {f₀ : E → F}
    (h : Scope ε) (hx : Near (𝓝 x₀) x)
    (hf : TendsCAt (J+1 : ℕ) uf @f f₀ x₀) :
    Model J ε x (f x) f (fderiv ℝ f₀ x₀) := by
  have ht := (tendsCAt_const hx).add ((tendsCAt_const h.small).smul
    (tendsCAt_id (x := (0 : E)) (n := J)))
  simp only [zero_smul, add_zero] at ht
  refine ⟨h, (tendsCAt_const hx).smul_sub_post ht (d := id) ?_ hf (by simp) (by simp)⟩
  refine tendsCAt_id.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually h.ne] with z hn
  rw [add_sub_cancel_left, inv_smul_smul₀ hn]

lemma center (h : Model J ε x y f D) :
    Near (𝓝 (D 0)) (ε⁻¹ • (f x - y)) := by
  simpa only [view, smul_zero, add_zero] using h.tends.near (.const 0)

lemma target (h : Model J ε x y f D) {y' : Hy F} (he : Ev (y = y')) :
    Model J ε x y' f D := by
  refine ⟨h.toScope, h.tends.congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually he] with z he
  rw [he]

lemma congr {g : Hy (E → F)} (h : Model J ε x y f D) {x₀ : E}
    (hx : Near (𝓝 x₀) x) (he : ∀ u : Hy E, Near (𝓝 x₀) u → Ev (f u = g u)) :
    Model J ε x y g D := by
  refine ⟨h.toScope, h.tends.congr ?_ .rfl⟩
  apply (eventually_prod_near (fun v => view ε x y f v = view ε x y g v)).mpr
  intro v hv
  filter_upwards [he _ (h.shift hx hv)] with i hi
  rw [view, view, hi]

variable {b : Hy G}

lemma andThen {g : Hy (F → G)} {D' : F → G}
    (h : Model J ε x y f D) (h0 : D 0 = 0) (k : Model J ε y b g D') :
    Model J ε x b (g ∘ f) (D' ∘ D) := by
  refine ⟨h.toScope, (h.tends.andThen (by rw [h0]; exact k.tends)).congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually h.ne] with z hn
  rw [view, view, smul_inv_smul₀ hn, add_sub_cancel]
  rfl

lemma prodMk {g : Hy (E → G)} {N : E → G}
    (h : Model J ε x y f D) (k : Model J ε x b g N) :
    Model J ε x (y,b) (fun z => (f z,g z)) (fun z => (D z,N z)) :=
  ⟨h.toScope, h.tends.prodMk k.tends⟩

lemma fst {y : Hy (F × G)} {f : Hy (E → F × G)} {D : E → F × G}
    (h : Model J ε x y f D) :
    Model J ε x y.1 (fun z => (f z).1) (fun z => (D z).1) :=
  ⟨h.toScope, h.tends.fst⟩

lemma snd {y : Hy (F × G)} {f : Hy (E → F × G)} {D : E → F × G}
    (h : Model J ε x y f D) :
    Model J ε x y.2 (fun z => (f z).2) (fun z => (D z).2) :=
  ⟨h.toScope, h.tends.snd⟩

lemma affine (h : Model J ε x y f D)
    (L : F →L[ℝ] G) (g : F → G) (eq : ∀ a b, g a - g b = L (a - b)) :
    Model J ε x (g y) (g ∘ f) (L ∘ D) := by
  refine ⟨h.toScope, (h.tends.post L.contDiff.contDiffAt).congr ?_ .rfl⟩
  filter_upwards with z
  rw [view, view, comp_apply, eq, map_smul]

lemma identity (h : Scope ε) : Model J ε x x id id := by
  refine ⟨h, tendsCAt_id.congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually h.ne] with z hn
  rw [view, id_eq, add_sub_cancel_left, inv_smul_smul₀ hn]

lemma inverse [CompleteSpace E] {D : E →L[ℝ] F}
    (h : Model J ε x y f D) (hJ : 1 ≤ J) (hi : D.IsInvertible)
    {x₀ : E} (hx : Near (𝓝 x₀) x)
    {g : Hy (F → E)} (hg : ∀ u : Hy E, Near (𝓝 x₀) u → Ev (g (f u) = u))
    {N : F → E} (hn : LeftInverse N D) :
    Model J ε y x g N := by
  refine ⟨h.toScope, ?_⟩
  rw [← D.map_zero]
  refine h.tends.inverse (by exact_mod_cast hJ) (by rwa [D.fderiv]) ?_ (.of_forall hn)
  refine (eventually_prod_near (fun u => view ε y x g (view ε x y f u) = u)).mpr fun u hu => ?_
  filter_upwards [h.ne, hg _ (h.shift hx hu)] with i he hg
  rw [view, view, smul_inv_smul₀ he, add_sub_cancel, hg, add_sub_cancel_left, inv_smul_smul₀ he]

private lemma into_zoom (h : Model J ε x y f D) :
    TendsCAt J uf (fun _ => ZoomAt.zoom ε⁻¹ f x) (fun z => D z - D 0) 0 := by
  refine (h.tends.sub (tendsCAt_const h.center)).congr ?_ .rfl
  filter_upwards with z
  rw [view, ZoomAt.zoom, inv_inv, ← smul_sub, sub_sub_sub_cancel_right]

lemma derivative (h : Model J ε x y f D) (hJ : 1 ≤ J) :
    Near (𝓝 (fderiv ℝ D 0)) (fderiv ℝ f x) := by
  have ht := (Near.const (0 : E)).index_pair.map (h.into_zoom.tendsto_fderiv (by exact_mod_cast hJ))
  rw [fderiv_sub_const] at ht
  refine ht.congr ?_
  filter_upwards [h.ne] with i he
  rw [ZoomAt.fderiv_zoom (inv_ne_zero he), smul_zero, add_zero]

lemma bound (h : Model J ε x y f D) {j : ℕ} (hj : j < J) :
    ∃ C : ℝ, Ev (ε ^ j * ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ C) := by
  have le : ((j+1 : ℕ) : ℕ∞ω) ≤ J := by exact_mod_cast Nat.succ_le_of_lt hj
  obtain ⟨C, _, hc⟩ := (h.into_zoom.near_jet (.const 0) le).bounded
  refine ⟨C, ?_⟩
  filter_upwards [h.pos, hc] with i he hc
  rw [ZoomAt.norm_iter_zoom (inv_pos.mpr he) _ _ _ (Nat.succ_ne_zero _), inv_pow,
    inv_inv, smul_zero, add_zero] at hc
  exact hc.le

end Model
end

lemma bound_on_halo {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {f : Hy (α → ℝ)}
    (h : ∀ x : Hy α, Near l x → ∃ C : ℝ, Ev (f x ≤ C)) :
    ∃ C : ℝ, ∀ᶠ z in uf ×ˢ l, @f z.1 z.2 ≤ C := by
  obtain ⟨n, s, hs, hn⟩ := uniformize_near (l := l) (fun n x => f x ≤ n)
    (.of_forall fun _ _ _ h k => k.trans (Nat.cast_le.mpr h)) (fun x hx => by
      obtain ⟨C, h⟩ := h x hx
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, h.mono fun h => h.trans hn.le⟩)
  exact ⟨n, eventually_prod_iff.mpr ⟨_, hn, _, hs, fun {_} h => @h⟩⟩

open Bichar hiding Phase
open Hb Hinge Band
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped FastInstances FastInstances.Elementwise

lemma offset (x : Hy (V 3)) : ∃ a, Weak.Offset x a := by
  by_cases h : ∀ C : ℝ, Ev (C ≤ ‖x‖)
  · exact ⟨none, near_atTop.mpr h⟩
  obtain ⟨_, hn⟩ := not_forall.mp h
  obtain ⟨a, ha⟩ := exists_near_of_norm_le ((ev_not.mpr hn).mono fun h => (lt_of_not_ge h).le)
  exact ⟨some a, ha⟩

lemma offset_congr {x y : Hy (V 3)} {a} (ha : Weak.Offset x a) (he : Ev (x = y)) :
    Weak.Offset y a := by
  cases a
  · exact Near.congr ha (he.mono fun h => congrArg norm h)
  · exact Near.congr ha he

private lemma lens_model
    {J : ℕ} {U hot : Set (V 4)} {ε : Hy ℝ} {g₀} {g G : Hy Met} {v₀} {v : Hy Vertex} {φ}
    (k : Weak.Kick J U hot ε g₀ g G v₀ v φ)
    {e₀} {e : Hy Bichar.Phase} {s t : ℝ} {σ}
    (he : Near (𝓝 e₀) e)
    (hs : Weak.Span g₀ U hot v₀.x σ s t e₀)
    {μ : ℝ} {n : V 3} (hμ : 0 < μ) (hn : rad n = 1)
    (hp : e₀.2 = μ • sp (v₀.k n))
    {a} (ha : Weak.Offset (ε⁻¹ • (e.1 - sp v.x)) a) :
    Model J ε e e (Weak.passage g G (v.x 0) s t)
      (fun y => (y.1, y.2 + Weak.impulse v₀ φ σ μ n a y.1)) := by
  have h := k.rule (.const s) (.const t) he hs hμ hn hp ha 0
  refine ⟨⟨k.small, k.pos⟩, (tendsCAt_id.add h).congr ?_ ?_⟩
  · filter_upwards [tendsto_fst.eventually k.pos] with z hz
    rw [view, sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hz.ne', add_sub_cancel]
  · exact Eventually.of_forall fun y => Prod.ext (add_zero _) rfl

open scoped Hinge.Fast

/-! ## Derivatives at the background -/

variable {X : Type} {d : Disk X} {p : Port d} {r : Run d}

namespace Patch
variable (h : Patch p r) {t : Phase}
include h

lemma diff_Ray (ht : t ∈ p.tray) : DifferentiableAt ℝ r.Ray t := by
  have hr := (h.backs t ht).goes.cd_go VSeam.smooth_one VSeam.smooth_one
  exact (hr.comp t (h.good.cut.there _).cd_ofChart).differentiableAt one_ne_zero

lemma dQ (ht : t ∈ p.tray) (a : Phase) :
    fderiv ℝ r.Q t a = (d.v.sectionMap (fderiv ℝ r.Ray t a).1, a.1.2) := by
  have hc := d.v.cd_cut_coord.differentiable (n := 1) one_ne_zero
  have hQ := (((hc _).hasFDerivAt.comp t (h.diff_Ray ht).hasFDerivAt.fst).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) t).fst.snd).fderiv
  erw [hQ, d.v.d_cut_coord]
  rfl

variable {q : Ends} (hq : q ∈ p.room)
include hq

lemma diff_T : DifferentiableAt ℝ (p.T r) q :=
  ((h.cd_T hq).of_le d.one_hi).differentiableAt one_ne_zero

lemma dT_left : LeftInverse (fderiv ℝ (p.T r) q) (fderiv ℝ r.Q (p.T r q)) := by
  have e := h.right hq
  have hc := h.cd_Q (h.backs_T hq)
  have hd := fderiv_comp (p.T r q) (by rw [e]; exact h.diff_T hq)
    ((hc.of_le d.one_hi).differentiableAt one_ne_zero)
  have he : p.T r ∘ r.Q =ᶠ[𝓝 (p.T r q)] id :=
    (isOpen_ball.eventually_mem (h.inside_ball hq)).mono fun _ hz => h.left (ball_subset_closedBall hz)
  rw [he.fderiv_eq, fderiv_id, e] at hd
  exact fun a => DFunLike.congr_fun hd.symm a

lemma dPos (a : Ends) :
    (fderiv ℝ r.Ray (p.T r q) (fderiv ℝ (p.T r) q a)).1 = d.v.fromSection a.1 := by
  have h1 := ((h.diff_Ray (h.inside hq)).hasFDerivAt.comp q (h.diff_T hq).hasFDerivAt).fst
  have hc := d.v.cd_cut_space.differentiable (n := 1) one_ne_zero
  have h2 := ((hc _).hasFDerivAt.comp q (hasFDerivAt_id q).fst)
  rw [d.v.d_cut_space] at h2
  refine DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq ?_)) a
  exact (p.room_open.eventually_mem hq).mono fun _ hz => h.position hz

lemma dGradient (a : Ends) :
    d.cot ((fderiv ℝ r.Ray (p.T r q) (fderiv ℝ (p.T r) q a)).2,
      (fderiv ℝ (p.T r) q a).2) = form (p.L r) q a := by
  have ht := (h.diff_T hq).hasFDerivAt
  have hb := (h.diff_Ray (h.inside hq)).hasFDerivAt.comp q ht
  have hc := d.cot.hasFDerivAt.comp q (hb.snd.prodMk ht.snd)
  have hd := hc.congr_of_eventuallyEq ((p.room_open.eventually_mem hq).mono fun _ hz => h.gradient hz)
  exact DFunLike.congr_fun hd.fderiv.symm a

end Patch

/-! ## A single limit experiment -/

structure Test (p : Port d) (P : Profile) (b : ℝ) (ε : Hy ℝ) (x : Hy X) (G : Hy Met) :
    Prop extends Foundation d, Scope ε where
  patch : Patch p d.start
  back : Near d.l x
  stage : Ev (Stage (d.run x G))
  small_d : Ev (|d.detune x| ≤ ε)
  kick : ∃ hot : Set (V 4), ∃ v : Hy Vertex, Ev (v.x = d.site x) ∧
    Weak.Kick d.J d.U hot ε (d.g d.orig) (d.g x) G d.v v P.phi ∧
    ∀ t ∈ p.tray, Weak.Span (d.g d.orig) d.U hot d.v.x .past d.P 0 (d.start.Ray t)
  lens : Installed d.P b p.H P

structure Beam (d : Disk X) (t : Phase) (μ : ℝ) (n : V 3) : Prop where
  freq : 0 < μ
  unit : rad n = 1
  aims : (d.start.Ray t).2 = μ • sp (d.v.k n)

def strike (d : Disk X) (P : Profile) (μ : ℝ) (n : V 3) (a : Option (V 3)) :=
  Weak.impulse d.v P.phi .past μ n a

def kickRay (I : V 3 → V 3) (e : State) : State := (e.1, e.2 + I e.1)

lemma Disk.passage (d : Disk X) {x G t} (h : (d.raw x).backs t) :
    Weak.passage (d.g x) G d.τ d.P 0 ((d.raw x).Ray t) = (d.run x G).Ray t := by
  -- Fly back from the hinge raw endpoint to time P.
  have s := h.step.lives
  have f := h.facing.fwd.lives
  have he : ray (d.g x) d.τ ((d.raw x).Ray t) d.P = d.seam.state (d.g x) t :=
    (f.comp s.rev).trans s.back
  rw [Weak.passage, he]
  rfl

variable {P : Profile} {b : ℝ} {ε : Hy ℝ} {x : Hy X} {G : Hy Met}

namespace Test
variable (h : Test p P b ε x G)
include h

lemma one : 1 ≤ d.J := (by decide : 1 ≤ 2).trans h.depth

lemma bg : High p uf (fun _ => d.raw x) d.start := h.high_near h.patch h.back

lemma low : Low p uf (fun _ => d.run x G) d.start := by
  obtain ⟨_,_,_,k,_⟩ := h.kick
  exact ⟨h.patch, h.stage, k.bg_lite, k.lite⟩

/-! ### Projection inversion -/

variable {t₀ : Phase} {t : Hy Phase}
  {μ : ℝ} {n : V 3} {a : Option (V 3)}

section
variable (ht₀ : t₀ ∈ p.tray)
include ht₀

lemma beam : ∃ μ n, Beam d t₀ μ n := by
  have hp : (d.start.Ray t₀).2 ≠ 0 := (h.patch.backs _ ht₀).facing.fwd.lives.finish.2
  have s := h.aligned.seat
  exact ⟨_, _, s.freq_pos hp, s.rad_view hp, (s.sp_k_view hp).symm⟩

lemma ray_model (ht : Near (𝓝 t₀) t) (beam : Beam d t₀ μ n)
    (off : Weak.Offset (ε⁻¹ • (((d.raw x).Ray t).1 - sp (d.site x))) a) :
    Model d.J ε t ((d.raw x).Ray t) (d.run x G).Ray
      (kickRay (strike d P μ n a) ∘ fderiv ℝ d.start.Ray t₀) := by
  obtain ⟨_, v, site, k, span⟩ := h.kick
  have high := h.bg.high_ray _ ht₀
  have m := Model.linear h.toScope ht high
  have eoff : Weak.Offset (ε⁻¹ • (((d.raw x).Ray t).1 - sp v.x)) a := by
    refine offset_congr off ?_
    filter_upwards [site] with i eq
    rw [eq]
  have m' := lens_model k (high.near ht) (span _ ht₀) beam.freq beam.unit beam.aims eoff
  refine (m.andThen (map_zero _) m').congr ht fun u hu => ?_
  filter_upwards [site, (h.bg.back ht₀ hu).2] with i eq backs
  have τ : v.x 0 = d.τ := by rw [eq, Disk.site, tx_zero]
  rw [comp_apply, τ, d.passage backs]

lemma Q_model (ht : Near (𝓝 t₀) t) :
    Model d.J ε t ((d.raw x).Q t) (d.run x G).Q (fderiv ℝ d.start.Q t₀) := by
  obtain ⟨_,_,hb⟩ := h.beam ht₀
  obtain ⟨_,off⟩ := offset (ε⁻¹ • (((d.raw x).Ray t).1 - sp (d.site x)))
  have m := h.ray_model ht₀ ht hb off
  have m' := m.fst.affine d.v.sectionMap d.v.cut.coord (fun _ _ => by
    dsimp only [Vertex.cut]
    rw [← map_sub, sub_sub_sub_cancel_right])
  rw [funext (h.patch.dQ ht₀)]
  exact m'.prodMk (Model.identity h.toScope).fst.snd

lemma tends_Q :
    TendsCAt 1 uf (fun _ => (d.run x G).Q) d.start.Q t₀ := by
  refine tends_one (h.bg.high_Q _ ht₀ |>.of_le d.one_hi).contDiffAt ?_ ?_ ?_
  · refine (eventually_prod_near (fun t => ContDiffAt ℝ 1 (d.run x G).Q t)).mpr
      fun t ht => ?_
    filter_upwards [h.stage, (h.low.back ht₀ ht).2] with i s backs
    exact (s.cd_Q backs).of_le d.one_hi
  · exact (h.low.reindex tendsto_fst).Q ht₀ tendsto_snd
  · refine (tendsto_prod_near (fderiv ℝ (d.run x G).Q) _).mpr fun t ht => ?_
    have hd := (h.Q_model ht₀ ht).derivative h.one
    rwa [ContinuousLinearMap.fderiv] at hd

end

lemma warm : Warm p uf (fun _ => d.run x G) d.start :=
  h.low.persists fun _ => h.tends_Q

lemma patches : Ev (Patch p (d.run x G)) := h.warm.patches

lemma raw : Ev (Patch p (d.raw x)) := h.bg.warm.patches

/-! ### Leg model -/

end Test

/-- Contribution of an impulse to the boosted gradient model. -/
def correction (d : Disk X) (I : V 3 → V 3) (w : Ends) : Cot :=
  d.cot (I (d.v.fromSection w.1),0)

/-- Scaled spatial offset. Close to a center, cut offset will just be
the image of this under fixed linear coordinates. -/
def shift (d : Disk X) (ε : ℝ) (x : X) (q : Ends) :=
  ε⁻¹ • (d.v.cut.space q.1 - sp (d.site x))

namespace Test
variable (h : Test p P b ε x G)
include h

variable {q₀ : Ends} {q : Hy Ends} {μ : ℝ} {n : V 3} {a : Option (V 3)}

section
variable (hq₀ : q₀ ∈ p.room) (hq : Near (𝓝 q₀) q)
include hq₀ hq

lemma T_raw : Near (𝓝 (p.T d.start q₀)) (p.T (d.raw x) q) :=
  (h.bg.high_T _ hq₀).near hq

lemma T_model :
    Model d.J ε q (p.T (d.raw x) q) (p.T (d.run x G))
      (fderiv ℝ (p.T d.start) q₀) := by
  have ht₀ := h.patch.inside hq₀
  have ht := h.T_raw hq₀ hq
  have m := h.Q_model ht₀ ht
  have e : Ev ((d.raw x).Q (p.T (d.raw x) q) = q) := by
    filter_upwards [h.raw, hq.open p.room_open hq₀] with i hi hm
    exact hi.right hm
  refine (m.target e).inverse h.one (h.patch.window.invert _ ht₀) ht
    (fun t ht => ?_) (h.patch.dT_left hq₀)
  filter_upwards [h.patches, ht.open isOpen_ball (h.patch.inside_ball hq₀)] with i hi hm
  exact hi.left (ball_subset_closedBall hm)

lemma value :
    Near (𝓝 0) (ε⁻¹ • (p.L (d.run x G) q - p.L (d.raw x) q)) := by
  have m := (h.T_model hq₀ hq).center
  rw [map_zero] at m
  exact m.fst.fst

lemma gradient_model
    (beam : Beam d (p.T d.start q₀) μ n)
    (off : Weak.Offset (shift d ε x q) a) :
    Model d.J ε q (fderiv ℝ (p.L (d.raw x)) q) (fderiv ℝ (p.L (d.run x G)))
      (fun w => form (p.L d.start) q₀ w + correction d (strike d P μ n a) w) := by
  have off' : Weak.Offset
      (ε⁻¹ • (((d.raw x).Ray (p.T (d.raw x) q)).1 - sp (d.site x))) a := by
    refine offset_congr off ?_
    filter_upwards [h.raw, hq.open p.room_open hq₀] with i hi hm
    rw [hi.position hm]
    rfl
  have m := h.T_model hq₀ hq
  have m' := h.ray_model (h.patch.inside hq₀) (h.T_raw hq₀ hq) beam off'
  have m₂ := ((m.andThen (map_zero _) m').snd.prodMk m.snd).affine
    d.cot d.cot (fun a b => (map_sub _ a b).symm)
  have mid (w : Ends) (I : V 3 → V 3) :
      form (p.L d.start) q₀ w + correction d I w =
      let v := fderiv ℝ (p.T d.start) q₀ w
      let r := fderiv ℝ d.start.Ray (p.T d.start q₀) v
      d.cot ((kickRay I r).2, v.2) := by
    rw [← h.patch.dGradient hq₀, correction, ← h.patch.dPos hq₀, ← map_add,
      Prod.mk_add_mk, add_zero]
    rfl
  simp_rw [mid]
  refine (m₂.target ?_).congr hq ?_
  · filter_upwards [h.raw, hq.open p.room_open hq₀] with i hi hm
    exact (hi.gradient hm).symm
  · intro w hw
    filter_upwards [h.patches, hw.open p.room_open hq₀] with i hi hm
    exact (hi.gradient hm).symm

end

lemma escape (hq : Near (𝓝 q₀) q) (far : q₀.1 ≠ 0) :
    Weak.Offset (shift d ε x q) none := by
  obtain ⟨_|a, ho⟩ := offset (shift d ε x q)
  · exact ho
  change Near (𝓝 a) (shift d ε x q) at ho
  have hz := ((h.back.map h.tends_site).map (continuous_sp.tendsto _)).add
    (h.small.smul ho)
  rw [zero_smul, add_zero] at hz
  have hc := d.v.cd_cut_space (n := 0)
  have he : d.v.cut.space q₀.1 = sp d.v.x := by
    refine (hq.fst.map (hc.continuous.tendsto _)).eq_of_eq hz ?_
    filter_upwards [h.ne] with i hi
    rw [shift, smul_inv_smul₀ hi, add_sub_cancel]
  exact (far (by
    rw [← (h.good.cut.there q₀.1).eq]
    change d.v.cut.coord (d.v.cut.space q₀.1) = 0
    rw [he]
    simp [Vertex.cut])).elim

lemma far_form (hq₀ : q₀ ∈ p.room) (hq : Near (𝓝 q₀) q)
    (off : Weak.Offset (shift d ε x q) none) :
    Near (𝓝 (form (p.L d.start) q₀)) (form (p.L (d.run x G)) q) := by
  obtain ⟨μ,n,hb⟩ := h.beam (h.patch.inside hq₀)
  have hd := (h.gradient_model hq₀ hq hb off).derivative h.one
  have hz (w) : correction d (strike d P μ n none) w = 0 := map_zero d.cot
  simp only [hz, add_zero, ContinuousLinearMap.fderiv] at hd
  exact hd

lemma cd_L (hq₀ : q₀ ∈ p.room) :
    ∀ᶠ z in uf ×ˢ 𝓝 q₀, ContDiffAt ℝ d.hi (p.L (d.run (@x z.1) (@G z.1))) z.2 := by
  filter_upwards [tendsto_fst.eventually h.patches, tendsto_snd.eventually (p.room_open.mem_nhds hq₀)]
    with z hp hm
  exact hp.cd_L hm

lemma far_L (hq₀ : q₀ ∈ p.room) (far : q₀.1 ≠ 0) :
    TendsCAt 2 uf (fun _ => p.L (d.run x G)) (p.L d.start) q₀ := by
  have h1 := h.warm.leg _ hq₀
  have hc := h.cd_L hq₀
  refine TendsCAt.succ (N := 1) h1.tendsto (hc.mono fun _ hz =>
    (hz.of_le d.one_hi).differentiableAt one_ne_zero)
    ((h1.contDiffAt.eventually (by simp)).mono fun _ hz => hz.differentiableAt one_ne_zero) ?_
  rw [Nat.cast_one]
  refine tends_one ((h.patch.cd_L hq₀).fderiv_right h.height)
    (hc.mono fun _ hz => hz.fderiv_right h.height) (h1.tendsto_fderiv le_rfl) ?_
  exact (tendsto_prod_near (form (p.L (d.run x G))) _).mpr
    (fun _ hq => h.far_form hq₀ hq (h.escape hq far))

lemma bound (hq₀ : q₀ ∈ p.room) (hq : Near (𝓝 q₀) q)
    {j : ℕ} (hj : j < d.J) :
    ∃ C : ℝ, Ev (ε ^ j * ‖iteratedFDeriv ℝ (j+2) (p.L (d.run x G)) q‖ ≤ C) := by
  obtain ⟨_,_,hb⟩ := h.beam (h.patch.inside hq₀)
  obtain ⟨_,off⟩ := offset (shift d ε x q)
  obtain ⟨C, hc⟩ := (h.gradient_model hq₀ hq hb off).bound hj
  refine ⟨C, ?_⟩
  filter_upwards [hc] with i hi
  rw [show j+2 = j+1+1 from rfl, iteratedFDeriv_succ_eq_comp_right, comp_apply,
    LinearIsometryEquiv.norm_map]
  exact hi

lemma boost {K R ρ : ℝ} (g : Guard p K R d.start) (hr : ρ ≤ R/2) :
    Boost d.J uf @ε ρ (fun _ => p.roll R (d.run x G)) (p.roll R d.start) := by
  refine ⟨h.pos, h.small, ?_, fun _ hm => h.cd_L (g.box_room hr hm), ?_⟩
  · rintro q₀ ⟨far,hm⟩
    change q₀.1 ≠ p.z R d.start at far
    rw [h.origin_z g] at far
    exact h.far_L (g.box_room hr hm) far
  · intro q₀ hm j hj
    exact bound_on_halo
      (f := fun q => ε ^ j * ‖iteratedFDeriv ℝ (j+2) (p.L (d.run x G)) q‖)
      (fun _ hq => h.bound (g.box_room hr hm) hq hj)

end Test

/-! ## On-axis Hessian at arbitrary offset -/

lemma Foundation.beam_zero (h : Foundation d) : Beam d 0 1 axis := by
  refine ⟨one_pos, Profile.axis_rad, ?_⟩
  rw [h.ray_zero, one_smul]
  funext i
  have aux (w : V 3) : (d.v.cut.ofChart 0).2 ⬝ᵥ w = sp (d.v.k axis) ⬝ᵥ w := by
    rw [Cut.ofChart_dot, d.v.d_cut_coord, Prod.snd_zero, zero_dotProduct, sub_zero]
    change (d.v.axialMat *ᵥ w) 0 = _
    rw [Vertex.axialMat_first, h.aligned.scale, inv_one, one_mul]
  simpa using! aux (Pi.single i 1)

/-- Spatial to profile coordinates. -/
def Disk.A (d : Disk X) : V 3 →L[ℝ] V 3 := matCL _ _ d.v.axialMat

lemma Foundation.profile (h : Foundation d) (w : Ends) :
    d.A (d.v.fromSection w.1) = input w := by
  have hs := (h.good.cut.there 0).d_right w.1
  erw [d.v.d_cut_coord, d.v.d_cut_space] at hs
  exact (txCLE 2).symm_apply_eq.mp hs

section
variable [Profile.PotentialTheory]

lemma seam_eq (d : Disk X) (hp : P.Good) :
    Weak.onSeam d.v P.phi axis = P.slice ∘ d.A := by
  funext y
  change P.phi _ _ = P.slice (d.v.axialMat *ᵥ y)
  rw [hp.phi_axis, Vertex.axialMat_mulVec]
  rfl

def insertCot : (V 3 →L[ℝ] ℝ) →L[ℝ] Cot :=
  input.precomp ℝ

lemma correction_axis (h : Foundation d) (hp : P.Good) (a : V 3) (w : Ends) :
    correction d (strike d P 1 axis (some a)) w =
      insertCot (fderiv ℝ P.slice (d.A a + input w)) := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [correction, strike, Weak.impulse, h.aligned.scale, seam_eq d hp]
  simp only [Half.sign, neg_neg, one_mul, one_smul, Disk.cot_apply, zero_dotProduct, add_zero]
  have e := Cut.covector_dot (fderiv ℝ (P.slice ∘ d.A) (a + d.v.fromSection w.1))
    (d.v.fromSection z.1)
  refine e.trans ?_
  rw [((hp.cd_slice.differentiable (by simp) _).hasFDerivAt.comp _ d.A.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, map_add, h.profile, h.profile]
  rfl

lemma form_axis (h : Foundation d) (hp : P.Good) (a : V 3) (H : Form) :
    fderiv ℝ (fun w => H w + correction d (strike d P 1 axis (some a)) w) 0 =
      model H P (d.A a) := by
  simp_rw [correction_axis h hp]
  have hg := (hp.cd_slice.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have hi := input.hasFDerivAt (x := 0) |>.const_add (d.A a)
  have hd := (hg _).hasFDerivAt.comp _ hi
  have he := H.hasFDerivAt.add (insertCot.hasFDerivAt.comp _ hd)
  refine he.fderiv.trans ?_
  rw [map_zero, add_zero]
  rfl

namespace Test
variable (h : Test p P b ε x G)
include h
variable {q : Hy Ends}

omit [Profile.PotentialTheory] in
lemma zero_beam : Beam d (p.T d.start 0) 1 axis := by
  rw [h.terminal_zero h.patch]
  exact h.beam_zero

lemma Hess {a : V 3} (hq : Near (𝓝 0) q)
    (ha : Near (𝓝 a) (shift d ε x q)) :
    Near (𝓝 (model p.H P (d.A a))) (form (p.L (d.run x G)) q) := by
  rw [← form_axis h.toFoundation h.lens.good]
  exact (h.gradient_model (a := some a) h.patch.origin hq h.zero_beam ha).derivative h.one

lemma critical (hq : Near (𝓝 0) q) (ha : Near (𝓝 0) (shift d ε x q)) :
    Near (𝓝 0)
      (ε⁻¹ • (fderiv ℝ (p.L (d.run x G)) q - fderiv ℝ (p.L (d.raw x)) q)) := by
  have hm := (h.gradient_model (a := some 0) h.patch.origin hq h.zero_beam ha).center
  rwa [map_zero, zero_add, correction_axis h.toFoundation h.lens.good, map_zero,
    map_zero, add_zero, h.lens.critical, map_zero] at hm

lemma stiff {S : Block} (s : Spring S p.H) (s' : ∀ a, Spring S (model p.H P a))
    {K : Hy ℝ} (hk : Near atTop K) (hq : Near (𝓝 0) q) :
    Ev (Stiff K (transferValue S) (form (p.L (d.run x G)) q)) := by
  obtain ⟨_|a, ha⟩ := offset (shift d ε x q)
  · exact s.stiff hk (h.far_form h.patch.origin hq ha)
  · exact (s' (d.A a)).stiff hk (h.Hess hq ha)

end Test
end

/-! ## Detuning: comparison to the cell center

Let the center phase at 0 be (`u,x,η`). We want the diagonal leg
value minus `u`, and residual, at that initial position. The leg
for the **true** center step in the background lands instead at the
center at the detuning `t`, not at transverse position `x`.

Interpolate only the desired final endpoint, along the center
from 0 to `t`. At the true step:

* leg evaluation gives the final axial position exactly;
* leg gradient reads launch and land angles and `lu`. The contact
  component of the center derivative ("pace") has ratio `lu` by
  the scalar-step normalization.

Thus we use two paths measuring failure of these identities.
They vanish at `t`; at zero they are (negative of) gap and residual.
C¹ convergence and pace positivity now give the estimates without
needing any rates of convergence of backgrounds.
-/

namespace Disk
variable (d : Disk X) (y : X)

def pace (s : ℝ) :=
  pair (d.center y s) (fderiv ℝ (d.center y) s 1)

def mark (s : ℝ) : Ends := ((d.spot y).1, (d.center y s).1.2)

end Disk

open Bichar.Cut (Pos)

open ContinuousLinearMap in
def contactForm (t : Phase) : Pos →L[ℝ] ℝ :=
  (fst ..) - (dotProductB t.2).comp (snd ..)

lemma cd_contactForm : ContDiff ℝ 1 contactForm :=
  contDiff_const.sub (((dotProductB (n := Fin 2)).contDiff.comp contDiff_snd).clm_comp contDiff_const)

lemma residual_eq {L : Ends → ℝ} {q} (hn : lu L q ≠ 0) :
    residual L q = lu L q • contactForm (launch L q) - contactForm (land L q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [residual_apply]
  change _ = lu L q * pair (launch L q) (stitch v) - (v.1 - (land L q).2 ⬝ᵥ (stitch v).2)
  rw [← leg_formula hn, sub_sub_sub_cancel_right]

def Port.lag (p : Port d) (y : X) (s : ℝ) :=
  (d.center y s).1.1 - p.L (d.raw y) (d.mark y s)

def Port.fault (p : Port d) (y : X) (s : ℝ) :=
  (d.pace y s / d.pace y 0) • contactForm (d.center y 0) -
    contactForm (d.center y s) - residual (p.L (d.raw y)) (d.mark y s)

/-- Endpoint identities for the paths. -/
structure Span (p : Port d) (y : X) : Prop where
  gap_eq : p.lag y (d.detune y) - p.lag y 0 =
    gap (p.L (d.raw y)) (d.spot y).1
  res_eq : p.fault y (d.detune y) - p.fault y 0 =
    residual (p.L (d.raw y)) (stitch (d.spot y).1)

lemma pace_pos [CellAPI] {y : X} (hc : d.seam.Good)
    (hm : (d.c y).Valid d.P (d.g y)) (hv : d.seam.Facing (d.g y) (d.e y)) :
    0 < d.pace y 0 :=
  VSeam.central_pos hc hm (by simpa using hm.chart.pos.le) hv

lemma Patch.span [CellAPI] {y : X} (h : Patch p (d.raw y))
    (hm : (d.c y).Valid d.P (d.g y)) (hv : d.seam.Facing (d.g y) (d.e y))
    (d0 : DifferentiableAt ℝ (d.center y) 0)
    (d1 : DifferentiableAt ℝ (d.center y) (d.detune y))
    (hh : (d.raw y).hops (d.center y 0))
    (hr : d.mark y (d.detune y) ∈ p.room)
    (ht : d.center y (d.detune y) ∈ p.tray) :
    Span p y := by
  have hc : (d.raw y).hop ∘ d.center y =ᶠ[𝓝 0] d.center y ∘ (d.c y).chart.f :=
    VSeam.central_germ h.good hm hv
  have he : (d.raw y).hop (d.center y 0) = d.center y (d.detune y) :=
    hc.eq_of_nhds
  have hvary : fderiv ℝ (d.raw y).hop (d.center y 0) (fderiv ℝ (d.center y) 0 1) =
      fderiv ℝ (d.center y) (d.detune y) 1 := by
    have dc := ((h.cd_hop hh).of_le d.one_hi).differentiableAt one_ne_zero
    have linear : fderiv ℝ (d.c y).chart.f 0 1 = 1 := hm.chart.dynamics.linear
    have dl := differentiableAt_of_deriv_ne_zero (hm.chart.dynamics.linear.symm ▸ one_ne_zero)
    have e := DFunLike.congr_fun (hc.fderiv_eq (𝕜 := ℝ)) 1
    rw [fderiv_comp _ dc d0, fderiv_comp (f := (d.c y).chart.f) 0 d1 dl,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, linear] at e
    exact e
  have l := h.leg hr
  have ha := h.launch_joint hh hr (by rwa [he]) (by rw [joint, he]; rfl)
  have hb : land (p.L (d.raw y)) (d.mark y (d.detune y)) = d.center y (d.detune y) := by
    rw [← l.eq, ha, he]
  have hp := (pace_pos h.good hm hv).ne'
  have step : d.pace y (d.detune y) / d.pace y 0 =
      lu (p.L (d.raw y)) (d.mark y (d.detune y)) := by
    have hl := l.pair (fderiv ℝ (d.center y) 0 1)
    rw [ha, he, hvary] at hl
    exact (div_eq_iff hp).mpr hl
  constructor
  · have hz : p.lag y (d.detune y) = 0 := sub_eq_zero.mpr (congrArg (·.1.1) hb.symm)
    rw [hz, zero_sub, Port.lag, neg_sub]
    rfl
  · have hz : p.fault y (d.detune y) = 0 := by
      rw [Port.fault, step, residual_eq l.pos.ne', ha, hb, sub_self]
    rw [hz, zero_sub, Port.fault, div_self hp, one_smul, sub_self, zero_sub, neg_neg]
    rfl

lemma lag_slope {y : X} (hd : DifferentiableAt ℝ (d.center y) 0)
    (hl : LegAt (d.raw y).hop (p.L (d.raw y)) (d.mark y 0))
    (hb : land (p.L (d.raw y)) (d.mark y 0) = d.center y 0)
    (r : ℝ) :
    fderiv ℝ (p.lag y) 0 r = r * d.pace y 0 := by
  have h₀ := hd.hasFDerivAt
  have hm := (hasFDerivAt_const (d.spot y).1 (0 : ℝ)).prodMk h₀.fst.snd
  have hf := h₀.fst.fst.sub ((hl.cd.differentiableAt one_ne_zero).hasFDerivAt.comp 0
    (f := d.mark y) hm)
  let v := fderiv ℝ (d.center y) 0 1
  let w : Ends := (0, v.1.2)
  have he : pair (launch (p.L (d.raw y)) (d.mark y 0)) w = 0 := by simp [w,pair]
  have h := leg_formula hl.pos.ne' w
  rw [he, hb, mul_zero, sub_eq_zero] at h
  rw [← smul_eq_mul, show r = r • (1 : ℝ) from (mul_one r).symm, map_smul]
  rw [smul_eq_mul r 1, mul_one]
  refine congrArg (r • ·) ((DFunLike.congr_fun hf.fderiv 1).trans ?_)
  change v.1.1 - fderiv ℝ _ _ w = _
  rw [h]
  rfl

private lemma path_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Hy ℝ} {a} (ht : Near (𝓝 0) t) (ha : Near (𝓝 a) (ε⁻¹ • t))
    {f : Hy (ℝ → E)} {f₀} (hf : TendsCAt 1 uf @f f₀ 0) :
    Near (𝓝 (fderiv ℝ f₀ 0 a)) (ε⁻¹ • (f t - f 0)) :=
  hf.tendsto_smul_sub tendsto_const_nhds ht (by simpa only [sub_zero])

def Port.slope (p : Port d) := fderiv ℝ (p.fault d.orig) 0

namespace Test
variable (h : Test p P b ε x G)
include h

lemma wire : TendsCAt 2 uf (fun _ => d.center x) (d.center d.orig) 0 :=
  VSeam.high_central h.good
    ⟨by decide, fun hh => (h.bg.g.ray hh).of_le h.height⟩ h.facing (h.dir.reindex h.back)

lemma start : d.center d.orig 0 = 0 := h.spot

lemma start_near : Near (𝓝 0) (d.center x 0) := h.back.map h.spot_tends

lemma mark_start : d.mark d.orig 0 = 0 := by rw [Disk.mark,h.start,h.spot]; rfl

lemma mark_room : d.mark d.orig 0 ∈ p.room := by rw [h.mark_start]; exact h.patch.origin

lemma center_one : TendsCAt 1 uf (fun _ => d.center x) (d.center d.orig) 0 :=
  h.wire.of_le (by decide)

lemma mark : TendsCAt 1 uf (fun _ => d.mark x) (d.mark d.orig) 0 :=
  (tendsCAt_const (h.wire.near (.const 0))).fst.prodMk h.center_one.fst.snd

lemma lag : TendsCAt 1 uf (fun _ => p.lag x) (p.lag d.orig) 0 :=
  h.center_one.fst.fst.sub (h.mark.andThen (h.bg.warm.leg _ h.mark_room))

lemma lag_slope' (a : ℝ) :
    fderiv ℝ (p.lag d.orig) 0 a = a * d.pace d.orig 0 :=
  lag_slope (h.center_one.contDiffAt.differentiableAt one_ne_zero)
    (h.patch.leg h.mark_room) (by
      erw [h.patch.land_eq h.mark_room, h.mark_start, h.terminal_zero h.patch, h.start]) a

lemma scaled : ∃ a, Near (𝓝 a) (ε⁻¹ • d.detune x) := by
  apply exists_near_of_norm_le (C := 1)
  filter_upwards [h.small_d, h.pos] with i hd hp
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp, mul_one]
  exact hd

lemma small_detune : Near (𝓝 0) (d.detune x) := by
  obtain ⟨a, ha⟩ := h.scaled
  have hm := h.small.smul ha
  rw [zero_smul] at hm
  exact hm.congr (h.ne.mono fun hn => smul_inv_smul₀ hn _)

lemma mark_near : Near (𝓝 0) (d.mark x 0) := by simpa only [h.mark_start] using h.mark.near (.const 0)

lemma at_site : Near (𝓝 0) (shift d ε x (d.mark x 0)) := by
  refine (Near.const 0).congr ?_
  filter_upwards with i
  rw [shift, show (d.mark x 0).1 = _ from d.pos_spot x]
  have he := (h.good.cut.here (sp (d.site x))).eq
  erw [he, sub_self, smul_zero]

variable [CellAPI]

lemma pace : 0 < d.pace d.orig 0 :=
  pace_pos h.good h.valid h.facing

lemma fault : TendsCAt 1 uf (fun _ => p.fault x) (p.fault d.orig) 0 := by
  have hc := h.center_one.post cd_contactForm.contDiffAt
  have hp : TendsCAt 1 uf (fun _ => d.pace x) (d.pace d.orig) 0 :=
    hc.clm_apply ((h.wire.fderiv_right (by decide)).clm_apply
      (tendsCAt_const tendsto_const_nhds)).fst
  have hd := h.mark.andThen ((h.bg.high_L _ h.mark_room).fderiv_right (m := 1) h.height)
  exact (((hp.div (tendsCAt_const (hp.near (.const 0))) h.pace.ne').smul
    (tendsCAt_const (hc.near (.const 0)))).sub hc).sub
      ((hd.post onDiagonal.contDiff.contDiffAt).sub (tendsCAt_const tendsto_const_nhds))

lemma span : Ev (Span p x) := by
  have hz := h.small_detune
  have hm := (h.mark.near hz).open p.room_open h.mark_room
  have hc := h.wire.near hz
  rw [h.start] at hc
  have ht := hc.mem (closedBall_mem_nhds _ h.patch.window.rpos)
  have hb : d.seam.Follows _ _ _ := VSeam.follows h.bg.bg
  have step := (h.hops.tends_hop h.good hb hb h.start_near).2
  have diff := h.center_one.eventually_contDiffAt le_rfl (by decide)
  filter_upwards [h.raw, h.back.ev h.cells, h.back.ev h.faces, (Near.const 0).index_pair.ev diff,
    hz.index_pair.ev diff, step, hm, ht] with i hi hc hf d0 d1 hh hr ht
  exact hi.span hc hf (d0.differentiableAt one_ne_zero) (d1.differentiableAt one_ne_zero) hh hr ht

lemma gap_site {a} (ha : Near (𝓝 a) (ε⁻¹ • d.detune x)) :
    Near (𝓝 (a * d.pace d.orig 0)) (ε⁻¹ • gap (p.L (d.run x G)) (d.spot x).1) := by
  have hm := (h.value h.patch.origin h.mark_near).add (path_step h.small_detune ha h.lag)
  rw [zero_add, h.lag_slope'] at hm
  refine hm.congr ?_
  filter_upwards [h.span] with i hi
  have eq : d.mark x 0 = stitch (d.spot x).1 := rfl
  rw [← smul_add, hi.gap_eq, gap, eq, sub_add_sub_cancel]
  rfl

lemma residual_site [Profile.PotentialTheory] {a} (ha : Near (𝓝 a) (ε⁻¹ • d.detune x)) :
    Near (𝓝 (p.slope a))
      (ε⁻¹ • residual (p.L (d.run x G)) (stitch (d.spot x).1)) := by
  have hc := (h.critical h.mark_near h.at_site).map (onDiagonal.continuous.tendsto 0)
  have hm := hc.add (path_step h.small_detune ha h.fault)
  rw [map_zero, zero_add] at hm
  refine hm.congr ?_
  filter_upwards [h.span] with i hi
  have eq : d.mark x 0 = stitch (d.spot x).1 := rfl
  rw [map_smul, ← smul_add, map_sub, hi.res_eq, Hinge.residual, eq, sub_add_sub_cancel]
  rfl

end Test

/-- A placement for which we have guard bounds, thus in particular
localization of the detuning critical point. -/
structure Trial (p : Port d) (P : Profile) (b : ℝ) (ε : Hy ℝ)
    (x : Hy X) (G : Hy Met) (K R : ℝ) : Prop extends Test p P b ε x G where
  central_guard : Guard p K R d.start
  guard : Ev (Guard p K R (d.run x G))

variable {K R : ℝ}

namespace Trial
variable (h : Trial p P b ε x G K R)
include h

lemma diag : Near (𝓝 0) (p.diag R (d.run x G)) := by
  have ht := tends_diag h.warm h.central_guard h.guard
  rw [Port.diag, h.origin_z h.central_guard, map_zero] at ht
  exact ht

lemma send : Near (𝓝 0) (p.send R (d.run x G)) := by
  rw [← h.origin_send h.central_guard]
  exact tends_send h.warm h.central_guard h.guard

variable [CellAPI] [Profile.PotentialTheory] {a : ℝ}

lemma locate (ha : Near (𝓝 a) (ε⁻¹ • d.detune x)) :
    ∃ v, Near (𝓝 v) (ε⁻¹ • (p.z R (d.run x G) - (d.spot x).1)) ∧
      ‖v‖ ≤ K * ‖p.slope a‖ := by
  have hr := h.residual_site ha
  have hk := (Near.const K).mul hr.norm
  have hi := h.start_near.fst.mem (ball_mem_nhds 0 h.central_guard.cush.radius)
  have hb : Ev (‖ε⁻¹ • (p.z R (d.run x G) - (d.spot x).1)‖ ≤
      K * ‖ε⁻¹ • residual (p.L (d.run x G)) (stitch (d.spot x).1)‖) := by
    filter_upwards [h.guard, hi] with i hg hi
    rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg.cush.error hg.rest (mem_ball_zero_iff.mp hi)) (norm_nonneg _)
  obtain ⟨v, hv⟩ := exists_near_of_norm_le
    ((hb.and (hk.mem (Iic_mem_nhds (lt_add_one _)))).mono fun ⟨h1,h2⟩ => h1.trans h2)
  exact ⟨v, hv, le_of_tendsto_of_tendsto hv.norm hk hb⟩

/-- The main estimate for the detuning test. -/
lemma detune (ha : Near (𝓝 a) (ε⁻¹ • d.detune x)) :
    Near (𝓝 (a * d.pace d.orig 0)) (ε⁻¹ • p.test R (d.run x G)) := by
  obtain ⟨v,hv,_⟩ := h.locate ha
  have ht : Near (𝓝 (stitch v))
      (ε⁻¹ • (p.diag R (d.run x G) - d.mark x 0)) :=
    (hv.map (stitch.continuous.tendsto _)).congr (by
      filter_upwards with i
      rw [map_smul,map_sub]; rfl)
  have hl : Near (𝓝 (fderiv ℝ (p.L d.start) 0 (stitch v)))
      (ε⁻¹ • (p.L (d.run x G) (p.diag R (d.run x G)) -
        p.L (d.run x G) (stitch (d.spot x).1))) :=
    (h.warm.leg _ h.patch.origin).tendsto_smul_sub h.mark_near h.diag ht
  have hd : fderiv ℝ (p.L d.start) 0 (stitch v) = v.1 :=
    sub_eq_zero.mp (DFunLike.congr_fun (h.launch_zero h.patch).2 v)
  have hv1 : Near (𝓝 v.1) (ε⁻¹ • ((p.z R (d.run x G)).1 - (d.spot x).1.1)) := hv.fst
  have hm := (hl.sub hv1).add (h.gap_site ha)
  rw [hd, sub_self, zero_add] at hm
  refine hm.congr ?_
  filter_upwards with i
  rw [← smul_sub, sub_sub_sub_comm, ← smul_add, gap, sub_add_cancel]
  rfl

lemma wall_pos : Ev (d.detune x = ε → 0 < p.test R (d.run x G)) := by
  refine ev_imp.mpr fun he => ?_
  have hm := h.detune ((Near.const 1).congr (by
    filter_upwards [he,h.ne] with i he hi
    rw [he, smul_eq_mul, inv_mul_cancel₀ hi]))
  rw [one_mul] at hm
  filter_upwards [hm.ev (lt_mem_nhds h.pace), h.pos] with i hi hp
  exact pos_of_mul_pos_right hi (inv_pos.mpr hp).le

lemma wall_neg : Ev (d.detune x = -ε → p.test R (d.run x G) < 0) := by
  refine ev_imp.mpr fun he => ?_
  have hm := h.detune ((Near.const (-1)).congr (by
    filter_upwards [he,h.ne] with i he hi
    rw [he, smul_neg, smul_eq_mul, inv_mul_cancel₀ hi]))
  rw [neg_one_mul] at hm
  filter_upwards [hm.mem (Iio_mem_nhds (neg_neg_of_pos h.pace)), h.pos] with i hi hp
  exact neg_of_mul_neg_right hi (inv_pos.mpr hp).le

lemma centered (hz : Ev (p.test R (d.run x G) = 0)) :
    Near (𝓝 0) (ε⁻¹ • (p.z R (d.run x G) - (d.spot x).1)) := by
  obtain ⟨a,ha⟩ := h.scaled
  have hm := (h.detune ha).eq_of_eq (.const 0) (by
    filter_upwards [hz] with i hi; rw [hi, smul_zero])
  obtain rfl := (mul_eq_zero.mp hm).resolve_right h.pace.ne'
  obtain ⟨v,hv,hb⟩ := h.locate ha
  rw [map_zero, norm_zero, mul_zero, norm_le_zero_iff] at hb
  exact hb ▸ hv

lemma centered_form (hz : Ev (p.test R (d.run x G) = 0)) :
    Near (𝓝 (model p.H P 0))
      (form (p.L (d.run x G)) (p.diag R (d.run x G))) := by
  rw [← d.A.map_zero]
  apply h.Hess h.diag
  have hm := ((h.centered hz).map (d.v.fromSection.continuous.tendsto _)).add h.at_site
  rw [map_zero, add_zero] at hm
  refine hm.congr ?_
  filter_upwards with i
  rw [map_smul, shift, shift, ← smul_add, map_sub]
  congr 1
  dsimp only [Vertex.cut, Disk.mark, Port.diag, stitch_apply]
  abel

end Trial

/-! ## Pinching and actual bridge on success -/

namespace Guard
variable (h : Guard p K R r)
include h

lemma through : Through r.G d.U 0 (p.roll R r).e d.P :=
  (h.hops h.room).passes.seam_step

lemma pin [Skill] [SkillAPI] {w} (hb : AtBridge d.P r.G (p.roll R r).e w) :
    ∃ c, (p.roll R r).pinned d.seam c := by
  have hr : d.U ⊆ {z | ContDiffAt ℝ 60 r.G z} :=
    fun _ hz => show ContDiffAt ℝ 60 _ _ from (h.actual.cd _ hz).of_le (by exact_mod_cast le_max_left ..)
  obtain ⟨s,hs,_,_,_,_,_,pass,he,hz⟩ :=
    SkillAPI.build (tests := univ) (U := univ) 0 hb (by simp) (h.through.mono hr)
      (h.through.mono (by simp)) univ_mem
  exact ⟨_, ⟨hs.valid pass, hz, h.actual.per⟩, he⟩

end Guard

namespace Trial
variable (h : Trial p P b ε x G K R)
include h

variable [CellAPI] [Profile.PotentialTheory] [BridgeAPI] {ρ δ : ℝ}

lemma bridge {S : Set ℝ} (hs : S ∈ 𝓝 (b * d.P)) :
    Ev (p.test R (d.run x G) = 0 →
      ∃ w, AtBridge d.P G (p.roll R (d.run x G)).e w ∧
        Pinched b d.gap d.P w ∧ exponent w ∈ S) := by
  refine ev_imp.mpr fun hz => ?_
  have hη : Near (𝓝 0) (p.send R (d.run x G)).2 := h.send.snd
  have step := h.lens.tuning.persist h.gap hs hη (h.centered_form hz)
  filter_upwards [hz,h.guard,step] with i hz g step
  have ht := g.hops g.room
  have hu := g.fixed hz
  have hj := jacobi (g.leg g.room) rfl hu ((g.cd_hop ht).of_le g.height)
  obtain ⟨_,w,hb,e⟩ := step _ _ _ hj rfl
  exact ⟨w, ht.atBridge g.good
    ⟨by decide, fun hr => (g.bg.smooth.ray hr).of_le g.height⟩
    ⟨by decide, fun hr => (g.actual.smooth.ray hr).of_le g.height⟩ hu hb, e⟩

lemma sharp (hρ : ρ ≤ R/2) :
    Sharp d (p.kit K R ρ) ε b x G := by
  refine ⟨h.boost h.central_guard hρ, ?_⟩
  intro hz w hw S hs
  change Ev (exponent w ∈ S)
  filter_upwards [hz,hw,h.bridge hs] with i hz hb h
  obtain ⟨_, hb', _, hs'⟩ := h hz
  exact (hb.exponent hb').symm ▸ hs'

lemma plays [Skill] [SkillAPI] (hρ : ρ ≤ R/2) (hδ : 0 < δ) (he : b = d.rate) :
    Ev (Plays d (p.kit K R ρ) K δ ε x G) := by
  subst b
  have ha := h.angle h.warm h.central_guard h.guard hδ
  filter_upwards [h.guard, ha, h.wall_pos, h.wall_neg, h.bridge univ_mem] with i g ha pos neg win
  refine ⟨g, neg, pos, fun hz => ?_, fun hz => ?_, fun _ => g.through⟩
  · obtain ⟨_,hb,_⟩ := win hz
    exact g.ok hz hρ ha (g.pin hb)
  · obtain ⟨_,hb,hp,_⟩ := win hz
    exact ⟨_,hb,hp⟩

end Trial

/-! ## Uniform band and parameter windows -/

private lemma rectangle {α β : Type} {l : Filter α} {m : Filter β}
    [l.IsCountablyGenerated] [m.IsCountablyGenerated]
    (p : Hy (α → β → Prop))
    (h : ∀ x : Hy α, Near l x → ∀ y : Hy β, Near m y → Ev (p x y)) :
    ∃ s ∈ l, ∃ t ∈ m, Ev (∀ x ∈ s, ∀ y ∈ t, p x y) := by
  obtain ⟨S,hS,hp⟩ := exists_set_of_near (l := l ×ˢ m) (fun z => p z.1 z.2)
    (fun z hz => h z.1 (hz.map tendsto_fst) z.2 (hz.map tendsto_snd))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hS
  exact ⟨s, hs, t, ht, hp.mono fun he x hx y hy => he (x,y) (hst ⟨hx,hy⟩)⟩

variable {lens : ℝ → Profile} {yes : Hy (Allow X)}

def Ready (p : Port d) (lens : ℝ → Profile) (ε : Hy ℝ) (yes : Hy (Allow X)) (b : ℝ) : Prop :=
  ∀ (x : Hy X) (a : Hy ℝ) (G : Hy Met), Ev (yes x a G) →
    Near d.l x → Near (𝓝 b) a → Test p (lens b) b ε x G

namespace Foundation
variable (h : Foundation d)
include h

lemma ports
    (hl : ∀ᶠ a in 𝓝 d.rate, ∀ p : Port d, Patch p d.start → Installed d.P a p.H (lens a))
    (w : Waves d lens ε yes) :
    ∃ p, Patch p d.start ∧ ∀ᶠ b in 𝓝 d.rate, Ready p lens ε yes b := by
  obtain ⟨H,hH,hk⟩ := w.kick
  obtain ⟨p,hp,maps⟩ := h.open_port hH
  refine ⟨p,hp,?_⟩
  filter_upwards [hl,hk] with b hl hk x a G he hx ha
  obtain ⟨hot,v,hv,k,s⟩ := hk x a G he hx ha
  refine ⟨h, ⟨w.small,w.pos⟩, hp, hx, ?_, ?_,
    ⟨hot,v,hv,k,fun _ ht => s _ (maps ht)⟩, hl p hp⟩
  · filter_upwards [w.safe,he,hx.ev h.safe] with i hs he bg
    exact ⟨h.good,h.height,bg,(hs _ _ _ he).1⟩
  · filter_upwards [w.safe,he] with i hs he using (hs _ _ _ he).2

variable [Profile.PotentialTheory]

/-- Find fixed constants for guard estimates. First extract stiffness on
a uniform window in `(K,q)`, uniformly for placements with parameters
in the halos at disk origin and at the central rate. Then use placement
Warm convergence, still for parameters in those halos. -/
lemma constants (hp : Patch p d.start)
    (installed : Installed d.P d.rate p.H (lens d.rate))
    (ready : Ready p lens ε yes d.rate) :
    ∃ K > (1 : ℝ), ∃ R : ℝ, (∀ᶠ x in d.l, Guard p K R (d.raw x)) ∧
      ∀ (x : Hy X) (a : Hy ℝ) (G : Hy Met), Ev (yes x a G) →
        Near d.l x → Near (𝓝 d.rate) a →
        Trial p (lens d.rate) d.rate ε x G K R := by
  have := h.countable
  obtain ⟨S,s,t⟩ := installed.spring
  obtain ⟨e,he,F,hF,stiff⟩ := rectangle (l := d.l ×ˢ 𝓝 d.rate) (m := atTop ×ˢ 𝓝 (0 : Ends))
    (fun y z => ∀ G, yes y.1 y.2 G →
      Stiff z.1 (transferValue S) (form (p.L (d.run y.1 G)) z.2))
    (fun y hy z hz => ev_forall.mpr fun G => ev_imp.mpr fun ha =>
      (ready _ _ G ha (hy.map tendsto_fst) (hy.map tendsto_snd)).stiff s t
        (hz.map tendsto_fst) (hz.map tendsto_snd))
  obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hF
  obtain ⟨K,hK,hk,good⟩ :=
    ((eventually_gt_atTop 1).and ((eventually_mem_set.mpr hu).and (h.raw_guards hp s))).exists
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨R,hR,raw⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min ha hp.window.spos))).and good).exists
  obtain ⟨hra,hrs⟩ := lt_min_iff.mp hR.2
  refine ⟨K,hK,R,raw,fun x b G hy hx hb => ?_⟩
  have fit := ready x b G hy hx hb
  refine ⟨fit, h.orig raw, fit.warm.guards_of_stiff h (one_pos.trans hK)
    hrs.le hR.1 (S := transferValue S) ?_⟩
  have mem : Ev ((x,b) ∈ e) := Tendsto.prodMk hx hb he
  filter_upwards [mem,hy,stiff] with i hm hy hs q hq
  exact hs _ hm (K,q) (huv ⟨hk,sub (mem_ball_zero_iff.mpr (hq.trans hra))⟩) _ hy

lemma prepares [BridgeAPI] [CellAPI] [Skill] [SkillAPI]
    (hl : ∀ᶠ a in 𝓝 d.rate, ∀ p : Port d, Patch p d.start → Installed d.P a p.H (lens a)) :
    Prepares d lens := by
  have := h.countable
  intro ε yes w
  obtain ⟨p,hp,ready⟩ := h.ports hl w
  obtain ⟨K,hK,R,raw,trials⟩ :=
    h.constants hp (hl.self_of_nhds p hp) ready.self_of_nhds
  have g : Guard p K R d.start := h.orig raw
  refine ⟨K,hK,fun δ hδ => ?_⟩
  let ρ := min δ (R/2)
  have hρ : ρ ≤ R/2 := min_le_right ..
  have pos : 0 < ρ := lt_min hδ (half_pos g.cush.radius)
  let k := p.kit K R ρ
  obtain ⟨s,hs,t,ht,hp⟩ := rectangle (l := d.l) (m := 𝓝 d.rate)
    (fun x a => ∀ G, yes x a G → Plays d k K δ ε x G)
    (fun x hx a ha => ev_forall.mpr fun G => ev_imp.mpr fun hy =>
      (trials x a G hy hx ha).plays hρ hδ rfl)
  have quiet := h.quiet raw hδ hρ
  obtain ⟨V,sub,op,rate⟩ := _root_.mem_nhds_iff.mp (inter_mem ht ready)
  refine ⟨k, ⟨pos,min_le_left ..⟩, p.works K hρ,
    _, inter_mem hs quiet, V, op.mem_nhds rate, op, fun _ h => h.2,
    hp.mono (fun hp x hx a ha => hp x hx.1 a (sub ha).1), ?_⟩
  intro b hb x a G hy hx ha
  have trial : Trial p (lens b) b ε x G K R := by
    refine ⟨(sub hb).2 x a G hy hx ha, g, ?_⟩
    filter_upwards [hp, hy, hx.mem hs, ha.open op hb] with i hp hy hx ha
    exact (hp _ hx _ (sub ha).1 _ hy).guard
  exact trial.sharp hρ

end Foundation

theorem makeAPI [SectionAPI] [Profile.ImpulseDesign] [Profile.PotentialTheory]
    [BridgeAPI] [CellAPI] [Skill] [SkillAPI] : API where
  design base hu hs ha :=
    let h := base.foundation
    let ⟨lens, hl, family⟩ := h.lenses hu hs ha
    ⟨h.good, h.site, h.tends_site, lens, h.prepares hl, family⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.BH.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH
