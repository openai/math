module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Operation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.RimSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Play
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Projecting to physical angle

Proof of `ProjectionAPI`.

* First do ordinary calculus. Prove the lift identity by chain rule. For
  the linearization it is convenient to run this identity along a line,
  varying the WKB data. Differentiate both sides, using jet commutation:
  the variation of the Cartesian jet is the jet of the variation. On
  the lifted side there is an extra term from varying the angle.
* Profiles (`Moving`): track inherited periodicity and the mean. The
  extra term has mean zero; the possibly amplified phase variation is
  still slow since the linear increment starts late.
* Implement for evaluation data in `Last`. In particular review that
  we are in the slow halo for the fiber (`Sun.halo`) and that traces of
  full profiles remain negligible. For the free-reply case we rely on
  demodulation of the nonlinear profile at the *new* seam
  (an input to `shifted_negative`).
* For pinning we just need the camera lift; this gives an exact mean to use
  in the readout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Projection

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Filter Optic Stab.Laser Stab.Laser.GlobalK Ultra WJ
open Render (rj1)
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Fiber.Quick

sb_fix_matrix

local notation "X4" => V 4

open scoped Ultra.Grow

open Function Fiber
open scoped Real

/-! ## Lifted-to-physical identities -/

local notation "Cd" => ContDiffAt ℝ ∞

structure Window (s : Site) : Prop extends Clear s where
  K : s.K ≠ 0
  carrier {x} : x ∈ s.exterior → Cd s.carrier x
  cell_cd {x} : x ∈ s.exterior → Cd s.mint.cell x

def Sees (s : Site) (u : Film) : Prop :=
  ∀ x ∈ s.exterior, ∀ θ, u.Clean x θ

def picture (s : Site) (u : Film) : Fabric := s.mint.metric (cam s u)

def line (u v : Film) (t : ℝ) : Film := u + t • v

lemma line_zero (u v : Film) : line u v 0 = u := by simp [line]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma diff {f : X4 → E} {x : X4} (i : Fin 4) :
    (rj1 f x).2 i = fderiv ℝ f x (rad x • Pi.single i 1) :=
  (map_smul _ _ _).symm

lemma vary_const (p q : E) : HasDerivAt (fun t : ℝ => p + t • q) q 0 :=
  (((hasDerivAt_id' _).smul_const q).congr_deriv (one_smul ..)).const_add p

lemma vary_angle {x : X4} {f g : X4 × ℝ → E} {θ : ℝ} {a : ℝ → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ f (x, θ)) (hg : DifferentiableAt ℝ g (x, θ))
    (ha : HasDerivAt a d 0) (h : θ = a 0) :
    HasDerivAt (fun t => f (x, a t) + t • g (x, a t))
      (g (x, θ) + d • dTheta f (x, θ)) 0 := by
  have b := (dTheta_slice hf).scomp_of_eq _ ha h
  have c := (dTheta_slice hg).scomp_of_eq _ ha h
  refine (b.add ((hasDerivAt_id' (0 : ℝ)).smul c)).congr_deriv ?_
  rw [zero_smul, zero_add, one_smul, comp_apply, ← h, add_comm]

lemma variation {f : ℝ → X4 → E} {x : X4} {g : X4 → E}
    (hf : Cd (uncurry f) (0, x))
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f t y) (g y) 0) :
    HasDerivAt (fun t => rj1 (f t) x) (rj1 g x) 0 :=
  hg.self_of_nhds.prodMk (hasDerivAt_pi.mpr fun i =>
    ((ReadsJet.first _).variation (hf.of_le (by decide)) hg).const_smul (rad x))

section

variable {s : Site} (hs : Window s) {u v : Film}
    (hu : Sees s u) (hv : Sees s v)

include hu hv in
lemma sees_line (t : ℝ) : Sees s (line u v t) :=
  fun x hx θ => (hu x hx θ).add ((hv x hx θ).smul t)

variable {x : X4} (hx : x ∈ s.exterior)
include hs hu hx

local notation "α" => Optic.angle s u

lemma angle_cd : Cd α x :=
  contDiffAt_const.mul ((hs.carrier hx).add (hu x hx 0).p)

lemma cam_cd : Cd (cam s u) x :=
  let h := hu x hx (α x)
  h.g.add ((h.v.comp x (contDiffAt_id.prodMk (angle_cd hs hu hx))).const_smul _)

lemma cam_jet :
    rj1 (cam s u) x =
      jet (rj1 s.carrier x).2 (front s.K⁻¹ u (x, α x)) := by
  refine Prod.ext (add_zero _).symm (funext fun i => ?_)
  have a := hu x hx (α x)
  have dg := (a.g.differentiableAt (by decide)).hasFDerivAt
  have dp := (a.p.differentiableAt (by decide)).hasFDerivAt
  have dv := (a.v.differentiableAt (by decide)).hasFDerivAt
  have dc := ((hs.carrier hx).differentiableAt (by decide)).hasFDerivAt
  have d : HasFDerivAt α _ x := (dc.add dp).const_mul s.K
  have h : HasFDerivAt (cam s u) _ x :=
    dg.add ((dv.comp x ((hasFDerivAt_id _).prodMk d)).const_smul s.K⁻¹)
  have q : HasFDerivAt (fun y => u.v (y, α x)) _ x :=
    dv.comp x ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))
  simp only [jet, front, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply,
    diff, h.fderiv, q.fderiv]
  let b : X4 := rad x • Pi.single i 1
  let z := fderiv ℝ s.carrier x b + fderiv ℝ u.p x b
  let D := fderiv ℝ u.v (x, α x)
  change fderiv ℝ u.g x b + s.K⁻¹ • D (b, s.K * z) =
    fderiv ℝ u.g x b + s.K⁻¹ • D (b, 0) + z • D (0, 1)
  rw [show (b, s.K * z) = (b, 0) + (s.K*z) • ((0 : X4), 1) by simp,
    map_add, map_smul D, smul_add, smul_smul, inv_mul_cancel_left₀ hs.K, add_assoc]

section

variable [Bank.API]

lemma picture_jet :
    rj1 (picture s u) x = push (rj1 s.mint.cell x)
      (jet (rj1 s.carrier x).2 (front s.K⁻¹ u (x, α x))) := by
  rw [← cam_jet hs hu hx]
  have e : picture s u =ᶠ[𝓝 x] (fun y => Bank.decode (s.mint.cell y) (cam s u y)) :=
    (hs.open_ext.eventually_mem hx).mono fun _ hy =>
      puncture_eq (fun y => Bank.decode (s.mint.cell y) (cam s u y)) (hs.nz hy)
  have dg := ((cam_cd hs hu hx).differentiableAt (by decide)).hasFDerivAt
  have h := (decode_da ..).hasFDerivAt.comp x ((hs.cell hx).hasFDerivAt.prodMk dg)
  refine Prod.ext e.eq_of_nhds (funext fun i => ?_)
  simp only [push, diff]
  rw [(h.congr_of_eventuallyEq e).fderiv]
  rfl

lemma actual_eval {g : Fabric} (e : Set.EqOn g (picture s u) s.exterior) :
    actual s g u x = reel s s.K⁻¹ u (x, α x) := by
  have j := rj1_congr ((hs.open_ext.eventually_mem hx).mono fun _ hy => e hy)
  rw [actual, Bank.Mint.calib, Pi.add_apply, Pi.add_apply, Pi.neg_apply,
    House.gau, House.gau, puncture_eq _ (hs.nz hx), puncture_eq _ (hs.nz hx),
    reel, constraint, push_zero, raw_base (hs.cell hx),
    j, picture_jet hs hu hx, ← add_assoc, sub_eq_add_neg]
  rfl

end

/-! ### Variation of the identities -/

local notation "β" => (fun t => Optic.angle s (line u v t) x)
local notation "δ" => (s.K * v.p x)

omit hs hu hx in
lemma angle_deriv : HasDerivAt β δ 0 := by
  have d := ((vary_const (u.p x) (v.p x)).const_add (s.carrier x)).const_mul s.K
  exact d

include hv

lemma cam_deriv :
    HasDerivAt (fun t => cam s (line u v t) x) (dcam s u v x) 0 := by
  have a : α x = β 0 := by simp only [line_zero]
  have w := vary_angle ((hu x hx (α x)).v.differentiableAt (by decide))
    ((hv x hx (α x)).v.differentiableAt (by decide)) angle_deriv a
  have d := (vary_const (u.g x) (v.g x)).add (w.const_smul s.K⁻¹)
  rw [smul_add, smul_smul, inv_mul_cancel_left₀ hs.K, ← add_assoc] at d
  exact d

lemma cam_line_cd : Cd (fun z => cam s (line u v z.1) z.2) ((0 : ℝ), x) := by
  let z := ((0 : ℝ), x)
  let a := hu x hx (β 0)
  let b := hv x hx (β 0)
  have ang : Cd (fun z => Optic.angle s (line u v z.1) z.2) z :=
    contDiffAt_const.mul (((hs.carrier hx).comp z contDiffAt_snd).add ((a.p.comp z contDiffAt_snd).add
      (contDiffAt_fst.smul (b.p.comp z contDiffAt_snd))))
  have f := contDiffAt_snd.prodMk ang
  exact ((a.g.comp z contDiffAt_snd).add (contDiffAt_fst.smul (b.g.comp z contDiffAt_snd))).add
    (((a.v.comp z f).add (contDiffAt_fst.smul (b.v.comp z f))).const_smul _)

variable [Bank.API]

lemma picture_var {h : Fabric}
    (e : Set.EqOn h (s.mint.dMetric (cam s u) (dcam s u v)) s.exterior) :
    HasDerivAt (fun t => rj1 (picture s (line u v t)) x) (rj1 h x) 0 := by
  refine variation ?_ ?_
  · refine (Bank.decode_cd.comp_contDiffAt _ (((hs.cell_cd hx).comp (0, x) contDiffAt_snd).prodMk
      (cam_line_cd hs hu hv hx))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hs.open_ext.eventually_mem hx)] with z hz
    rw [uncurry_apply_pair, picture, Bank.Mint.metric, puncture_eq _ (hs.nz hz)]
    rfl
  · filter_upwards [hs.open_ext.eventually_mem hx] with y hy
    simp only [picture, Bank.Mint.metric, e hy, Bank.Mint.dMetric, puncture_eq _ (hs.nz hy)]
    rw [← Ddecode_vert]
    have hp := (decode_da (s.mint.cell y) (cam s u y)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const _ (s.mint.cell y)).prodMk (cam_deriv hs hu hv hy)) (by rw [line_zero])
    exact hp

local notation "F" => front s.K⁻¹ u
local notation "V'" => front 0 v
local notation "R" => reel s s.K⁻¹ u

omit [Bank.API] hs in
lemma front_line (t θ : ℝ) :
    front s.K⁻¹ (line u v t) (x, θ) = F (x, θ) + t • V' (x, θ) := by
  conv_lhs =>
    rw [← load_front, ← (sharp_clean (z := (x, θ)) (sees_line hu hv t x hx θ)).feed_eq]
  rw [line, map_add, map_smul, (sharp_clean (z := (x, θ)) (hu x hx θ)).feed_eq,
    (sharp_clean (z := (x, θ)) (hv x hx θ)).feed_eq, ← add_assoc, load_front]

variable {g h : Fabric} (hg : Set.EqOn g (picture s u) s.exterior)
    (hh : Set.EqOn h (s.mint.dMetric (cam s u) (dcam s u v)) s.exterior)
    (good : Good (base s x) (front s.K⁻¹ u (x, Optic.angle s u x)))
include hg hh good

lemma actual_var :
    HasDerivAt (fun t => actual s (picture s (line u v t)) (line u v t) x)
      (reply s g h v x) 0 := by
  have j := rj1_congr ((hs.open_ext.eventually_mem hx).mono fun _ hy => hg hy)
  have det : (mat (rj1 g x).1).det ≠ 0 := by
    rw [j, picture_jet hs hu hx]
    exact good.1
  simp only [actual, reply, Pi.add_apply, House.lin, House.gau, puncture_eq _ (hs.nz hx)]
  have dg := (gauge_da (s.T x) det).hasFDerivAt.comp_hasDerivAt_of_eq _
    (picture_var hs hu hv hx hh) (by rw [line_zero, j])
  exact dg.add ((vary_const (u.β x) (v.β x)).const_add (s.mint.calib x))

lemma reply_eval (c : Cue) (hc : c.linear)
    (dF : DifferentiableAt ℝ F (x, α x)) (dV : DifferentiableAt ℝ V' (x, α x))
    (dR : DifferentiableAt ℝ R (x, α x)) :
    reply s g h v x =
      play s c s.K⁻¹ u v (x, α x) + δ • dTheta R (x, α x) := by
  have a := actual_var hs hu hv hx hg hh good
  simp only [show ∀ t : ℝ, actual s (picture s (line u v t)) (line u v t) x =
    reel s s.K⁻¹ (line u v t) (x, β t) from
      fun t => actual_eval hs (sees_line hu hv t) hx (fun _ _ => rfl),
    reel, front_line hu hv hx] at a
  apply a.unique
  rw [play, ite_eq_left hc]
  have z : α x = β 0 := by simp only [line_zero]
  have d := good.da.hasFDerivAt
  have r := d.comp_hasDerivAt_of_eq (α x) (dTheta_slice dF) rfl
  rw [(dTheta_slice dR).unique r, ← map_smul, ← map_add]
  have dv := vary_angle dF dV angle_deriv z
  exact d.comp_hasDerivAt_of_eq 0 dv (by rw [zero_smul, add_zero, line_zero])

end

/-! ## Quiet periodic profiles -/

/-- We track periodicity for the basic period and (off aperture) all periods. -/
def Lulls {F : Type} (s : Site) (f : X4 × ℝ → F) : Prop :=
  ∀ x ∈ s.exterior, ∀ᶠ y in 𝓝 x, ∀ r : ℝ, r = 2*π ∨ x ∉ s.aperture →
    ∀ t, f (y, t+r) = f (y, t)

namespace Lulls

variable {F F' H : Type} {s : Site} {f : X4 × ℝ → F}

lemma per (hf : Lulls s f) {x} (hx : x ∈ s.exterior) :
    Periodic (fun t => f (x, t)) (2*π) :=
  (hf _ hx).self_of_nhds _ (.inl rfl)

lemma pair {g : X4 × ℝ → F'} (hf : Lulls s f) (hg : Lulls s g)
    (k : X4 → F → F' → H) : Lulls s (fun z => k z.1 (f z) (g z)) := by
  intro x hx
  filter_upwards [hf x hx, hg x hx] with _ hf hg r hr t
  rw [hf r hr, hg r hr]

lemma map (hf : Lulls s f) (k : X4 → F → H) : Lulls s (fun z => k z.1 (f z)) :=
  hf.pair hf (fun x a _ => k x a)

lemma front {u : Film} (h : Lulls s u.v) (p : ℝ) : Lulls s (front p u) := by
  intro x hx
  filter_upwards [(h x hx).eventually_nhds] with y hy r hr t
  simpa only [one_smul] using front_match p 1 r one_pos
    (u := u) (v := u) (hy.mono fun _ hz => by rw [one_smul]; exact ⟨rfl, rfl, rfl, hz r hr⟩) t

lemma roll {f : X4 × ℝ → E} (h : Lulls s f) : Lulls s (dTheta f) := by
  intro x hx
  filter_upwards [(h x hx).eventually_nhds] with y hy r hr t
  have e : (fun z => f (z + (0, r))) =ᶠ[𝓝 (y, t)] f := by
    filter_upwards [continuousAt_fst.eventually hy] with ⟨_, _⟩ h
    rw [Prod.mk_add_mk, add_zero]; exact h r hr _
  rw [dTheta, dTheta, ← e.fderiv_eq, fderiv_comp_add_right, Prod.mk_add_mk, add_zero]

end Lulls

variable {w : Theater} {x : Hy X4}

structure Moving (w : Theater) (A : Hy (X4 → ℝ))
    (m : Hy (X4 → E)) (f : Hy (X4 × ℝ → E)) : Prop where
  lulls : Ev (Lulls w.site f)
  jet {x : Hy X4} : Here w x → ∀ t : Hy ℝ, CJfast w.scale.sub (A x) f x t
  mean : Ev (∀ x ∈ w.site.exterior, circleMean (fun θ => f (x, θ)) = m x)

def over (f : X4 × ℝ → E) (p : X4 → ℝ) (g : X4 × ℝ → E) (z : X4 × ℝ) :=
  f z + p z.1 • g z

namespace Moving

variable {A B D : Hy (X4 → ℝ)} {m : Hy (X4 → E)} {f g : Hy (X4 × ℝ → E)}
    (hw : Booth w)
include hw

lemma display {u : Hy Film} {c : Hy (X4 → E)} (hf : Moving w A m f)
    (e : Ev (∀ x ∈ w.site.exterior, c x = f (x, Optic.angle w.site u x))) :
    Display w u A c m f where
  eval := e
  jet := hf.jet
  per := hf.lulls.mono fun h _ hx => h.per hx
  quiet := by
    filter_upwards [hf.lulls] with _ h x hx hn
    filter_upwards [h x hx] with _ h a b using by
      rw [← h (a-b) (.inr hn) b, add_sub_cancel]
  mean := hf.mean
  slow hx := (cj_mean (hf.jet hx)).change
    (((hw.nbhd hx).and hf.mean).mono fun ⟨g, e⟩ => g.mono fun _ hx => (e _ hx).symm)

lemma da (hf : Moving w A m f) :
    Ev (∀ x ∈ w.site.exterior, ∀ θ, DifferentiableAt ℝ f (x, θ)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_forall.mpr fun θ =>
    ((hf.jet hx θ).cd (hw.nz hx)).mono fun h => h.differentiableAt (by decide)

lemma ct {f : Hy (X4 × ℝ → E)}
    (h : ∀ {x : Hy X4}, Here w x → ∀ t : Hy ℝ, CJfast w.scale.sub (A x) f x t) :
    Ev (∀ x ∈ w.site.exterior, Continuous (fun t => f (x, t))) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (show Ev (∀ t, Cd f (x, t)) from ev_forall.mpr fun t => (h hx t).cd (hw.nz hx)).mono fun hd =>
      continuous_iff_continuousAt.mpr fun t =>
        (hd t).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma over {p : Hy (X4 → ℝ)} (hf : Moving w A m f)
    (hg : Moving w B 0 g)
    (hp : ∀ {x : Hy X4}, Here w x → CJ w.scale.sub (D x) p x)
    (b : ∀ x : Hy X4, D x * B x ≲[w.scale.sub] A x) :
    Moving w A m (over f p g) where
  lulls := (hf.lulls.and hg.lulls).mono fun ⟨h, h'⟩ => h.pair h' (fun x a b => a + p x • b)
  jet hx θ := (hf.jet hx θ).add ((((hp hx).fast θ).smul (hg.jet hx θ)).mono (b _))
  mean := by
    filter_upwards [hf.mean, hg.mean, ct hw hf.jet, ct hw hg.jet] with _ hf hg cf cg x hx
    refine (circleMean_add (cf x hx) ((cg x hx).const_smul (p x))).trans ?_
    change _ + circleMean (fun t => p x • g (x, t)) = _
    rw [circleMean_smul, hf x hx, hg x hx, Pi.zero_apply, smul_zero, add_zero]

variable [CompleteSpace E]

lemma roll (hf : Moving w A m f) : Moving w A 0 (dTheta f) := by
  have j {x : Hy X4} (hx : Here w x) (t : Hy ℝ) := (hf.jet hx t).dTheta (hw.nz hx)
  refine ⟨hf.lulls.mono Lulls.roll, j, ?_⟩
  filter_upwards [hf.lulls, hf.da hw, ct hw j] with _ hl hd hc x hx
  exact circleMean_zero_of_hasDerivAt (hl.per hx) (hc x hx) (fun t => dTheta_slice (hd x hx t))

omit hw in
lemma slow (h : ∀ {x : Hy X4}, Here w x → CJ w.scale.sub (A x) m x) :
    Moving w A m (fun z => m z.1) where
  lulls := .of_forall (fun _ _ => .of_forall fun _ _ _ _ => rfl)
  jet hx θ := (h hx).fast θ
  mean := .of_forall (fun x _ => circleMean_const (m x))

end Moving

/-! ## Passing traces to negligible accuracy -/

lemma negl {σ : Scale} {x : Hy ℝ} (h : ∀ n : ℕ, x ≲[σ.sub] σ.a ^ n) :
    x ≺[σ.poly] 1 := by
  rw [σ.negl_iff]
  intro n
  have b : σ.K^n ≐[σ.sub] (σ.a^(4*n))⁻¹ := by
    simp only [pow_mul]
    constructor <;> exact .of_ev_eq (σ.a_pow.mono fun h => by rw [h, inv_pow, inv_inv])
  generalize hm : 4*n = m at b
  have c := h (m+1)
  simp only [pow_succ] at c
  ugrow [c, b, σ.a_sub, σ.a_pos]

lemma tape {f : Hy Fabric} (h : ∀ n, Charge w (w.scale.a ^ evenUp n) f) :
    CdNegl w.site.K f := by
  intro k
  obtain ⟨s, g⟩ := Plateau.diag (fun n => (Plateau.ev (fun z => cdGauge k f z)).and
    (Plateau.ev (fun z => |z| ≤ |w.scale.a ^ n|))) (fun n => by
      obtain ⟨s, hs, b⟩ := h (n+1) k
      refine ⟨s, fun m hm => ⟨hs, ?_⟩⟩
      have c := b.trans (pow_bound _ (show m+1 ≤ evenUp (n+1) by unfold evenUp; omega))
      simp only [pow_succ] at c
      ugrow [c, w.scale.a_sub, w.scale.a_pos])
  exact ⟨s, (g 0).1, Or.inr (negl (σ := w.scale) fun n => .of_abs_le (g n).2)⟩

lemma angle_gain {b : Budget} {f : Hy RollCmd} (hx : Ev (x ≠ 0))
    (h : ∀ θ : Hy ℝ, ‖f (x, θ)‖ ≺[b] 1)
    (j : ∀ θ : Hy ℝ, CJfast b 1 f x θ) (t : Hy ℝ) :
    ‖dTheta f (x, t)‖ ≺[b] 1 := by
  let g : Hy (ℝ → X4) := fun θ => f (x, θ)
  have s (y : Hy ℝ) : SmoothJetAt b 1 g y := by
    have q : SmoothJetAt b 1 (fun θ : ℝ => (dir x, θ) - (dir x, y)) y := by
      simp only [Prod.mk_sub_mk, sub_self]
      simp only [sub_eq_neg_add]
      exact .prodMk .zero (.comp_add_left (-y) (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero)))
    simpa only [g, rad_smul_dir] using (j y).comp_centered (f := fun θ => (dir x, θ)) q
  have c : InterpCone b (fun z => Ev (z ∈ Set.univ)) t 1 :=
    InterpCone.halo.mono fun _ _ => .of_forall (Set.mem_univ _)
  have i : jnorm 1 g t ≺₀[b] 1 :=
    c.jnorm_little (.const 2) (fun θ _ => .inr (h θ)) (fun θ _ => (s θ).jet _) (.of_forall (by intro; decide))
  have i' : jnorm 1 g t ≺[b] 1 := by ugrow [i]
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) i'
  filter_upwards [(j t).cd hx] with _ h
  rw [← (dTheta_slice (h.differentiableAt (by decide))).deriv, norm_deriv_eq_norm_fderiv]
  exact (norm_le_jnorm 0 ..).trans jnorm_fderiv_le

/-! ## Films and the halo -/

structure Sun (w : Theater) (Γ : Hy WaveFn) : Prop extends Booth w where
  window : Ev (Window w.site)
  beam : Ev (w.site.beam 10 ⊆ w.site.aperture)
  lantern : Wave w .run 1 (fun _ => Γ)

namespace Sun

variable {Γ : Hy WaveFn} (hw : Sun w Γ)
include hw

section

variable {r : Ask} {v : Hy (Duo Film)} (h : Level w r Γ v)
include h

lemma sees (i : Bool) : Ev (Sees w.site (v i)) := by
  filter_upwards [h.g.sm, h.p.sm, h.roll.sm, h.β.sm, h.j.sm, hw.subset]
    with _ g p v b j X y hy t
  have e := X hy
  exact ⟨g y hy e i, p y hy e i, v y hy e i t, b y e e i, j y e e i⟩

lemma lulls (i : Bool) : Ev (Lulls w.site (v i).v) := by
  filter_upwards [hw.open_ext, hw.beam, h.periodic, h.roll.lane 10 (by norm_num)]
    with _ o b p l x hx
  by_cases e : x ∈ w.site.aperture
  · filter_upwards [o.eventually_mem hx] with y hy r hr
    obtain rfl := hr.resolve_right (not_not.mpr e)
    exact (p y hy i).1
  · filter_upwards [l x hx (fun z => e (b z))] with _ g _ _ t
    rw [g i, g i]

lemma waves (i : Bool) : Moving w (w.site.weight r.z) 0 (v i).v where
  lulls := hw.lulls h i
  jet hx θ := h.roll.jets i _ θ hx
  mean := h.periodic.mono fun p x hx => (p x hx i).2

/-- In particular, the linearized input to the fiber has slow jets. -/
lemma bounded (hr : UnitTwist r) (hx : Here w x) (i : Bool) (θ : Hy ℝ) :
    CJfast w.scale.sub 1 (front 0 (v i)) x θ :=
  (cj_front (hw.nz hx) (h.g.jets i x hx) (h.p.jets i x hx) (h.roll.jets i x θ hx)
    (h.β.jets i x (hw.nz hx))).mono hr.le_one

end

variable {u : Hy Film} (hu : Level w .run Γ (fun _ => u))
include hu

local notation "a" => w.scale.a
local notation "b" => w.scale.sub
local notation "K" => w.site.K

lemma amplitude (hx : Here w x) (θ : Hy ℝ) : CJfast b a u.v x θ := by
  have l := (hw.lantern.jets false x θ hx).mono unit_run.le_one
  have k : CJfast b a (fun z => a • Γ z) x θ :=
    ((JAt.const (c := a) (A := a) (by ugrow [])).smul l).mono (by ugrow [])
  have d : CJfast b a (fun z => u.v z - a • Γ z) x θ :=
    (hu.nonlinear (by decide) false x θ hx).mono (by ugrow [unit_run.one w x, w.scale.a_sub])
  exact (d.add k).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

local notation "F" => front K⁻¹ u
local notation "D" => base w.site
local notation "R" => reel w.site K⁻¹ u

lemma focused (hx : Here w x) (θ : Hy ℝ) : CJfast b a F x θ := by
  have s : a ^ (if Ask.run.linear then 4 else 2 : ℕ) * w.site.weight Ask.run.z x ≲[b] a := by
    change a ^ 2 * _ ≲[b] _
    ugrow [unit_run.one w x, w.scale.a_sub]
  have f := cj_front (hw.nz hx) ((hu.slow.g false x hx).mono s) ((hu.slow.p false x hx).mono s)
    (hw.amplitude hu hx θ) ((hu.slow.β false x (hw.nz hx)).mono s)
  exact ((JAt.const (c := K⁻¹) (A := a)
    (by change ‖w.scale.K⁻¹‖ ≲[b] a; ugrow [w.scale.a_pow, w.scale.a_sub])).prodMk f.fst.snd).prodMk f.snd

lemma small (hx : Here w x) (θ : Hy ℝ) : ‖F (x, θ)‖ ≺[b] 1 :=
  (hw.focused hu hx θ).value.trans_strict w.scale.a_sub

variable [Bank.API]

lemma sharp (hx : Here w x) (θ : Hy ℝ) : Ev (Fiber.Good (D x) (F (x, θ))) := by
  have h := hw.gentle hx
  obtain ⟨d, hn, hd⟩ := h.ref
  have near := hn.prod (h.reduced (hw.small hu hx θ))
  refine (near.ev (.const (uncurry Fiber.Good))
    (hd.mono fun hd => isOpen_good.eventually_mem (good_zero hd))).mono ?_
  intro _ hg
  rw [uncurry_apply_pair, Fiber.Good, reduce, jet_slow] at hg
  exact hg

omit [Bank.API] in
lemma paired (hx : Here w x) (θ : Hy ℝ) :
    CJfast b 1 (fun z => (D z.1, F z)) x θ :=
  ((hw.cj hx).fast θ).prodMk ((hw.focused hu hx θ).mono w.scale.a_sub.bound)

lemma halo (hx : Here w x) (θ : Hy ℝ) :
    SmoothJetAt b 1 (uncurry constraint) (D (rad x • dir x), F (rad x • dir x, θ)) := by
  simp only [rad_smul_dir]
  exact (hw.gentle hx).halo (hw.small hu hx θ)

lemma moving : Moving w 1 (tone w.site u) R where
  lulls := (hw.lulls hu false).mono fun h =>
    (h.front _).map (fun x => constraint (D x))
  jet hx θ := (hw.paired hu hx θ).comp_left (hw.halo hu hx θ)
  mean := .of_forall fun _ _ => rfl

lemma lit : Ev (∀ x ∈ w.site.exterior, ∀ θ, Fiber.Good (D x) (F (x, θ))) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_forall.mpr fun θ => hw.sharp hu hx θ

section

variable {j : Job} {v : Hy (Duo Film)}
  (hv : Level w (.reply j) Γ v)
  (hz : UnitTwist (.reply j)) (i : Bool)
include hv hz

local notation "cue" => Ask.cue (Ask.reply j)
local notation "P" => play w.site cue K⁻¹ u (v i)

lemma active : Moving w 1 (still P) P where
  lulls := ((hw.lulls hu false).and (hw.lulls hv i)).mono fun ⟨h, g⟩ =>
    (h.front _).pair (g.front _) (fun x f l => fderiv ℝ (constraint (D x)) f l)
  mean := .of_forall fun _ _ => rfl
  jet {x} hx θ := by
    have j := ((hw.paired hu hx θ).comp_left (hw.halo hu hx θ).fderiv).clm_apply
      (.prodMk .zero (hw.bounded hv hz hx i θ))
    refine (j.mono (.of_ev_eq (.of_forall (mul_one _)))).congr ?_
    filter_upwards [hw.lit hu, hw.nbhd hx] with _ h g
    filter_upwards [continuousAt_fst.eventually ((blow x).eventually g)] with z hz
    exact partial_eq ((h _ hz _).cd.differentiableAt (by decide)) _

local notation "shift" => (fun x => K * Film.p (v i) x)
local notation "C" => over P shift (dTheta R)

/- Frequency-scale phase shift; this still has slow jets. -/

omit hu hw [Bank.API] in
lemma sweep (hx : Here w x) : CJ b 1 shift x := by
  have p := hv.slow.p i x hx
  refine ((JAt.const (A := K) (c := K) (by ugrow [])).mul p).mono ?_
  exact .of_ev_eq (((hz.one w x).and (w.scale.K_pos.and w.scale.a_pow)).mono fun ⟨e, h, g⟩ => by
    change w.scale.K * (a ^ 4 * _) = 1
    rw [e, mul_one, g, mul_inv_cancel₀ h.ne'])

lemma shifted : Moving w 1 (still P) C :=
  (hw.active hu hv hz i).over hw.toBooth ((hw.moving hu).roll hw.toBooth)
    («D» := 1) (sweep hv hz i) (fun _ => .of_ev_eq (.of_forall (one_mul _)))

variable {g h : Hy Fabric}
    (eg : Ev (Set.EqOn g (picture w.site u) w.site.exterior))
    (eh : Ev (Set.EqOn h (w.site.mint.dMetric (cam w.site u) (dcam w.site u (v i))) w.site.exterior))
include eg eh

lemma reveal : Display w u 1 (reply w.site g h (v i)) (still P) C := by
  refine (hw.shifted hu hv hz i).display hw.toBooth (ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_)
  let t : Hy ℝ := Optic.angle w.site u x
  have hn := hw.nz hx
  filter_upwards [hw.window, hw.sees hu false, hw.sees hv i, hx, eg, eh, hw.sharp hu hx t,
    (hw.focused hu hx t).cd hn, (hw.bounded hv hz hx i t).cd hn, (hw.moving hu).da hw.toBooth]
    with _ hs su sv hx eg eh good cu cv dc
  exact reply_eval hs su sv hx eg eh good cue rfl (cu.differentiableAt (by decide))
    (cv.differentiableAt (by decide)) (dc x hx _)

lemma shifted_negative
    (r : ∀ n, Rim.Rate w (.reply j) n u v)
    (t : ∀ x : Hy X4, Ev (x ∈ Cue.brim cue) → ∀ θ : Hy ℝ,
      ‖R (x, θ)‖ ≺[w.scale.poly] 1) :
    Negative w (.reply j) u (v i).j (reply w.site g h (v i)) (still P) C where
  toDisplay := hw.reveal hu hv hz i eg eh
  tape := tape (w := w) fun n => (r n).sensor i
  trace_mean hx := negl fun n => (r n).slow i _ hx
  trace {x} hx θ := by
    have here : Here w x := (hw.access.and hx).mono fun ⟨h, hx⟩ => h.brim _ hx
    have p := negl fun n => (r n).full i x θ hx
    have q := angle_gain (hw.nz here) (t x hx)
      (fun θ => ((hw.moving hu).jet here θ).mono_budget w.scale.sub_le) θ
    have s := (sweep hv hz i here).value.mono w.scale.sub_le
    refine p.norm_add ?_
    simp only [norm_smul]
    ugrow [s, q]

end

lemma negative {g : Hy Fabric} (eg : Ev (Set.EqOn g (picture w.site u) w.site.exterior))
    (r : ∀ n, Rim.Rate w .run n 0 (fun _ => u)) :
    Negative w .run u u.j (actual w.site g u) (tone w.site u) R where
  toDisplay := by
    refine (hw.moving hu).display hw.toBooth ?_
    filter_upwards [hw.window, hw.sees hu false, eg] with _ hs su eg _ hx
    exact actual_eval hs su hx eg
  tape := tape (w := w) fun n => (r n).sensor false
  trace hx θ := negl fun n => (r n).full false _ θ hx
  trace_mean hx := negl fun n => (r n).slow false _ hx

omit [Bank.API] in
lemma pin {j : Job} {v : Hy (Duo Film)} (hv : Level w (.reply j) Γ v) (i : Bool)
    {h : Hy Fabric} (eh : Ev (Set.EqOn h (dcam w.site u (v i)) w.site.exterior)) :
    ∃ c : Hy WaveFn, Display w u (w.site.weight j.z) h (v i).g c := by
  let A : Hy (X4 → ℝ) := w.site.weight (Ask.reply j).z
  have m := Moving.slow (A := A) (m := fun x => (v i).g x) (fun {_} => hv.g.jets i _)
  have p : ‖K⁻¹‖ ≲[b] 1 := by
    change ‖w.scale.K⁻¹‖ ≲[b] 1
    ugrow [w.scale.K_sub]
  have q := m.over hw.toBooth (hw.waves hv i) («D» := 1) (p := fun _ => K⁻¹)
    (fun _ => .const p) (fun _ => .of_ev_eq (.of_forall (one_mul _)))
  have r := q.over hw.toBooth ((hw.waves hu false).roll hw.toBooth) («D» := A) (p := (v i).p)
    (fun {_} => hv.p.jets i _) (fun x => .of_ev_eq ((unit_run.one w x).mono fun e => by rw [e, mul_one]))
  exact ⟨_, r.display hw.toBooth (eh.mono fun e _ hx => e hx)⟩

end Sun

/-! ## Assembly -/

variable [Bank.API] [House.WeatherAPI] [Bank.SafeAPI] [SightAPI] [Light.API]

lemma sun {d : Hy Games.Gain} (h : Proper w .run d) :
    Sun w (w.site.lantern d) := by
  have t := (stage h.online).toBooth
  refine ⟨t, ?_, h.online.sighted.mono fun s => s.beam_aperture le_rfl,
    (Light.API.leading h.online h.limited).wave⟩
  have a : Ev (∀ x ∈ w.site.exterior, Cd w.site.carrier x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.online.carrier_cj hx).cd (t.nz hx)
  have b : Ev (∀ x ∈ w.site.exterior, Cd w.site.mint.cell x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      ((t.cj hx).cd (t.nz hx)).mono fun hd => hd.fst.fst
  filter_upwards [t.access, w.scale.K_pos, a, b] with _ s k a b
  exact ⟨s.toClear, k.ne', a _, b _⟩

public lemma makeProjection : ProjectionAPI where
  negative h := (sun h.proper).negative (h.rate 0).level h.image
    (fun n => (h.rate n).rim (by decide))
  free j _ i _ h valid off r e t := ⟨_, _, (sun h.proper).shifted_negative
    (h.rate 0).level (r 0).level ((valid.ctrl off).mono fun v => v.1)
    i h.image e (fun n => (r n).rim off) t⟩
  pin _ _ i _ h _ _ r e := (sun h.proper).pin (h.rate 0).level (r 0).level i e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rim.Projection.makeProjection

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Projection
