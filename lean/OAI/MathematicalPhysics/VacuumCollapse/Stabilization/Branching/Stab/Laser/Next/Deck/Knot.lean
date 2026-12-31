module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Tackle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Knot

/-!
# Concrete coefficients in the model WKB system

Rigs the deck with the coefficients induced by our reduced system
and obtains their weighted estimates. The wave linearization includes
effects through cables, while the coefficients in transport are local
(computed at the background and the capped phase jet). These local
coefficients are homogeneous of degree at most two in the phase jet,
so can be estimated by scaling at a point.

We verify the `Rigged` hypothesis of `Model` with these choices.

We then make the calculations on jet space that will enter `Rigging`:
see `price` for the actual nonlinear WKB expressions read as a map
on jets, `price_derivative` for agreement of the linearization
with our concrete model, and `units_price` for the scaling law.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open EAlg.Reduced (Param)
open ContinuousLinearMap Filter
open scoped ContDiff

variable {d : Deck} {q b k j : ℕ} {flag : Prop} {A : Set Sp} {a : Hy ℝ}
variable {S : Hy Screen} {s : Screen} {r : Scale}

open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

theorem order : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

abbrev T := Ten ℝ
abbrev StateJet := Param × Jet2 T
abbrev TicketJet := QForm.Args Param SymIx

-- Instance shortcuts on some of the larger jet spaces.

namespace Quick

@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup T := by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ T := by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup Param := by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ Param := by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup TicketJet := by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ TicketJet := by infer_instance
end Quick
open scoped Quick

/-! ## Regular coefficients

A bookkeeping device for the periodic coefficients in our model.
-/

section
open SmoothBranching.Ultra.Extensions
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Fixed (d : Deck) (k : ℕ) (f : Sp → E) : Prop where
  per : Function.Periodic f d.jump
  cd : ∀ x ∈ closure d.active, ContDiffAt ℝ k f x

variable {f : Sp → E} {g : Sp → F}

theorem Fixed.voice (hf : Fixed d k f) (hd : d.Firm q b) :
    Voice flag d.active d.jump k 1 f :=
  ⟨(hd.folds_active.bound hf.per hf.cd).restrict subset_closure,
    fun _ => .of_forall (fun _ _ => hf.per _)⟩

theorem Fixed.prod (hf : Fixed d k f) (hg : Fixed d k g) :
    Fixed d k (fun x => (f x, g x)) :=
  ⟨fun x => Prod.ext (hf.per x) (hg.per x), fun x hx => (hf.cd x hx).prodMk (hg.cd x hx)⟩

theorem Fixed.comp (hf : Fixed d k f) {H : E → F}
    (hc : ∀ x ∈ closure d.active, ContDiffAt ℝ k H (f x)) :
    Fixed d k (H ∘ f) :=
  ⟨hf.per.comp H, fun x hx => (hc x hx).comp x (hf.cd x hx)⟩

theorem Fixed.near (hf : Fixed d k f) (hd : d.Firm q b)
    {x : Hy Sp} (hx : Ev (x ∈ d.active)) :
    ∃ y ∈ closure d.active, Near (𝓝 (f y)) (f x) := by
  have hc := hd.folds_active.image hf.per
    (fun x hx => (hf.cd x hx).continuousAt.continuousWithinAt)
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hc.exists_near
    (hx.mono fun h => mem_image_of_mem _ (subset_closure h))
  exact ⟨y, hy, he⟩

end

variable (hd : d.Firm q b)

include hd in
theorem fixed_base (hk : k < q) : Fixed d k d.u.uncurry :=
  ⟨jump_periodic hd.base_per, fun x _ => hd.cd_base hk x⟩

include hd in
theorem fixed_jet (hk : k + 2 < q) : Fixed d k (WJ.j2 d.u.uncurry) where
  per :=
    let h : Shifts univ d.jump d.u.uncurry := fun _ _ => jump_periodic hd.base_per _
    fun x => h.j2 isOpen_univ x trivial
  cd x _ := reads_j2.cd (by exact_mod_cast hd.cd_base hk x)

abbrev cov (s : Screen) := jCov s.φ
abbrev dryAir (d : Deck) := (d.env d.ξ d.u).uncurry

include hd in
theorem fixed_air [CableAPI] (hk : k < q) : Fixed d k (dryAir d) where
  per := jump_periodic (hd.cable.env_per hd.valid fun _ _ => jump_periodic hd.base_per _)
  cd _ _ :=
    (hd.cable.env_profile _ _).cd.contDiffAt.of_le (by
      have le : k ≤ b - 1 := Nat.le_sub_one_of_lt (hk.trans_le hd.levels)
      exact_mod_cast le)

def head (d : Deck) (x : Sp) : StateJet := (dryAir d x, WJ.j2 d.u.uncurry x)

include hd in
theorem fixed_head [CableAPI] (hk : k + 2 < q) : Fixed d k (head d) :=
  (fixed_air hd (by omega)).prod (fixed_jet hd hk)

/-! ## Wave -/

abbrev Switch := Dial × TenField

open Classical in
/-- Formal linearization of the environment; on the collar
this is zero even off the regularity domain. -/
def airSlope (d : Deck) : Switch →ₗ[ℝ] (Sp → Param) :=
  .pi fun x => if x ∈ d.collar then 0 else
    total (fun s => d.Senses (Ground.curry s.2)) (fun s => (d.de d.u (Ground.curry s.2) s.1).uncurry x)

theorem airSlope_collar {x} (hx : x ∈ d.collar) (s) : airSlope d s x = 0 := by
  unfold airSlope
  rw [LinearMap.pi_apply, ite_eq_left hx]
  rfl

include hd in
theorem base_small : JB d.active 1 1 d.u.uncurry :=
  ((fixed_base hd (lt_of_lt_of_le (by decide) hd.large)).voice hd (flag := True)).jb

include hd in
theorem airSlope_eq [CableAPI] {f} (hf : d.Senses (Ground.curry f)) (η) :
    airSlope d (η, f) = (d.de d.u (Ground.curry f) η).uncurry := by
  have hu : d.Senses d.u := fun x _ => by
    simpa using hd.cd_base (show 1 < q from lt_of_lt_of_le (by decide) hd.large) x
  funext x
  by_cases hx : x ∈ d.collar
  · rw [airSlope_collar hx,
      hd.cable.de_collar _ _ _ (mem_cube.mpr (Walk.narrow hd.radius hx.1.1).le) (.inr hx.2)]
  unfold airSlope
  rw [LinearMap.pi_apply, ite_eq_right hx]
  refine total_eq ?_ ?_ hf
  · exact fun _ _ h k =>
      ⟨fun x hx => (h x hx).add (k x hx), congrArg (·.uncurry x) (hd.cable.de_add hu h k _ _)⟩
  · exact fun r _ h =>
      ⟨fun x hx => (h x hx).const_smul r, congrArg (·.uncurry x) (hd.cable.de_smul _ _ _ r)⟩

theorem quiet_of_jb {f : Hy State} (h : JB d.active j a f.uncurry) :
    d.Quiet a f :=
  .inl fun _ hx => h.val hx

theorem senses_of_jb {f : Hy State} (h : JB d.active 1 a f.uncurry) :
    Ev (d.Senses f) := by
  simpa [Senses] using h.cd

include hd in
theorem air_voice [CableAPI] (ha : d.Boxed A) (hk : k < q) {f : Hy TenField}
    (hf : Voice flag A d.jump 1 a f) {η : Hy Dial}
    (cost : η ≲g[slotsGauge] a) (valid : flag → Ev (d.setup.Valid d.P η)) :
    Voice flag A d.jump k a (airSlope d (η, f)) := by
  rcases ha with rfl|rfl
  · have h : JB d.active 1 a (Ground.curry f).uncurry := by simpa using hf.jb
    have he : Ev (airSlope d (η, f) = (d.de d.u (Ground.curry f) η).uncurry) :=
      (senses_of_jb h).mono fun h => airSlope_eq hd h _
    refine ⟨?_, fun p => ?_⟩
    · have hb := hd.cable.de_jb (base_small hd) (senses_of_jb h) (quiet_of_jb h) cost
      exact ((hb.restrict (subset_univ _)).lower
        (Nat.le_sub_one_of_lt (hk.trans_le hd.levels))).congr (he.mono (·.symm))
    · filter_upwards [he, valid p, hf.echo p] with _ he hv hs
      rw [he]
      exact fun x _ => jump_periodic (hd.cable.de_per hv
        (fun _ _ => jump_periodic hd.base_per _) (by simpa using hs)) x
  · exact ⟨JB.zero.eqOn hd.open_collar (.of_forall (fun hx => (airSlope_collar hx _).symm)),
      fun _ => .of_forall (fun x hx =>
        (airSlope_collar ((hd.jump_collar x).mpr hx) _).trans (airSlope_collar hx _).symm)⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def touch : (Sp → E) →ₗ[ℝ] (Sp → Jet2 E) :=
  .pi fun x => total (ContDiffAt ℝ 2 · x) (fun f => WJ.j2 f x)

theorem touch_eq {f : Sp → E} {x} (hf : ContDiffAt ℝ 2 f x) : touch f x = WJ.j2 f x := by
  rw [touch, LinearMap.pi_apply]
  refine total_eq ?_ ?_ hf
  · exact fun _ _ h k => ⟨h.add k, reads_j2.add h k⟩
  · exact fun r _ h => ⟨h.const_smul r, reads_j2.smul h r⟩

theorem touch_congr {f g : Sp → E} {x} (he : f =ᶠ[𝓝 x] g) : touch f x = touch g x := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  have h : f - g =ᶠ[𝓝 x] 0 := he.mono fun _ => sub_eq_zero.mpr
  have hc : ContDiffAt ℝ 2 (f-g) x := contDiffAt_const.congr_of_eventuallyEq h
  rw [touch_eq hc, j2_congr h, reads_j2.zero]

theorem touch_voice {f : Hy (Sp → E)} (hf : Voice flag A d.jump (k+2) a f)
    (ho : IsOpen A) (hm : MapsTo (· + d.jump) A A) :
    Voice flag A d.jump k a (touch f) := by
  have he : Ev (EqOn (WJ.j2 f) (touch f) A) :=
    hf.jb.cd.mono fun h _ hx => (touch_eq
      ((h _ hx).of_le (by exact_mod_cast Nat.le_add_left 2 k))).symm
  exact ⟨(hf.jb.read reads_j2).eqOn ho he, fun p => filter_all _i =>
    ((¡(hf.echo p)).j2 ho).congr ¡he hm⟩

end

/-- The coefficient acting on slow state and environment jets
(for environment, only on the value). -/
def press (d : Deck) (x : Sp) :=
  fderiv ℝ (clip d.γ).form.resid (head d x)

include hd in
theorem fixed_press [CableAPI] [ClipAPI] (hk : k + 2 < q) : Fixed d k (press d) :=
  (fixed_head hd hk).comp fun _ _ =>
    ((ClipAPI.resid_cd d.γ).fderiv_right (by rw [← Nat.cast_succ]; exact order)).contDiffAt

def wave (d : Deck) : Switch →ₗ[ℝ] TenField where
  toFun s x := press d x (airSlope d s x, touch s.2 x)
  map_add' _ _ := by
    funext x; rw [map_add, Prod.snd_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, ← map_add]; rfl
  map_smul' _ _ := by
    funext x; rw [map_smul, Prod.smul_snd, map_smul, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, ← map_smul]; rfl

theorem wave_at (s x) : wave d s x = press d x (airSlope d s x, touch s.2 x) := rfl

include hd in
theorem wave_row {f g} (h : EqOn f g d.row) :
    EqOn (wave d (0, f)) (wave d (0, g)) d.row := by
  intro x hx
  have he := touch_congr (h.eventuallyEq_of_mem (hd.open_row.mem_nhds hx))
  rw [wave_at, wave_at, airSlope_collar (d.row_collar hx), airSlope_collar (d.row_collar hx)]
  exact congrArg _ (Prod.ext rfl he)

theorem dF_uncurry (d : Deck) (v η x) :
    (d.dF d.ξ d.u v η).uncurry x =
      press d x ((d.de d.u v η).uncurry x, WJ.j2 v.uncurry x) := by
  unfold press head
  rw [← uncurry_j2, ← uncurry_j2]
  rfl

include hd in
theorem wave_eq [CableAPI] {f η} (hf : ∀ x ∈ d.active, ContDiffAt ℝ 2 f x) :
    EqOn (wave d (η, f)) (d.dF d.ξ d.u (Ground.curry f) η).uncurry d.active := by
  have hc : d.Senses (Ground.curry f) := by
    unfold Senses
    rw [uncurry_curry]
    exact fun x hx => (hf x hx).of_le (by decide)
  intro x hx
  rw [wave_at, airSlope_eq hd hc, dF_uncurry, uncurry_curry, ← touch_eq (hf x hx)]

include hd in
theorem wave_voice [CableAPI] [ClipAPI] (ha : d.Boxed A) (hk : k + 2 < q)
    {f : Hy TenField} (hf : Voice flag A d.jump (k+2) a f)
    {η : Hy Dial} (cost : η ≲g[slotsGauge] a) (valid : flag → Ev (d.setup.Valid d.P η)) :
    Voice flag A d.jump k a (wave d (η, f)) := by
  have hm : MapsTo (· + d.jump) A A := by
    rcases ha with rfl|rfl
    exact fun _ => (hd.jump_active _).mpr
    exact fun _ => (hd.jump_collar _).mpr
  have h := air_voice hd ha (show k < q by omega) (hf.lower (by omega)) cost valid
  have e := touch_voice hf (hd.open_box ha) hm
  exact (Signal.clm (R := fun _ => a) (((fixed_press hd hk).voice hd).restrict ha.subset)
    ⟨h.jb.prod e.jb, fun p => filter_all _i => (¡(h.echo p)).prod ¡(e.echo p)⟩).mono (by ugrow [])

/-! ## Transport coefficients -/

def symbol (w : T × Sp) : ℝ := symb (Reduced.psym w.1) w.2

theorem symbol_cd {w} (hw : Reduced.Good w.1) :
    ContDiffAt ℝ ∞ symbol w :=
  cd_symb (Reduced.psym_cd contDiffAt_fst hw) contDiffAt_snd

theorem symb_dot (a : Mat 4 4) (v : Sp) : symb a v = v ⬝ᵥ (a *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, symb, boxJet, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem symb_scale (a : Mat 4 4) (t : ℝ) (v : Sp) : symb a (t • v) = t ^ 2 • symb a v := by
  rw [symb_dot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, ← symb_dot, smul_smul, pow_two]

def spark (u : T) (v : Sp) : T →L[ℝ] ℝ :=
  (fderiv ℝ symbol (u,v)).comp (.inl ..)

theorem spark_scale {u : T} (h : Reduced.Good u) (t : ℝ) (v : Sp) :
    spark u (t • v) = t ^ 2 • spark u v := by
  have der (w : Sp) : HasFDerivAt (fun x => symbol (x, w)) (spark u w) u :=
    ((symbol_cd (w := (u,w)) h).differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (x,w)) _
      ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..))
  apply (der (t • v)).unique
  simp only [symbol, symb_scale]
  exact (der v).const_smul (t^2)

def rig (d : Deck) : Rig := ⟨wave d, fun s x => spark (d.u.uncurry x) (cov s x).1⟩

/-- The LC coefficients at the reference state, in deck coordinates. -/
abbrev lcAt (d : Deck) := (d.lc d.ξ d.u).uncurry

theorem lc_eq (d : Deck) (x : Sp) :
    lcAt d x = (clip d.γ).form.lin (head d x) := by
  unfold head
  rw [← uncurry_j2]
  rfl

include hd in
theorem fixed_lc [CableAPI] [ClipAPI] (hk : k + 2 < q) : Fixed d k (lcAt d) := by
  rw [funext (lc_eq d)]
  exact (fixed_head hd hk).comp fun _ _ => ((ClipAPI.lin_cd d.γ).of_le order).contDiffAt

include hd in
theorem crew [CableAPI] [ClipAPI] [ScreenAPI] (r : Scale) :
    ∃ S : Hy Screen, d.Crew r S q b := by
  have : 10 ≤ q := le_trans (by decide) hd.large
  have h := fixed_lc hd (k := q-4) (by omega)
  obtain ⟨S, e⟩ := ScreenAPI.setup r hd h.per h.cd
  exact ⟨S, hd, e⟩

section
open SmoothBranching.Extensions
variable (c : d.Crew r S q b)
include c

theorem calm_cost (hk : k < q) : Weight S d.active k 1 (d.calm S).2 :=
  ⟨((fixed_base c.toFirm hk).voice c.toFirm (flag := True)).jb, .zero,
    (c.screen.phase_cost.lower hk.le).reprice fun _ hx => by
      unfold Screen.pw
      ugrow [(c.bank _ hx).mild]⟩

theorem cov_cost (hk : k + 2 < q) : Quote d.active k S.w (cov S) :=
  fun x hx => reads_jCov.jetAt (((c.screen.phase_cost x hx).less hk.le).relax (by ugrow []))

/-- Scaling principle, normalizing the phase jet at the test point
with a constant factor. -/
private theorem homogeneous {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sp → E} (hk : k+2 < q) (hf : Fixed d k f)
    (H : E × Cov → F) (n : ℕ)
    (cd : ∀ x ∈ closure d.active, ∀ v, ContDiffAt ℝ k H (f x, v))
    (scale : ∀ x ∈ closure d.active, ∀ v t, H (f x, t • v) = (t:ℝ)^n • H (f x, v)) :
    Signal flag d.active d.jump k (fun x => S.w x ^ n) (fun x => H (f x, cov S x)) := by
  refine ⟨?_, fun _ => c.screen.matches'.mono fun m => ?_⟩
  swap
  · have h : Shifts d.active d.jump S.φ := fun _ _ => m.periodic _
    exact fun x hx => congrArg H (Prod.ext (hf.per x) (h.jCov c.open_active x hx))

  intro x hx
  obtain ⟨y, hy, he⟩ := hf.near c.toFirm hx
  have hf' : Appears k f x (f y) := ⟨(hf.voice c.toFirm (flag := True)).cost _ hx, he⟩
  have mild := (c.bank _ hx).mild
  have t : AtCost k 1 (fun z => (S.w x)⁻¹ • cov S z) x :=
    ((cov_cost c hk x hx).const_smul .rfl).relax (by ugrow [mild])
  obtain ⟨_, h⟩ := Appears.of_bound t
  have u := ((hf'.prod h).comp (cd y hy _)).jet.const_smul (.refl (S.w x ^ n))
  simp only [mul_one] at u
  apply u.congr
  filter_upwards [hx, mild] with _ hx hm
  filter_upwards [c.open_active.eventually_mem hx] with z hz
  simp only [Function.comp_apply]
  rw [← scale z (subset_closure hz), smul_inv_smul₀ (zero_lt_one.trans_le hm).ne']

theorem ray (hk : k+2 < q) : Signal flag d.active d.jump k S.w (S.ray d) := by
  have hf : Fixed d k d.baseA :=
    (fixed_base c.toFirm (by omega)).comp fun _ hx => Reduced.psym_cd contDiffAt_id (c.good hx)
  have h := homogeneous c (flag := flag) hk hf (fun z => z.1 *ᵥ z.2.1) 1
    (fun _ _ _ => (contDiff_fst.matrix_mulVec contDiff_snd.fst).contDiffAt)
    (fun x _ v t => by simpa only [pow_one] using! Matrix.mulVec_smul (d.baseA x) t v.1)
  simpa only [pow_one] using! h

omit c in
private theorem potential_scale (l : LC SymIx ℝ) (v : Cov) (t : ℝ) :
    Screen.half (l.phasePot (t • v)) = t ^ 1 • Screen.half (l.phasePot v) := by
  simp only [pow_one, LC.phasePot, Prod.smul_fst, Prod.smul_snd, ← boxJetL_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [← Finset.smul_sum, ← smul_add, map_smul]

theorem potential [CableAPI] [ClipAPI] (hk : k+2 < q) :
    Signal flag d.active d.jump k S.w (S.potential d) := by
  have h := homogeneous c (flag := flag) hk (fixed_lc c.toFirm hk)
    (fun z => Screen.half (z.1.phasePot z.2)) 1
    (fun _ _ _ => (Screen.half.contDiff.comp LC.phasePot_cd).contDiffAt)
    (fun _ _ => potential_scale _)
  simpa only [pow_one] using! h

theorem tilt (hk : k+2 < q) : Signal flag d.active d.jump k S.pw' ((rig d).tilt S) :=
  homogeneous c hk (fixed_base c.toFirm (by omega)) (fun z => spark z.1 z.2.1) 2
    (fun x hx v =>
      let h := symbol_cd (w := (d.u.uncurry x, v.1)) (c.good hx)
      ((h.fderiv_right (by rw [← Nat.cast_succ]; exact order)).comp
        (_, v) (contDiffAt_fst.prodMk contDiffAt_snd.fst)).clm_comp contDiffAt_const)
    (fun _ hx v t => spark_scale (c.good hx) t v.1)

theorem rigged [CableAPI] [ClipAPI] : d.Rigged r S (rig d) q b where
  crew := c
  potential _ := potential c (by omega)
  ray _ := ray c (by omega)
  tilt _ := tilt c (by omega)
  wave hf := wave_eq c.toFirm hf
  wave_voice ha _ := wave_voice c.toFirm ha (by omega)
  hit_row h := wave_row c.toFirm h

end

/-!
## Rate of change of the WKB expression

We verify the pointwise identities: the concrete model system
is exactly the first variation of the deleted and eikonal expressions
at no fast field and zero wavelength, with parameters coming in
through environment variation (given by the linear response; we will
estimate actual environment differences separately). In particular
we identify the ray transport channel of the model.

We also verify scaling in the unit in which we measure the phase,
important for uniform estimates. We work directly on a jet space
including the phase jet.
-/

/-! ## The derivative of the deleted equation -/

theorem Dlin_diff {f : Carrier} {z} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (Dlin f) z ∧
    dTheta (Dlin f) z = fderiv ℝ (dTheta f) z := by
  have he : Dlin f =ᶠ[𝓝 z] fderiv ℝ f := (hf.eventually (by decide)).mono
    fun _ h => Dlin_eq (h.differentiableAt (by decide))
  have h := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  refine ⟨h.congr_of_eventuallyEq he, ?_⟩
  unfold dTheta
  rw [he.fderiv_eq]
  have hder : fderiv ℝ (dTheta f) z = (fderiv ℝ (fderiv ℝ f) z).flip (0, 1) := by
    unfold dTheta
    simpa using fderiv_clm_apply h (differentiableAt_const ((0, 1) : Pad))
  apply Eq.trans _ hder.symm
  exact DFunLike.ext _ _ fun v => hf.isSymmSndFDerivAt (by simp) (0,1) v

private theorem breeze_derivative {f : Carrier} {z} (hf : ContDiffAt ℝ 2 f z)
    (hb : DifferentiableAt ℝ (s.potential d) z.1) (hv : DifferentiableAt ℝ (s.ray d) z.1) :
    twirl (d.breeze s f) z = (-2 : ℝ) •
      (fderiv ℝ (dTheta f) z (s.ray d z.1, 0) + s.potential d z.1 (dTheta f z)) := by
  have h := Dlin_diff hf
  have df := hf.differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (d.breeze s f) z :=
    ((h.1.clm_apply ((hv.comp z differentiableAt_fst).prodMk (differentiableAt_const 0))).add
      ((hb.comp z differentiableAt_fst).clm_apply df)).const_smul (-2 : ℝ)
  rw [← h.2]
  exact (twirl_deriv hd).unique (((apply ℝ T (s.ray d z.1, 0)).hasFDerivAt.comp_hasDerivAt _
    (dTheta_slice h.1) |>.add ((s.potential d z.1).hasFDerivAt.comp_hasDerivAt _
      (dTheta_slice df))).const_smul _)

abbrev localWave (d : Deck) (x : Sp) := Reduced.form.lin (head d x)

private theorem transport_phase (f : Carrier) (z : Pad)
    (lc : lcAt d z.1 = localWave d z.1) :
    (localWave d z.1).transport (cov s z.1) (jFast f z).2.1 = (-2 : ℝ) •
      (fderiv ℝ (dTheta f) z (s.ray d z.1, 0) + s.potential d z.1 (dTheta f z)) := by
  have he : (localWave d z.1).vec (cov s z.1).1 = (-2 : ℝ) • s.ray d z.1 :=
    LC.vec_eq _ (Reduced.lin_a_sym _) _
  rw [LC.transport_eq_vec, he]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  have e : fderiv ℝ (dTheta f) z (s.ray d z.1, 0) = ∑ i, s.ray d z.1 i • (jFast f z).2.1.2 i :=
    clm_apply_eq_sum ((fderiv ℝ (dTheta f) z).comp (.inl ..)) (s.ray d z.1)
  have b : s.potential d z.1 (dTheta f z) =
      (2 : ℝ)⁻¹ • ((localWave d z.1).phasePot (cov s z.1) *ᵥ (jFast f z).2.1.1) := by
    rw [← lc]; rfl
  rw [← e, b, smul_add, smul_smul, neg_mul, mul_inv_cancel₀ (by norm_num), neg_one_smul,
    ← sub_eq_add_neg]

def Airy (d : Deck) (s : Screen) (x : Sp) :=
  DifferentiableAt ℝ (s.potential d) x ∧ DifferentiableAt ℝ (s.ray d) x

include hd in
theorem twist [ClipAPI] {f : Carrier} {z : Pad} (hz : z.1 ∈ closure d.active)
    (hv : Airy d s z.1) (hf : ContDiffAt ℝ 2 f z) :
    (localWave d z.1).transport (cov s z.1) (jFast f z).2.1 =
      twirl (d.breeze s f) z := by
  have lc := (lc_eq d z.1).trans (ClipAPI.lin_eq (z := head d z.1) (hd.safe _ hz))
  exact (transport_phase f z lc).trans (breeze_derivative hf hv.1 hv.2).symm

def still (d : Deck) (x : Sp) (v : Cov) : TicketJet := ((0, head d x), v, 0)
abbrev origin (d : Deck) (s : Screen) (x : Sp) := still d x (cov s x)

abbrev load (p : ℝ) (env : Sp → Param) (r : Rep) (z : Pad) : TicketJet :=
  ((p, env z.1, WJ.j2 r.g z.1), jCov r.φ z.1, jFast r.amp z)

abbrev velocity (d : Deck) (y : Cargo) :=
  load 0 (airSlope d (y.1, y.2.g)) y.2

include hd in
theorem smooth_head {x} (hx : x ∈ closure d.active) :
    Reduced.qform.Smooth ((head d x).1, (head d x).2.1.1) :=
  Reduced.qform_smooth (hd.good hx)

include hd in
theorem press_eq [ClipAPI] {x} (hx : x ∈ closure d.active) :
    press d x = fderiv ℝ Reduced.form.resid (head d x) :=
  (ClipAPI.resid_eq (z := head d x) (hd.safe _ hx)).fderiv_eq

include hd in
theorem del_derivative [ClipAPI] [Reduced.ReducedAPI]
    {y : Cargo} {z : Pad} (hz : z.1 ∈ closure d.active)
    (hv : Airy d s z.1) (hg : ContDiffAt ℝ 2 y.2.g z.1) (ha : ContDiffAt ℝ 2 y.2.amp z) :
    Reduced.qform.dDel (origin d s z.1) (velocity d y z) = (d.system s (rig d) y).1 z := by
  rw [origin, still, QForm.dDel_origin _ _ _ _ (smooth_head hd hz), Reduced.qform_one, ← press_eq hd hz]
  exact congrArg₂ (· + ·) (congrArg _ (Prod.ext rfl (touch_eq hg).symm)) (twist hd hz hv ha)

/-! ## Eikonal derivative -/

private theorem symb_add {a : Mat 4 4} (ha : a.IsSymm) (k v : Sp) (t : ℝ) :
    symb a (k + t • v) = symb a k + t * (2 * ((a *ᵥ k) ⬝ᵥ v) + t * symb a v) := by
  have h : k ⬝ᵥ a *ᵥ v = (a *ᵥ k) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, ha.eq]
  simp only [symb_dot, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h, dotProduct_comm v (a *ᵥ k)]
  ring

theorem partial_symbol {u} (hu : Reduced.Good u) (k v : Sp) :
    fderiv ℝ symbol (u, k) (0, v) = 2 * ((Reduced.psym u *ᵥ k) ⬝ᵥ v) := by
  have e : HasDerivAt (fun t : ℝ => (u, k + t • v)) (0, v) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const ((0,v) : T × Sp)).const_add (u,k)
    simpa only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using h
  refine (((symbol_cd (w := (u,k)) hu).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq _ e (by simp)).unique ?_
  unfold Function.comp symbol
  simp only [symb_add (Reduced.psym_sym _)]
  let a := Reduced.psym u
  have hi := hasDerivAt_id' (0 : ℝ)
  simpa using ((hi.mul ((hi.mul_const (symb a v)).const_add (2 * ((a *ᵥ k) ⬝ᵥ v)))).const_add
    (symb a k))

include hd in
theorem symbol_derivative {y : Cargo} {x} (hx : x ∈ closure d.active)
    (hf : DifferentiableAt ℝ y.2.φ x) :
    fderiv ℝ symbol (d.u.uncurry x, (cov s x).1) (y.2.g x, grad y.2.φ x) =
      (d.system s (rig d) y).2 x := by
  rw [show (y.2.g x, grad y.2.φ x) = ((0, grad y.2.φ x) + (y.2.g x, 0)) by simp,
    map_add, partial_symbol (hd.good hx)]
  have h : Dlin y.2.φ x (s.ray d x) = s.ray d x ⬝ᵥ grad y.2.φ x := by
    rw [Dlin_eq hf]
    exact fderiv_apply_eq_sum_pd ..
  exact congrArg₂ (· + ·) (congrArg (fun z : ℝ => 2 * z) h.symm) rfl

/-! ## Combined expression -/

def topJet : TicketJet →L[ℝ] T × Sp :=
  ((fst ..).comp ((fst ..).comp ((snd ..).comp ((snd ..).comp (fst ..))))).prod
    ((fst ..).comp ((fst ..).comp (snd ..)))

def price (w : TicketJet) : T × ℝ :=
  (Reduced.qform.Del w, symbol (topJet w))

include hd in
theorem price_cd {x v} (hx : x ∈ closure d.active) :
    ContDiffAt ℝ ∞ price (still d x v) :=
  (Reduced.qform.cd_Del_zero _ _ _ (smooth_head hd hx)).prodMk
    ((symbol_cd (hd.good hx)).comp _ topJet.contDiff.contDiffAt)

/-- Reading a defect on the padded domain. -/
abbrev pair (s : Defect) (z : Pad) := (s.1 z, s.2 z.1)

include hd in
/-- Main consistency identity. The jet variation includes the
formal environment response `airSlope`, i.e., only via the slow
field and dial. -/
theorem price_derivative [ClipAPI] [Reduced.ReducedAPI]
    {y : Cargo} {z : Pad} (hz : z.1 ∈ closure d.active)
    (hv : Airy d s z.1) (hg : ContDiffAt ℝ 2 y.2.g z.1) (ha : ContDiffAt ℝ 2 y.2.amp z)
    (hf : ContDiffAt ℝ 2 y.2.φ z.1) :
    fderiv ℝ price (origin d s z.1) (velocity d y z) = pair (d.system s (rig d) y) z := by
  have hs : DifferentiableAt ℝ symbol (topJet (origin d s z.1)) :=
    (symbol_cd (hd.good hz)).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ Reduced.qform.Del (origin d s z.1) :=
    (price_cd hd hz).fst.differentiableAt (by simp)
  have he := (ht.hasFDerivAt.prodMk (hs.hasFDerivAt.comp _ topJet.hasFDerivAt)).fderiv
  exact (DFunLike.congr_fun he _).trans (Prod.ext (del_derivative hd hz hv hg ha)
    (symbol_derivative hd hz (hf.differentiableAt (by decide))))

/-! ## Phase units

For jets, divide phase and wavelength by `t`, multiply amplitude by
`t`, preserving the deleted expression exactly. Eikonal scales by
`1/t²`.
-/

def units (t : ℝ) : TicketJet →L[ℝ] TicketJet :=
  prodMap (prodMap (t⁻¹ • .id ..) (.id ..)) (prodMap (t⁻¹ • .id ..) (t • .id ..))

def unitsOut (t : ℝ) : T × ℝ →L[ℝ] T × ℝ :=
  prodMap (.id ..) (t⁻¹ ^ 2 • .id ..)

variable {t : ℝ}

theorem units_apply (t : ℝ) (w : TicketJet) :
    units t w = ((t⁻¹ • w.1.1, w.1.2), t⁻¹ • w.2.1, t • w.2.2) :=
  rfl

theorem units_still (t : ℝ) (d : Deck) (x : Sp) (v : Cov) :
    units t (still d x v) = still d x (t⁻¹ • v) := by
  simp only [units_apply, still, smul_zero]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cross_scale (ht : t ≠ 0) (k : Cov) (v : Jet1 E) :
    crossJet (t⁻¹ • k) (t • v) = crossJet k v := by
  have e (r : ℝ) (u : E) : (t⁻¹ • r) • t • u = r • u := by
    rw [smul_eq_mul, smul_smul, mul_right_comm, inv_mul_cancel₀ ht, one_mul]
  unfold crossJet modGrad
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, e]

private theorem beat_scale (ht : t ≠ 0) (p : ℝ) (g : Jet2 E) (k : Cov) (v : Fast E) :
    beat (t⁻¹ • p) g (t⁻¹ • k) (t • v) = beat p g k v := by
  simp only [beat, Prod.smul_fst, Prod.smul_snd, cross_scale ht, smul_eq_mul]
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ht, one_mul]

end

private theorem del_scale (ht : t ≠ 0) (p : ℝ) (y : Param) (g : Jet2 T) (k : Cov) (v : Fast T) :
    Reduced.qform.del 1 (t⁻¹ • p) y g (t⁻¹ • k) (t • v) = Reduced.qform.del 1 p y g k v := by
  rw [QForm.del, QForm.del, beat_scale ht]
  simp only [Prod.smul_fst, Prod.smul_snd]
  rw [show ((0 : Param), t • v.1.1.1) = t • (0, v.1.1.1) from Prod.ext (by simp) rfl,
    stepDiff_smul, smul_eq_mul, mul_inv_cancel_left₀ ht, symb_smul, symb_scale, smul_smul]
  have e (r : ℝ) : t * (t⁻¹ ^ 2 • r) * t = r := by simp only [smul_eq_mul]; field_simp
  rw [e]

theorem units_price (ht : t ≠ 0) (w : TicketJet) :
    price (units t w) = unitsOut t (price w) :=
  Prod.ext (del_scale ht _ _ _ _ _) (symb_scale _ _ _)

include hd in
theorem units_derivative (ht : t ≠ 0) {x : Sp} (hx : x ∈ closure d.active) (s) (v) :
    fderiv ℝ price (units t (origin d s x)) (units t v) =
      unitsOut t (fderiv ℝ price (origin d s x) v) := by
  have h : DifferentiableAt ℝ price (origin d s x) :=
    (price_cd hd hx).differentiableAt (by simp)
  have hu : DifferentiableAt ℝ price (units t (origin d s x)) := by
    rw [origin, units_still]
    exact (price_cd hd hx).differentiableAt (by simp)
  have e := hu.hasFDerivAt.comp _ (units t).hasFDerivAt
  rw [show price ∘ units t = unitsOut t ∘ price from funext (units_price ht)] at e
  exact DFunLike.congr_fun (e.unique ((unitsOut t).hasFDerivAt.comp _ h.hasFDerivAt)) v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Knot
