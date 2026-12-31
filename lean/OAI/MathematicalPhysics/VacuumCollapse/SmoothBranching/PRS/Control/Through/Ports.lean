module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.Ignite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot

/-!
# Estimates in and out of the diffraction core

Proof of the `Windows` estimates, i.e., how one through-focus patch of
the oscillatory expansion appears to the linear analysis.

* Trace (`outline`), with any mild fiber map. The constituent rays
  are supported on their lanes, with a launch estimate toward the axis.
  After multiplying by radius this gives the trace with error of order
  radius. (Here and throughout we allow the carrier sub-power budget.)
* `Plot`: magnifying at the local scale, we can compose conormal
  estimates cheaply.
* `Page`: formulas and geometry in a window, matching coordinates, lanes,
  conical phases; everything in this section is ordinary.
* `Shoot` collects the hypotheses; `Shot` at a point; `Roll` includes a plot.
  We use plots at the natural conormal scale and in chamber coordinates.
* Fluctuations: even/odd estimates, leading wave with its improved remainder
  when off the core, tails. Powers computed using `Shot.cost`:
  `R` is the spatial magnification unit, `p` is comparable to `frac`
  (wavelength divided by that unit); both order one or smaller.
* Eikonal at actual slow state with small residual, for both signs away
  from the core (we can use the estimate with `a^6` in zoom coordinates
  independently of radius).
* Exterior: off the thin box, aperture ⇒ definite radius; apply the same
  estimates without spatial magnification loss.

Cf. PRS III.E on refined waves. For the displayed specifications
themselves, see `Forward.Pattern`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra Stab.Laser Stab.Laser.Focus
open Stab.Laser.GlobalK Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef
open EAlg WJ Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Trace -/

namespace Ports

variable {T : ℝ}
local notation "JTy" => X → Mat 10 10

lemma radial {z : X} (hz : z ∈ dia T) : segment ℝ z (spine (z 0)) ⊆ dia T := by
  rintro _ ⟨a, b, ha, hb, e, rfl⟩
  let y := a • z + b • spine (z 0)
  have time : y 0 = z 0 := by simp [y, spine, ← add_mul, e]
  have space : sp y = a • sp z := by ext; simp [sp, y, spine]
  change |y 0| + 2 * rad (sp y) < T
  rw [time, space, rad_smul, abs_of_nonneg ha]
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)) hz
  exact mul_le_of_le_one_left (rad_nonneg _) (e ▸ le_add_of_nonneg_right hb)

variable {z : Hy X}

lemma space_cost : ‖z - spine (z 0)‖ ≲ radius z := by
  refine Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro i
  calc
    ‖z - spine (z 0)‖ = ‖tx 0 (sp z)‖ := by
      congr 1
      funext j
      cases j using Fin.cases <;> simp [spine, sp]
    _ ≤ _ := by simpa [norm_tx, radius] using norm_le_rad (sp z)

variable {β : Budget} {J : Hy (JTy)}

/-- A benign position-dependent linear map applied to the rays. -/
def Mild (β : Budget) (T : ℝ) (J : Hy (JTy)) : Prop :=
  ∀ z : Hy X, Ev (z ∈ dia T) → TameAt β J z

lemma Mild.diff (hJ : Mild β T J) (hz : Ev (z ∈ dia T)) :
    ‖J z - J (spine (z 0))‖ ≲[β] radius z := by
  refine (jet_jump (β := β) (s := 1) (f := J) ?_).trans ?_
  · intro w hw
    exact hJ w ((hw.and hz).mono fun h => radial h.2 (by rw [segment_symm]; exact h.1))
  · ugrow [space_cost (z := z)]

lemma sj_mulVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → Mat 10 10)} {g : Hy (E → Ten ℝ)} {x : Hy E} {A : Hy ℝ}
    (hf : TameAt β f x) (hg : SmoothJetAt β A g x) :
    SmoothJetAt β A (fun y => f y *ᵥ g y) x :=
  (hf.bilinear mulVecB hg).mono (by ugrow [])

lemma Mild.transport (hJ : Mild β T J) (hz : Ev (z ∈ dia T))
    {w b : Hy (Ten ℝ)} (hw : ‖radius z • w - b‖ ≲[β] radius z) (hb : ‖b‖ ≲[β] 1) :
    ‖radius z • (J z *ᵥ w) - J (spine (z 0)) *ᵥ b‖ ≲[β] radius z := by
  have e : SmoothJetAt β (radius z)
      (fun _ : ℝ => J z *ᵥ (radius z • w - b) + (J z - J (spine (z 0))) *ᵥ b) 0 :=
    (sj_mulVec (.const (hJ z hz).val) (.const hw)).add
      (((JAt.const (hJ.diff hz)).bilinear mulVecB (.const hb)).mono (by ugrow []))
  simpa only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_smul,
    sub_add_sub_cancel] using e.val

lemma outline_eval (q : Inlet) (l : Lamp) (d : Games.Gain) (J : JTy)
    (j : Bool) (z : X) :
    sign j • outline q l d J (z 0, sign j • dir (sp z)) =
      shots (J (spine (z 0))) (fun θ => l.screen q d (side j) (sight (side j) z, θ)) := by
  cases j <;> simp [outline, shots, sign, flip, Lamp.screen, sight, side,
    Half.sign, film, carrier_neg, Matrix.mulVec_neg]

variable [Flint.API] {h : Harbor} {l : Hy Lamp} {d : Hy Games.Gain} (g : Fire h l d)
    (ht : h.Range T) (hJ : Mild h.ω.sub T J)

include g ht hJ

lemma outline_tame : DomeTame h.ω.sub T (outline h.q l d J) := by
  intro u hu
  have e : TameAt h.ω.sub id u := .id ((dome_cost hu).mono (Budget.base_le _))
  have s : TameAt h.ω.sub (fun p => J (spine p.1)) u :=
    (sj_tx e.fst .zero).comp_left (hJ _ (hu.mono fun h => by simpa [dia] using h.1))
  have v : Ev (Dome T (flip u)) :=
    hu.mono fun h => ⟨h.1, by simpa [flip] using h.2⟩
  have a (θ : ℝ) : TameAt h.ω.sub (fun p => l.screen h.q d .back (flip p, θ)) u :=
    (e.fst.prodMk e.snd.neg).comp_left ((g.screen ht .back).tame _ _ v)
  exact (sj_mulVec s (a _)).prodMk (sj_mulVec s (a _))

lemma picture_bound [Transit] (hz : Ev (punct T z)) (j : Bool) :
    ‖radius z • shots (J z) (fun θ => l.ray h.q d (side j) (z, θ)) -
      sign j • outline h.q l d J (z 0, sign j • dir (sp z))‖ ≲[h.ω.sub] radius z := by
  let s := side j
  have a (θ : ℝ) :
      ‖radius z • (J z *ᵥ l.ray h.q d s (z, θ)) -
        J (spine (z 0)) *ᵥ l.screen h.q d s (sight s z, θ)‖ ≲[h.ω.sub] radius z :=
    hJ.transport (hz.mono fun h => h.1) ((g.streams ht s).bound z θ hz)
      ((g.screen ht s).tame θ _ (hz.mono Chart.sight_dome)).val
  simp only [outline_eval]
  exact Budget.Bound.max (a _) (a _)

end Ports

/-! ## Plots -/

namespace Ports

variable (w : Scale)
local notation "a" => w.a
local notation "K" => w.K

lemma weigh (z : Hy X) :
    rr K z ≐ rho a z ∧ frac a z ≐ (K * rr K z)⁻¹ := by
  have s : Ev (0 ≤ radius z ∧ radius z ≤ rho a z ∧ a ^ 4 ≤ rho a z ∧
      rho a z ≤ radius z + a ^ 4) :=
    .of_forall ⟨radius_nonneg _, rz_le_rho _ _, le_rho _ _, rho_upper _ _⟩
  simp only [frac]
  ugrow [s, rr_size w z, w.a_pow, w.K_pos]

lemma core_cost {z : Hy X} (hz : Ev (¬ Forward.Far K z)) :
    K * rho a z ≲[w.sub] 1 := by
  simp only [Forward.Far, not_le] at hz
  have l := w.log_slim.1.mono w.slim_le
  ugrow [hz, l, rr_size w z, weigh w z, w.K_pos]

lemma far_cost {z : Hy X} (hz : Ev (Forward.Far K z)) :
    radius z ≐ rr K z ∧ frac a z ≺ 1 ∧ Ev (0 < radius z) := by
  simp only [Forward.Far] at hz
  have l : 1 ≺ Real.log K := by ugrow [w.huge.log.one_strict]
  ugrow [hz, l, rr_size w z, weigh w z, w.K_pos]

lemma far_of {z : Hy X} (hz : 1 ≲ radius z) : Ev (Forward.Far K z) := by
  simp only [Forward.Far]
  ugrow [hz, w.log_slim.1.mono w.slim_le, w.K_sub, w.K_pos, (rr_size w z).2]

/-- Map into the magnified vertex-chart scale. -/
structure Plot (z : Hy X) (σ : Hy (X → X)) (x : Hy X) : Prop where
  hit : Ev (σ x = z)
  jet : TameAt w.sub σ x
  spatial : SmoothJetAt w.sub (rho a z) (fun y => sp (σ y)) x

variable {w} {z : Hy X} {σ : Hy (X → X)} {x : Hy X}
local notation "R" => rho w.a z
local notation "β" => w.sub

lemma Plot.edge (hit : Ev (σ x = z)) (jet : TameAt β σ x) (hz : 1 ≲ radius z) :
    Plot w z σ x :=
  ⟨hit, jet, (sj_sp jet).mono (by ugrow [hz, weigh w z, rr_size w z, w.K_pos])⟩

lemma Plot.lens (w : Scale) (hz : ‖z‖ ≲ 1) :
    Plot w z (zoom 1 (rr w.K z) z) 0 := by
  have ts := rr_size w z
  have rs : rr w.K z ≲ 1 := by ugrow [hz, ts, radius_le z, w.K_sub]
  refine ⟨.of_forall (zoom_zero ..), ?_, ?_⟩
  · exact Magnify.of_sj (u := id) (x := z) (b := w.sub) (s := 1) (r := rr w.K z)
      (.id (by ugrow [hz])) .rfl (by ugrow [rs])
  · simp only [sp_zoom]
    jgrow [sj_sp (sj_id_zero X), size_radius z, ts, weigh w z, w.K_pos]

lemma Plot.blow (h : Plot w z σ x) :
    TameAt β (fun y => sh R⁻¹ (σ y)) x := by
  apply sj_tx (h.jet.apply 0)
  jgrow [h.spatial]

lemma Plot.eqn (h : Plot w z σ x) : Ev (base a z = sh R⁻¹ (σ x)) :=
  h.hit.mono fun e => congrArg (sh R⁻¹) e.symm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Hy ℝ}

lemma Plot.slow (h : Plot w z σ x) {f : Hy (X → F)}
    (hρ : SmoothJetAt β A (fun y => f (sh R y)) (base a z)) :
    SmoothJetAt β A (fun y => f (σ y)) x := by
  refine (h.blow.comp_left (hρ.congr_point h.eqn)).congr ?_
  filter_upwards [rho_ne w z] with i hi
  exact .of_forall fun _ => by simp only [sh_sh_inv hi]

lemma bump {f : Hy (X → F)} (hf : SmoothJetAt β A f x) (θ : Hy ℝ) :
    SmoothJetAt β A (fun v : X × ℝ => f v.1) (x, θ) :=
  hf.comp_centered (f := Prod.fst) ((JAt.id_center (x := (x, θ))).fst)

lemma Plot.wave (h : Plot w z σ x) {f : Hy (X × ℝ → F)} {θ : Hy ℝ}
    (hρ : SmoothJetAt β A (fun y => f (sh R y.1, y.2)) (base a z, θ)) :
    SmoothJetAt β A (fun y : X × ℝ => f (σ y.1, y.2)) (x, θ) := by
  let g : Hy (X × ℝ → X × ℝ) := fun y => (sh R⁻¹ (σ y.1), y.2)
  have tg : TameAt β (fun y => g y - g (x, θ)) (x, θ) :=
    (bump (h.blow.sub (.const h.blow.val)) θ).prodMk (JAt.id_center (x := (x, θ))).snd
  refine ((hρ.congr_point (y := g (x, θ)) (h.eqn.mono fun e => Prod.ext e rfl)).comp_centered
    (f := g) tg).congr ?_
  filter_upwards [rho_ne w z] with i hi
  exact .of_forall fun _ => by simp only [g, sh_sh_inv hi]

lemma shift_angle {δ : Hy (X → ℝ)} (hδ : TameAt β δ x) (θ : Hy ℝ) {f : Hy (X × ℝ → F)}
    (hf : ∀ t : Hy ℝ, SmoothJetAt β A f (x, t)) :
    SmoothJetAt β A (fun y : X × ℝ => f (y.1, y.2 + δ y.1)) (x, θ) := by
  refine (hf _).comp_centered (f := fun y : X × ℝ => (y.1, y.2 + δ y.1)) ?_
  simp only [Prod.mk_sub_mk, add_sub_add_comm]
  exact (JAt.id_center (x := (x, θ))).fst.prodMk ((JAt.id_center (x := (x, θ))).snd.add
    (bump (hδ.sub (.const hδ.val)) θ))

end Ports

/-! ## Formulas and geometry -/

namespace Ports
open Forward Stab.Laser.Polar.Shop

local notation "D₀" => (10 * Way.L)

lemma boundD : D₀ ≤ Way.maxT := by norm_num [Way.maxT, Way.L]

def frame (s : Site) (i : UnitID) :=
  back s i ∘ (s.inlet i).c.chart

def a₀ (s : Site) := s.K ^ (-1 / 4 : ℝ)

def phase (s : Site) (i : UnitID) (u : State) :=
  (s.inlet i).c.phase (a₀ s) u ∘ s.way.zoom i

/-- Ordinary setting in one tile. -/
structure Film (s : Site) (i : UnitID) (b : Bool) (d : Games.Gain) (u : State)
    (P : Pattern) : Prop where
  good : s.way.Good
  core : (s.inlet i).Core
  has : s.has i
  side_id : b = i.origin
  age : 1 < s.H i
  agrees : Agrees s d i u P
  a_pos : 0 < a₀ s
  a_pow : (a₀ s) ^ 4 = s.K⁻¹
  det (x) : ‖x‖ < 1 → (s.way.link i x).det ≠ 0

/-- A point in that window; `y` chamber and `z` vertex coordinates. -/
structure Page (s : Site) (i : UnitID) (b : Bool) (d : Games.Gain) (u : State)
    (P : Pattern) (y z : X) : Prop extends Film s i b d u P where
  dz : z ∈ dia D₀
  hit : s.way.chart i z = y

section Ordinary

variable {s : Site} {i : UnitID} {b : Bool} {d : Games.Gain} {u : State} {P : Pattern}
    {y z : X}
local notation "x" => s.way.zoom i y
local notation "q" => s.inlet i
local notation "a" => a₀ s
local notation "J" => frame s i
local notation "Φᵢ" => phase s i u
local notation "ℓ" => Lamp.castLight (s.lamp i) (s.inlet i) d

lemma Film.page (h : Film s i b d u P) (hy : y ∈ s.way.diamond i D₀) :
    Page s i b d u P y (s.way.loc i y) :=
  let e := h.good.diamond_loc h.has boundD y hy
  ⟨h, e.1, e.2⟩

namespace Page

variable (h : Page s i b d u P y z)
include h

lemma dy : y ∈ s.way.diamond i D₀ := ⟨_, h.dz, h.hit⟩

lemma tile : y ∈ s.way.tile i := h.good.diamond_tile h.has boundD h.dy

lemma big : y ∈ s.way.diamond i Way.maxT := s.way.diamond_mono i boundD h.dy

lemma vertex : s.way.loc i y = z := by
  rw [← h.hit]
  exact h.good.loc_chart h.has ((dia_time h.dz).le.trans (by norm_num [Way.L]))

lemma nhd : ∀ᶠ t in 𝓝 y, Page s i b d u P t (s.way.loc i t) :=
  (h.good.diamond_open h.has boundD).eventually_mem h.dy |>.mono fun _ => h.toFilm.page

lemma chart : (q).c.chart z = x := by
  rw [← h.hit]
  exact h.good.inlet_chart h.has _ ((dia_time h.dz).le.trans boundD)

lemma inverse : (q).c.toChart x = z :=
  (h.good.inlet_toChart h.has _ h.big).trans h.vertex

lemma z_small : ‖z‖ < Way.maxT := Way.dia_small (dia_mono boundD h.dz)

lemma x_small : ‖x‖ ≤ 0.5 := by
  rw [← h.hit]
  refine (h.good.chart_bound h.has (h.z_small.le.trans ?_)).trans ?_
  · norm_num [Way.maxT, Way.L]
  · exact (mul_le_mul_of_nonneg_left h.z_small.le zero_le_two).trans
      (by norm_num [Way.maxT, Way.L])

lemma loc_cd : ContDiffAt ℝ ∞ (s.way.loc i) y :=
  h.good.loc_cd h.has ((h.good.tile_time h.has h.tile).trans (by norm_num))

lemma young : i.age (y 0) < 2 * s.H i :=
  (h.good.tile_slot h.has h.tile).2.trans (by
    linarith only [h.age, Real.log_le_sub_one_of_pos zero_lt_two])

lemma j_eq : J z = back s i x := congrArg (back s i) h.chart

lemma V : P.V y = J z *ᵥ u.1 z := by
  rw [h.agrees.V y h.dy, h.j_eq, ← h.inverse]
  rfl

lemma A : P.A y = shots (J z) (fun θ => ℓ (z, θ)) := by
  rw [h.agrees.A y h.dy, h.j_eq, ← h.inverse]
  simp only [window, Site.seed, Lamp.seed_castLight]
  rfl

lemma Φ (hy : Aperture s b y) : P.Φ y = Φᵢ y :=
  h.agrees.Φ y h.dy (h.side_id ▸ hy)

lemma U (θ : ℝ) :
    P.U (y, θ) = P.V y + J z *ᵥ (s.K⁻¹ • u.2.2 (z, θ + s.K * Φᵢ y)) := by
  rw [h.agrees.U y h.dy, h.V, h.j_eq, ← Matrix.mulVec_add, ← h.inverse]
  simp only [window]
  apply congrArg (Matrix.mulVec _)
  change (q).c.cam a u θ x - (q).c.base x = _
  rw [Cove.cam, Cove.media_eq, h.a_pow, div_inv_eq_mul, mul_comm _ s.K,
    add_comm _ θ, Pi.add_apply, add_assoc, add_sub_cancel_left]
  rfl

-- Demodulation formulas, with optional phase lag.

lemma odd (θ r δ : ℝ) (e : δ = s.K * (Φᵢ y - r)) :
    P.oddFluc y (θ - s.K * r) =
      J z *ᵥ (s.K⁻¹ • halfOdd u.2.2 (z, θ + δ)) := by
  have m : θ - s.K * r + s.K * Φᵢ y = θ + δ := by rw [e]; ring
  rw [Pattern.oddFluc, h.U, h.U, add_sub_add_left_eq_sub, add_right_comm _ Real.pi, m]
  simp only [halfOdd, one_div, ← Matrix.mulVec_sub, ← smul_sub, ← Matrix.mulVec_smul]
  rw [smul_comm]

lemma even (θ r δ : ℝ) (e : δ = s.K * (Φᵢ y - r)) :
    P.evenFluc y (θ - s.K * r) =
      J z *ᵥ (s.K⁻¹ • halfEven u.2.2 (z, θ + δ)) := by
  have m : θ - s.K * r + s.K * Φᵢ y = θ + δ := by rw [e]; ring
  rw [Pattern.evenFluc, h.U, h.U, add_right_comm _ Real.pi, m, add_add_add_comm,
    smul_add, ← two_smul ℝ (P.V y), smul_smul, show (1 : ℝ) / 2 * 2 = 1 by norm_num,
    one_smul, add_sub_cancel_left]
  simp only [halfEven, one_div, ← Matrix.mulVec_add, ← smul_add, ← Matrix.mulVec_smul]
  rw [smul_comm]

lemma rem (hy : Aperture s b y) (θ : ℝ) :
    P.oddFluc y (θ - s.K * P.Φ y) - (a / s.K) • wavelet (P.A y) θ =
      J z *ᵥ (s.K⁻¹ • (halfOdd u.2.2 - a • ℓ) (z, θ)) := by
  have e : wavelet (P.A y) θ = J z *ᵥ ℓ (z, θ) := by
    rw [h.A]
    exact wavelet_music (((s.lamp i).castLight_musical q d z).clm (mulVecB (J z))) _
  rw [h.Φ hy, h.odd _ _ 0 (by ring), e, add_zero, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
    Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul, ← div_eq_inv_mul]

/-! ### Which lane? -/

lemma leg {l} (hy : s.way.On i.origin i l y) :
    side (incoming s b y) = s.way.leg i.origin i l (y 0) := by
  rw [h.side_id, incoming, h.good.index_eq hy, h.good.label_eq hy, Way.leg]
  split <;> rfl

lemma pass (hy : Aperture s b y) :
    ∃ l, s.way.On i.origin i l y ∧ s.way.size i l < 10 := by
  rw [h.side_id] at hy
  obtain ⟨k, l, o, m, _⟩ := hy
  obtain rfl := h.good.tile_own h.has rfl h.tile o
  exact ⟨_, o, m⟩

lemma lane (hy : Aperture s b y) : x ∈ (q).lane (side (incoming s b y)) 10 := by
  obtain ⟨l, o, m⟩ := h.pass hy
  exact ⟨_, (h.good.inlet_on h.has _ _ l h.big).mpr ⟨o, (h.leg o).symm⟩, m⟩

lemma of_lane {s' r} (hy : x ∈ (q).lane s' r) :
    side (incoming s b y) = s' ∧ ∃ l, s.way.On b i l y ∧ s.way.size i l < r := by
  obtain ⟨m, o, sz⟩ := hy
  obtain ⟨o', e⟩ := (h.good.inlet_on' h.has _ _ m h.big).mp o
  refine ⟨(h.leg o').trans e, _, h.side_id.symm ▸ o', ?_⟩
  change (q).size (s.way.zoomLabel i (s.way.relabel i m)) < _
  rwa [h.good.zoomLabel_relabel h.has]

lemma active {s'} (hy : x ∈ (q).lane s' 4) : Active s b y :=
  let ⟨l, o, m⟩ := (h.of_lane hy).2
  ⟨_, l, o, m, h.young⟩

lemma sees (j : Bool) :
    x ∈ (q).lane (side j) 10 ↔ Aperture s b y ∧ incoming s b y = j := by
  constructor
  · intro hy
    obtain ⟨e, l, o, m⟩ := h.of_lane hy
    refine ⟨⟨_, l, o, m, h.young.trans (by linarith only)⟩, ?_⟩
    have inj : Function.Injective side := by rintro (_ | _) (_ | _) e <;> cases e <;> rfl
    exact inj e
  · rintro ⟨hy, rfl⟩; exact h.lane hy

lemma selected (hy : Aperture s b y) :
    ∀ᶠ t in 𝓝 y, Aperture s b t ∧ incoming s b t = incoming s b y := by
  filter_upwards [h.nhd, (s.way.cd_zoom i).continuous.continuousAt.eventually
    ((h.core.lane_open _ _).eventually_mem (h.lane hy))] with t m l
  exact (m.sees _).mp l

lemma φ (j : Bool) : P.φ i j = (q).c.branch a u (side j) ∘ s.way.zoom i := by
  rw [h.agrees.φ]; rfl

lemma angle (j : Bool) (r : frac a z < 7 / 10) :
    P.φ i j y - rawPhase s i j y = u.2.1 (side j) z := by
  rw [h.φ, Function.comp_apply, Cove.branch, Cove.offset, h.inverse, fringe_eq_one r.le,
    one_mul, ← add_assoc, add_sub_cancel]
  exact add_sub_cancel_left _ _

lemma project (r : frac a z < 7 / 10) (hy : Aperture s b y) :
    P.Φ y = P.φ i (incoming s b y) y ∧ rawPhase s i (incoming s b y) y = s.way.phase b y := by
  constructor
  · rw [h.Φ hy, h.φ, phase, Function.comp_apply, Cove.phase]
    have v := aim_lane h.core (h.lane hy)
    rw [blend_eq (by rw [h.inverse]; exact r.le)
      (le_trans (by norm_num) v.le)]
    rfl
  · obtain ⟨_, o, _⟩ := h.pass hy
    change (q).c.φ (side _) x = _
    rw [h.leg o, h.side_id]
    exact h.good.inlet_phase o h.big _

lemma off_fringe (r : frac a z < 7 / 10) :
    ∀ᶠ t in 𝓝 y, frac a (s.way.loc i t) < 7 / 10 := by
  have cf : Continuous (frac a) :=
    continuous_const.div
      (continuous_kap.comp (f := fun z => (a ^ 4, z)) (continuous_const.prodMk continuous_id))
      (fun t => (rho_pos h.a_pos.ne' t).ne')
  exact h.loc_cd.continuousAt.eventually
    (cf.continuousAt.eventually (gt_mem_nhds (h.vertex.symm ▸ r)))

lemma project_near (r : frac a z < 7 / 10) (hy : Aperture s b y) :
    P.Φ =ᶠ[𝓝 y] P.φ i (incoming s b y) ∧
      rawPhase s i (incoming s b y) =ᶠ[𝓝 y] s.way.phase b := by
  rw [EventuallyEq, EventuallyEq, ← eventually_and]
  filter_upwards [h.selected hy, h.off_fringe r, h.nhd] with t m r h
  rw [← m.2]
  exact h.project r m.1

lemma wide (hy : ¬ ThinBox s b y) : Way.L / 200 ≤ ‖z‖ :=
  le_of_not_gt fun m => hy ⟨_, _, h.has, h.side_id, m, h.hit.symm⟩

lemma width (hy : ¬ ThinBox s b y) (ha : Aperture s b y) :
    Way.L / 500 ≤ radius z := by
  obtain ⟨l, o, _⟩ := h.pass ha
  have t := h.good.cone_width o h.big
  rw [h.vertex] at t
  let S := s.way.leg i.origin i l (y 0)
  have e := abs_sub_abs_le_abs_sub (z 0) (S.sign * rad (sp z))
  rw [abs_mul, S.abs_sign, one_mul, abs_of_nonneg (rad_nonneg _)] at e
  have w := h.wide hy
  rw [← tx_sp z, norm_tx, Real.norm_eq_abs] at w
  change _ ≤ rad (sp z)
  rcases le_max_iff.mp w with w | w
  · linarith only [w, e.trans t, Way.L_pos]
  · linarith only [w, norm_le_rad (sp z), Way.L_pos]

lemma off (clear : ¬ ThinBox s b y ∨ 0 < radius z) (ha : ¬ Active s b y) :
    ∀ᶠ t in 𝓝 y, ∀ s', s.way.zoom i t ∉ (q).lane s' 2 := by
  have k : ∀ᶠ t in 𝓝 y, ∀ l, s.way.size i l ≤ 2 → ¬ s.way.On b i l t := by
    refine h.good.off h.has (h.good.tile_field h.has h.tile) (by norm_num) ?_
      (fun l m o => ha ⟨_, _, o, m.trans_lt (by norm_num), h.young⟩)
    intro _ l m e
    let r := l.1 / s.way.ζ i
    have t : |r| < Way.L / 200 :=
      (h.good.label_time h.has (l := l) (m.trans_lt (by norm_num))).trans
        (by norm_num [Way.tw, Way.L])
    have k : y = s.way.chart i (tx r 0) := by
      rw [Way.chart_center, e]
      simp [r, mul_div_cancel₀ _ (h.good.ζ_pos h.has).ne']
    have v : z = tx r 0 := by
      rw [← h.vertex, k]
      exact h.good.loc_chart h.has (t.le.trans (by norm_num [Way.L]))
    rcases clear with u | u
    · exact u ⟨_, _, h.has, h.side_id, by simpa [norm_tx] using t, k⟩
    · simp [v, radius] at u
  filter_upwards [k, h.nhd] with _ k m s' l
  obtain ⟨_, o, v⟩ := (m.of_lane l).2
  exact k _ v.le o

end Page
end Ordinary

/-! ## Package of hypotheses

Now we work nonstandardly. Notation:

* Point in three coordinate systems:
  `y` chamber,
  `x` affinely normalized for this focus (Eulerian zoom coordinates),
  `z` vertex-centered zoom coordinates.
* `r` radius (spatial, of `z`), also `R` smoothed radius.
* `J` on vertex coordinates — map from interior to exterior fiber.
* `Φᵢ` local modulation phase on chamber, `ℓ` leading wave on vertex coordinates.
* `σ`, `χ` plots into vertex and chamber coordinates respectively.
-/

structure Shoot (w : Theater) (i : Hy UnitID) (b : Bool) (d : Hy Games.Gain)
    (u : Hy State) (P : Hy Pattern) : Prop where
  film : Ev (Film w.site i b d u P)
  online : w.Online
  seat : Bank.Seat w.site.way w.site.T i
  fire : Fire (w.venue.harbor i) (w.site.lamp i) d
  stamp : (w.venue.harbor i).pier.Stamp D₀ 2 u
  glint : (w.venue.harbor i).pier.Glint D₀ ((w.site.lamp i).castLight (w.site.inlet i) d) u
  focus : ∀ n, (w.venue.harbor i).pier.Focus D₀ n ((w.site.inlet i).c.error w.scale.a u)

structure Shot (w : Theater) (i : Hy UnitID) (b : Bool) (d : Hy Games.Gain)
    (u : Hy State) (P : Hy Pattern) (y z : Hy X) : Prop extends Shoot w i b d u P where
  page : Ev (Page w.site i b d u P y z)

/-- A shot, and parametrisation in the window near it.
Used both for conormal and Eulerian jets. -/
structure Roll (w : Theater) (i : Hy UnitID) (b : Bool) (d : Hy Games.Gain)
    (u : Hy State) (P : Hy Pattern) (y z : Hy X) (χ σ : Hy (X → X)) (o : Hy X) : Prop
    extends Shot w i b d u P y z where
  plot : Plot w.scale z σ o
  near : Ev (Tendsto χ (𝓝 o) (𝓝 y))
  roll : Ev (∀ᶠ t in 𝓝 o, Page w.site i b d u P (χ t) (σ t))

variable {w : Theater} {i : Hy UnitID} {b : Bool} {d : Hy Games.Gain} {u : Hy State}
  {P : Hy Pattern} {y z : Hy X} {χ σ : Hy (X → X)} {o : Hy X}

local notation "H" => w.venue.harbor i
local notation "x" => w.site.way.zoom i y
local notation "q" => w.site.inlet i
local notation "J" => frame w.site i
local notation "Φᵢ" => phase w.site i u
local notation "ℓ" => Lamp.castLight (w.site.lamp i) (w.site.inlet i) d
local notation "β" => w.scale.sub
local notation "K" => w.scale.K
local notation "a" => w.scale.a
local notation "r" => radius z
local notation "R" => rho a z
local notation "frac₀" => frac a z
local notation "p" => (w.scale.K * rr w.scale.K z)⁻¹

namespace Shoot
variable (g : Shoot w i b d u P)
include g

lemma has : Ev (w.site.has i) := g.film.mono Film.has

lemma fare : Way.Fare w.site.way i := g.online.climate.rig.fare g.has

omit g in
lemma range : (H).Range D₀ := by
  constructor
  · change 8 * Way.L ≤ _
    linarith only [Way.L_pos]
  · change _ < 15 * Way.L
    linarith only [Way.L_pos]

lemma hall : (H).pier.Hall D₀ := ⟨g.fire.core.pier, range (w := w) (i := i)⟩

lemma shot (hz : Ev (z ∈ dia D₀)) :
    Shot w i b d u P (w.site.way.chart i z) z :=
  ⟨g, (g.film.and hz).mono fun v => ⟨v.1, v.2, rfl⟩⟩

lemma mild : Mild β D₀ J := by
  intro z hz
  have v : Ev (‖(q).c.chart z‖ < 1) :=
    (g.shot hz).page.mono fun h => by rw [h.chart]; exact h.x_small.trans_lt (by norm_num)
  have dz : Ev (z ∈ dia (15 * Way.L)) :=
    hz.mono fun h => dia_mono (by norm_num [Way.L]) h
  exact ((g.fire.core.pier.chart dz).mono_budget (Budget.base_le β)).comp_left
    ((g.seat.linkInv v).mono_budget w.toLoc.level_le_sub)

end Shoot

namespace Shot

variable (g : Shot w i b d u P y z)
include g

lemma dz : Ev (diamond D₀ z) := g.page.mono Page.dz

lemma z_base : ‖z‖ ≲ 1 := by ugrow [g.page.mono Page.z_small]

lemma x_small : Ev (‖x‖ < 1) :=
  g.page.mono fun h => h.x_small.trans_lt (by norm_num)

lemma matrix : TameAt β J z := g.mild _ g.dz

lemma loc : TameAt β (w.site.way.loc i) y :=
  (g.fare.loc (g.page.mono Page.x_small)).mono_budget w.toLoc.level_le_sub

lemma vertex : Ev (z = w.site.way.loc i y) := g.page.mono fun h => h.vertex.symm

lemma roll (hz : 1 ≲ r) : Roll w i b d u P y z id (w.site.way.loc i) y :=
  ⟨g, Plot.edge (g.page.mono Page.vertex) g.loc hz, .of_forall (by intro; exact tendsto_id),
    g.page.mono Page.nhd⟩

end Shot

lemma Shoot.lens_roll (g : Shoot w i b d u P) (hz : Ev (z ∈ dia D₀)) :
    Roll w i b d u P (w.site.way.chart i z) z (lens w.site i z) (zoom 1 (rr K z) z) 0 := by
  have hm := g.shot hz
  have hp := Plot.lens w.scale hm.z_base
  have v : Ev (Tendsto (zoom 1 (rr K z) z) (𝓝 0) (𝓝 z)) := by
    filter_upwards [hp.jet.sm, hp.hit] with _ cd hit
    simpa only [hit] using cd.continuousAt.tendsto
  refine ⟨hm, hp, ?_, ?_⟩
  · filter_upwards [hm.page, v] with _ h cv
    exact (h.good.chart_cd h.has
      ((dia_time h.dz).le.trans (by norm_num [Way.L]))).continuousAt.tendsto.comp cv
  · filter_upwards [hm.page, v] with _ h cv
    exact (cv.eventually ((open_dia _).eventually_mem h.dz)).mono
      fun _ dz => ⟨h.toFilm, dz, rfl⟩

/-! ## Smoothness in chamber coordinates -/

lemma cd_sh_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : X → E}
    {d : ℝ} {z : X} (hd : d ≠ 0)
    (hv : ContDiffAt ℝ ∞ (fun t => v (sh d t)) (sh d⁻¹ z)) :
    ContDiffAt ℝ ∞ v z := by
  have c' : ContDiffAt ℝ ∞ (sh d⁻¹) z := (shCLM _).contDiff.contDiffAt
  simpa only [sh_sh_inv hd] using hv.fun_comp z c'

namespace Shot
variable (g : Shot w i b d u P y z)
include g

lemma periodic : Ev (∀ θ, P.U (y, θ + 2 * Real.pi) = P.U (y, θ)) := by
  filter_upwards [g.page, g.stamp.circle] with _ h v θ
  have e (t : ℝ) : u.2.2 (z, t + 2 * Real.pi) = u.2.2 (z, t) := (v z h.dz).1 t
  rw [h.U, h.U, add_right_comm _ (2 * Real.pi), e]

lemma cd_w : Ev (∀ θ, ContDiffAt ℝ ∞ u.2.2 (z, θ)) :=
  ev_forall.mpr fun θ => ((rho_ne w.scale z).and (g.stamp.wave _ θ g.dz).sm).mono
    fun h => Wavelength.cd_wave h.1 h.2

lemma cd_mean : Ev (ContDiffAt ℝ ∞ u.1 z) :=
  ((rho_ne w.scale z).and (g.stamp.mean _ g.dz).sm).mono fun h => cd_sh_inv h.1 h.2

variable [SnapshotAPI]

lemma cd_phi : Ev (ContDiffAt ℝ ∞ Φᵢ y) := by
  have j := (SnapshotAPI.lag g.hall g.stamp).phase _ g.dz
  filter_upwards [g.page, rho_ne w.scale z, j.sm] with _ h ne t
  have l : ContDiffAt ℝ ∞ (fun v => (q).c.phase a u ((q).c.chart v) - v 0) z := cd_sh_inv ne t
  rw [← h.vertex] at l
  refine (((l.add (contDiffAt_apply ℝ ℝ 0 _)).fun_comp y h.loc_cd)).congr_of_eventuallyEq ?_
  exact h.nhd.mono fun _ m => by simp only [sub_add_cancel, m.chart]; rfl

lemma cd_branch (j : Bool) : Ev (ContDiffAt ℝ ∞ (P.φ i j) y) := by
  have e := (SnapshotAPI.lag g.hall g.stamp).offset (side j) _ g.dz
  filter_upwards [g.page, rho_ne w.scale z, e.sm] with _ h ne t
  have l : ContDiffAt ℝ ∞ (fun v => (q).c.offset a u (side j) ((q).c.chart v)) z :=
    cd_sh_inv ne t
  rw [← h.vertex] at l
  refine (((contDiffAt_apply ℝ ℝ 0 _).add l).fun_comp y h.loc_cd).congr_of_eventuallyEq ?_
  rw [h.φ]
  exact h.nhd.mono fun _ m => by
    simp only [m.chart, Function.comp_apply, Cove.branch, m.inverse]
    rfl

lemma smooth : Ev (∀ θ, ContDiffAt ℝ ∞ P.U (y, θ)) := by
  filter_upwards [g.page, g.cd_mean, g.cd_w, g.cd_phi, g.matrix.sm] with _ h m v t j θ
  rw [← h.vertex] at m v j
  have L : ContDiffAt ℝ ∞ (fun t : X × ℝ => w.site.way.loc i t.1) (y, θ) :=
    h.loc_cd.fun_comp (y, θ) contDiffAt_fst
  have F : ContDiffAt ℝ ∞
      (fun t : X × ℝ => (w.site.way.loc i t.1, t.2 + w.site.K * Φᵢ t.1)) (y, θ) :=
    L.prodMk (contDiffAt_snd.add (contDiffAt_const.mul (t.fun_comp (y, θ) contDiffAt_fst)))
  refine ((mulVecB.contDiff.contDiffAt.fun_comp (y, θ) (j.fun_comp (y, θ) L)).clm_apply
    ((m.fun_comp (y, θ) L).add
      (((v _).fun_comp (y, θ) F).const_smul w.site.K⁻¹))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually h.nhd] with ⟨t, τ⟩ h
  rw [h.U, h.V, ← Matrix.mulVec_add]; rfl

end Shot

/-! ## Estimates along plots -/

lemma odd_eq (v : WaveFn) : halfOdd v = v - halfEven v := by
  ext t
  simp only [halfOdd, halfEven, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

local notation "time₀" => (fun t => w.site.way.loc i t 0)

lemma Shot.cost (g : Shot w i b d u P y z) :
    R ≲ 1 ∧ p ≐ frac₀ ∧ p ≐ K⁻¹ / R ∧ p ≲ 1 ∧
      Ev (0 < p ∧ 0 < frac₀ ∧ 0 < R) := by
  have hv : Ev (0 < frac₀ ∧ 0 < R) :=
    w.scale.a_pos.mono fun h => ⟨div_pos (pow_pos h _) (rho_pos h.ne' _), rho_pos h.ne' _⟩
  ugrow [hv, weigh w.scale z, rr_size w.scale z, w.scale.K_pos, w.scale.K_sub, g.z_base,
    radius_le z]

lemma far_rates (hf : Ev (Forward.Far K z)) :
    r ≐ R ∧ Ev (frac₀ ≤ 1 / 2) :=
  let e := far_cost w.scale hf
  ⟨by ugrow [e.1, (weigh w.scale z).1], by ugrow [e.2.1]⟩

local macro "venue_norm" : tactic =>
  `(tactic| dsimp only [Pier.a, Pier.cost, Games.Venue.harbor, Harbor.pier, Loc.venue])

namespace Shot
variable (g : Shot w i b d u P y z)
include g

lemma even (θ : Hy ℝ) : (H).pier.Angle z θ (a ^ 2 / R) (halfEven u.2.2) :=
  (g.glint.even _ _ g.dz).mono (by venue_norm; ugrow [w.scale.a_sub, g.cost])

lemma odd (θ : Hy ℝ) : (H).pier.Angle z θ (a / R) (halfOdd u.2.2) := by
  simp only [odd_eq]
  exact (g.stamp.wave _ _ g.dz).sub ((g.even θ).mono (by venue_norm; ugrow [w.scale.a_sub]))

lemma odd_rapid (hcold : (H).pier.Cold z) (n : ℕ) (θ : Hy ℝ) :
    (H).pier.Angle z θ (a / R * frac₀ ^ n) (halfOdd u.2.2) := by
  simp only [odd_eq]
  exact (g.glint.rapid n _ _ g.dz hcold).sub
    ((g.glint.rapid_even n _ _ g.dz hcold).mono (by venue_norm; ugrow [w.scale.a_sub]))

lemma rays (hf : Ev (Forward.Far K z)) (θ : Hy ℝ) :
    (H).pier.Angle z θ r⁻¹ ℓ := by
  have e := g.glint.odd _ θ g.dz (far_rates hf).2
  have v : (H).pier.Angle z θ (a / R) (a • ℓ) := by
    refine ((g.odd θ).sub (e.mono (by venue_norm; ugrow [g.cost, w.scale.a_sub]))).congr ?_
    exact .of_forall (.of_forall fun _ => (sub_sub_cancel _ _).symm)
  have v' : (H).pier.Angle z θ (a⁻¹ * (a / R)) (a⁻¹ • a • ℓ) :=
    (JAt.const (by simp only [Real.norm_eq_abs]; ugrow [])).smul v
  refine (v'.mono (by venue_norm; ugrow [(far_rates hf).1])).congr ?_
  filter_upwards [w.scale.a_pos] with _ h
  rw [inv_smul_smul₀ h.ne']

omit g in
lemma little (hf : Ev (Forward.Far K z)) : Ev (frac₀ < 7 / 10) :=
  (far_rates hf).2.mono fun h => h.trans_lt (by norm_num)

lemma cold (hoff : Ev (¬ Active w.site b y)) : (H).pier.Cold z := by
  refine cold_off g.fire.core Shoot.range g.dz (by norm_num : (0 : ℝ) < 4) ?_
  filter_upwards [g.page, hoff] with _ h off
  intro s'
  exact fun a' => off (h.active (s' := s') (h.chart ▸ a'))

end Shot

namespace Roll
variable (g : Roll w i b d u P y z χ σ o)
include g

lemma mat : TameAt β (fun t => J (σ t)) o :=
  g.plot.jet.comp_left (g.matrix.congr_point (g.plot.hit.mono fun h => h.symm))

lemma mean : SmoothJetAt β (a ^ 2) (P.V ∘ χ) o :=
  (sj_mulVec g.mat (g.plot.slow (g.stamp.mean _ g.dz))).congr
    (g.roll.mono fun h => h.mono fun _ e => e.V)

lemma lag [SnapshotAPI] :
    SmoothJetAt β R (fun t => Φᵢ (χ t) - time₀ (χ t)) o := by
  refine (g.plot.slow (f := fun z' => (q).c.phase a u ((q).c.chart z') - z' 0)
    ((SnapshotAPI.lag g.hall g.stamp).phase _ g.dz)).congr ?_
  filter_upwards [g.roll] with _ h
  filter_upwards [h] with t e
  rw [e.chart, e.vertex]; rfl

lemma wave {A : Hy ℝ} {v : Hy WaveFn} {θ : Hy ℝ}
    (hv : (H).pier.Angle z θ A v) :
    SmoothJetAt β (K⁻¹ * A)
      (fun t : X × ℝ => J (σ t.1) *ᵥ (K⁻¹ • v (σ t.1, t.2))) (o, θ) :=
  sj_mulVec (bump g.mat θ)
    ((JAt.const (by simp only [Real.norm_eq_abs]; ugrow [])).smul (g.plot.wave hv))

lemma dim {phase' : Hy (X → ℝ)}
    (lag : TameAt β (fun t => K * (Φᵢ (χ t) - phase' (χ t))) o)
    {e : Hy ℝ}
    (wo : ∀ θ : Hy ℝ, (H).pier.Angle z θ (a / R * e) (halfOdd u.2.2))
    (we : ∀ θ : Hy ℝ, (H).pier.Angle z θ (a ^ 2 / R * e) (halfEven u.2.2)) :
    Pattern.Dim w.toLoc P χ o e phase' where
  odd θ := by
    refine ((shift_angle lag θ (fun t => g.wave (wo t))).mono (by ugrow [g.cost])).congr ?_
    filter_upwards [g.roll] with _ h
    exact (continuousAt_fst.eventually h).mono fun _ m => m.odd _ _ _ rfl
  even θ := by
    refine ((shift_angle lag θ (fun t => g.wave (we t))).mono (by ugrow [g.cost])).congr ?_
    filter_upwards [g.roll] with _ h
    exact (continuousAt_fst.eventually h).mono fun _ m => m.even _ _ _ rfl

/-- In the diffraction core, the phase shift from local time costs at
most a sub-power on this plot. -/
lemma central [SnapshotAPI] (hc : Ev (¬ Forward.Far K z)) :
    Pattern.Dim w.toLoc P χ o 1 time₀ := by
  apply g.dim
  · jgrow [g.lag, core_cost w.scale hc]
  · simp only [mul_one]; exact g.odd
  · simp only [mul_one]; exact g.even

lemma rapid (hoff : Ev (¬ Aperture w.site b y)) (n : ℕ) :
    Pattern.Dim w.toLoc P χ o (p ^ n) Φᵢ := by
  have t := g.cold (hoff.mono fun h e => h e.aperture)
  have v : frac₀ ^ n ≲[β] p ^ n := (β).of_bound (g.cost.2.1.2.pow n)
  exact g.dim (by simp only [sub_self, mul_zero]; exact .zero)
    (fun _ => (g.odd_rapid t _ _).mono (.mul .rfl v))
    (fun _ => (g.glint.rapid_even _ _ _ g.dz t).mono (.mul .rfl v))

/-- Off core, on an aperture: we can line up the phases locally. The
odd error has size at most `a * p * (p + a^2)`, the even fluctuation
at most `a^2 * p * (p + a^2)`, up to the sub-power allowance. -/
lemma matching (hf : Ev (Forward.Far K z)) (ha : Ev (Aperture w.site b y))
    {t : Hy ℝ} (ht : p * (p + a ^ 2) ≲[β] t) :
    Pattern.Match w.toLoc P χ o t := by
  have sel : Ev (∀ᶠ v in 𝓝 o, Aperture w.site b (χ v)) := by
    filter_upwards [g.page, g.near, ha] with _ h v m
    exact (v.eventually (h.selected m)).mono fun _ => And.left
  constructor
  · intro θ
    have e := g.wave (g.glint.odd _ θ g.dz (far_rates hf).2)
    refine (e.mono (by venue_norm; ugrow [ht, g.cost])).congr ?_
    filter_upwards [g.roll, sel] with _ h m
    exact (continuousAt_fst.eventually (h.and m)).mono fun _ v => v.1.rem v.2 _
  · intro θ
    have e := g.wave (g.glint.even _ θ g.dz)
    refine (e.mono (by venue_norm; ugrow [ht, g.cost])).congr ?_
    filter_upwards [g.roll, sel] with _ h m
    filter_upwards [continuousAt_fst.eventually (h.and m)] with v n
    simpa only [add_zero] using! n.1.even v.2 (P.Φ _) 0 (by rw [n.1.Φ n.2, sub_self, mul_zero])

lemma amp (hf : Ev (Forward.Far K z)) : SmoothJetAt β r⁻¹ (P.A ∘ χ) o := by
  have v (θ : Hy ℝ) : SmoothJetAt β r⁻¹ (fun t => J (σ t) *ᵥ ℓ (σ t, θ)) o := by
    apply sj_mulVec g.mat
    refine (g.plot.wave (g.rays hf θ)).comp_centered (f := fun v => (v, θ)) ?_
    simp only [Prod.mk_sub_mk, sub_self]
    exact JAt.id_center.prodMk .zero
  exact ((v _).prodMk (v _)).congr (g.roll.mono fun h => h.mono fun _ e => e.A)

lemma angle (hf : Ev (Forward.Far K z)) (j : Bool) :
    SmoothJetAt β (a ^ 2 * r) (fun t => P.φ i j (χ t) - rawPhase w.site i j (χ t)) o := by
  refine ((g.plot.slow (g.stamp.phase (side j) _ g.dz)).mono
    (by venue_norm; ugrow [(far_rates hf).1])).congr ?_
  filter_upwards [g.roll, g.page, g.near, Shot.little hf] with _ roll h m v
  filter_upwards [roll, m.eventually (h.off_fringe v)] with t n v
  exact n.angle j (n.vertex ▸ v)

end Roll

/-! ## Eikonal in the chamber

The defect estimate is given in zoom affine coordinates with a zoom metric,
from the local expansion. Transport the symbolic value to chamber variables;
the inverse time span costs less than any positive power of K.
-/

local notation "G" => Pattern.g (Pattern.toCanon P w.site b)

namespace Shot
variable (g : Shot w i b d u P y z)
include g

lemma small_mean : ‖P.V y‖ ≺[β] 1 := by
  have e : SmoothJetAt β (a ^ 2) (fun _ : ℝ => J z *ᵥ u.1 z) 0 :=
    sj_mulVec (.const g.matrix.val) (.const ((g.stamp.mean _ g.dz).bound))
  ugrow [e.val, w.scale.a_sub, g.page.mono fun h => congrArg norm h.V]

variable [SnapshotAPI]

lemma eik_value (j : Bool) :
    Ev ((q).c.eik a u (side j) z =
      w.site.way.span i ^ 2 * symb (G y) (grad (P.φ i j) y)) := by
  have hp : Ev (ContDiffAt ℝ ∞ (P.φ i j) (w.site.way.blow i x)) := by
    filter_upwards [g.page, g.cd_branch j] with _ h v
    rwa [h.good.blow_zoom h.has]
  have hv : ‖P.V y‖ ≺[Budget.level 1] 1 :=
    fun t => g.small_mean (t.mono w.toLoc.level_le_sub)
  filter_upwards [g.page, g.x_small, g.seat.eik g.x_small hp hv] with _ h hx v
  have m : w.site.way.link i x *ᵥ P.V y = (q).c.slow u x := by
    rw [h.V, h.j_eq, back, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det _ hx)),
      Matrix.one_mulVec, ← h.inverse]
    rfl
  have t : P.φ i j ∘ w.site.way.blow i = (q).c.branch a u (side j) := by
    rw [h.φ]
    funext t
    simp only [Function.comp_apply, h.good.zoom_blow h.has]
    rfl
  rw [m, t, h.good.blow_zoom h.has] at v
  rw [Cove.eik, h.chart, h.side_id]
  exact v

lemma eik (hf : Ev (Forward.Far K z)) (j : Bool) :
    symb (G y) (grad (P.φ i j) y) ≲[β] a ^ 2 / K := by
  have v : (q).c.eik a u (side j) z ≲[β] a ^ 6 :=
    (g.focus 6).eik _ _ g.dz (far_rates hf).2
  ugrow [g.eik_value j, v, g.fare.span.2.mono w.toLoc.level_le_sub, w.scale.a_pow]

omit [SnapshotAPI] in
lemma project (hf : Ev (Forward.Far K z)) (ha : Ev (Aperture w.site b y)) :
    Ev (P.Φ =ᶠ[𝓝 y] P.φ i (incoming w.site b y) ∧
      rawPhase w.site i (incoming w.site b y) =ᶠ[𝓝 y] w.site.way.phase b) := by
  filter_upwards [g.page, little hf, ha] with _ h v a'
  exact h.project_near v a'

end Shot

/-! ## Ray matching -/

local notation "ray" => Lamp.ray (w.site.lamp i) q d

lemma Shoot.miss [Flint.API] [Transit] (g : Shoot w i b d u P) {t : ℝ} (ht : 0 < t) :
    Ev (∀ y z, Page w.site i b d u P y z → ∀ s, w.site.way.zoom i y ∉ (q).lane s t →
      ∀ θ, ray s (z, θ) = 0) := by
  have e : Ev (∀ s z, diamond D₀ z → (q).c.chart z ∉ (q).lane s t →
      ∀ θ, ray s (z, θ) = 0) :=
    eventually_all.mpr fun s =>
      mute g.fire.core Shoot.range (g.fire.streams Shoot.range s).regular ht
  filter_upwards [e] with _ e _ _ h s m
  exact e s _ h.dz (h.chart.symm ▸ m)

namespace Shot
variable [Flint.API] [Transit] (g : Shot w i b d u P y z)
include g

lemma quiet (ha : Ev (¬ Active w.site b y)) (clear : Ev (¬ ThinBox w.site b y ∨ 0 < r)) :
    Ev (P.A =ᶠ[𝓝 y] 0) := by
  filter_upwards [g.page, ha, clear, g.miss zero_lt_two] with _ h m k v
  filter_upwards [h.nhd, h.off k m] with t h off
  have e (s) := v _ _ h s (off s)
  rw [h.A]
  simp [Lamp.castLight, e, shots]

lemma branch (j : Bool) :
    Ev (P.branch w.site b j y = shots (J z) (fun θ => ray (side j) (z, θ))) := by
  filter_upwards [g.page, g.miss (by norm_num : (0 : ℝ) < 10)] with _ h v
  rw [Pattern.branch]
  split
  · next a' =>
      rw [h.A]
      have e := v _ _ h (side (!j))
        (fun m => Bool.not_ne_self j (((h.sees _).mp m).2.symm.trans a'.2))
      cases j <;> simp [side] at e <;> simp [Lamp.castLight, e, side]
  · next m =>
      have e := v _ _ h _ (mt (h.sees j).mp m)
      simp [shots, e]
      rfl

lemma axis (hf : Ev (Forward.Far K z)) (j : Bool) :
    ‖r • P.branch w.site b j y - P.tr i j (z 0) (dir (sp z))‖ ≲[β] r := by
  refine .trans (.of_ev_eq ?_) (picture_bound g.fire Shoot.range g.mild
    (g.dz.and (far_cost w.scale hf).2.2) j)
  filter_upwards [g.page, g.branch j] with _ h t
  rw [t, Pattern.tr, h.agrees.trace]
  rfl

end Shot

lemma Shoot.trace [Flint.API] (g : Shoot w i b d u P) (t : Hy ℝ) (n : Hy (V 3))
    (h : Ev (|t| ≤ Way.L ∧ rad n = 1)) : TameAt β (P.trace i) (t, n) :=
  (outline_tame g.fire Shoot.range g.mild _
    (h.mono fun m => ⟨m.1.trans_lt (by norm_num [Way.L]), m.2⟩)).congr
      (g.film.mono fun h => by rw [h.agrees.trace]; exact .rfl)

/-! ## Also in the exterior regime -/

namespace Shot
variable (g : Shot w i b d u P y z)
include g

lemma away (hw : Ev (¬ ThinBox w.site b y)) : Away z := by
  intro t
  have v : Ev (‖z‖ < Way.L / 200) :=
    t.ev (continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num [Way.L])))
  exact ev_not.mp (by
    filter_upwards [g.page, hw] with _ h m
    exact (h.wide m).not_gt) v

lemma width (hw : Ev (¬ ThinBox w.site b y)) (ha : Ev (Aperture w.site b y)) : 1 ≲ r := by
  have v : Ev (Way.L / 500 ≤ r) := by
    filter_upwards [g.page, hw, ha] with _ h m k
    exact h.width m k
  ugrow [v, Way.L_pos]

lemma mean (hw : Ev (¬ ThinBox w.site b y)) : SmoothJetAt β (a ^ 2) P.V y := by
  have v := g.stamp.clear _ g.dz (g.away hw)
  refine (g.loc.comp_left ((sj_mulVec g.matrix v).congr_point g.vertex)).congr ?_
  exact g.page.mono fun h => h.nhd.mono fun _ m => m.V

lemma mute (hw : Ev (¬ ThinBox w.site b y)) (ha : Ev (¬ Active w.site b y)) :
    Ev (∀ᶠ y' in 𝓝 y, ∀ θ, P.U (y', θ) = P.V y') := by
  filter_upwards [g.page, g.stamp.hush _ g.dz (g.away hw) (g.cold ha)] with _ h m
  rw [← h.vertex] at m
  filter_upwards [h.nhd, h.loc_cd.continuousAt.eventually m] with t h m θ
  rw [h.U, m, smul_zero, Matrix.mulVec_zero, add_zero]

lemma regular [SnapshotAPI] (hw : Ev (¬ ThinBox w.site b y)) (ha : Ev (Aperture w.site b y)) :
    Pattern.Regular w.toLoc b G P y := by
  have m := g.width hw ha
  have hf := far_of w.scale m
  have t := g.roll m
  obtain ⟨j, e⟩ : ∃ j, Ev (incoming w.site b y = j) := by
    rcases ev_or.mp (.of_forall (show incoming w.site b y = false ∨ incoming w.site b y = true
        from by cases incoming w.site b y <;> simp)) with m | m <;> exact ⟨_, m⟩
  have v := g.project hf ha
  refine ⟨?_, .trans (.of_ev_eq ?_) (g.eik hf j), (t.amp hf).mono (by ugrow [m]), ?_⟩
  · refine ((t.angle hf j).mono (by ugrow [(far_rates hf).1, g.cost])).congr ?_
    filter_upwards [e, v] with _ e v
    rw [← e]
    exact v.1.sub v.2.symm
  · filter_upwards [e, v] with _ e v
    rw [grad_congr v.1, e]
  · exact t.matching hf ha (by
      ugrow [(far_rates hf).1, m, w.scale.a_pow, g.cost, w.scale.a_sub])

lemma edge [Flint.API] [Transit] [SnapshotAPI] : Pattern.Edge w.toLoc b 0 G P y :=
  ⟨g.smooth, g.periodic, fun hw => ⟨by simpa using g.mean hw,
    fun ha => (g.quiet ha (hw.mono Or.inl)).and (g.mute hw ha),
    g.regular hw⟩⟩

end Shot

/-! ## The focusing estimates -/

lemma center_dia {v : X} (hv : ‖v‖ ≤ Way.L) : v ∈ dia D₀ := by
  have ht : |v 0| ≤ Way.L :=
    (norm_le_pi_norm v 0).trans hv
  have hr : rad (sp v) ≤ 2 * Way.L :=
    (rad_le _).trans
      (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
        ((norm_sp_le _).trans hv) (norm_nonneg _) zero_le_two)
  change |v 0| + 2 * rad (sp v) < D₀
  linarith only [ht, hr, Way.L_pos]

lemma Shoot.center [Flint.API] [Transit] [SnapshotAPI] (g : Shoot w i b d u P) :
    Pattern.Core w.toLoc b 0 G P i := by
  refine ⟨g.trace, fun z hz => ?_⟩
  have m := g.lens_roll (hz.mono center_dia)
  refine ⟨by simp only [Pi.zero_apply, sub_zero]; exact m.mean, m.central, fun hf => ?_⟩
  exact {
    phase := m.angle hf
    eik := fun j => (m.eik hf j).trans (by ugrow [m.cost])
    branch := fun ha => (m.project hf ha).mono And.left
    amp := m.amp hf
    quiet := fun ha => m.quiet ha ((far_cost w.scale hf).2.2.mono Or.inr)
    axis := fun j => (m.axis hf j).trans (by ugrow [(far_cost w.scale hf).2.2])
    leading := fun ha => m.matching hf ha .rfl
    tail := fun ha => ⟨_, m.lag.mono (by ugrow [(far_rates hf).1]), m.rapid ha⟩ }

end Ports

open Ports

theorem Windows.assemble [Stage.Setup] [Flint.API] [Transit] [SnapshotAPI]
    [Bank.SpotAPI] [Bank.ZoomAPI] : Windows where
  good {w} hw {i b} hi {d} hd {u} stamp glint focus {P} agrees := by
    have k := hi.mono And.left
    have hc := Stage.Setup.core hw k
    have s : Shoot w i b d u P := by
      refine ⟨?_, hw, hw.seat k, ⟨hc, Stage.Setup.flux hw k, Stage.Setup.ready hw k, hd⟩,
        stamp, glint, focus⟩
      filter_upwards [hw.climate.rig.good, hc.core, hi, (hw.climate.H_huge k).one_lt,
        agrees, w.scale.a_pos, w.scale.a_pow, hw.equipped] with _ h c i t e ap a eq
      exact ⟨h, c, i.1, i.2, t, e, ap, a, fun _ hx => ((eq.effective i.1).laws hx).link_det⟩
    refine ⟨fun y hy => ?_, s.center⟩
    exact Shot.edge (z := w.site.way.loc i y) ⟨s, (s.film.and hy).mono fun e => e.1.page e.2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Through.Windows.assemble

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through
