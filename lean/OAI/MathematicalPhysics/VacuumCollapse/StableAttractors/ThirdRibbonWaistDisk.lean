module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonWaistPacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt

/-!
# Thin disk: extracting the potential

Implementation file.

On an unrotated slab (disk of radius ℓ^.88, |t| ≤ ℓ), project the
slow metric correction onto its only significant component and freeze
the basis change on axis; call the result `projected`. We estimate its
Laplacian using the solver's Poisson law; the gain first holds on the
waist where we have the Fermi identities and then extends to the slab
as a `Twin` estimate (also for one time derivative). The source intensity
is similarly known through the time derivative (Packet). This gives a
tiny Laplacian of the mismatch with our explicit annular model potential.

Thus gradients agree throughout the slab, by maximum principle and the
strong estimates for both gradients on the outer boundary (`mismatch_grad`).

Finally we restore the full coordinate change on the hollow core (after
rotation), estimating the error in our projection and giving the final
model comparison and jet formulas there. We treat the coordinate change
for the fast field as well; here we distinguish the components not just
by the solver's estimates but also by suppression of TT on the hollow
core since our waist datum is annular.

`Rig`: facts using only the geometric and profile hypotheses.
`GoodWave`: also using a solver output (or in fact just the Strong bounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
namespace Ribbon.Test
open scoped Dominance
open Gauge Filter Set Topology ER Profile WaistGeom

variable {P ι E F κ : Type} {N : ℕ}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open WC
attribute [local simp] ixt_zero ixt_tx ixt_last

/-! ## Geometry of the projection -/

structure Rig (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (a : ℋ (P → Ann N)) : Prop
    extends T.WC p g a where
  fer : T.Fermi p g

-- The embeddings admit even isotropic costs. We frequently allow huge powers of R
-- (`fee`) and track just the power of ℓ together with the slow taper (`rate`).

abbrev isoCap (T : Test ι) [Cur] : X 4 := fun _ => T.R
abbrev fee (T : Test ι) := (T.R ^ (10^30 : ℝ) : ℋ ℝ)
abbrev rate (T : Test ι) [Cur] (x : X 4) (q : ℝ) := T.s.ℓ ^ q * T.taper (x 0)^2

def centerX (x : X 4) := axisPt (axisKey x)

def beta (g : Tube) (s : Span) (x : X 4) :=
  weight g (centerX x) * (s.d (x 3) * (j g s (centerX x))⁻¹)^2

def pee (Q : Fields) (x : X 4) := Q.p x s(0, 0)

/-- Project to the 00 slot, pre-accounting for change of basis and weight, frozen on axis.
Only here projected onto a single slot; occupancy errors estimated below in `pX_diff`. -/
def projected (g : Tube) (s : Span) (Q : Fields) (x : X 4) :=
  beta g s x * pee Q x

local macro "tally " h:ident " [" facts:term,* "]" : tactic => do
  let args := #[(← `(($h).toValid.sep))] ++ facts.getElems
  `(tactic| (
    try dsimp only [fee, rate, seedSize, diskRadius, Span.lam]
    dominance +defeq only [$args,*]))

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {a : ℋ (P → Ann N)}
  {L : ℋ (P → Four ℂ)} {Q : ℋ (P → Fields)}
  {x : ℋ (X 4)} {s : ℋ ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.fcost {c : ℋ (ι → ℝ)} {d e : ℋ (κ → ℝ)} {f : ℋ (P × E → F)}
    {G : Gauge} {m : Mask (ι ⊕ κ)} {x : ℋ E}
    (hf : G.Sym ⊤ f (p, x) (Sum.elim c d) s m)
    (h : ∀ i, G.Dom (d i) (e i)) :
    G.Sym ⊤ f (p, x) (Sum.elim c e) s m :=
  hf.cost (by rintro (i | i); exact Dom.refl; exact h i)

private lemma axis_fit (u : ℋ ℝ) :
    T.JF p u (fun _ => T.R) T.hollowCap (fun z => ixt z.2 0 0) := by
  refine Fits.route fun i => ?_
  cases i using tx_cases with
  | zero => exact .inl ⟨.inr (), rfl, fun _ => rfl⟩
  | tx i => exact .inr ⟨0, fun _ => by simp⟩
  | last => exact .inr ⟨0, fun _ => rfl⟩

private lemma center_fit {c : ℋ (X 4)} : T.JF p x c c (fun z => centerX z.2) := by
  refine Fits.route fun i => ?_
  cases i using tx_cases with
  | zero => exact .inl ⟨.inr 0, rfl, fun _ => rfl⟩
  | tx i => exact .inr ⟨0, fun _ => by simp [centerX, axisPt]⟩
  | last => exact .inl ⟨.inr 3, rfl, fun _ => rfl⟩

namespace Rig
open scoped Est
variable (h : T.Rig p g a)
include h

lemma iso_core (i) : T.K.g.Dom (T.isoCap i) (T.coreCap i) := (h.core i).2.1

lemma disk_center (hx : T.Disk x) : T.Disk (centerX x) :=
  disk_ixt hx.label (by
    simp only [norm_zero, diskRadius]
    dominance only [h.ℓ_pos]) hx.time

lemma cap_info (hx : T.Disk x) (i) :
    T.K.g.Dom (T.s.slow T.R x i) T.R ∧
    T.K.g.Dom (T.s.edge T.R x i) (T.s.W T.R x) ∧
    T.K.g.Dom (T.s.edge T.R x i) (T.coreCap i) := by
  have ht := (h.inside hx).time
  obtain ⟨_, _, _, _, he, hs, hw⟩ := h.caps ht i
  exact ⟨by dominance only [hs, h.par ht i, h.depth hx.time],
    by dominance only [hw, h.par ht i, h.depth hx.time], he⟩

private lemma fine {f : ℋ (P → X 4 → F)} {r : ℋ (X 4 → ℝ)}
    (hf : T.Fine p f r) (hx : T.Disk x) (hr : T.K.g.Dom (r x) 1) :
    T.JS p x T.isoCap T.R (fun z => f z.1 z.2) := by
  have hy := h.inside hx
  have hw := hf x hy [] (by simp)
  change T.K.g.Sym ⊤ _ _ _ (T.s.R0 ^ (0.000001 : ℝ) * r x) _ at hw
  refine (hw.cost ?_).mono ?_
  · rintro (i | i)
    · change T.K.g.Dom (T.w (x 3) i / T.R ^ (0.5 : ℝ)) (T.w 0 i)
      tally h [h.uniform hy.time h.waistTime i]
    · exact (h.cap_info hx i).1
  · tally h [hr]

lemma A_iso (hx : T.Disk x) (i k) :
    T.JS p x T.isoCap T.R (fun z => (g z.1).A T.s z.2 i k) := by
  have ht := (h.inside hx).time
  exact h.fine (h.geo.A i k) hx (by
    dominance +defeq only [h.par ht i, h.par ht k])

lemma j_iso (hx : T.Disk x) :
    T.JS p x T.isoCap (T.R^2) (fun z => j (g z.1) T.s z.2) := by
  have hf := h.fine h.geo.frm hx Dom.refl
  have hd := h.fine (h.geo.dj 0) hx (show T.K.g.Dom (1 : ℋ ℝ) 1 from Dom.refl)
  unfold j Tube.djFrame Mat.mm
  exact Sym.sum _ fun k _ => ((hd.apply k).mul ((hf.apply k).apply 0)).mono (by dominance)

lemma jinv_iso (hx : T.Disk x) :
    T.JS p x T.isoCap T.R (fun z => (j (g z.1) T.s z.2)⁻¹) :=
  h.fine h.geo.djFrame_inv hx Dom.refl

lemma M_iso (hx : T.Disk x) (i k) :
    T.JS p x T.isoCap (T.R ^ 2) (fun z => M (g z.1) z.2 i k) := by
  have he := (h.fer.emb _ (h.inside hx) hx.time).1
  have hi := h.fine h.geo.frm_inv hx Dom.refl
  unfold M Mat.mm
  exact Sym.sum _ fun l _ => (((hi.apply i).apply l).mul ((he.rpd k).apply l)).mono
    (by dominance +defeq only)

lemma weight_iso (hx : T.Disk x) :
    T.JS p x T.isoCap 1 (fun z => weight (g z.1) z.2) := by
  obtain ⟨he, C, hC⟩ := h.fer.emb _ (h.inside hx) hx.time
  refine (he.apply 0).smooth (g := fun u => Real.exp (-2 * u))
    (S := Icc (-C) C) (fun _ _ => by est) (.of_compact isCompact_Icc ?_)
  evt [hC]
  exact abs_le.mp (by simpa using hC)

lemma d_iso (hx : T.Disk x) :
    T.JS p x T.isoCap 1 (fun z => T.s.d (z.2 3)) := by
  have ht : T.JS p x T.isoCap 1 (fun z => z.2 3) :=
    Sym.fibreCoord 3 (by
      change T.K.g.Dom _ (T.R * 1)
      tally h []) (by
      change T.K.g.Dom (x 3) _
      tally h [hx.time])
  exact (((Sym.const (Dom.of_ordinary h.good.κ_bound)).mul ht).mono
    (by dominance)).drift.exp (h.depth hx.time).1

variable [fι : Fintype ι]
include fι

lemma beta_iso (hx : T.Disk x) :
    T.JS p x T.isoCap (T.R ^ 2) (fun z => beta (g z.1) T.s z.2) := by
  have hy := h.disk_center hx
  have hw := (center_fit (x := x)).wire (h.weight_iso hy)
  have hi := (h.d_iso hx).mul ((center_fit (x := x)).wire (h.jinv_iso hy))
  simp only [beta, sq]
  exact (hw.mul (hi.mul hi)).mono (by dominance +defeq only)

/-- Gain the transverse radius in subtracting a quantity frozen on axis. -/
lemma off_axis {f : ℋ (P × X 4 → ℝ)} {ρ : ℋ ℝ}
    (hx : T.Disk x) (hb : T.K.g.Dom (xx x) ρ) (hr : T.K.g.Dom T.s.ℓ ρ)
    (hf : ∀ y : ℋ (X 4), T.Disk y → T.JS p y T.isoCap s f) :
    T.JS p x T.coreCap (ρ * (s * T.R))
      (fun z => f z - f (z.1, centerX z.2)) := by
  refine fibre_difference (s := s) (a := Prod.snd) (Fits.snd_proj.cost_right h.iso_core)
    (center_fit.cost_right h.iso_core) ?_ ?_
  · intro u hu
    have hz : Ev (‖u • xx x‖ ≤ T.diskRadius) := by
      evt [hu, hx.rad] with hu hr
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hr
    refine (hf _ (disk_ixt hx.label hz hx.time)).here ?_
    evt []
    dsimp only
    congr 1
    ext i
    cases i using tx_cases <;> simp [xx, centerX, axisPt, axisKey]
  · intro i
    refine ⟨ρ, ?_, Dom.refl⟩
    cases i using tx_cases <;>
      simp only [centerX, Axes.coord_pi, Pi.sub_apply, axisPt, axisKey,
        ixt_zero, ixt_last, ixt_tx, sub_self, Pi.zero_apply, sub_zero]
    · exact Sym.zero
    · exact (h.xx_sym hb hr).apply _
    · exact Sym.zero

omit fι
variable {w : ℋ ℝ}

omit h in
lemma dtPos : Ev (0 < T.s.dt (x 3)) := Ev.all (dt_pos _ _)

lemma p_edge (hq : T.Bounds p Q w) (hx : T.Disk x) (i) :
    T.JS p x (T.s.edge T.R x) (w * T.rate x 1 * T.fee / T.s.W T.R x ^ band i)
      (fun z => (Q z.1).p z.2 i) := by
  have hy := h.inside hx
  refine (h.toZero hy.time (hq.p i _ hy 0)).mono ?_
  unfold pRad; tally h [h.depth hx.time, dtPos (T := T) (x := x)]

lemma p_core (hq : T.Bounds p Q w) (hx : T.Disk x) (i) :
    T.JS p x T.coreCap (w * T.rate x 1 * T.fee)
      (fun z => (Q z.1).p z.2 i) := by
  refine ((h.p_edge hq hx i).fcost fun j => (h.cap_info hx j).2.2).mono ?_
  dominance +defeq only [h.sep, h.W x]

lemma p_rest (hq : T.Bounds p Q w) (hx : T.Disk x)
    (hb : T.K.g.Dom (xx x) T.s.ℓ) (i) (hi : i ≠ s(0, 0)) :
    T.JS p x T.coreCap (w * T.rate x 2 * T.fee)
      (fun z => (Q z.1).p z.2 i) := by
  refine ((h.p_edge hq hx i).fcost fun j => (h.cap_info hx j).2.2).mono ?_
  have hw : T.K.g.Dom T.s.ℓ⁻¹ (T.s.W T.R x) := by unfold Span.W; tally h [hb]
  have : 1 ≤ band i := by rw [band, ite_eq_right hi]; split <;> decide
  tally h [this, hw]

include fι

lemma projected_est (hq : T.Bounds p Q) (hx : T.Disk x) :
    T.JS p x T.coreCap (T.rate x 1 * T.fee ^ 2)
      (fun z => projected (g z.1) T.s (Q z.1) z.2) :=
  (((h.beta_iso hx).fcost h.iso_core).mul (h.p_core hq hx s(0, 0))).mono (by tally h [])

lemma projected_edge (hq : T.Bounds p Q) (hx : T.Disk x) (he : Ev (‖xx x‖ = T.diskRadius)) (i) :
    T.Twin p x (T.rate x 0.1)
      (fun z => pd (tx i) (projected (g z.1) T.s (Q z.1)) z.2) := by
  have he' (j) : T.K.g.Dom (T.isoCap j) (T.s.edge T.R x j) := by
    obtain ⟨_, _, hs, he, _⟩ := h.caps (h.inside hx).time j
    exact hs.trans he
  have hp := ((h.beta_iso hx).fcost he').mul (h.p_edge hq hx s(0, 0))
  refine (h.twin ((hp.rpd (tx i)).fcost fun j => (h.cap_info hx j).2.2)).mono ?_
  have hw : T.K.g.Dom (T.s.W T.R x) (T.s.ℓ^(-0.89 : ℝ)) := by
    unfold diskRadius at he
    unfold Span.W; tally h [he]
  simp only [band, ↓reduceIte, pow_zero]
  tally h [hw, (h.cap_info hx (tx i)).2.1]

end Rig

/-! ## Recovering the Poisson law -/

private lemma projected_lap {Q : Fields} {g : Tube} {s : Span} {x : X 4}
    (hp : CAt 2 (pee Q) x) (hf : CAt 2 (projected g s Q) x) :
    lap (projected g s Q) x = beta g s x * lap (pee Q) x := by
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y := sheet (x 0) (x 3) 1
  let c := beta g s x • ContinuousLinearMap.id ℝ ℝ
  have he : Y (xx x) = x := by simpa only [Y, sheet, one_smul] using ixt_xx x
  rw [← he] at hp hf
  have h₁ := pds_sheet [i, i] hp
  have h₂ := pds_sheet [i, i] hf
  have hc := pds_clm c [i, i] (hp.chain ((sheet_reg _ _ _ _).lower le_top))
  change pds _ (fun z => projected g s Q (sheet (x 0) (x 3) 1 z)) _ =
    beta g s x * pds _ (fun z => pee Q (sheet (x 0) (x 3) 1 z)) _ at hc
  rw [h₁, h₂] at hc
  dsimp only [Y] at he hc
  simpa [he, pds_cons, pds_nil] using hc

private def residual (g : Tube) (s : Span) (Q : Fields) (b : Incoming) (x : X 4) :=
  lap (projected g s Q) x + Complex.normSq (g.chief s b x) * (s.lam^2)⁻¹

private def driftA (g : Tube) (s : Span) (Q : Fields) (x : X 4) :=
  ∑ i, ∑ k, (g.A s x (tx i) (tx k) - g.A s (centerX x) (tx i) (tx k)) *
    pd (tx i) (pd (tx k) (pee Q)) x

/-- Where the Fermi identities are available, subtract the drift of the second order
coefficient from axis and identify the residual. This is where all normalization
factors of the beam source are matched to the metric projection. -/
private lemma residual_eq {Q : Fields} {g : Tube} {s : Span} {x : X 4}
    (hp : CAt 2 (pee Q) x) (hf : CAt 2 (projected g s Q) x)
    (hw : WaistGeom.Point g s (centerX x)) (he : g.FermiPoint (centerX x)) (b : Incoming) :
    residual g s Q b x =
      ((j g s (centerX x))⁻¹)^2 *
        (s.d (x 3) * (g.poisson s b Q x - driftA g s Q x) -
         (j g s x - j g s (centerX x)) * (j g s x + j g s (centerX x)) *
          (Complex.normSq (g.chief s b x) * (s.lam^2)⁻¹)) := by
  have hj : j g s (centerX x) ≠ 0 := hw.val.e_transv
  have hd : s.d (x 3) ≠ 0 := (Real.exp_pos _).ne'
  have hav :
      g.poisson s b Q x - driftA g s Q x =
        (s.d (x 3) * weight g (centerX x)) * lap (pee Q) x +
        (j g s x / s.lam)^2 / s.d (x 3) * Complex.normSq (g.chief s b x) := by
    unfold Tube.poisson driftA lap j pee
    simp only [sub_mul, Finset.sum_sub_distrib, hw.screen he,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [show centerX x 3 = x 3 from rfl]
    abel
  rw [residual, projected_lap hp hf, hav, beta]
  field_simp
  ring

structure GoodWave (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (a : ℋ (P → Ann N))
    (L : ℋ (P → Four ℂ)) (Q : ℋ (P → Fields)) : Prop extends T.Rig p g a where
  strong : T.Strong p g (fun v => (a v).incoming T.s (g v) (L v)) Q

namespace GoodWave
variable [fι : Fintype ι] (h : T.GoodWave p g a L Q)
include h fι

private lemma beam_cost (hx : T.Disk x) :
    T.JS p x T.coreCap (T.rate x (-1.01))
      (fun z => Complex.normSq (T.shot g a L z.1 z.2) * (T.s.lam^2)⁻¹) := by
  have hz := h.shot_est L hx
  have hr := hz.clm Complex.reCLM
  have hi := hz.clm Complex.imCLM
  exact (((hr.mul hr).add (hi.mul hi)).mul (Sym.const Dom.refl)).mono (by tally h [])

private lemma drift_cost (hx : T.Disk x) :
    T.JS p x T.coreCap (T.rate x (-0.16))
      (fun z => driftA (g z.1) T.s (Q z.1) z.2) := by
  have hp := h.p_core h.strong.toBounds hx s(0, 0)
  unfold driftA
  refine Sym.sum _ fun i _ => Sym.sum _ fun k _ => ?_
  have hd := h.off_axis hx (ρ := T.diskRadius)
    (by dominance +defeq only [hx.rad]) (by tally h [])
    (f := fun z => (g z.1).A T.s z.2 (tx i) (tx k))
    (fun _ hy => h.A_iso hy _ _)
  refine (hd.mul ((hp.rpd (tx k)).rpd (tx i))).mono ?_
  simp only [coreCap, Span.core, ixt_tx]; tally h []

private lemma resid_cost (hx : T.Disk x) :
    T.JS p x T.coreCap (T.rate x (-1.01))
      (fun z => residual (g z.1) T.s (Q z.1) ((a z.1).incoming T.s (g z.1) (L z.1)) z.2) := by
  unfold residual lap
  refine Sym.add (Sym.sum _ fun i _ => ?_) (h.beam_cost hx)
  refine (((h.projected_est h.strong.toBounds hx).rpd (tx i)).rpd (tx i)).mono ?_
  simp only [coreCap, Span.core, ixt_tx]
  tally h []

private lemma resid_sharp (hx : T.Disk x) (ht : Ev (x 3 = 0)) :
    T.JS p x T.coreCap (T.rate x (-0.2))
      (fun z => residual (g z.1) T.s (Q z.1) ((a z.1).incoming T.s (g z.1) (L z.1)) z.2) := by
  have hy := h.inside hx
  have hd := h.disk_center hx
  have hi := ((center_fit (x := x)).wire (h.jinv_iso hd)).fcost h.iso_core
  have hs := ((h.j_iso hx).add ((center_fit (x := x)).wire (h.j_iso hd))).fcost h.iso_core
  have hj := h.off_axis hx (ρ := T.diskRadius)
    (by dominance +defeq only [hx.rad]) (by tally h [])
    (f := fun z => j (g z.1) T.s z.2) (fun _ hy => h.j_iso hy)
  have hp := (h.toZero hy.time (h.strong.poisson _ hy 0)).fcost fun i => (h.cap_info hx i).2.2
  have hb := h.beam_cost hx
  have hv := (h.d_iso hx).fcost h.iso_core
  refine (((hi.pow 2).mul ((hv.mul ((hp.mono ?_).sub (h.drift_cost hx))).sub
    (((hj.mul hs).mul hb).mono ?_))).mono ?_).congr ?_
  · unfold pRad; tally h [h.depth hx.time, Rig.dtPos (T := T) (x := x)]
  · tally h []
  · tally h []
  evt [h.fer.point _ hx.label, h.point_germ (h.inside hd), ht,
    (h.p_core h.strong.toBounds hx s(0, 0)).fib 2,
    (h.projected_est h.strong.toBounds hx).fib 2] with e w ht j k
  rw [← ht] at e
  have ck : Continuous (fun z : P × X 4 => axisKey z.2) := by unfold axisKey; fun_prop
  filter_upwards [((continuous_fst.prodMk ck).tendsto (p, x)).eventually e,
    ((continuous_fst.prodMk (axisPt_continuous.comp ck)).tendsto (p, x)).eventually w,
    j, k] with z e w j k
  exact residual_eq j k w e _

/-- Poisson residual small. Crude size ℓ⁻¹ on slab; sharp gain on waist (germ Fermi,
`residual_eq`, solver Poisson defect); promote to `Twin` with a mean value bound. -/
private lemma resid_twin (hx : T.Disk x) :
    T.Twin p x (T.rate x (-0.4))
      (fun z => residual (g z.1) T.s (Q z.1) ((a z.1).incoming T.s (g z.1) (L z.1)) z.2) := by
  refine h.step_twin (r := T.rate x (-1.01)) hx ?_
    (fun _ ht => h.resid_cost (disk_ixt hx.label hx.rad ht)) (by tally h [])
  exact (h.twin (h.resid_sharp (h.disk_drop hx) (Ev.all rfl))).mono (by
    simp only [rate, dropT, ixt_zero]; tally h [])

end GoodWave

/-! ## Maximum principle comparison on slab -/

namespace Rig
variable [fι : Fintype ι] (h : T.Rig p g a)
include h fι

omit fι in
private lemma dy_disk (hx : T.Disk x) :
    T.JS p x T.coreCap (T.s.ℓ ^ (-0.12 : ℝ)) (fun z => dy T.s z.2) :=
  h.dy_est (by tally h []) (by
    have hb := hx.rad; unfold diskRadius at hb
    tally h [hb])

lemma model_uc (hx : T.Disk x) {O : ℋ (P → Mat 2)}
    (hO : T.K.g.Sym ⊤ O p (T.w 0) 1 Mask.simple) :
    UCAt ⊤ (fun z => model (a z.1) T.s (O z.1) z.2) (p, x) := by
  intro n hn
  have hf := ((h.coefficients hx.label).uc.prod (rotate hO.liftLeft (h.dy_disk hx)).uc)
  evt [hf n hn, (h.shutter (x := x)).2.uc n hn] with f w
  have hc := ((pot_joint _ trivial).lower hn).chain f
  exact (contDiffAt_const.mul w).mul hc

private lemma model_edge (hx : T.Disk x) (he : Ev (‖xx x‖ = T.diskRadius)) (i) :
    T.Twin p x (T.rate x 0.1)
      (fun z => pd (tx i) (model (a z.1) T.s (a z.1).O) z.2) := by
  have hy := h.dy_disk hx
  have hr : T.JS p x T.coreCap ((T.s.ℓ ^ (-0.12 : ℝ))^2)
      (fun z => 2 * r2 (dy T.s z.2)) := by
    exact ((Sym.fixed (2 : ℝ)).mul (((hy.apply 0).pow 2).add ((hy.apply 1).pow 2))).mono
      (by dominance)
  have hb : Ev (‖T.s.ℓ⁻¹ • xx x‖^2 ≤ r2 (dy T.s x)) := Ev.all (r2_ge _)
  have hp : Ev (0 ≤ r2 (dy T.s x)) := hb.mono fun h => (sq_nonneg _).trans h
  unfold diskRadius at he
  have hw : Ev (16 < r2 (dy T.s x)) := by tally h [he, hp, hb]
  have hf := h.model_uc hx h.ann.O
  have hi := hr.inv (by tally h [he, hp, hb]) (by tally h [he, hp, hb])
  have ha := ((A_sym (h.coefficients hx.label)).mul (Sym.fixed (Profile.H 16))).neg
  refine (h.twin (((h.shutter).2.mul ((ha.mul (hy.apply i)).mul hi)).congr ?_)).mono ?_
  · evt [hf.fib 1, hw, h.ann.orth, h.ℓ_pos] with f w o l
    have c : ContinuousAt (fun z : P × X 4 => r2 (dy T.s z.2)) (p, x) :=
      (r2_reg _).continuousAt.comp ((WC.dy_cont _).comp continuous_snd).continuousAt
    filter_upwards [f, c.eventually (lt_mem_nhds w), (continuous_fst.tendsto (p, x)).eventually o]
      with z f w o
    simpa only [div_eq_mul_inv] using (grad_outer i l.ne' o w.le f)
  · tally h []

end Rig

def mismatch (a : Ann N) (g : Tube) (s : Span) (Q : Fields) (x : X 4) :=
  projected g s Q x - model a s a.O x

private lemma lap_sub {f g : X 4 → ℝ} {x} (hf : CAt 2 f x) (hg : CAt 2 g x) :
    lap (fun y => f y - g y) x = lap f x - lap g x := by
  unfold lap; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [pds_cons, pds_nil] using pds_sub [tx i, tx i] hf hg

namespace GoodWave
variable [fι : Fintype ι] (h : T.GoodWave p g a L Q)
include h fι

lemma mismatch_uc (hx : T.Disk x) :
    UCAt ⊤ (fun z => mismatch (a z.1) (g z.1) T.s (Q z.1) z.2) (p, x) := by
  intro n hn
  evt [(h.projected_est h.strong.toBounds hx).uc n hn, h.model_uc hx h.ann.O n hn] with f g
  exact f.sub g

private lemma lap_twin (hx : T.Disk x) :
    T.Twin p x (T.rate x (-0.4))
      (fun z => lap (mismatch (a z.1) (g z.1) T.s (Q z.1)) z.2) := by
  have hd := (h.intensity_twin L h.fer hx).mul
    (Twin.const (Dom.refl (a := (T.s.lam^2)⁻¹)))
  refine ((h.resid_twin hx).sub (hd.mono ?_)).congr ?_
  · tally h []
  evt [(h.model_uc hx h.ann.O).fib 2, (h.projected_est h.strong.toBounds hx).fib 2,
    h.ann.orth, h.ℓ_pos, h.r_pos, h.lam_pos] with f g o l r n
  filter_upwards [f, g, (continuous_fst.tendsto (p, x)).eventually o] with z f g o
  refine (lap_sub g f).trans ?_
  dsimp only [residual, shot, datum] at *
  rw [lap_model l r n.ne' o f]
  ring

private lemma edge_twin (hx : T.Disk x) (he : Ev (‖xx x‖ = T.diskRadius)) (i) :
    T.Twin p x (T.rate x 0.1)
      (fun z => pd (tx i) (mismatch (a z.1) (g z.1) T.s (Q z.1)) z.2) := by
  refine ((h.projected_edge h.strong.toBounds hx he i).sub (h.model_edge hx he i)).congr ?_
  evt [(h.model_uc hx h.ann.O).fib 1, (h.projected_est h.strong.toBounds hx).fib 1] with f g
  filter_upwards [f, g] with z f g
  exact pd_sub _ g.diff1 f.diff1

omit h fι in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.Twin.here {f : ℋ (P × X 4 → ℝ)} {y : ℋ (X 4)}
    (hf : T.Twin p y s f) (he : Ev (y = x)) :
    T.Twin p x s f :=
  ⟨hf.size.here (by evt [he]; rw [he]), hf.time.here (by evt [he]; rw [he])⟩

/-- No need to fix a harmonic ambiguity for the potential itself: apply the
maximum principle directly to its transverse derivatives. -/
lemma mismatch_grad (hx : T.Disk x) (i) :
    T.Twin p x (T.rate x 0.1)
      (fun z => pd (tx i) (mismatch (a z.1) (g z.1) T.s (Q z.1)) z.2) := by
  refine Twin.here ?_ (Ev.all (ixt_xx _))
  refine Twin.maximum (b := T.rate x (-0.4) * T.hollowCap (tx i))
    (by tally h []) hx.rad (fun _ hz => (h.mismatch_uc (disk_ixt hx.label hz hx.time)).rpd (tx i))
    ?_ ?_ ?_
  · intro z hz
    exact h.edge_twin (disk_ixt hx.label (hz.mono fun e => e.le) hx.time) (by simpa only [xx_ixt]) i
  · intro z hz
    have hy := disk_ixt hx.label hz hx.time
    refine ((h.lap_twin hy).rpd (tx i)).congr ?_
    evt [(h.mismatch_uc hy).fib 3] with f
    filter_upwards [f] with w hw
    exact lap_pd (tx i) hw
  · simp only [hollowCap, ixt_tx]; tally h []

end GoodWave

/-! ## Restoring full change of basis on the hollow core -/

private def basisY (g : Tube) (O : Mat 2) (y : X 4) := (M g y).mm (turnM O)

/-- Coefficients relating components `(i,j)` after to `(k,l)` before. -/
private def cv (g : Tube) (O : Mat 2) (i k j l : Fin 4) (y : X 4) :=
  weight g y * basisY g O y k i * basisY g O y l j

private lemma unpack_base (f : Mat 4) (t : Ten ℝ) :
    unpack (inBase f t) = Mat.pull (unpack t) f.inv :=
  unpack_pack_eq (Mat.Symm.pull (unpack_swap t) _)

private lemma cv_sum {g : Tube} {s : Span} {O : Mat 2} {x : X 4} (f : X 4 → Ten ℝ)
    (hw : WaistGeom.Point g s (turn O x)) (i j) :
    pullMetric (g.mapX O) (natural fun z => unpack (g.push f z)) x i j =
      ∑ k, ∑ l, cv g O i k j l (turn O x) * f (turn O x) s(k, l) := by
  have he : jac (g.mapX O) x = (jac g.emb (turn O x)).mm (turnM O) :=
    (jac_comp (hw.emb.diff (by decide)) ((turn_reg O x 1).diff1)).trans (by rw [jac_turn])
  unfold pullMetric natural Tube.push
  rw [he]
  unfold Tube.mapX
  dsimp only
  rw [hw.val.back, unpack_base, Mat.smul_pull, ← Mat.pull_mm, ← Mat.mm_assoc]
  change weight g (turn O x) * Mat.pull (unpack (f _)) (basisY g O _) i j = _
  let B := basisY g O (turn O x)
  change _ * (∑ k, B k i * ∑ l, f (turn O x) s(k, l) * B l j) = _
  simp only [Finset.mul_sum, cv]
  dsimp only [B]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma basis_e {g : Tube} {s : Span} {x : X 4} (O : Mat 2)
    (hw : WaistGeom.Point g s (centerX x)) (hc : Tube.CenterOK s g (axisKey x)) (i) :
    basisY g O (centerX x) 0 i =
      if i = 0 then s.d (x 3) * (j g s (centerX x))⁻¹ else 0 := by
  unfold basisY Mat.mm centerX
  simp only [hw.M_axis hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    turnM_zero, div_eq_mul_inv]
  split <;> simp [axisKey]

abbrev view (a : P → Ann N) (z : P × X 4) := turn (a z.1).O z.2

namespace Rig
variable (h : T.Rig p g a)
include h

omit h in
lemma short_x (hx : T.Hollow x) : T.K.g.Dom (xx x) T.s.ℓ := by
  have ht : Ev (‖xx x‖ ≤ T.s.ℓ) := hx.2.mono fun he => he.1
  dominance only [ht]

lemma hollow_disk (hx : T.Hollow x) : T.Disk x := by
  exact ⟨hx.1, by tally h [short_x hx], hx.2.mono fun he => he.2⟩

lemma view_x (hx : T.Hollow x) :
    T.K.g.Dom (xx (view a (p, x))) T.s.ℓ := by
  have hb : Ev (‖xx (view a (p, x))‖ ≤ 2 * ‖xx x‖) := by
    evt [h.ann.orth] with e
    unfold view; rw [xx_turn]
    exact orth_mv_norm e.self_of_nhds _
  dominance +defeq only [hb, short_x hx]

lemma view_disk (hx : T.Hollow x) : T.Disk (view a (p, x)) :=
  ⟨hx.1, by tally h [h.view_x hx], hx.2.mono fun he => he.2⟩

private lemma view_fit_aux (hx : T.Hollow x) {t : ℋ ℝ} (ht : T.K.g.Dom T.R t) :
    let c : ℋ (X 4) := ixt T.R (fun _ => T.s.ℓ⁻¹) t
    T.JF p x c c (view a) := by
  intro c
  refine Fits.of_inv ?_
  intro i
  cases i using tx_cases with
  | zero =>
    exact Drift.fibreCoord 0 (by simp only [c, ixt_zero]; tally h [])
  | last =>
    exact Drift.fibreCoord 3 (by simp only [c, ixt_last]; tally h [ht])
  | tx i =>
    simp only [c, ixt_tx, inv_inv]
    have hc (k) : T.K.g.Dom (T.coreCap k) (c k) := by
      cases k using tx_cases <;> simp only [c, coreCap, Span.core, ixt_zero, ixt_last, ixt_tx]
      · exact Dom.refl
      · exact Dom.refl
      · exact ht
    have hz := (h.xx_sym (short_x hx) Dom.refl).fcost hc
    simp only [view, Axes.coord_pi, turn_tx, Mat.mv]
    refine Sym.drift (Sym.sum _ fun j _ => ?_)
    exact (((h.ann.O.apply i).apply j).liftLeft.mul (hz.apply j)).mono (by dominance +defeq only)

lemma view_fit (hx : T.Hollow x) : T.JF p x T.coreCap T.coreCap (view a) :=
  h.view_fit_aux hx Dom.refl

lemma view_fit' (hx : T.Hollow x) : T.JF p x T.hollowCap T.hollowCap (view a) :=
  h.view_fit_aux (t := T.s.ℓ⁻¹) hx (by tally h [])

private lemma cv_iso (hx : T.Disk x) (i k j l) :
    T.JS p x T.isoCap (T.R ^ 4) (fun z => cv (g z.1) (a z.1).O i k j l z.2) := by
  have hm (m n) : T.JS p x T.isoCap 1 (fun z => turnM (a z.1).O m n) := by
    cases m using tx_cases with
    | zero => exact Sym.fixed _
    | last => exact Sym.fixed _
    | tx m =>
      simp only [turnM_tx]
      cases n using tx_cases with
      | zero => exact Sym.fixed _
      | last => exact Sym.fixed _
      | tx n =>
        simp only [ixt_tx]
        exact ((h.ann.O.apply m).apply n).liftLeft
  have hb (k i) : T.JS p x T.isoCap (T.R ^ 2)
      (fun z => basisY (g z.1) (a z.1).O z.2 k i) := by
    unfold basisY Mat.mm
    exact Sym.sum _ fun m _ => ((h.M_iso hx k m).mul (hm m i)).mono (by dominance +defeq only)
  exact (((h.weight_iso hx).mul (hb k i)).mul (hb l j)).mono (by dominance +defeq only)

variable [fι : Fintype ι]
include fι

omit fι in
private lemma basis_germ (hx : T.Disk x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), ∀ i,
      basisY (g z.1) (a z.1).O (centerX z.2) 0 i =
      if i = 0 then T.s.d (z.2 3) * (j (g z.1) T.s (centerX z.2))⁻¹ else 0) := by
  have hy := h.inside (h.disk_center hx)
  evt [h.point_germ hy, h.geo.center (axisKey x) hy] with w c
  have ck : Continuous (fun z : P × X 4 => axisKey z.2) := by unfold axisKey; fun_prop
  filter_upwards [((continuous_fst.prodMk ck).tendsto (p, x)).eventually c,
    ((continuous_fst.prodMk (axisPt_continuous.comp ck)).tendsto (p, x)).eventually w]
    with z c w
  exact basis_e _ w c

private lemma cv_small (hx : T.Disk x) (hb : T.K.g.Dom (xx x) T.s.ℓ) (i k j l)
    (hs : (k = 0 ∧ i ≠ 0) ∨ (l = 0 ∧ j ≠ 0)) :
    T.JS p x T.coreCap (T.s.ℓ * (T.R ^ 4 * T.R))
      (fun z => cv (g z.1) (a z.1).O i k j l z.2) := by
  refine (h.off_axis hx hb Dom.refl (f := fun z => cv (g z.1) (a z.1).O i k j l z.2)
    (fun _ hy => h.cv_iso hy i k j l)).congr ?_
  evt [h.basis_germ hx] with e
  filter_upwards [e] with z e
  rcases hs with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> simp [cv, e, hi]

private lemma cv_beta (hx : T.Disk x) (hb : T.K.g.Dom (xx x) T.s.ℓ) (i j) :
    T.JS p x T.coreCap (T.s.ℓ * (T.R ^ 4 * T.R))
      (fun z => cv (g z.1) (a z.1).O i 0 j 0 z.2 -
        if i = 0 ∧ j = 0 then beta (g z.1) T.s z.2 else 0) := by
  refine (h.off_axis hx hb Dom.refl (f := fun z => cv (g z.1) (a z.1).O i 0 j 0 z.2)
    (fun _ hy => h.cv_iso hy i 0 j 0)).congr ?_
  evt [h.basis_germ hx] with e
  filter_upwards [e] with z e
  by_cases hi : i = 0 <;> simp [cv, e, beta, sq, hi, mul_ite, mul_assoc]

variable {w : ℋ ℝ}

/-- Projection error gains one ℓ. The 00 component of the input
is not particularly small but matched by the projection (frozen coefficient `beta`);
other components are small. Allow general weight `w` for use on differences as well. -/
lemma pX_diff (hq : T.Bounds p Q w) (hx : T.Hollow x) (i j) :
    T.JS p x T.coreCap (w * T.rate x 2 * T.fee ^ 2)
      (fun z => (g z.1).pX (a z.1).O (Q z.1) z.2 i j -
        if i = 0 ∧ j = 0 then projected (g z.1) T.s (Q z.1) (view a z) else 0) := by
  have hy := h.view_disk hx
  have hb := h.view_x hx
  have hz : T.JS p (view a (p, x)) T.coreCap (w * T.rate (view a (p, x)) 2 * T.fee ^ 2)
      (fun z => ∑ k, ∑ l,
        (cv (g z.1) (a z.1).O i k j l z.2 -
          if (k = 0 ∧ l = 0) ∧ i = 0 ∧ j = 0 then beta (g z.1) T.s z.2 else 0) *
          (Q z.1).p z.2 s(k, l)) := by
    refine Sym.sum _ fun k _ => Sym.sum _ fun l _ => ?_
    by_cases he : k = 0 ∧ l = 0
    · rcases he with ⟨rfl, rfl⟩
      simp only [true_and]
      exact ((h.cv_beta hy hb i j).mul (h.p_core hq hy _)).mono (by tally h [])
    · simp only [he, false_and, ite_false, sub_zero]
      have hp := h.p_rest hq hy hb s(k, l) (by simpa [Sym2.eq_iff] using he)
      exact (((h.cv_iso hy i k j l).fcost h.iso_core).mul hp).mono (by tally h [])
  refine ((h.view_fit hx).wire hz).congr ?_
  evt [h.point_germ (h.inside hy), (h.view_fit hx).uc.continuous] with hw hc
  have ht := (continuous_fst.tendsto (p, x)).prodMk_nhds hc
  filter_upwards [ht.eventually hw] with z hw
  dsimp only [Tube.pX, view] at *
  rw [cv_sum _ hw]
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  simp [and_assoc, ite_and, projected, pee]

lemma pX_all (hq : T.Bounds p Q w) (hx : T.Hollow x) :
    T.JS p x T.coreCap (w * (T.s.ℓ * T.hollowLoss * T.taper (x 0)^2))
      (fun z => (g z.1).pX (a z.1).O (Q z.1) z.2) := by
  refine Sym.pi fun i => Sym.pi fun j => ?_
  have hd := (h.pX_diff hq hx i j).mono
    (show T.K.g.Dom _ (w * (T.s.ℓ * T.hollowLoss * T.taper (x 0)^2)) by
      unfold hollowLoss; tally h [])
  by_cases he : i = 0 ∧ j = 0
  · simp only [ite_eq_left he] at hd
    have hy := h.view_disk hx
    have hp := ((h.beta_iso hy).fcost h.iso_core).mul (h.p_core hq hy s(0, 0))
    refine (hd.add (((h.view_fit hx).wire hp).mono ?_)).congr ?_
    · simp only [hollowLoss, rate, view, turn_zero]; tally h []
    · exact Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  · simpa only [he, ite_false, sub_zero] using hd

lemma pX_rest (hq : T.Bounds p Q) (hx : T.Hollow x) (i j) (hne : i ≠ 0 ∨ j ≠ 0) :
    T.JS p x T.coreCap (T.s.ℓ ^ 2 * T.hollowLoss * T.taper (x 0)^2)
      (fun z => (g z.1).pX (a z.1).O (Q z.1) z.2 i j) := by
  have hd := h.pX_diff hq hx i j
  simp only [show ¬(i = 0 ∧ j = 0) by tauto, ite_false, sub_zero] at hd
  exact hd.mono (by unfold hollowLoss; tally h [])

end Rig

lemma pX_sub (g : Tube) (O : Mat 2) (Q Q' : Fields) (x) :
    g.pX O (Q-Q') x = g.pX O Q x - g.pX O Q' x := by
  have hs (y) : unpack ((Q-Q').p y) = unpack (Q.p y) - unpack (Q'.p y) := rfl
  simp only [Tube.pX, pullMetric, natural, Tube.push, unpack_base, hs, Mat.sub_pull, smul_sub]

/-! ## Fast field: include the angular variable

Change of basis estimates as for p. Here all slots away from indices containing
zero are small before the change of basis (via TT and defect bounds), and stay
small after the change due to the coefficients' vanishing on axis.
-/

namespace Rig
variable [fι : Fintype ι]
  {c d : ℋ (X 4)} {ψ : ℋ ℝ} (h : T.Rig p g a)

omit fι in
private lemma strip : T.JF p (x, ψ) (ang c) c (fun z => z.2.1) :=
  Fits.fst_proj.comp (f := Prod.snd) Fits.snd_proj

include fι in
private lemma with_ang {f : ℋ (P × X 4 → X 4)} (hf : T.JF p x c d f) :
    T.JF p (x, ψ) (ang c) (ang d) (fun z => (f (z.1, z.2.1), z.2.2)) := by
  refine Fits.prodMk ?_ (Fits.snd_proj.comp (f := Prod.snd) Fits.snd_proj)
  have hs := strip (T := T) (p := p) (x := x) (ψ := ψ) (c := c)
  refine Fits.of_scaled ?_ ?_
  · exact UCAt.comp (f := fun z : P × X 4 × ℝ => (z.1, z.2.1)) (x := (p, x, ψ))
      hf.uc (Fits.fst_proj.prodMk hs).uc
  · exact fun i => (hf.scaled i).fiber (g := fun z : P × X 4 × ℝ => z.2.1) (x := (x, ψ)) hs

include h fι

private lemma hX_of (hx : T.Hollow x) (hc : T.JF p x c c (view a)) (i j)
    (hf : ∀ k l, T.JS p (view a (p, x), ψ) (ang c) s
      (fun z => cv (g z.1) (a z.1).O i k j l z.2.1 * (Q z.1).h z.2 s(k, l))) :
    T.JS p (x, ψ) (ang c) s (fun z => (g z.1).hX (a z.1).O (Q z.1) z.2 i j) := by
  have hw := with_ang (ψ := ψ) hc
  have hs := Sym.sum Finset.univ fun k _ => Sym.sum Finset.univ fun l _ => hf k l
  refine (hw.wire hs).congr ?_
  evt [h.point_germ (h.inside (h.view_disk hx)), hw.uc.continuous] with e c
  filter_upwards [((continuous_fst.tendsto _).prodMk_nhds c.fst).eventually e] with z e
  exact cv_sum (fun y => (Q z.1).h (y, z.2.2)) e i j

omit fι in
private lemma h_disk (hq : T.Bounds p Q) (hx : T.Disk x) (ψ : ℋ ℝ) :
    T.JS p (x, ψ) (ang T.coreCap) (T.seedSize x * T.fee) (fun z => (Q z.1).h z.2) := by
  have hy := h.inside hx
  refine (h.toZero hy.time (hq.h _ hy ψ 0)).mono ?_
  unfold hRad; tally h [h.depth hx.time]

lemma hX_all (hq : T.Bounds p Q) (hx : T.Hollow x) (ψ : ℋ ℝ) :
    T.JS p (x, ψ) (ang T.coreCap) (T.s.ℓ ^ (1.5 : ℝ) * T.hollowLoss * T.taper (x 0))
      (fun z => (g z.1).hX (a z.1).O (Q z.1) z.2) := by
  refine Sym.pi fun i => Sym.pi fun j => h.hX_of hx (h.view_fit hx) i j (fun k l => ?_)
  have hy := h.view_disk hx
  have hc := (h.cv_iso hy i k j l).fcost h.iso_core
  refine ((strip.wire hc).mul ((h.h_disk hq hy ψ).apply _)).mono ?_
  simp only [seedSize, hollowLoss, view, turn_zero]; tally h []

omit fι in
lemma r2_core (hx : T.Hollow x) : Ev (r2 (dy T.s x) < 4) := by
  evt [hx.2, h.ℓ_pos] with hx hl
  have hz : ‖dy T.s x‖ ≤ 1 := by
    rw [dy, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hl]
    simpa using hx.1
  exact (r2_le _).trans_lt (by nlinarith only [hz, norm_nonneg (dy T.s x)])

end Rig

private lemma other_slots {f : ℋ (P → Ten ℝ)} {c : ℋ (ι → ℝ)} {G : Gauge} {m : Mask ι}
    (ht : G.Sym ⊤ (fun z => tt (f z)) p c s m)
    (hd : G.Sym ⊤ (fun z => defect (f z)) p c s m)
    (i j) (hi : i ≠ 0) (hj : j ≠ 0) :
    G.Sym ⊤ (fun z => f z s(i, j)) p c s m := by
  have hr := ht.clm Complex.reCLM
  have hm := ht.clm Complex.imCLM
  have h0 := hd.apply 0
  have hk (k) (hk : k ≠ (0 : Fin 4)) : G.Sym ⊤ (fun z => f z s(3, k)) p c s m := by
    simpa only [defect, ite_eq_right hk] using hd.apply k
  by_cases h : i = 3
  · subst i; exact hk _ hj
  by_cases h' : j = 3
  · subst j; simpa only [Sym2.eq_swap (a := (3 : Fin 4)) (b := i)] using hk _ hi
  fin_cases i <;> fin_cases j <;> try contradiction
  · refine (h0.add hr).congr (Ev.all (Eventually.of_forall fun z => ?_))
    simp [tt, defect]; ring
  · exact hm
  · change G.Sym ⊤ (fun z => f z s(2, 1)) p c s m
    simp only [Sym2.eq_swap (a := (2 : Fin 4)) (b := 1)]
    exact hm
  · refine (h0.sub hr).congr (Ev.all (Eventually.of_forall fun z => ?_))
    simp [tt, defect]; ring

namespace GoodWave
open Rig
variable [fι : Fintype ι] (h : T.GoodWave p g a L Q)
include h fι

omit fι in
private lemma ang_cost (i) : T.K.g.Dom (ang T.coreCap i) (ang T.hollowCap i) := by
  cases i
  · exact h.coreH _
  · exact Dom.refl

private lemma h_small (hx : T.Disk x) (he : Ev (r2 (dy T.s x) < 4))
    (ψ : ℋ ℝ) (k l) (hk : k ≠ 0) (hl : l ≠ 0) :
    T.JS p (x, ψ) (ang T.hollowCap) (T.seedSize x * T.s.ℓ * T.fee)
      (fun z => (Q z.1).h z.2 s(k, l)) := by
  have hy := h.inside hx
  refine other_slots (f := fun z : P × X 4 × ℝ => (Q z.1).h z.2) ?_ ?_ k l hk hl
  · have hf := (h.toZero hy.time (h.strong.chief_error _ hy ψ 0)).fcost h.ang_cost
    have hb := h.waist_zero_r2 (he.mono fun e => Or.inl e)
    have hd : T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ * T.R ^ 104)
        (fun z => T.shot g a L z.1 z.2) := by
      refine (h.shot_diff L hx).congr ?_
      evt [hb]
      filter_upwards [hb] with z e
      simp [datum, e]
    have hp : T.JS p (x, ψ) (ang T.hollowCap) 1 (fun z => ph z.2.2) := by
      simp only [ph, mul_comm Complex.I]
      refine Drift.phase (Drift.fibreCoord (Sum.inr ()) ?_)
      change T.K.g.Dom _ (1 * 1)
      dominance
    refine ((hf.mono ?_).add ((hp.mul (strip.wire hd)).mono ?_)).congr
      (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
    · unfold hRad; tally h [h.depth hx.time]
    · tally h []
  · refine ((h.toZero hy.time (h.strong.defect_h _ hy ψ 0)).fcost h.ang_cost).mono ?_
    unfold hRad; tally h [h.depth hx.time]

lemma hollow_est : T.HollowEst p (fun v => (g v).hX (a v).O (Q v)) := by
  refine ⟨fun _ hx ψ => h.hX_all h.strong.toBounds hx ψ, ?_⟩
  intro x hx ψ i j hi hj
  refine h.hX_of hx (h.view_fit' hx) i j fun k l => ?_
  have hy := h.view_disk hx
  by_cases e : k = 0 ∨ l = 0
  · have hc := h.weaken (h.cv_small hy (h.view_x hx) i k j l (by tauto))
    refine ((strip.wire hc).mul
      (((h.h_disk h.strong.toBounds hy ψ).apply _).fcost h.ang_cost)).mono ?_
    simp only [seedSize, hollowLoss, view, turn_zero]; tally h []
  · push Not at e
    have he : Ev (r2 (dy T.s (view a (p, x))) < 4) := by
      evt [h.ann.orth, h.r2_core hx] with o he
      rw [dy, r2_smul, view, xx_turn, r2_mv o.self_of_nhds]
      simpa [dy, r2_smul] using he
    have hc := h.weaken ((h.cv_iso hy i k j l).fcost h.iso_core)
    refine ((strip.wire hc).mul (h.h_small hy he ψ k l e.1 e.2)).mono ?_
    simp only [seedSize, hollowLoss, view, turn_zero]; tally h []

end GoodWave

/-! ## Reading out jets -/

section
variable {O : Mat 2} {f : X 4 → ℝ} {x : X 4}

private lemma turn_pd (i) (hf : CAt 1 f (turn O x)) :
    pd i (fun y => f (turn O y)) x = ∑ j, turnM O j i * pd j f (turn O x) := by
  rw [pd_comp _ hf.diff1 (turn_reg O x 1).diff1]
  rw [← jac_turn O x]; rfl

private lemma turn_time (hf : CAt 1 f (turn O x)) :
    pd 3 (fun y => f (turn O y)) x = pd 3 f (turn O x) := by
  rw [turn_pd _ hf]
  simp [turnM_col_last]

private lemma turn_grad (i) (hf : CAt 1 f (turn O x)) :
    pd (tx i) (fun y => f (turn O y)) x = ∑ j, O j i * pd (tx j) f (turn O x) := by
  rw [turn_pd _ hf, sum_tx]
  simp [turnM_zero, turnM_tx, turnM_last, tx_ne_zero, tx_ne_last]

end

namespace Rig
variable [fι : Fintype ι] (h : T.Rig p g a)
include h fι

lemma twin_turn (hx : T.Hollow x) {f : ℋ (P × X 4 → ℝ)}
    (hf : T.Twin p (view a (p, x)) s f) :
    T.Twin p x s (fun z => f (z.1, view a z)) := by
  have hw := h.view_fit' hx
  refine ⟨hw.wire hf.size, (hw.wire hf.time).congr ?_⟩
  evt [hf.size.fib 1, hw.uc.continuous] with e c
  filter_upwards [((continuous_fst.tendsto _).prodMk_nhds c).eventually e] with z e
  exact turn_time (O := (a z.1).O) (x := z.2) (f := fun y => f (z.1, y)) e

end Rig

abbrev form (a : Ann N) (s : Span) := model a s (Mat.one _)

abbrev screenP (g : Tube) (a : Ann N) (Q : Fields) := g.pX a.O Q

private def uu : Mat 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj 0 : Mat 4 →L[ℝ] X 4)

private def err (g : Tube) (a : Ann N) (s : Span) (Q : Fields) (x : X 4) :=
  screenP g a Q x 0 0 - projected g s Q (turn a.O x)

private lemma link_grad {g : Tube} {a : Ann N} {Q : Fields} {s : Span} {x : X 4}
    (ho : a.O.tp.mm a.O = Mat.one _)
    (hp : CAt 1 (screenP g a Q) x) (he : CAt 1 (err g a s Q) x)
    (hn : CAt 1 (form a s) x)
    (hm : CAt 1 (mismatch a g s Q) (turn a.O x)) (i) :
    pd (tx i) (screenP g a Q) x 0 0 - pd (tx i) (form a s) x =
      pd (tx i) (err g a s Q) x + ∑ j, a.O j i * pd (tx j) (mismatch a g s Q) (turn a.O x) := by
  rw [← turn_grad i hm]
  have hc : CAt 1 (fun y => mismatch a g s Q (turn a.O y)) x := hm.chain (turn_reg _ _ _)
  change uu (pd (tx i) (screenP g a Q) x) - _ = _
  rw [← pd_clm _ uu hp.diff1, ← pd_sub _ (hp.clm uu).diff1 hn.diff1,
    ← pd_add _ he.diff1 hc.diff1]
  congr 1
  funext y
  unfold err mismatch
  rw [model_turn ho, sub_add_sub_cancel]
  rfl

namespace GoodWave
variable [fι : Fintype ι] (h : T.GoodWave p g a L Q)
include h fι

lemma form_uc (hx : T.Hollow x) :
    UCAt ⊤ (fun z => form (a z.1) T.s z.2) (p, x) :=
  h.model_uc (h.hollow_disk hx) (O := fun _ => Mat.one 2) (Sym.fixed _)

lemma P_uc (hx : T.Hollow x) :
    UCAt ⊤ (fun z => screenP (g z.1) (a z.1) (Q z.1) z.2) (p, x) :=
  (h.pX_all h.strong.toBounds hx).uc

/-- Restore the projection in the maximum principle estimate and change variables
back by the rotation. This gives our sharp comparison for gradients after full
change of basis, to the annular model in the desired chart. -/
lemma hessian_seed (hx : T.Hollow x) (i) :
    T.Twin p x (T.rate x 0.07)
      (fun z => pd (tx i) (screenP (g z.1) (a z.1) (Q z.1)) z.2 0 0 -
        pd (tx i) (form (a z.1) T.s) z.2) := by
  have e := h.pX_diff h.strong.toBounds hx 0 0
  simp only [and_self, ite_true] at e
  have he : T.Twin p x (T.rate x 0.07)
      (fun z => pd (tx i) (err (g z.1) (a z.1) T.s (Q z.1)) z.2) := by
    refine (h.twin (e.rpd (tx i))).mono ?_
    simp only [coreCap, Span.core, ixt_tx]; tally h []
  have hy := h.view_disk hx
  have hs : T.Twin p x (T.rate x 0.07)
      (fun z => ∑ j, (a z.1).O j i *
        pd (tx j) (mismatch (a z.1) (g z.1) T.s (Q z.1)) (view a z)) := by
    refine Twin.sum _ fun j _ => ?_
    have ht : T.Twin p x 1 (fun z => (a z.1).O j i) :=
      .frozen (((h.ann.O.apply j).apply i).liftLeft)
        (Ev.all (Eventually.of_forall fun _ => by simp))
    refine (ht.mul (h.twin_turn hx (h.mismatch_grad hy j))).mono ?_
    simp only [view, rate, turn_zero]; tally h []
  refine (he.add hs).congr ?_
  evt [h.ann.orth, (h.P_uc hx).fib 1, e.fib 1, (h.form_uc hx).fib 1,
    (h.mismatch_uc hy).fib 1, (h.view_fit hx).uc.continuous] with o f e n m c
  have k := continuous_fst.tendsto (p, x)
  filter_upwards [k.eventually o, f, e, n, (k.prodMk_nhds c).eventually m] with z o f e n m
  exact link_grad o f e n m i

omit h fι in
private lemma mixed_link {f : X 4 → Mat 4} {a : Ann N} {s : Span} {x : X 4}
    (hf : CAt 2 f x) (hn : CAt 2 (form a s) x) (i) :
    pd 3 (pd (tx i) f) x 0 0 =
      pd 3 (fun y => pd (tx i) f y 0 0 - pd (tx i) (form a s) y) x := by
  have e : CAt 1 (pd (tx i) f) x := hf.pd _ (by decide)
  symm
  refine (pd_sub 3 (e.clm uu).diff1 (hn.pd _ (by decide)).diff1).trans ?_
  rw [pd_clm _ uu e.diff1, pd_comm _ _ hn]
  unfold form
  rw [time_model]
  simp
  rfl

/-- Since the model is time independent the mixed Hessian components are small. -/
lemma mixed (hx : T.Hollow x) (i) :
    T.JS p x T.hollowCap (T.rate x 0.07)
      (fun z => pd 3 (pd (tx i) (screenP (g z.1) (a z.1) (Q z.1))) z.2 0 0) := by
  refine (h.hessian_seed hx i).time.congr ?_
  evt [(h.P_uc hx).fib 2, (h.form_uc hx).fib 2] with f n
  filter_upwards [f, n] with z f n
  exact mixed_link f n i

/-- On the core, trade the exact annulus for its base mode (coefficients small). -/
lemma grad (hx : T.Hollow x) (i) :
    T.JS p x T.hollowCap (T.rate x 0.012)
      (fun z => pd (tx i) (screenP (g z.1) (a z.1) (Q z.1)) z.2 0 0 -
        Shutter.W T.s.r (z.2 0) * (a z.1).w i) := by
  have hy := h.dy_est (x := x) Dom.refl (by simpa using Rig.short_x hx)
  have hs : T.K.g.Safe {y : X 2 | True} (dy T.s x) := by
    refine (Safe.of_compact (isCompact_closedBall (0 : X 2) 2) ?_).mono (by simp)
    evt [h.r2_core hx] with he
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [he, r2_ge (dy T.s x)]
  have hc : T.JS p x T.coreCap (T.s.ℓ ^ (0.015 : ℝ))
      (fun z => ∑ j : Fin N, ∑ k,
        (a z.1).c (z.2 0) j k * atom (j.val+1) k i (dy T.s z.2)) := by
    refine Sym.sum _ fun j _ => Sym.sum _ fun k _ => ?_
    exact ((((h.coefficients_c hx.1).apply j).apply k).mul
      (hy.smooth (fun _ _ => atom_reg (j.val+1) k i _) hs)).mono (by dominance)
  refine ((((h.hessian_seed hx i).size).mono ?_).add
    ((h.weaken ((h.shutter).2.mul hc)).mono ?_)).congr ?_
  · tally h []
  · tally h []
  evt [(h.form_uc hx).fib 1, h.ℓ_pos, h.r2_core hx] with f l r
  have c : ContinuousAt (fun z : P × X 4 => r2 (dy T.s z.2)) (p, x) :=
    (r2_reg _).continuousAt.comp ((WC.dy_cont _).comp continuous_snd).continuousAt
  filter_upwards [f, c.eventually (gt_mem_nhds r)] with z f r
  dsimp only [form] at *
  rw [grad_core i l.ne' r.le f, mul_add]
  abel

omit h fι in
private lemma rep {f : ℋ (P × X 4 → ℝ)} (hf : T.JS p x T.hollowCap s f) (n : ℕ) :
    T.JS p x T.hollowCap (s * T.s.ℓ⁻¹ ^ n)
      (fun z => pds (List.replicate n (tx 0)) (fun y => f (z.1, y)) z.2) := by
  induction n with
  | zero => simpa [pds_nil]
  | succ n ih =>
    simp only [List.replicate_succ, pds_cons]
    refine (ih.rpd (tx 0)).mono ?_
    simp only [hollowCap, ixt_tx, pow_succ]; dominance +defeq only

omit h fι in
private lemma jet_link {f : X 4 → Mat 4} {a : Ann N} {s : Span} {u : ℝ}
    (hl : s.ℓ ≠ 0) (j : Fin (N+1)) (i) (hf : CAt (j.val+1) f (ixt u 0 0))
    (hn : CAt (j.val+1) (form a s) (ixt u 0 0)) :
    s.ℓ ^ j.val * pds (List.replicate j.val (tx 0)) (pd (tx i) f) (ixt u 0 0) 0 0 -
        Shutter.W s.r u * coeff a u j i =
      s.ℓ ^ j.val * pds (List.replicate j.val (tx 0))
        (fun y => pd (tx i) f y 0 0 - pd (tx i) (form a s) y) (ixt u 0 0) := by
  have e : CAt (List.replicate j.val (tx 0)).length (pd (tx i) f) (ixt u 0 0) :=
    hf.pd _ (by simp)
  change _ = _ * pds _ (fun y => uu (pd (tx i) f y) - _) _
  rw [pds_sub _ (e.clm uu) (hn.pd _ (by simp)), pds_clm _ _ e, mul_sub]
  unfold form
  rw [jet_core i hl (xx_ixt ..) j hn]
  rfl

lemma jet {u : ℋ ℝ} (hu : T.Label u) (j : Fin (N+1)) (i) :
    T.JS p u (fun _ => T.R) (T.rate (ixt u 0 0) 0.07)
      (fun z => T.s.ℓ ^ j.val * pds (List.replicate j.val (tx 0))
        (pd (tx i) (screenP (g z.1) (a z.1) (Q z.1))) (ixt z.2 0 0) 0 0 -
          Shutter.W T.s.r z.2 * coeff (a z.1) z.2 j i) := by
  have hx : T.Hollow (ixt u 0 0) := ⟨hu, by
    evt [h.ℓ_pos] with l; simp [xx_ixt, l.le]⟩
  have hf := (axis_fit (T := T) (p := p) u).wire (rep (h.hessian_seed hx i).size j.val)
  refine (((Sym.const (Dom.refl (a := T.s.ℓ ^ j.val))).mul hf).mono ?_).congr ?_
  · tally h []
  evt [(axis_fit (T := T) (p := p) u).uc.continuous, h.ℓ_pos,
    (h.P_uc hx).fib (j.val+1), (h.form_uc hx).fib (j.val+1)] with c l f n
  have k := (continuous_fst.tendsto (p, u)).prodMk_nhds c
  filter_upwards [k.eventually f, k.eventually n] with z f n
  exact jet_link l.ne' j i (by simpa only [Nat.cast_add, Nat.cast_one] using f)
    (by simpa only [Nat.cast_add, Nat.cast_one] using n)

lemma waist_est :
    T.WaistEst p a (fun v => (g v).pX (a v).O (Q v)) := by
  constructor
  · intro x hx
    exact (h.pX_all h.strong.toBounds hx).mono (by dominance +defeq only)
  · exact fun _ hx i j hij => h.pX_rest h.strong.toBounds hx i j hij
  · exact fun _ hx i => h.grad hx i
  · exact fun _ hx i => h.mixed hx i
  · intro u hu i
    simpa only [Fin.val_zero, pow_zero, List.replicate_zero, pds_nil, one_mul] using! h.jet hu 0 i
  · intro u hu j i
    simpa only [coeff, Fin.cons_succ] using! h.jet hu j.succ i

end Ribbon.Test.GoodWave
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
