module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Input
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Frame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzProject

-- internal

/-!
# Exact identities for the scaled geometry

Over ℝ; see ScaleGeom.API for estimates.

* Linear algebra: null frame at an axis; block-null forms.
* The record: a tuple collecting all smoothly varying compact data.
  Show that many of the expressions needed, in particular the null
  frame, have formulas in terms of these data that work smoothly near
  any ideal (axially aligned) model.
* Read the record from a real tube and derive scaling identities for
  the backwards Jacobian, pulled metric, density, etc.
* Transverse alignment through two derivatives.
* Scaled connection, Hessian of the backwards chart.
* The second order wave part applied to tube coordinates gives wb; divergence
  version on axis gives scalar focusing (the integrating factor uses
  flux = density/depth × a principal coefficient).

In our application we have exact alignment of H on axis, approximate
alignment elsewhere. In an aligned model one gets a positive screen for
both H and its inverse. Near such a model we can build an exact null frame
(at tube points) by formulas smooth at the model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Entries Est PD

open scoped Accelerate
open Filter Topology Mat

/-! ## Null frames -/

lemma pull_entry {d k} (g : Mat d) (F : Mat d k) (i j) :
    g.pull F i j = g.bil (F.tp i) (F.tp j) := by
  rw [bil_eq_dot]; rfl

lemma gram_det {g F : Mat 4} (h : g.pull F = nullGram) : F.det ≠ 0 := by
  have hi : nullGram.mm nullGram = one 4 := by
    entries (defs := [nullGram])
  have hn := det_ne_of_left_inv hi
  rw [← h, det_pull] at hn
  intro h0
  apply hn; rw [h0]; ring

/-- Arguments of `axFrame`. -/
abbrev BasisData := Mat 4 × X 4 × X 4 × X 4

namespace BasisData

variable (z : BasisData)

def g := z.1
def n := z.2.1
def u := z.2.2.1
def v := z.2.2.2
def frame := axFrame z.g z.n z.u z.v

variable {z}

private lemma four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by intro i; fin_cases i <;> assumption

/-- Smooth on good axis data, and builds correct frames nearby. -/
lemma works (h : AxOK z.g z.n z.u z.v) :
    CAt ⊤ frame z ∧ ∀ᶠ x : BasisData in 𝓝 z, x.g.Symm → x.g.bil x.n x.n = 0 →
      x.g.pull x.frame = nullGram := /-impl-/ by
  let seed (x : BasisData) := (x.g, x.n, tp ![x.u, x.v], x.g.mv x.n)
  have n' : CAt ⊤ n z := contDiffAt_snd.fst
  have block : CAt ⊤ (fun x : BasisData => tp ![x.u, x.v]) z :=
    CAt.tp (contDiffAt_pi.mpr (Fin.forall_fin_two.mpr
      ⟨contDiffAt_snd.snd.fst, contDiffAt_snd.snd.snd⟩))
  have seed' : CAt ⊤ seed z :=
    contDiffAt_fst.prodMk (n'.prodMk (block.prodMk (CAt.mv contDiffAt_fst n')))
  -- Last seed pairs nontrivially with the ray.
  have ray : z.g.bil z.n (z.g.mv z.n) ≠ 0 := by
    rw [h.symm.bil, bil_eq_dot]
    exact mt dotProduct_self_eq_zero.mp h.ray
  have orth : ∀ i, z.g.bil z.n ((tp ![z.u, z.v]).col i) = 0 :=
    Fin.forall_fin_two.mpr ⟨(h.symm.bil ..).trans h.ortho1, (h.symm.bil ..).trans h.ortho2⟩
  have ev := buildNull_ok h.symm h.null orth h.gram ray
  -- Use this result's regularity, then transform conventions.
  constructor
  · have c := contDiffAt_pi.mp (CAt.tp (ev.self_of_nhds.1.comp z seed'))
    exact CAt.tp (contDiffAt_pi.mpr (four (c 3).neg (c 1) (c 2) n'))
  filter_upwards [seed'.continuousAt.eventually ev] with x hx hs hn
  let F := buildNull (seed x)
  have p (i j) : x.g.bil (F.tp i) (F.tp j) = nullMink i j :=
    (pull_entry ..).symm.trans (congrFun (congrFun (hx.2 hs hn) i) j)
  change x.g.pull (tp ![-F.tp 3, F.tp 1, F.tp 2, x.n]) = nullGram
  rw [← show F.tp 0 = x.n from buildNull_col (seed x)]
  ext i j
  rw [pull_entry, tp_tp]
  revert i j
  apply four <;> apply four <;> simp [p, nullMink, nullGram]

end BasisData

lemma frame_ax {z : BasisData} (h : AxOK z.g z.n z.u z.v) :
    z.g.pull z.frame = nullGram ∧ z.frame.det ≠ 0 ∧ CAt ⊤ BasisData.frame z := by
  obtain ⟨c, e⟩ := BasisData.works h
  have hb := e.self_of_nhds h.symm h.null
  exact ⟨hb, gram_det hb, c⟩

/-! ## Axis block of the scaled metric -/

/-- The transverse screen of a form. -/
def block (H : Mat 4) : Mat 2 := fun i j => H (tx i) (tx j)

lemma block_bil (H : Mat 4) (v w : X 2) :
    (block H).bil v w = H.bil (ixt 0 v 0) (ixt 0 w 0) := by
  simp only [bil, sum_tx, ixt_zero, ixt_tx, ixt_last, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  rfl

private lemma block_pos_aux {H : Mat 4} {a : Fin 4} (ha : ∀ i, tx i ≠ a)
    (h : IsLorentz H) (hz : H a a = 0) (hx : ∀ i, H a (tx i) = 0) :
    (block H).PosDef := by
  refine ⟨fun i j => h.symm (tx i) (tx j), fun v hne => ?_⟩
  rw [block_bil]
  by_contra! hc
  let e := axis (X 4) a
  have heu : H.bil e e = 0 := (bil_axis_axis ..).trans hz
  have hen : e ≠ 0 := by
    change Pi.single a 1 ≠ (0 : X 4)
    exact Pi.single_ne_zero_iff.mpr one_ne_zero
  have heo : H.bil e (ixt 0 v 0) = 0 := by
    simp [e, bil_axis_left, mv, sum_tx, ixt_zero, ixt_tx, ixt_last, hx]
  obtain ⟨b, hb⟩ := h.ortho_causal heu.le hc hen heo
  apply hne
  ext i
  rw [← ixt_tx 0 v 0, hb]
  change b * (Pi.single a 1 : X 4) (tx i) = 0
  simp [ha]

/-- Invertible block-null form. -/
structure Adapted (H : Mat 4) : Prop extends H.IsMetric where
  tt : H 3 3 = 0
  tA (i : Fin 2) : H 3 (tx i) = 0

/-- Expansion of the t-row of H times column i of H⁻¹. -/
lemma row_t {H : Mat 4} (h : H.IsMetric) (i) :
    H 3 0 * H.inv i 0 + (∑ j, H 3 (tx j) * H.inv (tx j) i) +
      H 3 3 * H.inv 3 i = if 3 = i then 1 else 0 := by
  rw [h.inv.symm i 0, ← mm_inv_sum h.det, sum_tx]

namespace Adapted
variable {H : Mat 4}

lemma pair (h : Adapted H) (i) :
    H 3 0 * H.inv i 0 = if 3 = i then 1 else 0 := by
  simpa [h.tA, h.tt] using row_t h.toIsMetric i

lemma tu (h : Adapted H) : H 3 0 * H.inv 3 0 = 1 := h.pair 3
lemma tu_ne (h : Adapted H) : H 3 0 ≠ 0 := left_ne_zero_of_mul (h.tu ▸ one_ne_zero)
lemma inv_tu_ne (h : Adapted H) : H.inv 3 0 ≠ 0 :=
  right_ne_zero_of_mul (h.tu ▸ one_ne_zero)

lemma inv_uu (h : Adapted H) : H.inv 0 0 = 0 :=
  (mul_eq_zero.mp (h.pair 0)).resolve_left h.tu_ne

lemma inv_Au (h : Adapted H) (i) : H.inv (tx i) 0 = 0 :=
  (mul_eq_zero.mp ((h.pair _).trans (ite_eq_right (tx_ne_last i).symm))).resolve_left h.tu_ne

lemma pos (h : Adapted H) (hl : IsLorentz H) : (block H).PosDef :=
  block_pos_aux tx_ne_last hl h.tt h.tA

lemma inv_pos (h : Adapted H) (hl : IsLorentz H) : (block H.inv).PosDef :=
  block_pos_aux tx_ne_zero hl.inv h.inv_uu
    (fun i => (hl.inv.symm ..).trans (h.inv_Au i))

end Adapted

/-! ## Null slope -/

def disc (H : Mat 4) := 1 - H 3 3 * H 0 0 / H 3 0 ^ 2
def pen (H : Mat 4) := -((H 3 0)⁻¹ / (1 + Real.sqrt (disc H)))

lemma slope_eq (H : Mat 4) : slope H = H 3 3 * pen H := by
  unfold slope pen disc
  ring

lemma Adapted.slope {H : Mat 4} (h : Adapted H) : slope H = 0 := by
  rw [slope_eq, h.tt, zero_mul]

lemma Adapted.disc_pos {H : Mat 4} (h : Adapted H) : 0 < disc H := by
  simp [disc, h.tt]

lemma slope_null {H : Mat 4} (he : H 3 0 ≠ 0) (hd : 0 < disc H) :
    H 3 3 + 2 * slope H * H 3 0 + slope H ^ 2 * H 0 0 = 0 := by
  rw [slope_eq]
  have hp : 0 < 1 + Real.sqrt (disc H) := by positivity
  have hs := Real.sq_sqrt hd.le
  unfold pen
  generalize Real.sqrt (disc H) = c at hp hs ⊢
  unfold disc at hs
  field_simp at hs ⊢
  linear_combination H 3 3 * hs

lemma smooth_disc {H : Mat 4} (he : H 3 0 ≠ 0) : CAt ⊤ disc H := by
  have h := CAt.entry (show CAt ⊤ (fun x => x) H from contDiffAt_id)
  exact contDiffAt_const.sub (((h 3 3).mul (h 0 0)).div ((h 3 0).pow 2)
    (pow_ne_zero _ he))

lemma smooth_pen {H : Mat 4} (he : H 3 0 ≠ 0) (hd : 0 < disc H) : CAt ⊤ pen H :=
  (((CAt.entry contDiffAt_id 3 0).inv he).div
    (contDiffAt_const.add ((smooth_disc he).sqrt hd.ne'))
    (show (1 + Real.sqrt (disc H)) ≠ 0 by positivity)).neg

lemma smooth_slope {H : Mat 4} (he : H 3 0 ≠ 0) (hd : 0 < disc H) : CAt ⊤ slope H := by
  rw [show slope = _ from funext slope_eq]
  exact (CAt.entry contDiffAt_id 3 3).mul (smooth_pen he hd)

/-! ## Frames from compact data -/

/-- (G,V,H,`r=√d`). -/
abbrev Record := Mat 4 × Mat 4 × Mat 4 × ℝ

namespace Record
variable (z : Record)

def G := z.1
def V := z.2.1
def H := z.2.2.1
def r := z.2.2.2
def ρ := ixt z.r (fun _ => 1) z.r
def σ := ixt 1 (fun _ => z.r) 1

/-- q-weighted columns of the embedding. -/
def Y : Mat 4 := fun i j => z.σ j * z.V i j
def n := z.V.tp 3 + slope z.H • z.V.tp 0

def basis : BasisData := (z.G, z.n, z.V.tp 1, z.V.tp 2)
def F := z.basis.frame
/-- K represents the backward Jacobian: see Patch.dj. -/
def K := z.H.inv.mm (z.Y.tp.mm z.G)
def D := z.K.mm z.F

lemma F_col : z.F.tp 3 = z.n := rfl

/-- Relations valid at tube points and at standard parts;
use this form of the pullback relation to retain information even at r=0. -/
structure Clean : Prop where
  host : z.G.IsMetric
  metric : z.H.IsMetric
  pull (i j) : z.G.bil (z.V.tp i) (z.V.tp j) = z.ρ i * z.ρ j * z.H i j

/-- Conditions valid at standard part of compact data. -/
structure Ideal : Prop extends z.Clean where
  adapted : Adapted z.H
  lorentz : IsLorentz z.H
  nonzero : z.V.tp 3 ≠ 0

lemma weights (i) : z.σ i * z.ρ i = z.r := by
  cases i using tx_cases <;> simp [σ, ρ, ixt_zero, ixt_tx, ixt_last]

lemma Y_col (i) : z.Y.tp i = z.σ i • z.V.tp i := rfl

variable {z}

lemma Ideal.n_eq (h : z.Ideal) : z.n = z.V.tp 3 := by
  rw [n, h.adapted.slope, zero_smul, add_zero]

lemma Ideal.axis (h : z.Ideal) :
    AxOK z.G z.n (z.V.tp 1) (z.V.tp 2) := by
  rw [h.n_eq]
  have ht (i : Fin 2) : z.G.bil (z.V.tp (tx i)) (z.V.tp 3) = 0 := by
    rw [h.pull, h.metric.symm, h.adapted.tA, mul_zero]
  refine ⟨h.host.symm, ?_, ?_, ht 0, ht 1, ?_⟩
  · exact fun he => h.nonzero (mv_injective h.host.det (he.trans (mv_zero _).symm))
  · rw [h.pull, h.adapted.tt, mul_zero]
  · suffices z.G.pull (tp ![z.V.tp 1, z.V.tp 2]) = block z.H by
      rw [this]; exact h.adapted.pos h.lorentz
    ext i j
    rw [pull_entry, tp_tp, show ![z.V.tp 1, z.V.tp 2] =
      fun i => z.V.tp (tx i) by funext k; fin_cases k <;> rfl,
      h.pull]
    simp [ρ, ixt_tx, block]

lemma Clean.null (h : z.Clean) (he : z.H 3 0 ≠ 0) (hd : 0 < disc z.H) :
    z.G.bil z.n z.n = 0 := by
  simp only [n, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, h.pull,
    smul_eq_mul, ρ, ixt_zero, ixt_last]
  rw [h.metric.symm 0 3]
  linear_combination z.r ^ 2 * slope_null he hd

/-! ### Smoothness -/

variable (z)

lemma smooth_G : CAt ⊤ G z := contDiffAt_fst
lemma smooth_V : CAt ⊤ V z := contDiffAt_snd.fst
lemma smooth_H : CAt ⊤ H z := contDiffAt_snd.snd.fst
lemma smooth_r : CAt ⊤ r z := contDiffAt_snd.snd.snd

lemma smooth_ρ (i) : CAt ⊤ (fun y => y.ρ i) z := by
  cases i using tx_cases
  · exact z.smooth_r
  · simp only [ρ, ixt_tx]; exact contDiffAt_const
  · exact z.smooth_r

lemma smooth_σ (i) : CAt ⊤ (fun y => y.σ i) z := by
  cases i using tx_cases
  · simp only [σ, ixt_zero]; exact contDiffAt_const
  · simp only [σ, ixt_tx]; exact z.smooth_r
  · simp only [σ, ixt_last]; exact contDiffAt_const

lemma smooth_Y : CAt ⊤ Y z :=
  CAt.mat_iff.mpr fun i j => (z.smooth_σ j).mul (z.smooth_V.entry i j)

lemma smooth_col (i) : CAt ⊤ (fun y => y.V.tp i) z :=
  contDiffAt_pi.mpr fun j => z.smooth_V.entry j i

variable {z}

namespace Ideal

lemma smooth_slope' (h : z.Ideal) : CAt ⊤ (fun y => slope y.H) z :=
  (smooth_slope h.adapted.tu_ne h.adapted.disc_pos).comp _ z.smooth_H

lemma smooth_n (h : z.Ideal) : CAt ⊤ n z :=
  (z.smooth_col 3).add (h.smooth_slope'.smul (z.smooth_col 0))

lemma smooth_basis (h : z.Ideal) : CAt ⊤ basis z :=
  z.smooth_G.prodMk (h.smooth_n.prodMk ((z.smooth_col 1).prodMk (z.smooth_col 2)))

lemma smooth_ax (h : z.Ideal) : CAt ⊤ BasisData.frame z.basis :=
  (BasisData.works (z := z.basis) h.axis).1

lemma smooth_F (h : z.Ideal) : CAt ⊤ F z :=
  h.smooth_ax.comp _ h.smooth_basis

lemma smooth_K (h : z.Ideal) : CAt ⊤ K z :=
  (z.smooth_H.matInv h.metric.det).mm (z.smooth_Y.tp.mm z.smooth_G)

lemma smooth_D (h : z.Ideal) : CAt ⊤ D z := h.smooth_K.mm h.smooth_F
end Ideal

/-! ### Coframe identities -/

lemma Clean.HK (h : z.Clean) : z.H.mm z.K = z.Y.tp.mm z.G := by
  rw [K, ← mm_assoc, mm_inv h.metric.det, one_mm]

lemma Clean.D_row (h : z.Clean) (i j) :
    z.H i 0 * z.D 0 j + (∑ k, z.H i (tx k) * z.D (tx k) j) +
      z.H i 3 * z.D 3 j = z.σ i * z.G.bil (z.V.tp i) (z.F.tp j) := by
  calc
    _ = z.H.mm z.D i j := (sum_tx (fun a => z.H i a * z.D a j)).symm
    _ = z.G.bil (z.Y.tp i) (z.F.tp j) := by
      rw [D, ← mm_assoc, h.HK, mm_assoc, bil_eq_dot]; rfl
    _ = _ := by rw [Y_col, bil_smul_left, smul_eq_mul]

/-- Regular point: not necessarily adapted, but slope and frame pivots work. -/
structure Regular (z : Record) : Prop extends z.Clean where
  tu_ne : z.H 3 0 ≠ 0
  disc_pos : 0 < disc z.H
  gram : z.G.pull z.F = nullGram

lemma Regular.det (h : z.Regular) : z.F.det ≠ 0 := gram_det h.gram

lemma Regular.D_u (h : z.Regular) (j) :
    z.D 0 j = (z.H 3 0)⁻¹ * ((if j = 0 then -1 else 0) -
      slope z.H * z.G.bil (z.V.tp 0) (z.F.tp j) -
      (∑ k, z.H 3 (tx k) * z.D (tx k) j) -
      z.H 3 3 * z.D 3 j) := by
  have e := h.D_row 3 j
  rw [σ, ixt_last, one_mul] at e
  have g : z.G.bil (z.F.tp 3) (z.F.tp j) = (if j = 0 then -1 else 0) := by
    rw [← pull_entry, h.gram]; fin_cases j <;> rfl
  rw [F_col, n, bil_add_left, bil_smul_left, smul_eq_mul] at g
  rw [eq_inv_mul_iff_mul_eq₀ h.tu_ne]
  linear_combination e + g

lemma Regular.D_t (h : z.Regular) (j) :
    z.D 3 j = (z.H 3 0)⁻¹ * (
      z.G.bil (z.V.tp 0) (z.F.tp j) -
      (∑ k, z.H 0 (tx k) * z.D (tx k) j) -
      z.H 0 0 * z.D 0 j) := by
  have e := h.D_row 0 j
  rw [σ, ixt_zero, one_mul, h.metric.symm 0 3] at e
  rw [eq_inv_mul_iff_mul_eq₀ h.tu_ne]
  linear_combination e

lemma Regular.D_adapted (h : z.Regular) (ha : Adapted z.H) (j) :
    z.D 0 j = (z.H 3 0)⁻¹ * (if j = 0 then -1 else 0) := by
  rw [h.D_u]; simp [ha.slope, ha.tA, ha.tt]

namespace Ideal

lemma eventually_regular (h : z.Ideal) :
    ∀ᶠ y in 𝓝 z, y.Clean → y.Regular := by
  have sd := ((smooth_disc h.adapted.tu_ne).comp _ z.smooth_H).continuousAt
  filter_upwards [(z.smooth_H.entry 3 0).continuousAt.eventually_ne h.adapted.tu_ne,
    sd.eventually (lt_mem_nhds h.adapted.disc_pos),
    h.smooth_basis.continuousAt.eventually (BasisData.works (z := z.basis) h.axis).2]
    with y he hd hg hc
  exact ⟨hc, he, hd, hg hc.host.symm (hc.null he hd)⟩

lemma regular (h : z.Ideal) : z.Regular :=
  h.eventually_regular.self_of_nhds h.toClean

lemma D_ne (h : z.Ideal) : z.D 0 0 ≠ 0 := by
  rw [h.regular.D_adapted h.adapted]; simp [h.adapted.tu_ne]

end Ideal
end Record

/-! ## The record at a tube point

Still over the reals. Now we use the actual rescalings. We work where
the embedding is an invertible chart (Patch).
-/

open ER

abbrev depth (s : Span) (x : X 4) := s.d (x 3)

lemma depth_pos (s : Span) (x : X 4) : 0 < depth s x := Real.exp_pos _

/-- Data read at x from the tube. -/
def record (s : Span) (b : Tube) (x : X 4) : Record :=
  (gOf b x, vOf s b x, hOf s b x, depth s x ^ (0.5 : ℝ))

structure Patch (s : Span) (b : Tube) (x : X 4) : Prop where
  emb : CAt 3 b.emb x
  back : CAt 3 b.back (b.emb x)
  metric : CAt 2 b.base.metric (b.emb x)
  oriented : ∀ᶠ y in 𝓝 (b.emb x), Oriented (b.base.metric y) (b.base.clock y)
  left : b.back ∘ b.emb =ᶠ[𝓝 x] id
  right : b.emb ∘ b.back =ᶠ[𝓝 (b.emb x)] id
  frame : b.frm =ᶠ[𝓝 x] fun z => (record s b z).F

abbrev pulled (b : Tube) := pullMetric b.emb b.base.metric

section
variable {s : Span} {b : Tube} {x : X 4}
local notation "d" => (depth s x)
local notation "q" => (s.par x)
local notation "J" => (jac b.emb x)
local notation "Z" => (record s b x)

namespace Patch

lemma ev (h : Patch s b x) : ∀ᶠ y in 𝓝 x, Patch s b y := by
  have c := h.emb.continuousAt
  filter_upwards [h.emb.ev (by decide),
    c.eventually (h.back.ev (by decide)), c.eventually (h.metric.ev (by decide)),
    c.eventually (eventually_eventually_nhds.mpr h.oriented),
    eventually_eventually_nhds.mpr h.left, c.eventually (eventually_eventually_nhds.mpr h.right),
    eventually_eventually_nhds.mpr h.frame] with y E B M O L R F
  exact ⟨E, B, M, O, L, R, F⟩

lemma orientation (h : Patch s b x) : Oriented (Z).G (b.base.clock (b.emb x)) :=
  h.oriented.self_of_nhds

lemma ambient (h : Patch s b x) : MetricAt 2 b.base.metric (b.emb x) :=
  ⟨h.metric, h.oriented.mono (fun _ hy => hy.lorentz.symm), h.orientation.lorentz.det⟩

lemma inv_jac (h : Patch s b x) : (b.jacBack x).mm J = one 4 := by
  unfold Tube.jacBack
  rw [← jac_comp (h.back.differentiableAt (by decide))
    (h.emb.differentiableAt (by decide)), jac_congr h.left, jac_id]

lemma det (h : Patch s b x) : (J).det ≠ 0 := det_ne_of_left_inv h.inv_jac

lemma jacBack (h : Patch s b x) : b.jacBack x = (J).inv :=
  (inv_eq_left_inv h.inv_jac).symm

lemma pulled_lorentz (h : Patch s b x) : IsLorentz (pulled b x) :=
  h.orientation.lorentz.pull h.det

lemma principal (h : Patch s b x) : b.A s x = d • (pulled b x).inv := by
  change _ = _ • (((Z).G).pull J).inv
  ext i j
  rw [inv_pull, Pi.smul_apply, Pi.smul_apply, pull_entry, tp_tp,
    Tube.A, Tube.inv, invTen_unpack, h.jacBack]
  rfl

end Patch

/-! ### Diagonal rescaling -/

def diag (a : X 4) : Mat 4 := fun i j => if i = j then a i else 0

variable (s b x)

lemma ixt_pos {v : X 2} (hv : ∀ i, 0 < v i) (i) : 0 < ixt 1 v 1 i := by
  cases i using tx_cases
  · exact zero_lt_one
  · rw [ixt_tx]; apply hv
  · exact zero_lt_one

lemma par_pos (i) : 0 < q i :=
  ixt_pos (fun _ => Real.rpow_pos_of_pos (depth_pos s x) _) i

lemma mm_diag (A : Mat 4) (a : X 4) (i j) : A.mm (diag a) i j = A i j * a j := by
  simp [mm, diag]

lemma diag_mm (A : Mat 4) (a : X 4) (i j) : (diag a).mm A i j = a i * A i j := by
  simp [mm, diag]

lemma tp_diag (a : X 4) : (diag a).tp = diag a := by
  ext i j
  by_cases h : i = j
  · subst i; rfl
  simp [diag, h, Ne.symm h]

lemma pull_diag (A : Mat 4) (a : X 4) (i j) :
    A.pull (diag a) i j = a i * a j * A i j := by
  rw [pull, tp_diag, diag_mm, mm_diag]; ring

lemma det_diag (a : X 4) : (diag a).det = ∏ i, a i :=
  Matrix.det_diagonal

lemma det_q : 0 < (diag q).det := by
  rw [det_diag]
  exact Finset.prod_pos (fun i _ => par_pos s x i)

lemma scaled : (pulled b x).pull (diag q) = d • (Z).H := by
  ext i j
  rw [pull_diag, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  change _ = d * (q i * q j / d * pulled b x i j)
  field_simp [(depth_pos s x).ne']

lemma scaled' : (Z).H = d⁻¹ • (pulled b x).pull (diag q) := by
  rw [scaled, inv_smul_smul₀ (depth_pos s x).ne']

lemma scaled_inv : d • (pulled b x).inv = (Z).H.inv.pull (diag q) := by
  rw [scaled', inv_smul, _root_.inv_inv, smul_pull, inv_pull, tp_inv,
    tp_diag, ← pull_mm, inv_mm_self (det_q s x).ne', pull_one]

variable {s b x}

lemma Patch.A (h : Patch s b x) (i j) :
    b.A s x i j = q i * q j * (Z).H.inv i j := by
  rw [h.principal, scaled_inv, pull_diag]

lemma Patch.lorentz (h : Patch s b x) : IsLorentz (Z).H := by
  rw [scaled']
  exact (h.pulled_lorentz.pull (det_q s x).ne').smul (inv_pos.mpr (depth_pos s x))

variable (s b x)

lemma r_sq : (Z).r ^ 2 = d := by
  change (d ^ (0.5 : ℝ)) ^ 2 = _
  rw [← Real.rpow_mul_natCast (depth_pos s x).le]
  norm_num

lemma column_pos (i) : 0 < columnWeight s x i :=
  ixt_pos (fun _ => Real.rpow_pos_of_pos (depth_pos s x) _) i

lemma σ_eq (i) : (Z).σ i = q i * columnWeight s x i := by
  cases i using tx_cases
  · exact (one_mul 1).symm
  · rw [Record.σ, Span.par, columnWeight, ixt_tx, ixt_tx, ixt_tx, Span.ti,
      ← Real.rpow_add (depth_pos s x), sub_add_cancel]
    rfl
  · exact (one_mul 1).symm

lemma σ_pos (i) : 0 < (Z).σ i :=
  σ_eq s b x i ▸ mul_pos (par_pos s x i) (column_pos s x i)

lemma Y_eq : (Z).Y = (J).mm (diag q) := by
  ext i j
  rw [Record.Y, σ_eq, mm_diag]
  change _ * (J i j / columnWeight s x j) = _
  field_simp [(column_pos s x j).ne']

lemma Y_pull : (Z).G.pull (Z).Y = d • (Z).H := by
  rw [Y_eq, pull_mm]
  exact scaled s b x

variable {s b x}

lemma Patch.clean (h : Patch s b x) : (Z).Clean := by
  refine ⟨h.orientation.lorentz.isMetric, h.lorentz.isMetric, fun i j => ?_⟩
  have e := congrFun (congrFun (Y_pull s b x) i) j
  rw [pull_entry, Record.Y_col, Record.Y_col, bil_smul_left, bil_smul_right,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e
  apply mul_left_cancel₀ (σ_pos s b x j).ne'
  apply mul_left_cancel₀ (σ_pos s b x i).ne'
  rw [e]
  calc
    _ = ((Z).σ i * (Z).ρ i) * ((Z).σ j * (Z).ρ j) * (Z).H i j := by
      rw [Record.weights, Record.weights, ← pow_two, r_sq]
    _ = _ := by ring

namespace Patch

lemma KY (h : Patch s b x) : (Z).K.mm (Z).Y = d • one 4 := by
  rw [Record.K, mm_assoc, mm_assoc, ← Mat.pull, Y_pull, mm_smul,
    inv_mm_self h.clean.metric.det]

open Record in
lemma D_ray (h : Patch s b x) (i) :
    (Z).D i 3 = d * (if i = 3 then 1 else 0) +
      slope (Z).H * (d * if i = 0 then 1 else 0) := by
  have hv (j) : (Z).K.mv ((Z).Y.tp j) i = d * (if i = j then 1 else 0) :=
    congrFun (congrFun h.KY i) j
  change (Z).K.mv ((Z).F.tp 3) i = _
  rw [← hv, ← hv, F_col, n, mv_add, mv_smul, Y_col, Y_col]
  simp [σ, ixt_zero, ixt_last]

lemma D_03 (h : Patch s b x) : (Z).D 0 3 = slope (Z).H * d := by
  rw [h.D_ray]
  simp [show (0 : Fin 4) ≠ 3 by decide]

lemma D_A3 (h : Patch s b x) (i) : (Z).D (tx i) 3 = 0 := by
  simp [h.D_ray, tx_ne_zero, tx_ne_last]

lemma dj_full (h : Patch s b x) : b.dj s x = (diag q).mm (Z).K := by
  have he : (b.dj s x).mm (Z).Y = ((diag q).mm (Z).K).mm (Z).Y := by
    rw [mm_assoc, h.KY, Y_eq, Tube.dj, smul_mm, ← mm_assoc,
      h.inv_jac, one_mm, mm_smul, mm_one]
  have hd : (Z).Y.det ≠ 0 := by
    rw [Y_eq, det_mm]
    exact mul_ne_zero h.det (det_q s x).ne'
  apply_fun fun y => y.mm (Z).Y.inv at he
  simpa only [mm_assoc, mm_inv hd, mm_one] using he

lemma dj (h : Patch s b x) (i) :
    b.dj s x i = q i • (Z).K i := by
  rw [h.dj_full]
  exact funext (diag_mm _ _ _)

lemma F (h : Patch s b x) : b.frm x = (Z).F := h.frame.self_of_nhds

lemma djFrame (h : Patch s b x) (i j) :
    b.djFrame s x i j = q i * (Z).D i j := by
  rw [Tube.djFrame, h.dj_full, mm_assoc, diag_mm, h.F]
  rfl

lemma elliptic (h : Patch s b x) (v : X 2) :
    Test.ellipticForm s x (b.A s x) v = (block (Z).H.inv).bil v v := by
  rw [h.principal, scaled_inv, Test.ellipticForm, block_bil]
  rw [pull_bil]
  apply congrArg (fun t => (Z).H.inv.bil t t)
  ext i
  simp only [mv, diag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases i using tx_cases
  · simp only [ixt_zero, mul_zero]
  · rename_i j
    have hn := (par_pos s x (tx j)).ne'
    rw [Span.par, ixt_tx] at hn
    rw [Span.par, ixt_tx, ixt_tx, ixt_tx, mul_div_cancel₀ _ hn]
  · simp only [ixt_last, mul_zero]

end Patch

variable (s b x)

/-- Density scaling, used in scalar focusing. -/
lemma dens :
    (pulled b x).dens / d = d ^ (s.α 0 + s.α 1) * (Z).H.dens := by
  have e := congrArg Mat.det (scaled s b x)
  rw [det_pull, det_smul] at e
  have hdq : (diag q).det * d ^ (s.α 0 + s.α 1) = d := by
    rw [det_diag, Fin.prod_univ_four]
    change 1 * q (tx 0) * q (tx 1) * 1 * _ = _
    rw [one_mul, mul_one, Span.par, ixt_tx, ixt_tx, Span.ti, Span.ti,
      ← Real.rpow_add (depth_pos s x), ← Real.rpow_add (depth_pos s x),
      show 0.5 - s.α 0 + (0.5 - s.α 1) + (s.α 0 + s.α 1) = 1 by ring, Real.rpow_one]
  have he := congrArg (fun t => √|t|) e
  simp only [abs_mul, abs_pow, Real.sqrt_mul (abs_nonneg _),
    abs_of_pos (det_q s x), abs_of_pos (depth_pos s x)] at he
  rw [Real.sqrt_sq (det_q s x).le, show d ^ 4 = (d ^ 2) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)] at he
  rw [div_eq_iff (depth_pos s x).ne']
  apply mul_right_cancel₀ (det_q s x).ne'
  calc
    _ = d ^ 2 * (Z).H.dens := he
    _ = _ := by linear_combination -(d * (Z).H.dens) * hdq

end

/-! ## Alignment and low transverse derivatives -/

namespace Deriv

abbrev Field := X 4 → ℝ

/-- An equation from inverting the block-null matrix, set up to expose
the vanishings used in controlling the transverse Hamiltonian. -/
structure Row (x : X 4) (p y : Field) (r w : Fin 2 → Field) (t z : Field) : Prop where
  sp : CAt 2 p x
  sy : CAt 2 y x
  sr (i) : CAt 2 (r i) x
  sw (i) : CAt 2 (w i) x
  st : CAt 2 t x
  sz : CAt 2 z x
  p_ne : p x ≠ 0
  rt (i) : r i x = 0
  tt : t x = 0
  dt (i) : pd (tx i) t x = 0
  eqn : (fun v => p v * y v + (∑ k, r k v * w k v) + t v * z v) =ᶠ[𝓝 x] fun _ => 0

namespace Row
variable {x : X 4} {p y : Field} {r w : Fin 2 → Field} {t z : Field}
  (h : Row x p y r w t z)
include h

lemma zero : y x = 0 := by
  have e := h.eqn.self_of_nhds
  simpa [h.rt, h.tt, h.p_ne] using e

lemma first (i) :
    pd (tx i) y x = - (p x)⁻¹ * ∑ k, pd (tx i) (r k) x * w k x := by
  have hy := h.zero
  rcases h with ⟨sp, sy, sr, sw, st, sz, hp, rt, tt, dt, e⟩
  have he := pd_congr (tx i) e
  pdiff at he
  simp only [hy, rt, tt, dt, zero_mul, mul_zero, add_zero, zero_add] at he
  rw [neg_mul, ← mul_neg, eq_inv_mul_iff_mul_eq₀ hp]
  exact eq_neg_of_add_eq_zero_left he

lemma first_zero (hw : ∀ k, w k x = 0) (i) : pd (tx i) y x = 0 := by
  simp [h.first, hw]

lemma second (hw : ∀ k, w k x = 0) (i j) :
    pd (tx i) (pd (tx j) y) x =
      - (p x)⁻¹ * ((∑ k, (pd (tx j) (r k) x * pd (tx i) (w k) x +
        pd (tx i) (r k) x * pd (tx j) (w k) x)) + pd (tx i) (pd (tx j) t) x * z x) := by
  have hy := h.zero
  have hd := h.first_zero hw
  rcases h with ⟨sp, sy, sr, sw, st, sz, hp, rt, tt, dt, e⟩
  have he := pd_congr (tx i) (pd_congr_ev (tx j) e)
  pdiff at he
  simp only [hy, hd, hw, rt, tt, dt, zero_mul, mul_zero, add_zero, zero_add] at he
  rw [neg_mul, ← mul_neg, eq_inv_mul_iff_mul_eq₀ hp]
  rw [add_assoc] at he
  exact eq_neg_of_add_eq_zero_left he

end Row
end Deriv

/-! ### Weight derivatives -/

/-- Exponent of a parabolic weight. -/
def rate (s : Span) := ixt 0 (fun i => 0.5 - s.α i) 0

def weight (s : Span) (a : ℝ) (x : X 4) := depth s x ^ a

lemma weight_exp (s : Span) (a) :
    weight s a = fun x => Real.exp (a * s.κ * x 3) := by
  funext x
  rw [weight, depth, Span.d, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

lemma par_eq (s : Span) (i) :
    (fun x => s.par x i) = weight s (rate s i) := by
  funext x
  cases i using tx_cases
  · simp [weight, rate, ixt_zero, Span.par]
  · rw [weight, rate, ixt_tx, Span.par, ixt_tx]; rfl
  · simp [weight, rate, ixt_last, Span.par]

lemma smooth_weight (s : Span) (a) (x : X 4) (k) : CAt k (weight s a) x := by
  rw [weight_exp]
  est

/-- Log-depth derivative. -/
def pace (s : Span) (i : Fin 4) := if i = 3 then s.κ else 0

lemma pd_weight (s : Span) (a) (x : X 4) (i) :
    pd i (weight s a) x = weight s a x * (a * pace s i) := by
  rw [weight_exp]
  pdiff
  rw [show axis (X 4) i = Pi.single i 1 by rfl]
  by_cases h : i = 3
  · simp [pace, h]
  · simp [pace, h, Ne.symm h]

lemma smooth_depth (s : Span) (x : X 4) (k) : CAt k (depth s) x := by
  unfold depth Span.d
  est

lemma smooth_par (s : Span) (x : X 4) (i) (k) : CAt k (fun y => s.par y i) x := by
  rw [par_eq]
  exact smooth_weight _ _ _ _

/-- Exponent converting a scaled metric entry to the original. -/
def cost (s : Span) (i j) := 1 - (rate s i + rate s j)

lemma conversion (s : Span) (x : X 4) (i j) :
    weight s (cost s i j) x * (s.par x i * s.par x j) = depth s x := by
  rw [congrFun (par_eq s i) x, congrFun (par_eq s j) x]
  simp only [weight, ← Real.rpow_add (depth_pos s x), cost, sub_add_cancel, Real.rpow_one]

lemma pull_entry_scaled (s : Span) (b : Tube) (i j) :
    (fun y => pulled b y i j) =
      fun y => weight s (cost s i j) y * hOf s b y i j := by
  funext y
  change _ = _ * (s.par y i * s.par y j / depth s y * pulled b y i j)
  rw [← mul_assoc, ← mul_div_assoc, conversion, div_self (depth_pos s y).ne', one_mul]

namespace Patch

variable {s : Span} {b : Tube} {x : X 4}

lemma pulled_metric (h : Patch s b x) : MetricAt 2 (pulled b) x :=
  h.ambient.pull h.emb h.det

lemma smooth_H (h : Patch s b x) : CAt 2 (hOf s b) x :=
  CAt.mat_iff.mpr fun i j =>
    (((smooth_par s x i 2).mul (smooth_par s x j 2)).div
      (smooth_depth s x 2) (depth_pos s x).ne').mul (h.pulled_metric.reg.entry i j)

lemma smooth_inv (h : Patch s b x) : CAt 2 (fun y => (hOf s b y).inv) x :=
  h.smooth_H.matInv h.clean.metric.det

lemma smooth_A (h : Patch s b x) : CAt 2 (b.A s) x := by
  apply CAt.congr ((smooth_depth s x 2).smul (h.pulled_metric.reg.matInv h.pulled_lorentz.det))
  exact h.ev.mono fun _ hy => hy.principal

end Patch

/-- Patch with axial alignment. -/
structure OnAxis (s : Span) (b : Tube) (x : X 4) : Prop extends Patch s b x where
  aligned : Aligned (hOf s b) x

namespace OnAxis
variable {s : Span} {b : Tube} {x : X 4} (h : OnAxis s b x)
include h

lemma block : Adapted (hOf s b x) := ⟨h.clean.metric, h.aligned.tt, h.aligned.tA⟩

lemma row (i : Fin 4) (hi : i ≠ 3) :
    Deriv.Row x (fun y => hOf s b y 3 0) (fun y => (hOf s b y).inv i 0)
      (fun k y => hOf s b y 3 (tx k)) (fun k y => (hOf s b y).inv (tx k) i)
      (fun y => hOf s b y 3 3) (fun y => (hOf s b y).inv 3 i) := by
  refine ⟨h.smooth_H.entry _ _, h.smooth_inv.entry _ _, fun _ => h.smooth_H.entry _ _,
    fun _ => h.smooth_inv.entry _ _, h.smooth_H.entry _ _, h.smooth_inv.entry _ _,
    h.block.tu_ne, h.aligned.tA, h.aligned.tt, h.aligned.dtt, ?_⟩
  filter_upwards [h.ev] with y hy
  exact (row_t hy.clean.metric i).trans (ite_eq_right hi.symm)

lemma A_uu : (fun y => b.A s y 0 0) =ᶠ[𝓝 x] fun y => (hOf s b y).inv 0 0 := by
  filter_upwards [h.ev] with y hy
  rw [hy.A, Span.par, ixt_zero, one_mul, one_mul]
  rfl

lemma A_00 : b.A s x 0 0 = 0 := h.A_uu.self_of_nhds.trans h.block.inv_uu

lemma A_Au (i) : b.A s x (tx i) 0 = 0 := by
  rw [h.A]
  exact mul_eq_zero_of_right _ (h.block.inv_Au _)

lemma A_tu : b.A s x 3 0 = (hOf s b x).inv 3 0 := by
  rw [h.A, Span.par, ixt_last, ixt_zero, one_mul, one_mul]
  rfl

lemma A_tu_ne : b.A s x 3 0 ≠ 0 := h.A_tu.symm ▸ h.block.inv_tu_ne

lemma d_Auu (i) : pd (tx i) (fun y => b.A s y 0 0) x = 0 := by
  rw [pd_congr _ h.A_uu]
  exact (h.row 0 (by decide)).first_zero h.block.inv_Au i

lemma d_AAu (i j) :
    pd (tx j) (fun y => b.A s y (tx i) 0) x =
      s.par x (tx i) * pd (tx j) (fun y => (hOf s b y).inv (tx i) 0) x := by
  have e : (fun y => b.A s y (tx i) 0) =ᶠ[𝓝 x]
      fun y => s.par y (tx i) * (hOf s b y).inv (tx i) 0 := by
    filter_upwards [h.ev] with y hy
    rw [hy.A, show s.par y 0 = 1 from rfl, mul_one]; rfl
  rw [pd_congr _ e, pd_mul _ (smooth_par s x (tx i) 1).diff1
    ((h.smooth_inv.entry (tx i) 0).diff (by decide)), h.block.inv_Au, mul_zero, zero_add]

lemma ray_deriv (i) :
    pd (tx i) (fun y => b.djFrame s y 0 3) x = 0 := by
  have e : (fun y => b.djFrame s y 0 3) =ᶠ[𝓝 x]
      fun y => hOf s b y 3 3 * (pen (hOf s b y) * depth s y) := by
    filter_upwards [h.ev] with y hy
    rw [hy.djFrame, show s.par y 0 = 1 from rfl, one_mul,
      hy.D_03, slope_eq, mul_assoc]
    rfl
  have hp : CAt 2 pen (hOf s b x) :=
    (smooth_pen h.block.tu_ne h.block.disc_pos).lower le_top
  have hj : CAt 2 (fun y => pen (hOf s b y) * depth s y) x :=
    (hp.chain h.smooth_H).mul (smooth_depth s x 2)
  rw [pd_congr _ e, pd_mul _ ((h.smooth_H.entry 3 3).diff (by decide))
    (hj.diff (by decide)), h.aligned.dtt, h.aligned.tt, zero_mul, zero_mul, zero_add]

end OnAxis

lemma OnAxis.center {s : Span} {b : Tube} {z : ℝ × ℝ}
    (h : OnAxis s b (axisPt z)) (hr : (record s b (axisPt z)).Regular) :
    Tube.CenterOK s b z where
  null := by rw [h.djFrame, hr.D_adapted h.block, ite_eq_right (by decide), mul_zero, mul_zero]
  d_null := h.ray_deriv
  screen i := by rw [h.djFrame, hr.D_adapted h.block, ite_eq_right (tx_ne_zero i), mul_zero, mul_zero]

lemma OnAxis.phase {s : Span} {b : Tube} {z : ℝ × ℝ}
    (h : OnAxis s b (axisPt z)) :
    Test.PhaseAligned (b.A s) z := ⟨h.A_00, h.d_Auu, h.A_Au⟩

lemma Patch.point_ok {s : Span} {b : Tube} {x : X 4} (h : Patch s b x)
    (hr : (record s b x).Regular) (hn : (record s b x).D 0 0 ≠ 0)
    (hi : ∃ l : ScalF, CAt 4 l (b.emb x) ∧
      (fun y => Raw.z (b.base.a y)) =ᶠ[𝓝 (b.emb x)] grad4 l) :
    Tube.PointOK s b x where
  metric := h.ambient.det
  accel := by
    rw [Ambient.normFactor, invTen_unpack]
    exact h.orientation.neg.ne
  frame := h.F.symm ▸ hr.gram
  frame_det := h.F.symm ▸ hr.det
  n_tangent i := by rw [h.djFrame, h.D_A3, mul_zero]
  e_transv := by rw [h.djFrame]; exact mul_ne_zero (par_pos s x 0).ne' hn
  back := h.left.self_of_nhds
  integrable := hi

/-! ## Scaled connection identities -/

/-- Rescaled partials of the pulled metric. -/
def jet (s : Span) (b : Tube) (x : X 4) (i j k : Fin 4) :=
  pd i (fun y => hOf s b y j k) x +
    cost s j k * pace s i * hOf s b x j k

/-- Rescaled Christoffel symbols. -/
def gamma (s : Span) (b : Tube) (x : X 4) (i j k : Fin 4) :=
  ∑ l, (hOf s b x).inv i l *
    (s.par x j * jet s b x j k l + s.par x k * jet s b x k j l -
      s.par x l * jet s b x l j k) / 2

def hostGamma (b : Tube) (x : X 4) := christ b.base.metric (b.emb x)
def hostTrace (b : Tube) (x : X 4) (i : Fin 4) :=
  (gOf b x).trace (hostGamma b x i)

namespace Patch
open scoped TensRing

variable {s : Span} {b : Tube} {x : X 4} (h : Patch s b x)
include h

local notation "d" => (depth s x)
local notation "q" => (s.par x)
local notation "Z" => (record s b x)
local notation "Γ" => (christ (pulled b) x)

lemma jet_eq (i j k) : q j * q k * pd i (pulled b) x j k = d * jet s b x i j k := by
  rw [← pd_mat_entry _ (h.pulled_metric.reg.diff (by decide)), pull_entry_scaled s,
    pd_mul _ (smooth_weight _ _ _ 1).diff1 ((h.smooth_H.entry j k).diff (by decide)),
    pd_weight, jet, ← conversion s x j k]
  ring

lemma gamma_eq (i j k) : q j * q k * Γ i j k = q i * gamma s b x i j k := by
  unfold gamma christ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  apply mul_left_cancel₀ (depth_pos s x).ne'
  have e : d * (pulled b x).inv i l = q i * q l * (hOf s b x).inv i l :=
    (congrFun (congrFun (scaled_inv s b x) i) l).trans (pull_diag ..)
  tens_ring [e, h.jet_eq j k l, h.jet_eq k j l, h.jet_eq l j k]

lemma chart_pull :
    pullMetric b.back (pulled b) =ᶠ[𝓝 (b.emb x)] b.base.metric := by
  have he : CAt 3 b.emb (b.back (b.emb x)) :=
    (show b.back (b.emb x) = x from h.left.self_of_nhds).symm ▸ h.emb
  filter_upwards [h.back.ev (by decide),
    h.back.continuousAt.eventually (he.ev (by decide)),
    eventually_eventually_nhds.mpr h.right] with y hb he hi
  unfold pulled
  rw [← pullMetric_comp _ (he.diff (by decide)) (hb.diff (by decide)),
    pullMetric_congr hi rfl, pullMetric_id]

local notation "L" => (b.jacBack x)

lemma hes_unscaled (α β i) :
    hes4 b.back (b.emb x) α β i =
      (∑ k, L i k * hostGamma b x k α β) -
      ∑ j, ∑ k, Γ i j k * L j α * L k β := by
  have hn : (L).det ≠ 0 := det_ne_of_right_inv h.inv_jac
  have hx : b.back (b.emb x) = x := h.left.self_of_nhds
  have hg : MetricAt 1 (pulled b) (b.back (b.emb x)) :=
    hx.symm ▸ h.pulled_metric.lower (by decide)
  have he : hostGamma b x = pullChrist b.back (b.emb x) Γ := by
    rw [hostGamma, ← christ_congr h.chart_pull, christ_pull hg (h.back.lower (by decide)) hn,
      hx]
  rw [he]
  let v : X 4 := fun a => hes4 b.back (b.emb x) α β a +
    ∑ j, ∑ k, Γ a j k * L j α * L k β
  exact eq_sub_of_add_eq (congrFun (mv_inv_mv hn v).symm i)

/-- Wave coefficient. -/
lemma wb (i) :
    b.wb s x i = b.dj s x i ⬝ᵥ hostTrace b x -
      ∑ j, ∑ k, b.A s x j k * Γ i j k := by
  rw [Tube.wb, Pi.smul_apply, smul_eq_mul]
  simp only [Raw.wave, Tube.dj, Pi.smul_apply, Tube.A, Tube.inv, invTen_unpack,
    dotProduct, hostTrace, Mat.trace, bil, smul_eq_mul, h.hes_unscaled]
  rw [show unpack (b.host x) = gOf b x from rfl]
  tens_ring

lemma wb_scaled (i) :
    b.wb s x i = q i * ((Z).K i ⬝ᵥ hostTrace b x -
      ∑ j, ∑ k, (Z).H.inv j k * gamma s b x i j k) := by
  rw [h.wb, h.dj, smul_dotProduct, smul_eq_mul, mul_sub]
  simp only [h.A]
  tens_ring [h.gamma_eq i]

lemma hes_scaled (α β i) :
    d ^ 2 * hes4 b.back (b.emb x) α β i =
      q i * (d * (∑ k, (Z).K i k * hostGamma b x k α β) -
        ∑ j, ∑ k, gamma s b x i j k * (Z).K j α * (Z).K k β) := by
  have e (k l) : d * L k l = q k * (Z).K k l := congrFun (h.dj k) l
  rw [h.hes_unscaled]
  tens_ring [e, h.gamma_eq i]

end Patch

/-! ## Scalar focus -/

def tracePhysical (b : Tube) (x : X 4) :=
  Raw.trConn (b.inv x) (b.base.a (b.emb x)) (b.base.frozen.C b.base.G (b.emb x))

def zField (b : Tube) (x : X 4) := Raw.z (b.base.a (b.emb x))

private lemma trace_aux (g : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ)
    (h : (Mat.det (unpack g)) ≠ 0) :
    let u := invTen g
    Raw.trConn u a (Raw.C g u p a) =
      (fun k => Raw.tr u (Raw.gamma u p k)) -
      (2 : ℝ) • (Mat.inv (unpack g)).mv (Raw.z a) := by
  intro u
  have hu : Raw.IsInv g u := invTen_isInv h
  rw [Raw.trConn, Raw.C_expand hu, hu.lorenz_eq, Raw.gSource,
    show Raw.mv u = (Mat.inv (unpack g)).mv by rw [← invTen_unpack]; rfl,
    show Raw.mv g = (Mat.mv (unpack g)) from rfl]
  rw [mv_sub, mv_sub, mv_add, mv_sub, mv_smul, inv_mv_mv h, inv_mv_mv h]
  abel

lemma Patch.trace {s : Span} {b : Tube} {x : X 4} (h : Patch s b x) :
    tracePhysical b x = hostTrace b x - (2 : ℝ) • (gOf b x).inv.mv (zField b x) := by
  refine (trace_aux (b.host x) (b.dh x) (b.base.a (b.emb x)) h.ambient.det).trans ?_
  refine congrArg₂ (· - ·) ?_ rfl
  funext k
  rw [Raw.tr, invTen_unpack, Tube.host, Tube.dh, unpack_gamma]
  rfl

namespace OnAxis
variable {s : Span} {b : Tube} {x : X 4} (h : OnAxis s b x)
include h
local notation "Z" => (record s b x)

/-- Contraction against `dj·G⁻¹`, on-axis. -/
lemma contract (v : X 4) :
    b.dj s x 0 ⬝ᵥ (gOf b x).inv.mv v =
      b.A s x 3 0 * (v ⬝ᵥ pd 3 b.emb x) := by
  have e : (Z).Y.tp 3 = pd 3 b.emb x := by
    rw [Y_eq]
    funext i
    rw [tp_apply, mm_diag, show s.par x 3 = 1 from rfl, mul_one]
    rfl
  rw [h.dj, show s.par x 0 = 1 from rfl, one_smul, h.A_tu, dotProduct_comm v, ← e]
  change (Z).K.mv ((Z).G.inv.mv v) 0 = (Z).H.inv 3 0 * ((Z).Y.tp.mv v) 3
  rw [Record.K, mm_mv, mm_mv, mv_inv_mv h.clean.host.det, Mat.mv, sum_tx]
  have ha : Adapted (Z).H := h.block
  have hu (i) : (Z).H.inv 0 (tx i) = 0 :=
    (ha.toIsMetric.inv.symm ..).trans (ha.inv_Au i)
  simp only [ha.inv_uu, hu, zero_mul, Finset.sum_const_zero, zero_add, ha.toIsMetric.inv.symm 0 3]

end OnAxis

private lemma divergence_base {g : X 4 → Mat 4} {x} (h : MetricAt 1 g x) :
    (∑ i, pd i (fun y => (g y).dens * (g y).inv i 0) x) =
      -(g x).dens * ∑ i, ∑ j, (g x).inv i j * christ g x 0 i j := by
  let f : X 4 → ℝ := fun y => y 0
  have hf : CAt 2 f x := contDiffAt_pi.mp contDiffAt_id 0
  have he (i) : pd i f = fun _ => if i = 0 then 1 else 0 := by
    funext y
    unfold f
    pdiff
    change (Pi.single i 1 : X 4) 0 = _
    simp [Pi.single_apply, @eq_comm _ 0 i]
  have hg (i y) : gradVec g f y i = (g y).inv i 0 := by
    simp [gradVec, gradCov, mv, he]
  have hb (i j) : hess g f x i j = -christ g x 0 i j := by
    simp [hess, he]
  have e := dens_box h hf
  simp only [hg, box, Mat.trace, hb, mul_neg, Finset.sum_neg_distrib] at e
  rw [← e, neg_mul]

/-- Ratio of metric density to depth. -/
def ratio (s : Span) (b : Tube) (x : X 4) := (pulled b x).dens / depth s x
def flux (s : Span) (b : Tube) (i) (x : X 4) := ratio s b x * b.A s x i 0

section
variable {s : Span} {b : Tube} {x : X 4}

lemma Patch.divergence (h : Patch s b x) :
    ∑ i, pd i (flux s b i) x =
      -ratio s b x * ∑ i, ∑ j, b.A s x i j * christ (pulled b) x 0 i j := by
  have e : ∀ i, flux s b i =ᶠ[𝓝 x]
      fun y => (pulled b y).dens * (pulled b y).inv i 0 := by
    intro i
    filter_upwards [h.ev] with y hy
    rw [flux, hy.principal, ratio, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      div_mul_cancel₀ _ (depth_pos s y).ne']
  simp only [fun i => pd_congr i (e i)]
  rw [divergence_base (h.pulled_metric.lower (by decide)), h.principal]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ratio]
  rw [neg_mul, neg_mul, ← mul_assoc (_ / _), div_mul_cancel₀ _ (depth_pos s x).ne']

lemma Patch.ratio_pos (h : Patch s b x) : 0 < ratio s b x :=
  div_pos (Real.sqrt_pos_of_pos (abs_pos.mpr h.pulled_metric.det)) (depth_pos s x)

lemma Patch.smooth_ratio (h : Patch s b x) : CAt 2 (ratio s b) x :=
  (h.pulled_metric.reg.dens h.pulled_metric.det).div (smooth_depth _ _ _) (depth_pos s x).ne'

lemma Patch.smooth_flux (h : Patch s b x) (i) : CAt 2 (flux s b i) x :=
  h.smooth_ratio.mul (h.smooth_A.entry i 0)

lemma OnAxis.flux_ne (h : OnAxis s b x) : flux s b 3 x ≠ 0 :=
  mul_ne_zero h.ratio_pos.ne' h.A_tu_ne

end

def zTrace (b : Tube) (z : ℝ × ℝ) :=
  zField b (axisPt z) ⬝ᵥ pd 3 b.emb (axisPt z)

section
variable {s : Span} {b : Tube} {z : ℝ × ℝ}
local notation "x" => (axisPt z)

lemma OnAxis.div_focus (h : OnAxis s b x) :
    ∑ i, pd i (flux s b i) x =
      2 * flux s b 3 x * (b.focus s z - zTrace b z) := by
  unfold Tube.focus
  change _ = 2 * flux s b 3 x *
    ((b.wb s x 0 - b.dj s x 0 ⬝ᵥ tracePhysical b x) / _ - _)
  rw [h.wb, h.trace, dotProduct_sub, dotProduct_smul, h.contract, h.divergence]
  rw [flux, smul_eq_mul, zTrace]
  field_simp [h.A_tu_ne]
  ring

lemma OnAxis.flux_tx (h : OnAxis s b x) :
    ∑ i, pd (tx i) (flux s b (tx i)) x =
      flux s b 3 x * ((Quad.mkOf (b.A s)).L z).tr := by
  rw [tr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flux
  rw [pd_mul _ (h.smooth_ratio.diff (by decide))
    ((h.smooth_A.entry _ _).diff (by decide)), h.A_Au, mul_zero, zero_add]
  dsimp only [Quad.mkOf]
  rw [mul_assoc, mul_div_cancel₀ _ h.A_tu_ne]

lemma flux_u (ha : ∀ᶠ y in 𝓝 z, OnAxis s b (axisPt y)) :
    pd 0 (flux s b 0) x = 0 := by
  have e : (fun v => flux s b 0 (axisPt (v, z.2))) =ᶠ[𝓝 z.1] fun _ => 0 := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually ha] with v hv
    exact mul_eq_zero_of_right _ hv.A_00
  have h := (ha.self_of_nhds.smooth_flux 0).diff (by decide)
  have hd : HasDerivAt (fun v => flux s b 0 (axisPt (v, z.2)))
      (pd 0 (flux s b 0) x) z.1 :=
    h.hasFDerivAt.comp_hasDerivAt (f := fun v => axisPt (v, z.2)) z.1 (hasDerivAt_ixt_u _ 0 _)
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

/-- Scalar focusing identity, as an ODE for W=flux. -/
lemma focusing (ha : ∀ᶠ y in 𝓝 z, OnAxis s b (axisPt y)) :
    HasDerivAt (fun v => flux s b 3 (axisPt (z.1, v)))
      (2 * flux s b 3 x *
        (b.focus s z - ((Quad.mkOf (b.A s)).L z).tr / 2 - zTrace b z)) z.2 := by
  have h := ha.self_of_nhds
  have e := h.div_focus
  rw [sum_tx, flux_u ha, h.flux_tx] at e
  have ed : pd 3 (flux s b 3) x =
      2 * flux s b 3 x *
        (b.focus s z - ((Quad.mkOf (b.A s)).L z).tr / 2 - zTrace b z) := by
    linear_combination e
  rw [← ed]
  exact ((h.smooth_flux 3).diff (by decide)).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_ixt_t z.1 0 _)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom
