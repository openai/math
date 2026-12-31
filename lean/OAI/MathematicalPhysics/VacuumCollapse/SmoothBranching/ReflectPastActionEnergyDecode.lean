module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height.APIEnergyHeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.AdapterTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracReduction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Height: curvature reduction and currents

In raw variables, pull back to a coordinate chart and apply
the Dirac decoder of wall evolution (`framed_G`). Thus Dirac
holds modulo explicitly controlled defects. For parity only
the wall value of algebraic constraints is needed.

The currents for this reduction give both the temporal energy
and a way of recovering higher norms; see `flux`, `current`,
and the pointwise bounds `top_bounds`, `full_bounds`.
Here we construct the `model` of `System` and prepare all
pointwise ingredients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace ADS.Action.Height
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing
open CEFE Sweep Adapter _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-! ## Coefficient functions -/

def e (a : Gap) := legsMat (legs (ESU.A₀ + a))

lemma e_zero : e 0 = 1 := by vring

lemma smooth_e : ContDiff ℝ ∞ e := by poly_fam

lemma extend_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hf
  let b : ContDiffBump (0:E) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x => f (b x • x), contDiff_iff_contDiffAt.mpr fun x =>
    (h ?_).comp x ((b.contDiff.smul contDiff_id).contDiffAt), ?_⟩
  · rcases le_or_gt r (dist x 0) with j|j
    · rwa [b.zero_of_le_dist j, zero_smul, dist_self]
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg b.nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) (by simpa using j)
  · filter_upwards [b.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]

lemma det_near : ∀ᶠ a in 𝓝 0, (e a).det ≠ 0 :=
  smooth_e.continuous.matrix_det.continuousAt.eventually_ne
    (by rw [e_zero, Matrix.det_one]; exact one_ne_zero)

lemma exists_ei : ∃ ei, ContDiff ℝ ∞ ei ∧ ei =ᶠ[𝓝 0] fun a => (e a)⁻¹ :=
  extend_zero (det_near.mono fun _ h => smooth_e.contDiffAt.matrix_inv h)

def ei := exists_ei.choose

lemma smooth_ei : ContDiff ℝ ∞ ei := exists_ei.choose_spec.1

/-- Neighborhood of zero for decoding. -/
def Valid (a : Gap) := ∀ᶠ b in 𝓝 a, (e b).det ≠ 0 ∧ ei b = (e b)⁻¹

lemma valid_zero : Valid 0 := det_near.and exists_ei.choose_spec.2

lemma Valid.near {a} (h : Valid a) : ∀ᶠ b in 𝓝 a, Valid b := eventually_eventually_nhds.mpr h
lemma Valid.det {a} (h : Valid a) : (e a).det ≠ 0 := h.self_of_nhds.1
lemma Valid.inv {a} (h : Valid a) : ei a = (e a)⁻¹ := h.self_of_nhds.2

abbrev Op := NL Signal Signal

def letter (a : Gap) (i : Fin 4) : Op := Symbol.cliff (ei a i)

lemma smooth_letter : ContDiff ℝ ∞ letter := by
  refine contDiff_pi.mpr fun i => Symbol.cliff.contDiff.comp ?_
  exact contDiff_pi.mp smooth_ei i

def codex (P : Mat 4 4) : NL (Two LorAlg) Signal :=
  (plin% (fun r : Two LorAlg => join 0 (pull₂ P r).2)).mk'.toContinuousLinearMap

lemma smooth_codex : ContDiff ℝ ∞ codex := by
  refine contDiff_clm_apply_iff.mpr fun r => ?_
  change ContDiff _ _ (fun P => join 0 (pull₂ P r).2)
  poly_fam

def reconstruct (P : Mat 4 4) : NL Signal (Two LorAlg) :=
  (plin% (Sweep.curvature P)).mk'.toContinuousLinearMap

lemma smooth_reconstruct : ContDiff ℝ ∞ reconstruct := by
  refine contDiff_clm_apply_iff.mpr fun s => ?_
  change ContDiff _ _ (fun P => Sweep.curvature P s)
  poly_fam

/-- e-bracket in the case the solder is the identity. -/
def bent (b : Gap) := w11 (fun (u : TAlg) v => u.γ.act v + u.lam • v) b ESU.leg

lemma bent_eq (b : Gap) (h : legs b = ESU.leg) : bent b = map₂ TAlg.e (tSquare b) := by
  rw [bent, ← h]; vring

def via (b : Gap) (s : Signal) : Signal :=
  let r := diagonal (tail s);
  -((fun i => (b i).op (s 0)) + flip3 (opWedge b r - torsionOp (bent b) r))

lemma via_bilin : IsBilinearMap ℝ via := by poly_fam

lemma via_lower (b : Gap) (h : legs b = ESU.leg) (s : Signal) :
    via b s = -lowerSpin b s := by
  rw [via, bent_eq b h]
  rfl

def viaL : NL Gap Op := Symbol.asCL₂ via_bilin.toLinearMap

def advection (P : Mat 4 4) : NL Gap Op :=
  viaL.comp (plin% (pull₁ (E := TAlg) P)).mk'.toContinuousLinearMap

lemma smooth_advection : ContDiff ℝ ∞ advection := by
  refine contDiff_clm_apply_iff.mpr fun b => ?_
  have h : ContDiff ℝ ∞ (fun P => pull₁ P b) := by poly_fam
  exact viaL.contDiff.comp h

lemma legs_one (b : Gap) (h : legsMat (legs b) = 1) : legs b = ESU.leg := by
  funext i j
  change legsMat (legs b) j i = _
  simp [h, ESU.leg, Matrix.one_apply, Pi.single_apply]

lemma advection_eq {a} (h : Valid a) (b : Gap) (hb : legsMat (legs b) = e a) (s) :
    advection (ei a) b s = -lowerSpin (pull₁ (ei a) b) s := by
  refine via_lower (pull₁ (ei a) b) (legs_one _ ?_) _
  rw [legs_pull, legsMat_pull, hb, h.inv, mat_mul_inv h.det]

abbrev pair : NL Signal (NL Signal ℝ) := Symbol.pairSpin

def charge (a : Gap) (s : Signal) := pair s (letter a 0 s)

lemma smooth_charge : ContDiff ℝ ∞ (Function.uncurry charge) :=
  (pair.contDiff.comp contDiff_snd).clm_apply
    (((contDiff_pi.mp smooth_letter 0).comp contDiff_fst).clm_apply contDiff_snd)

/-- Spatial projection of the wall normal. -/
def normal (p : ESU) := tail (ESU.I₀ p).n

def Wall (p : ESU) (s : Signal) :=
  ESU.z p = 0 → Symbol.mirrorL (normal p) s = s

def Aligned (p : ESU) (a : Gap) :=
  ESU.z p = 0 → Symbol.Aligned (e a) (ESU.I₀ p).n (normal p)

/-! ## Recipe for a system with adjustable band -/

@[instance_reducible] def recipe (r : ℝ) : System where
  band := r
  encode := codex ∘ ei
  reco := reconstruct ∘ e
  sym := letter
  low := advection ∘ ei
  pec p s := s 0 = 0 ∧ Wall p s
  aligned := Aligned
  fuel := charge

section
variable [System]

structure Laws : Prop where
  band_pos : 0 < band
  valid {a} : ‖a‖ ≤ band → Valid a
  encode_eq : System.encode = codex ∘ ei
  reco_eq : reco = reconstruct ∘ e
  sym_eq : sym = letter
  low_eq : low = advection ∘ ei
  pec_eq : pec = fun p s => s 0 = 0 ∧ Wall p s
  aligned_eq : aligned = Aligned
  fuel_eq : fuel = charge

omit [System] in
lemma recipe_laws : ∀ᶠ r in 𝓝[>] 0, @Laws (recipe r) := by
  obtain ⟨δ, hp, h⟩ := Metric.eventually_nhds_iff.mp valid_zero.near
  filter_upwards [Ioo_mem_nhdsGT hp] with r hr
  let := recipe r
  exact ⟨hr.1, fun ha => h (by rw [dist_zero_right]; exact ha.trans_lt hr.2),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Laws

variable (h : Laws)
include h

lemma smooth_encode : ContDiff ℝ ∞ System.encode := h.encode_eq.symm ▸ smooth_codex.comp smooth_ei

lemma smooth_reco : ContDiff ℝ ∞ reco := h.reco_eq.symm ▸ smooth_reconstruct.comp smooth_e

lemma smooth_sym : ContDiff ℝ ∞ sym := h.sym_eq.symm ▸ smooth_letter

lemma smooth_low : ContDiff ℝ ∞ low := h.low_eq.symm ▸ smooth_advection.comp smooth_ei

lemma smooth_fuel : ContDiff ℝ ∞ (Function.uncurry fuel) :=
  h.fuel_eq.symm ▸ smooth_charge

lemma wall {p s} (hs : pec p s) : Wall p s := by
  rw [h.pec_eq] at hs
  exact hs.2

lemma pec_sub {p x y} : pec p x → pec p y → pec p (x-y) := by
  rw [h.pec_eq]
  exact fun hx hy => ⟨by rw [Pi.sub_apply, hx.1, hy.1, sub_self],
    fun hz => by rw [map_sub, hx.2 hz, hy.2 hz]⟩

lemma symmetry (a i) (x y : Signal) :
    pair (sym a i x) y = pair x (sym a i y) := by
  rw [h.sym_eq]; exact Symbol.cliff_symm ..

lemma vacant (i) : sym 0 i = Symbol.cliff (ESU.leg i) := by
  rw [h.sym_eq, letter, valid_zero.inv, e_zero, inv_one]
  congr 1
  funext j
  simp [Matrix.one_apply, ESU.leg, Pi.single_apply, eq_comm]

lemma skew (x : Signal) : pair x (B₀ x) = 0 := by
  rw [B₀, h.low_eq, Function.comp_apply, advection_eq valid_zero _ (by rw [e, add_zero]),
    valid_zero.inv, e_zero, inv_one, pull₁_one, map_neg, neg_eq_zero]
  exact Symbol.round_zero _ (-1) (fun _ => rfl) (fun _ => rfl) (fun i => by
    rw [neg_one_smul]
    rfl) x

lemma principal (a : Gap) (u : Frm Signal) :
    Sweep.dirac (pull₁ (ei a) u) = ∑ i, sym a i (u i) := by
  rw [h.sym_eq]
  change Symbol.diracL _ = ∑ i, Symbol.diracL (fun j => ei a i j • u i)
  rw [← map_sum]
  congr 1
  funext j
  rw [Finset.sum_apply, pull₁, push, sum4_eq]
  rfl

lemma symbol {a} (ha : Valid a) (ξ : V 4) :
    ∑ i, ξ i • sym a i = Symbol.spin (e a) ξ := by
  simp_rw [h.sym_eq, letter, Symbol.spin_eq, ← map_smul, ← map_sum, Symbol.frame_apply,
    ha.inv]
  congr 1
  funext j
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma wall_symbol {p a} (ha : Valid a) (hp : ESU.z p = 0)
    (hal : aligned p a) {s} (hs : Wall p s) :
    ∑ i, (ESU.I₀ p).n i * pair s (sym a i s) = 0 := by
  rw [h.aligned_eq] at hal
  have zero : Symbol.pairSpin s (Symbol.spin (e a) (ESU.I₀ p).n s) = 0 := by
    have hm : Symbol.mirrorL (normal p) (Symbol.spin (e a) (ESU.I₀ p).n s) =
        -Symbol.spin (e a) (ESU.I₀ p).n (Symbol.mirrorL (normal p) s) :=
      DFunLike.congr_fun (Symbol.mirror_spin (hal hp)) s
    have hs' := Symbol.mirror_symm (normal p) s (Symbol.spin (e a) (ESU.I₀ p).n s)
    rw [hm, hs hp, map_neg] at hs'
    linarith only [hs']
  rw [← h.symbol ha, sum_apply, map_sum] at zero
  simpa only [smul_apply, map_smul, smul_eq_mul, pair] using zero

/-! ## Regularity -/

lemma cm_dir {a u} (ha : Cm ESU ∞ a) (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (dir a u) :=
  Cm.sum fun i _ => ((ha.postcomp h.smooth_sym).apply i).clm_apply (hu.Ederiv i)

lemma cm_force {a u} (ha : Cm ESU ∞ a) (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (force a u) :=
  (h.cm_dir ha hu).sub (hu.postcomp B₀.contDiff)

variable [RawAPI] {f : ESU → Phase}

omit h [System] in
lemma cm_W (hf : Cm ESU ∞ f) : Cm ESU ∞ (W f) :=
  (cm_toRaw hf).snd.snd

lemma cm_Z (hf : Cm ESU ∞ f) : Cm ESU ∞ (Z f) :=
  (hf.fst.postcomp h.smooth_encode).clm_apply (cm_W hf)

lemma cm_B (hf : Cm ESU ∞ f) : Cm ESU ∞ (B f) :=
  (hf.fst.postcomp h.smooth_low).clm_apply (cm_toRaw hf).snd.fst

lemma cm_recoError (hf : Cm ESU ∞ f) : Cm ESU ∞ (recoError f) :=
  (cm_W hf).sub ((hf.fst.postcomp h.smooth_reco).clm_apply (h.cm_Z hf))

lemma cm_dirError (hf : Cm ESU ∞ f) : Cm ESU ∞ (dirError f) :=
  (h.cm_dir hf.fst (h.cm_Z hf)).sub ((h.cm_B hf).clm_apply (h.cm_Z hf))

end Laws

/-! ## Decoder identities -/

variable {f : ESU → Phase} {p : ESU}

def defects (g : ESU → Raw) (x : ESU) := rawError g x 0

def correction (f : ESU → Phase) (x : ESU) : Raw :=
  ((toRaw f x).I, (toRaw f x).A, reco (f x).a (Z f x))

omit [System] in
lemma defects_H (g : ESU → Raw) (x : ESU) :
    (defects g x).H = hWedge (colegs (g x).cof) (g x).r := by
  have h : hTarget (g x).I.Ω 0 = 0 := funext fun _ => Prod.ext rfl (smul_zero _)
  change resH _ _ _ 0 = _
  rw [resH, h, sub_zero]
  rfl

def extract (m b : Mat 4 4) (d : Tri HP) : Two LorAlg :=
  pull₂ m (readH (pull₃ b d), 0)

omit [System] in
lemma extract_zero (m b) : extract m b 0 = 0 := (plin% (extract m b)).map_zero

omit [System] in
lemma extract_wedge {m : Mat 4 4} (hm : m.det ≠ 0) (r : Two LorAlg) :
    extract m m⁻¹ (hWedge (colegs m) r) = r - reconstruct m (codex m⁻¹ r) := by
  have hd (s) : ((anti s, 0) : Two LorAlg) = s - diagonal (tail (join 0 s.2)) := by vring
  change pull₂ m (readAt m _, 0) = _
  rw [readAt_hWedge hm, antiAt, hd, (plin% (pull₂ (E := LorAlg) m)).map_sub,
    ← pull₂_mul, mat_inv_mul hm, pull₂_one]
  rfl

def forcing (b : Mat 4 4) (s : Signal) (r : Res) : Signal :=
  flip3 (pull₃ b r.G - Reduction.torsion s (pull₂ b r.F))

omit [System] in
lemma forcing_zero (b s) : forcing b s 0 = 0 := (plin% (forcing b s)).map_zero

poly_compile [extract, forcing]

namespace Laws

variable (h : Laws)
include h

lemma recoError_eq [RawAPI] (hv : Valid (f p).a) :
    recoError f p = extract (e (f p).a) (ei (f p).a) (defects (toRaw f) p).H := by
  rw [recoError, Z, h.reco_eq, h.encode_eq, Function.comp_apply, Function.comp_apply,
    hv.inv, defects_H, toRaw_cof]
  exact (extract_wedge hv.det _).symm

lemma Z_aux (f p) : Z f p 0 = 0 := by
  rw [Z, h.encode_eq]
  rfl

variable [RawAPI]

lemma cm_correction (hf : Cm ESU ∞ f) : Cm ESU ∞ (correction f) :=
  (cm_toRaw hf).fst.prodMk ((cm_toRaw hf).snd.fst.prodMk
    ((hf.fst.postcomp h.smooth_reco).clm_apply (h.cm_Z hf)))

omit h in
lemma cof_correction (f x) : (correction f x).cof = e (f x).a :=
  toRaw_cof f x

lemma r_correction (f x) :
    (correction f x).r = Sweep.curvature (correction f x).cof (Z f x) := by
  rw [cof_correction]
  change reco _ _ = _
  rw [h.reco_eq]
  rfl

end Laws

omit [System] in
lemma flat_G {s : V 4 → Signal} {u : V 4 → Raw}
    (hs : DifferentiableAt ℝ s 0) (hu : DifferentiableAt ℝ u 0)
    (hm : (u 0).cof = 1)
    (hr : ∀ y, (u y).r = Sweep.curvature (u y).cof (s y))
    (hψ : ∀ y, s y 0 = 0) :
    Sweep.dirac (parts s 0) + lowerSpin (u 0).A (s 0) =
      flip3 ((unsplitAt u 0 0).G - Reduction.torsion (s 0) (unsplitAt u 0 0).F) := by
  have hz : Reduction.zed (u 0).A (s 0) (parts s 0) = 0 := by
    let L : NL Signal LorAlg := ContinuousLinearMap.proj 0
    have ht : (fun i => parts s 0 i 0) = 0 := by
      funext i
      change L (pd i s 0) = 0
      rw [← pd_clm_comp L hs, show (fun y => L (s y)) = fun _ => 0 from funext hψ, pd_const]
    rw [Reduction.zed_cov, ht, hψ, Reduction.cov_zero]
  rw [Reduction.framed_G (c := 1) hs hu hm (by intro y; rw [one_smul, hr]), hz, sub_zero,
    one_smul, add_sub_cancel_left, Reduction.flip_flip]

omit [System] in
lemma cylinder_G [RawAPI] [GeoExterior] {s : ESU → Signal} {u : ESU → Raw}
    (hs : Cm ESU ∞ s) (hu : Cm ESU ∞ u)
    (hr : ∀ y, (u y).r = Sweep.curvature (u y).cof (s y))
    (hψ : ∀ y, s y 0 = 0) {P} (hm : (u p).cof * P = 1) :
    Sweep.dirac (pull₁ P (Ed s p)) + lowerSpin (pull₁ P (u p).A) (s p) =
      forcing P (s p) (defects u p) := by
  obtain ⟨z,h0,hj,hz⟩ := Changing.coordinates p P
  have hz₂ := hz.of_le (show (2:ℕ∞ω) ≤ ∞ by decide)
  have hu' := (hu (z 0)).of_le (show (1:ℕ∞ω) ≤ ∞ by decide)
  have h₁ := (cmAt_flat_iff.mp ((hs _).comp _ hz)).differentiableAt (by decide)
  have h₂ := (contDiffAt_rawPull (by decide) hz₂ hu').differentiableAt one_ne_zero
  have eq (y) : (rawPull z u y).r =
      Sweep.curvature (rawPull z u y).cof (s (z y)) := by
    rw [rawPull, pullRawAt_cof, Sweep.curvature, pull₂_mul]
    change pull₂ _ (u _).r = _
    rw [hr]; rfl
  have h := flat_G h₁ h₂ (by rw [rawPull, pullRawAt_cof, hj, h0, hm]) eq (fun _ => hψ _)
  have d := unsplit_rawPull hz₂ hu' 0
  rw [pull₃_zero_current] at d
  dsimp only [Function.comp_def] at h
  rw [parts_comp_frameJac ((hs _).of_le (by decide)) (hz.of_le (by decide)), d, rawPull, hj,
    h0] at h
  exact h

lemma Laws.dirError_eq [RawAPI] [GeoExterior] (h : Laws)
    (hf : Cm ESU ∞ f) (hv : Valid (f p).a) :
    dirError f p = forcing (ei (f p).a) (Z f p) (defects (correction f) p) := by
  rw [dirError, B, h.low_eq, Function.comp_apply,
    advection_eq hv _ (toRaw_cof ..), sub_neg_eq_add,
    ← cylinder_G (h.cm_Z hf) (h.cm_correction hf) (h.r_correction _) (h.Z_aux _)
      (by rw [Laws.cof_correction, hv.inv, mat_mul_inv hv.det]), h.principal]
  rfl

/-! ## Parity -/

omit [System] in
lemma adapted [GeoExterior] (hz : ESU.z p = 0) : Adapted (ESU.I₀ p) := by
  refine ⟨hz, ?_, rfl, ?_⟩
  · change ESU.z p / 2 = 0
    rw [hz, zero_div]
  · rw [← dot_I₀ p]
    vring_mod [hz]

omit [System] in
lemma tangent_e {v : Phase} (hg : v.Good p) (hz : ESU.z p = 0) :
    (e v.a)ᵀ *ᵥ (ESU.I₀ p).n = (ESU.I₀ p).n := by
  have he : (fun i => (v.a i).act (ESU.I₀ p)) = 0 := funext hg.fixes
  show _ = _
  vring_mod [he, hz]

omit [System] in
lemma aligned_good [GeoExterior] {v : Phase} (hg : v.Good p) (hv : Valid v.a) :
    Aligned p v.a := by
  intro hz
  refine ⟨(adapted hz).unit, 1, ?_⟩
  rw [Symbol.frame_apply, one_smul, ← Parity.normal4_tx, normal,
    Parity.normal4_tail (adapted hz)]
  nth_rw 1 [← tangent_e hg hz]
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, mat_mul_inv hv.det,
    Matrix.transpose_one, Matrix.one_mulVec]

omit [System] in
lemma W_frozen [GeoExterior] (h : ∀ x, (f x).c = 0) : W f p = (f p).F := by
  have h0 : CmAt ESU 1 (0 : ESU → Frm LorAlg) p := cmAt_const
  have hd : Ed₁ (fun x => (f x).c) p = 0 := by
    have j := Ed₁_add h0 h0
    rw [add_zero] at j
    rw [show (fun x => (f x).c) = 0 from funext h]
    exact add_eq_left.mp j.symm
  change Ed₁ (fun x => (f x).c) p +
    (rShift (ESU.I₀ p) (ESU.A₀ + (f p).a) (f p).c + (f p).F) = _
  rw [hd, h, zero_add, show rShift _ _ 0 = 0 by vring, zero_add]

omit [System] in
lemma defects_frozen [SplitAPI] [RawAPI] (hf : Cm ESU ∞ f)
    (h : ∀ x, (f x).c = 0) : defects (toRaw f) = residual f := by
  funext x
  rw [defects, rawError_toRaw ((hf _).of_le (by decide)), h, toRawError_zero_potential]
  rfl

namespace Laws

variable (h : Laws) [RawAPI]
include h

lemma recoError_zero (hv : Valid (f p).a) (hd : (defects (toRaw f) p).H = 0) :
    recoError f p = 0 := by
  rw [h.recoError_eq hv, hd, extract_zero]

lemma correction_eq (hv : Valid (f p).a) (hd : (defects (toRaw f) p).H = 0) :
    correction f p = toRaw f p :=
  Prod.ext rfl (Prod.ext rfl (sub_eq_zero.mp (h.recoError_zero hv hd)).symm)

variable [EdgeAPI] [GeoExterior]

lemma wall_condition (hg : (f p).Good p) (hv : Valid (f p).a)
    (hw : ESU.z p = 0 → traceTwo p (W f p) ∧ (defects (toRaw f) p).H = 0) :
    aligned p (f p).a ∧ pec p (Z f p) := by
  rw [h.aligned_eq, h.pec_eq]
  have ha := aligned_good hg hv
  refine ⟨ha, h.Z_aux .., fun hz => Symbol.odd_zero.mp ?_⟩
  apply odd_of_tang_insert_zero (adapted hz) hv.det (ha hz) (h.Z_aux ..)
  obtain ⟨ht,hd⟩ := hw hz
  rw [← cof_correction f p, ← h.r_correction, h.correction_eq hv hd]
  have j := (EdgeAPI.traceTwo_iff hz _).mp ht
  rw [EdgeAPI.tangent_eq hz] at j
  exact j

variable [SplitAPI] [RM.Period]

lemma background {g} (hb : Background g)
    (p : ESU) (ha : ‖(g p).a‖ ≤ band)
    (hw : ESU.z p = 0 → BackgroundWall g p) :
    aligned p (g p).a ∧ pec p (Z g p) := by
  refine h.wall_condition (hb.good p) (h.valid ha) fun hz => ?_
  rw [W_frozen hb.c_zero, defects_frozen hb.smooth hb.c_zero]
  exact ⟨(hw hz).trace, (hw hz).h_zero⟩

variable [StagePt] {t₀ t : ℝ}

omit [RawAPI] h [System] in
lemma trace_book (hb : Background pump) (hf : Book t₀ t f)
    (hp : p.1 ≤ t) (hz : ESU.z p = 0) (hw : BackgroundWall pump p) :
    traceTwo p (W f p) := by
  have hc (x : ESU) (ht : x.1 ≤ t) (he : ESU.z x = 0) : traceOne x (f x).c := by
    have ht' : traceOne x ((f x).c - (pump x).c) := (hf.wall x ht he).c
    rwa [hb.c_zero, sub_zero] at ht'
  have cm : CmAt ESU 1 (fun x => (f x).c) p :=
    (hf.smooth.snd.snd.fst _).of_le (by decide)
  have hdiff : traceTwo p (W f p - W pump p) :=
    ((edge_iff hz (hf.good p ⟨hp, hz.ge⟩) hb.c_zero (hc p hp hz)
      (trace_highDiff cm hc hp hz)).mp (hf.wall p hp hz)).trace
  rw [W_frozen hb.c_zero] at hdiff
  exact sub_add_cancel (W f p) (pump p).F ▸ EdgeAPI.traceTwo_add hdiff hw.trace

lemma book
    (thick : ∀ {a b : ℝ}, a < b → iSlab (Icc a b) ⊆ closure (interior (iSlab (Icc a b))))
    (hb : Background pump)
    (hf : Book t₀ t f) (hlt : t₀ < t)
    (p : ESU) (hp : p ∈ iSlab (Icc t₀ t))
    (ha : ‖(f p).a‖ ≤ band)
    (hw : ESU.z p = 0 → BackgroundWall pump p) :
    aligned p (f p).a ∧ pec p (Z f p) ∧ recoError f p = 0 ∧ dirError f p = 0 := by
  have d (x) (hx : x ∈ iSlab (Icc t₀ t)) : defects (toRaw f) x = 0 :=
    (rawError_toRaw_eq_zero_iff ((hf.smooth _).of_le (by decide))).mpr (hf.actual x hx)
  have dz x hx := congrArg Res.H (d x hx)
  have hv := h.valid ha
  have ht : p.1 ≤ t := hp.1.2
  obtain ⟨h₁,h₂⟩ := h.wall_condition (hf.good p ⟨ht, hp.2⟩) hv
    fun hz => ⟨trace_book hb hf ht hz (hw hz), dz p hp⟩
  refine ⟨h₁,h₂, h.recoError_zero hv (dz p hp), ?_⟩
  have near : ∀ᶠ x in 𝓝 p, Valid (f x).a :=
    hf.smooth.fst.continuous.continuousAt.eventually hv.near
  obtain ⟨s,hsub,ho,hps⟩ := mem_nhds_iff.mp near
  have hcl : p ∈ closure (interior (s ∩ iSlab (Icc t₀ t))) := by
    rw [interior_inter, ho.interior_eq]
    exact ho.inter_closure ⟨hps, thick hlt hp⟩
  have he : defects (correction f) p = defects (toRaw f) p :=
    Splitting.rawError_eq ((h.cm_correction hf.smooth p).of_le (by decide))
      ((cm_toRaw hf.smooth p).of_le (by decide)) hcl
      (fun _ hx => h.correction_eq (hsub hx.1) (dz _ hx.2)) _
  rw [h.dirError_eq hf.smooth hv, he, d p hp, forcing_zero]

end Laws

end

/-! ## Accuracy to all orders

Vary the point arbitrarily in the active slab. An all-word differential
algebra of bounded quantities modulo negligible ones. No extension or
regularity of error **bounds** away from this slab is needed; we
differentiate exact global identities.
-/

namespace Fine

open Ultra

variable [Request] [Design] [Scene]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

structure Rel (x y : Hy E) : Prop where
  left : ‖(x:E)‖ ≲ 1
  right : ‖(y:E)‖ ≲ 1
  diff (j : ℕ) : dist (x:E) y ≲ m ^ j

variable {x y x' y' z : Hy E}

lemma Rel.self (hx : ‖(x:E)‖ ≲ 1) : Rel x x :=
  ⟨hx, hx, fun _ => by simpa only [dist_self] using (Bound.zero (y := m ^ _))⟩

lemma Rel.congr (h : Rel x y) (hx : Ev ((x:E) = x')) (hy : Ev ((y:E) = y')) :
    Rel x' y' where
  left := h.left.congr (hx.mono fun he => congrArg _ he) (by filter_upwards with i; rfl)
  right := h.right.congr (hy.mono fun he => congrArg _ he) (by filter_upwards with i; rfl)
  diff j := (h.diff j).congr (by filter_upwards [hx, hy] with i h₁ h₂; rw [h₁,h₂])
    (by filter_upwards with i; rfl)

lemma Rel.trans (h : Rel x y) (k : Rel y z) : Rel x z where
  left := h.left
  right := k.right
  diff j := (Bound.of_le (by filter_upwards with i; exact dist_nonneg)
    (by filter_upwards with i; exact dist_triangle ..)).trans ((h.diff j).add (k.diff j))

omit [Request] [Design] [Scene] in
lemma max_bound {a b c : Hy ℝ} (ha : a ≲ c) (hb : b ≲ c) :
    max (a:ℝ) b ≲ c := by
  refine (Bound.of_abs_le ?_).trans (ha.abs.add hb.abs)
  filter_upwards with i
  rcases max_choice (a:ℝ) b with h|h
  · rw [h]; exact (le_add_of_nonneg_right (abs_nonneg b)).trans (le_abs_self _)
  · rw [h]; exact (le_add_of_nonneg_left (abs_nonneg a)).trans (le_abs_self _)

lemma Rel.prod {u v : Hy F} (h : Rel x y) (k : Rel u v) :
    Rel ((x:E),(u:F)) ((y:E),(v:F)) :=
  ⟨max_bound h.left k.left, max_bound h.right k.right, fun j => max_bound (h.diff j) (k.diff j)⟩

lemma Rel.map [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]
    (h : Rel x y) {f : E → F} (hf : ContDiff ℝ ∞ f) : Rel (f x) (f y) := by
  obtain ⟨c, hc⟩ := bound_one_iff.mp (max_bound h.left h.right)
  let K := Metric.closedBall (0:E) c
  have hK : Ev ((x:E) ∈ K ∧ (y:E) ∈ K) := by
    filter_upwards [hc] with i hi
    simpa [K] using (le_abs_self _).trans hi
  have kc : IsCompact K := isCompact_closedBall ..
  obtain ⟨C,hC⟩ := kc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall ..) kc
  constructor
  · exact bound_one_iff.mpr ⟨C, hK.mono fun h => by simpa using hC _ h.1⟩
  · exact bound_one_iff.mpr ⟨C, hK.mono fun h => by simpa using hC _ h.2⟩
  · intro j
    exact (Bound.of_le (by filter_upwards with i; exact dist_nonneg)
      (hK.mono fun h => hL.dist_le_mul _ h.1 _ h.2)).trans ((h.diff j).const_mul _)

end

section
variable {p : Hy ESU} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Close (p : Hy ESU) (u v : Hy (ESU → E)) : Prop where
  fst_cm : Ev (Cm ESU ∞ u)
  snd_cm : Ev (Cm ESU ∞ v)
  all (w : List (Fin 4)) : Rel (Ederivs w u p) (Ederivs w v p)

variable {u v t u' v' : Hy (ESU → E)}

lemma Close.congr (h : Close p u v)
    (e₁ : Ev ((u:ESU → E) = u')) (e₂ : Ev ((v:ESU → E) = v')) : Close p u' v' where
  fst_cm := by filter_upwards [e₁, h.fst_cm] with i he hi; rwa [← he]
  snd_cm := by filter_upwards [e₂, h.snd_cm] with i he hi; rwa [← he]
  all w := (h.all w).congr (by filter_upwards [e₁] with i hi; rw [hi])
    (by filter_upwards [e₂] with i hi; rw [hi])

lemma Close.trans (h : Close p u v) (k : Close p v t) : Close p u t :=
  ⟨h.fst_cm, k.snd_cm, fun w => (h.all w).trans (k.all w)⟩

omit [Request] [Design] [Scene] in
lemma snoc (w : List (Fin 4)) (i) (x : ESU → E) :
    Ederivs (w ++ [i]) x = Ederivs w (Ederiv i x) := frDs_snoc ..

lemma Close.ed (h : Close p u v) (i) : Close p (Ederiv i u) (Ederiv i v) where
  fst_cm := h.fst_cm.mono fun he => he.Ederiv i
  snd_cm := h.snd_cm.mono fun he => he.Ederiv i
  all w := by simpa only [snoc] using h.all (w ++ [i])

lemma Close.prod {a b : Hy (ESU → F)} (h : Close p u v) (k : Close p a b) :
    Close p (fun x => (u x,a x)) (fun x => (v x,b x)) where
  fst_cm := by filter_upwards [h.fst_cm,k.fst_cm] with i h₁ h₂; exact h₁.prodMk h₂
  snd_cm := by filter_upwards [h.snd_cm,k.snd_cm] with i h₁ h₂; exact h₁.prodMk h₂
  all w := by
    have hle : (w.length : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine ((h.all w).prod (k.all w)).congr ?_ ?_
    · filter_upwards [h.fst_cm,k.fst_cm] with i h₁ h₂
      exact (ESU.isDFrame.frDs_prodMk w ((h₁ p).of_le hle) ((h₂ p).of_le hle)).symm
    · filter_upwards [h.snd_cm,k.snd_cm] with i h₁ h₂
      exact (ESU.isDFrame.frDs_prodMk w ((h₁ p).of_le hle) ((h₂ p).of_le hle)).symm

variable [FiniteDimensional ℝ E]

lemma Close.map (h : Close p u v) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Close p (fun x => f (u x)) (fun x => f (v x)) where
  fst_cm := h.fst_cm.mono fun he => he.postcomp hf
  snd_cm := h.snd_cm.mono fun he => he.postcomp hf
  all w := by
    induction w using List.reverseRecOn generalizing E with
    | nil => exact (h.all []).map hf
    | append_singleton w i ih =>
      simp only [snoc]
      let g (x : E × E) := fderiv ℝ f x.1 x.2
      have hg : ContDiff ℝ ∞ g :=
        ((hf.fderiv_right le_rfl).comp contDiff_fst).clm_apply contDiff_snd
      have eq (t : ESU → E) (ht : Cm ESU ∞ t) :
          (fun x => g (t x,Ederiv i t x)) = Ederiv i (fun x => f (t x)) :=
        funext fun x => (frD_postcomp _ ((ht x).of_le (by decide))
          (hf.differentiable (by decide) _) _).symm
      refine (ih (h.prod (h.ed i)) hg).congr ?_ ?_
      · filter_upwards [h.fst_cm] with j hj; rw [eq _ hj]
      · filter_upwards [h.snd_cm] with j hj; rw [eq _ hj]

lemma Close.Ed (h : Close p u v) : Close p (Ed u) (Ed v) := by
  let f (x : E × E × E × E) : Frm E := row4 x.1 x.2.1 x.2.2.1 x.2.2.2
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd.fst
    · exact contDiff_snd.snd.snd
  refine (((h.ed 0).prod ((h.ed 1).prod ((h.ed 2).prod (h.ed 3)))).map hf).congr ?_ ?_
  all_goals filter_upwards with j; funext x i; fin_cases i <;> rfl

end

/-! Raw defects are a cylinder differential polynomial. -/

variable {p : Hy ESU}

lemma Close.defects {u v : Hy (ESU → Raw)} (h : Close p u v) :
    Close p (defects u) (defects v) := by
  let D (x : Frm TAlg) (dx : Frm (Frm TAlg)) :=
    d₁ fun i j => dx i j - sum4 fun k => ESU.gamma i j k • x k
  let D' (x : Two LorAlg) (dx : Frm (Two LorAlg)) :=
    d₂ fun i => dx i - two fun j k => sum4 fun l =>
      ESU.gamma i j l • x.get l k + ESU.gamma i k l • x.get j l
  let f (x : Raw × Frm Tcr × Frm (Frm TAlg) × Frm (Two LorAlg)) :=
    unsplit x.1 x.2.1 (D x.1.A x.2.2.1) (D' x.1.r x.2.2.2) 0
  have hf : ContDiff ℝ ∞ f := by unfold f D D'; poly_fam
  exact (h.prod ((h.map contDiff_fst).Ed.prod
    ((h.map contDiff_snd.fst).Ed.prod (h.map contDiff_snd.snd).Ed))).map hf

omit [Request] [Design] [Scene] in
lemma stationary_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : Cm ESU ∞ f) (hs : ∀ t x, f (ESU.shift t x) = f x)
    (w : List (Fin 4)) : ∃ C, ∀ x, ‖Ederivs w f x‖ ≤ C := by
  have hc : Continuous (fun q => Ederivs w f (0,q)) :=
    (hf.Ederivs w).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  have e := Ederivs_shift (-x.1) w f x
  rw [funext (hs _), show ESU.shift (-x.1) x = (0,x.2) by simp [ESU.shift]] at e
  rw [e]
  exact hC _ trivial

lemma infinity [GeoExterior] : Close p ESU.I₀ ESU.I₀ where
  fst_cm := by filter_upwards with i; exact cm_I₀
  snd_cm := by filter_upwards with i; exact cm_I₀
  all w := by
    obtain ⟨C,hC⟩ := stationary_bound cm_I₀ (fun _ _ => rfl) w
    exact Rel.self (bound_one_iff.mpr ⟨C, by filter_upwards with i; simpa using hC p⟩)

lemma m_lt : m ≺ 1 :=
  (Bound.of_le (by filter_upwards with i; exact m_pos.le)
    (by filter_upwards with i; exact ((m_lt_M.trans M_lt_h).trans h_lt_d).le)).trans_strict d_small

lemma size : M ^ (0.483:ℝ) ≺ 1 := by
  have hM : M ≺ 1 :=
    (Bound.of_le (by filter_upwards with i; exact M_pos.le)
      (by filter_upwards with i; exact (M_lt_h.trans h_lt_d).le)).trans_strict d_small
  have hc : ContinuousAt (fun x : ℝ => x ^ (0.483:ℝ)) 0 :=
    continuousAt_id.rpow_const (.inr (by norm_num))
  apply near_zero_iff.mp
  have h0 := (near_zero_iff.mpr hM).map_nhds hc
  simpa only [Real.zero_rpow (show (0.483:ℝ) ≠ 0 by norm_num)] using h0

omit [Request] [Design] [Scene] in
lemma zero_words {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w) :
    Ederivs w (0 : ESU → E) = 0 := frDs_zero ..

lemma Close.ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (ESU → E)} (h : Close p u (fun [UIdx] => 0)) (w) (j : ℕ) :
    Ev (‖Ederivs w u p‖ ≤ m ^ j) := by
  have hm : m^(j+1) ≺ m^j := by
    simpa only [pow_succ,mul_one] using (Bound.refl (m^j)).mul_strict m_lt
      (by filter_upwards with i; exact pow_ne_zero _ m_pos.ne')
  filter_upwards [(((h.all w).diff (j+1)).trans_strict hm).lt] with i hi
  rw [zero_words, Pi.zero_apply, dist_zero_right, abs_norm,
    abs_of_pos (pow_pos m_pos _)] at hi
  exact hi.le

variable [Stage] [StageOK]

lemma valid : Ev (∀ x, Valid (pump x).a) := by
  obtain ⟨δ, hp, hδ⟩ := Metric.eventually_nhds_iff.mp valid_zero.near
  filter_upwards [StageOK.small [], (near_zero_iff.mpr size).mem (gt_mem_nhds hp)] with i hi hie x
  apply hδ
  rw [dist_zero_right]
  exact (show ‖(pump x).a‖ ≤ ‖pump x‖ from le_max_left ..).trans_lt ((hi x).trans_lt hie)

lemma self_pump : Close p pump pump where
  fst_cm := StageOK.background.mono fun hb => hb.smooth
  snd_cm := StageOK.background.mono fun hb => hb.smooth
  all w := Rel.self ((Bound.of_le (by filter_upwards with i; exact norm_nonneg _)
    ((StageOK.small w).mono fun he => he p)).trans size.bound)

lemma gap : Close p (fun x => (pump x).a) (fun x => (pump x).a) :=
  self_pump.map contDiff_fst

variable [GeoExterior]

lemma frozen_raw : Ev (toRaw pump = fun x =>
    (ESU.I₀ x, ESU.A₀ + (pump x).a, (pump x).F)) := by
  filter_upwards [StageOK.background] with i hb
  funext x
  refine Prod.ext rfl (Prod.ext ?_ (W_frozen hb.c_zero))
  change ESU.A₀ + (pump x).a + insertJ₁ (ESU.I₀ x) (pump x).c = ESU.A₀ + (pump x).a
  rw [hb.c_zero, (plin% (insertJ₁ (ESU.I₀ x))).map_zero, add_zero]

lemma self_raw : Close p (toRaw pump) (toRaw pump) :=
  (infinity.prod ((gap.map (contDiff_const (c := ESU.A₀) |>.add contDiff_id)).prod
    (self_pump.map contDiff_snd.snd.snd))).congr (frozen_raw.mono Eq.symm) (frozen_raw.mono Eq.symm)

lemma self_z [System] (h : Laws) : Close p (Z pump) (Z pump) :=
  (gap.prod (self_raw.map contDiff_snd.snd)).map
    ((h.smooth_encode.comp contDiff_fst).clm_apply contDiff_snd)

variable [Years.Pace] [StageActive] [RawAPI] [SplitAPI]
    (hp : Ev ((p:ESU) ∈ iSlab active))

include hp

lemma defects_tiny : Close p (defects (toRaw pump)) (fun [UIdx] => 0) where
  fst_cm := (self_raw (p := p)).defects.fst_cm
  snd_cm := by filter_upwards with i; exact cm_const
  all w := {
    left := (self_raw.defects.all w).left
    right := by simp only [zero_words, Pi.zero_apply, norm_zero]; exact .zero
    diff := fun j => Bound.of_le (by filter_upwards with i; exact dist_nonneg) (by
      filter_upwards [StageOK.background, StageActive.error w j, hp] with i hb he hpi
      rw [defects_frozen hb.smooth hb.c_zero, zero_words, Pi.zero_apply, dist_zero_right]
      exact he p hpi)
  }

variable [System] (h : Laws)
include h

lemma reco_tiny : Close p (recoError pump) (fun [UIdx] => 0) := by
  let f (x : (Mat 4 4 × Mat 4 4) × Res) := extract x.1.1 x.1.2 x.2.H
  have hf : ContDiff ℝ ∞ f := by unfold f; poly_fam
  refine (((gap.map (smooth_e.prodMk smooth_ei)).prod (defects_tiny hp)).map hf).congr ?_ ?_
  · exact valid.mono fun hv => funext fun x => (h.recoError_eq (hv x)).symm
  · filter_upwards with i
    exact funext fun _ => extract_zero _ _

lemma corrected : Close p (correction pump) (toRaw pump) := by
  let f (x : Raw × Two LorAlg) : Raw := (x.1.I, x.1.A, x.1.r - x.2)
  have hf : ContDiff ℝ ∞ f := by unfold f; poly_fam
  refine ((self_raw.prod (reco_tiny hp h)).map hf).congr ?_ ?_
  · filter_upwards with i
    exact funext fun _ => Prod.ext rfl (Prod.ext rfl (sub_sub_cancel _ _))
  · filter_upwards with i
    exact funext fun _ => Prod.ext rfl (Prod.ext rfl (sub_zero _))

lemma dir_tiny : Close p (dirError pump) (fun [UIdx] => 0) := by
  let f (x : (Mat 4 4 × Signal) × Res) := forcing x.1.1 x.1.2 x.2
  have hf : ContDiff ℝ ∞ f := by unfold f; poly_fam
  refine ((((gap.map smooth_ei).prod (self_z h)).prod ((corrected hp h).defects.trans
    (defects_tiny hp))).map hf).congr ?_ ?_
  · filter_upwards [StageOK.background, valid] with i hb hv
    exact funext fun x => (h.dirError_eq hb.smooth (hv x)).symm
  · filter_upwards with i
    exact funext fun _ => forcing_zero _ _

omit hp in
lemma pumpError (w : List (Fin 4)) (j : ℕ) :
    Ev (∀ p ∈ iSlab active,
      ‖Ederivs w (recoError pump) p‖ ≤ m ^ j ∧
      ‖Ederivs w (dirError pump) p‖ ≤ m ^ j) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp =>
    ((reco_tiny hp h).ev w j).and ((dir_tiny hp h).ev w j)

end Fine

/-! ## Currents: spatial ellipticity and time energy

All current identities are pointwise; in this file no estimates or
integration on variable slabs. Time energy uses the actual symbol.
For spatial ellipticity use a K-type quadratic form from the *empty*
symbol. Its divergence is coercive (modulo time and equation) at
zero gap by Clifford algebra, so also at small gap by openness.

There is a companion algebraic coercivity given all tangential
derivatives. This fits recovery of higher spatial derivatives. The
tangential operators here carry a small connection correction for PEC
and extend over the interior.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ESU → E} {L : ESU → NL E F}

lemma cm1 (hf : Cm ESU ∞ f) (x) : CmAt ESU 1 f x := (hf x).of_le (by decide)

lemma ed_add (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (i x) :
    Ederiv i (fun p => f p + g p) x = Ederiv i f x + Ederiv i g x :=
  frD_add _ (cm1 hf x) (cm1 hg x) i

lemma ed_sub (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (i x) :
    Ederiv i (fun p => f p - g p) x = Ederiv i f x - Ederiv i g x :=
  frD_sub _ (cm1 hf x) (cm1 hg x) i

lemma ed_smul {a : ESU → ℝ} (ha : Cm ESU ∞ a) (hf : Cm ESU ∞ f) (i x) :
    Ederiv i (fun p => a p • f p) x = Ederiv i a x • f x + a x • Ederiv i f x :=
  frD_smul _ (cm1 ha x) (cm1 hf x) i

lemma ed_app (hL : Cm ESU ∞ L) (hf : Cm ESU ∞ f) (i x) :
    Ederiv i (fun p => L p (f p)) x = Ederiv i L x (f x) + L x (Ederiv i f x) :=
  frD_clm_apply _ (cm1 hL x) (cm1 hf x) i

lemma ed_map (A : NL E F) (hf : Cm ESU ∞ f) (i x) :
    Ederiv i (fun p => A (f p)) x = A (Ederiv i f x) :=
  frD_clm _ (cm1 hf x) A i

lemma cm_map (A : NL E F) (hf : Cm ESU ∞ f) : Cm ESU ∞ (fun p => A (f p)) :=
  hf.postcomp A.contDiff

lemma ed_sum {ι : Type} {F : ι → ESU → E} (h : ∀ i, Cm ESU ∞ (F i))
    (s : Finset ι) (i x) :
    Ederiv i (fun p => ∑ j ∈ s, F j p) x = ∑ j ∈ s, Ederiv i (F j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact frD_const ..
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [ed_add (h j) (Cm.sum fun j _ => h j), ih]

end

lemma cm_pair {u v : ESU → Signal} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    Cm ESU ∞ (fun p => pair (u p) (v p)) :=
  (cm_map pair hu).clm_apply hv

lemma ed_pair {u v : ESU → Signal} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) (i x) :
    Ederiv i (fun p => pair (u p) (v p)) x =
      pair (Ederiv i u x) (v x) + pair (u x) (Ederiv i v x) := by
  rw [ed_app (cm_map pair hu) hv, ed_map _ hu]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Stationary (f : ESU → E) : Prop where
  smooth : Cm ESU ∞ f
  shift : ∀ t x, f (ESU.shift t x) = f x

namespace Stationary

variable {f : ESU → E} (h : Stationary f)
include h

lemma slice (p : ESU) : f (0,p.2) = f p := by simpa [ESU.shift] using h.shift (-p.1) p

lemma ed (i) : Stationary (Ederiv i f) where
  smooth := h.smooth.Ederiv i
  shift t x := by rw [← Ederiv_shift, funext (h.shift t)]

lemma time (p : ESU) : Ederiv 0 f p = 0 := by
  rcases p with ⟨t,x⟩
  have he : (fun s => f (s,x)) = fun _ => f (0,x) := funext fun _ => (h.slice _).symm
  rw [Ederiv_time (cm1 h.smooth _), he, deriv_const]

lemma post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ ∞ g) : Stationary (fun x => g (f x)) :=
  ⟨h.smooth.postcomp hg, fun t x => congrArg g (h.shift t x)⟩

end Stationary

end

def nu (p : ESU) := (ESU.I₀ p).n

def pr (i j : Fin 4) (p : ESU) := ESU.leg i j - nu p i * nu p j

def mirror (p : ESU) : Op := Symbol.mirrorL (normal p)

def hook (j : Fin 4) (p : ESU) : Op := (-(1/2) : ℝ) • Ederiv j mirror p

def cov (j : Fin 4) (u : ESU → Signal) (p : ESU) : Signal :=
  Ederiv j u p + hook j p (u p)

def along (i : Fin 4) (u : ESU → Signal) (p : ESU) : Signal :=
  ∑ j, pr i j p • cov j u p

lemma nu_zero (p) : nu p 0 = 0 := rfl

lemma nu_ed (p) : Ed ESU.z p = nu p := funext (Ederiv_z p)

section

variable [GeoExterior]

lemma stationary_nu : Stationary nu := ⟨cm_I₀.snd.fst, fun _ _ => rfl⟩

lemma stationary_pr (i j) : Stationary (pr i j) :=
  stationary_nu.post (g := fun x => ESU.leg i j - x i * x j) (by poly_fam)

lemma stationary_mirror : Stationary mirror :=
  (stationary_nu.post (g := tail) (by poly_fam)).post Symbol.cd_mirror

lemma stationary_hook (j) : Stationary (hook j) :=
  (stationary_mirror.ed j).post (g := fun x => (-(1/2):ℝ) • x) (by fun_prop)

variable {u : ESU → Signal} {p : ESU}

lemma cm_cov (hu : Cm ESU ∞ u) (j) : Cm ESU ∞ (cov j u) :=
  (hu.Ederiv j).add ((stationary_hook j).smooth.clm_apply hu)

lemma cm_along (hu : Cm ESU ∞ u) (i) : Cm ESU ∞ (along i u) :=
  Cm.sum fun j _ => (stationary_pr i j).smooth.smul (cm_cov hu j)

lemma along_time (u) : along 0 u = Ederiv 0 u := by
  funext p
  have h : along 0 u p = cov 0 u p := by
    simp [along, pr, nu_zero, ESU.leg, Pi.single_apply]
  simp [h, cov, hook, stationary_mirror.time]

lemma mirror_sq (hz : ESU.z p = 0) (s : Signal) :
    mirror p (mirror p s) = s :=
  DFunLike.congr_fun (Symbol.mirror_sq (adapted hz).unit) s

lemma along_wall_local (hu : Cm ESU ∞ u)
    (hw : ∀ᶠ x in 𝓝 p, Wall x (u x)) (i) :
    Wall p (along i u p) := by
  intro hz
  let f x := u x - mirror x (u x)
  have hf : Cm ESU ∞ f := hu.sub (stationary_mirror.smooth.clm_apply hu)
  have ht := congrFun (tangent_Ed (cm1 hf p) hz
    (hw.mono fun _ hx he => sub_eq_zero.mpr (hx he).symm)) i
  have ht' : ∑ j, pr i j p • Ederiv j f p = 0 := by
    simpa only [pr, tanProj_eq hz, nu_ed, pull₁, push, sum4_eq,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, ESU.leg,
      Matrix.one_apply, Pi.single_apply, mul_comm, Ed, Pi.zero_apply] using ht
  let X := ∑ j, pr i j p • Ederiv j u p
  have eq : along i u p = (1/2:ℝ) •
      (X + mirror p X + ∑ j, pr i j p • Ederiv j f p) := by
    rw [along, show mirror p X = ∑ j, pr i j p • mirror p (Ederiv j u p) by
      simp only [X, map_sum, map_smul]]
    dsimp only [X]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [cov, hook, smul_apply, ed_sub hu (stationary_mirror.smooth.clm_apply hu),
      ed_app stationary_mirror.smooth hu]
    module
  change mirror p _ = _
  rw [eq, ht', add_zero, map_smul, map_add, mirror_sq hz, add_comm]

/-- PEC mirror part through an interval. -/
def Walls (x y : ℝ) (u : ESU → Signal) :=
  ∀ p : ESU, p.1 ∈ Icc x y → Wall p (u p)

variable {x y : ℝ}

lemma Walls.along (hw : Walls x y u) (h : x < y) (hu : Cm ESU ∞ u) (i) :
    Walls x y (along i u) := by
  rintro ⟨t,q⟩ ht hz
  have hc := cm_along hu i
  have hc' := stationary_mirror.smooth.clm_apply hc
  have ht' : t ∈ closure (Ioo x y) := by rw [closure_Ioo h.ne]; exact ht
  have hq : ContinuousAt (fun s => (s,q)) t := continuousAt_id.prodMk continuousAt_const
  have e := tendsto_nhds_unique_of_frequently_eq (hc'.continuous.continuousAt.comp hq)
    (hc.continuous.continuousAt.comp hq) ((mem_closure_iff_frequently.mp ht').mono fun s hs =>
      along_wall_local hu (continuous_fst.continuousAt.eventually
        (isOpen_Ioo.mem_nhds hs) |>.mono fun p hp => hw p (Ioo_subset_Icc_self hp)) i hz)
  exact e

lemma Walls.time (hw : Walls x y u) (h : x < y) (hu : Cm ESU ∞ u) :
    Walls x y (Ederiv 0 u) := by rw [← along_time]; exact hw.along h hu 0

end

/-! ## Spatial current -/

open Sweep.Symbol (cliff)

def biv (r s : V 4) : Op :=
  (1/2:ℝ) • (cliff r * cliff s - cliff s * cliff r)

lemma biv_switch (r s) : biv r s = -biv s r := by
  rw [biv, biv, ← smul_neg, neg_sub]

lemma biv_swap (r s x) : biv r s x = -biv s r x := by rw [biv_switch]; rfl

lemma biv_same (r) : biv r r = 0 := by rw [biv, sub_self, smul_zero]

lemma biv_linear (s) : IsLinearMap ℝ (fun r => biv r s) where
  map_add r t := by
    simp only [biv, map_add, add_mul, mul_add, add_sub_add_comm, smul_add]
  map_smul c r := by simp [biv, ← smul_sub, smul_comm c]

lemma leg_combo (r : V 4) : ∑ i, r i • ESU.leg i = r := by
  funext j
  simp [Finset.sum_apply, ESU.leg, Pi.single_apply]

lemma biv_combo (r s) : ∑ i, r i • biv (ESU.leg i) s = biv r s := by
  let L := (biv_linear s).mk'
  change ∑ i, r i • L (ESU.leg i) = L r
  simp_rw [← map_smul, ← map_sum, leg_combo]

lemma biv_apply (r s x) : biv r s x =
    (1/2:ℝ) • (cliff r (cliff s x) - cliff s (cliff r x)) := rfl

lemma biv_wall [GeoExterior] {p : ESU} (hz : ESU.z p = 0) (s x) :
    mirror p (biv (nu p) s x) = -biv (nu p) s (mirror p x) := by
  have hn := (adapted hz).unit
  have h1 : Symbol.reflec (normal p) (nu p) = -nu p := by vring_mod [hn]
  have h2 : ∃ c : ℝ, Symbol.reflec (normal p) s = s - c • nu p := by
    exact ⟨2 * mdot s (nu p), by vring⟩
  obtain ⟨c,h2⟩ := h2
  change dot (normal p) (normal p) = 1 at hn
  simp only [mirror, biv_apply, map_smul, map_sub, Symbol.covariance hn, h1, h2, map_neg,
    sub_apply, smul_apply, neg_apply]
  module

def K (i j : Fin 4) := biv (ESU.leg i) (ESU.leg j)

lemma cliff_time : cliff (ESU.leg 0) = 1 := by
  ext1 u
  rw [Symbol.cliff_apply]
  change _ = u
  show _ = _
  vring

lemma K_time (j) : K 0 j = 0 := by
  rw [K, biv, cliff_time, one_mul, mul_one, sub_self, smul_zero]

def flux (i : Fin 4) (u : ESU → Signal) (p : ESU) :=
  ∑ j, pair (u p) (K i j (cov j u p))

lemma cm_flux [GeoExterior] {u} (hu : Cm ESU ∞ u) (i) : Cm ESU ∞ (flux i u) :=
  Cm.sum fun j _ => cm_pair hu (cm_map _ (cm_cov hu j))

lemma flux_time (u p) : flux 0 u p = 0 := by simp [flux, K_time]

lemma along_eq (u i p) : along i u p = cov i u p -
    nu p i • (∑ j, nu p j • cov j u p) := by
  simp [along, pr, ESU.leg, Pi.single_apply, sub_smul, Finset.sum_sub_distrib,
    Finset.smul_sum, mul_smul]

lemma biv_n_n (n y) :
    ∑ j, n j • biv n (ESU.leg j) y = 0 := by
  have e (j) := biv_swap n (ESU.leg j) y
  simp_rw [e, smul_neg, Finset.sum_neg_distrib, ← smul_apply, ← sum_apply, biv_combo, biv_same]
  simp

lemma flux_normal (u p) :
    ∑ i, nu p i • flux i u p =
      ∑ j, pair (u p) (biv (nu p) (ESU.leg j) (along j u p)) := by
  simp_rw [flux, K, Finset.smul_sum, ← map_sum, ← map_smul, ← map_sum,
    along_eq, map_sub, map_smul]
  rw [Finset.sum_comm, Finset.sum_sub_distrib, biv_n_n, sub_zero]
  simp_rw [← smul_apply, ← sum_apply, biv_combo]

lemma flux_wall [GeoExterior] {u} (hu : Cm ESU ∞ u) {x y : ℝ} (h : x < y)
    (hw : Walls x y u) (p : ESU) (ht : p.1 ∈ Icc x y) (hz : ESU.z p = 0) :
    ∑ i, nu p i • flux i u p = 0 := by
  rw [flux_normal]
  apply Finset.sum_eq_zero
  intro j _
  let v := biv (nu p) (ESU.leg j) (along j u p)
  have he : mirror p v = -v := by
    dsimp only [v]
    have ht' : mirror p (along j u p) = _ := hw.along h hu j p ht hz
    rw [biv_wall hz, ht']
  have h₁ : mirror p (u p) = u p := hw p ht hz
  have h₂ : pair (mirror p (u p)) v = pair (u p) (mirror p v) := Symbol.mirror_symm ..
  rw [h₁, he, map_neg] at h₂
  change pair (u p) v = 0
  linarith only [h₂]

abbrev Grad := Frm Signal
abbrev Jet := Signal × Grad

def jet (u : ESU → Signal) (p : ESU) : Jet := (u p, Ed u p)

def tilted (p : ESU) (x : Jet) (j : Fin 4) : Signal := x.2 j + hook j p x.1

def curve (p : ESU) (x : Jet) (i j : Fin 4) : Signal :=
  (1/2:ℝ) • (∑ k, bracketE i j k • x.2 k) +
    (Ederiv i (hook j) p x.1 + hook j p (x.2 i))

def dens (p : ESU) (x : Jet) :=
  ∑ i, ∑ j,
    (pair (x.2 i) (K i j (tilted p x j)) +
      pair x.1 (K i j (curve p x i j)))

lemma div_piece [GeoExterior] {u} (hu : Cm ESU ∞ u) (p : ESU) (i j) :
    Ederiv i (fun q => pair (u q) (K i j (cov j u q))) p =
      (pair (Ederiv i u p) (K i j (cov j u p)) +
        pair (u p) (K i j (curve p (jet u p) i j))) +
      pair (u p) (K i j ((1/2:ℝ) •
        (Ederiv i (Ederiv j u) p + Ederiv j (Ederiv i u) p))) := by
  have hc : Ederiv i (cov j u) p = curve p (jet u p) i j +
      (1/2:ℝ) • (Ederiv i (Ederiv j u) p + Ederiv j (Ederiv i u) p) := by
    unfold cov
    rw [ed_add (hu.Ederiv j) ((stationary_hook j).smooth.clm_apply hu),
      ed_app (stationary_hook j).smooth hu]
    dsimp only [curve, jet, Ed]
    rw [← Ederiv_bracket ((hu p).of_le (by decide))]
    module
  rw [ed_pair hu (cm_map _ (cm_cov hu j)), ed_map _ (cm_cov hu j), hc, map_add,
    map_add, add_assoc]

lemma sum_skew (f : Fin 4 → Fin 4 → ℝ) (h : ∀ i j, f i j = -f j i) :
    ∑ i, ∑ j, f i j = 0 := by
  have e : ∑ i, ∑ j, f i j = -(∑ i, ∑ j, f i j) := by
    conv => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h ..
  linarith

lemma divergence [GeoExterior] {u} (hu : Cm ESU ∞ u) (p : ESU) :
    ∑ i, Ederiv i (flux i u) p = dens p (jet u p) := by
  have h i j : Cm ESU ∞ (fun q => pair (u q) (K i j (cov j u q))) :=
    cm_pair hu (cm_map _ (cm_cov hu j))
  unfold flux
  simp_rw [ed_sum (h _), div_piece hu]
  simp only [dens, Finset.sum_add_distrib]
  refine (add_eq_left.mpr (sum_skew _ ?_))
  intro i j
  rw [K, biv_swap, map_neg, K, add_comm]

/-! ## Pointwise coercivity -/

/-- Strict negativity on the kernel of measurements implies a coercive
estimate nearby, uniformly over compact parameters. -/
lemma coerce {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace P] [CompactSpace P] (d r : Gap → P → E → ℝ)
    (cd : Continuous (fun x : Gap × P × E => d x.1 x.2.1 x.2.2))
    (cr : Continuous (fun x : Gap × P × E => r x.1 x.2.1 x.2.2))
    (hd : ∀ a p x (c : ℝ), d a p (c • x) = c^2 * d a p x)
    (hr : ∀ a p x (c : ℝ), r a p (c • x) = c^2 * r a p x)
    (nr : ∀ a p x, 0 ≤ r a p x)
    (ker : ∀ p x, x ≠ 0 → r 0 p x = 0 → d 0 p x < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 0, ∀ p x, ‖x‖^2 + C*d a p x ≤ C^2 * r a p x := by
  let D (x : (Gap × ℝ) × P × E) := d x.1.1 x.2.1 x.2.2
  let R (x : (Gap × ℝ) × P × E) := r x.1.1 x.2.1 x.2.2
  let U := {x | x.1.2 + D x < 0} ∪ {x | x.1.2 * (x.1.2 + D x) < R x}
  have ho : IsOpen U := by
    have : Continuous (fun x => x.1.2 + D x) :=
      continuous_fst.snd.add (cd.comp (continuous_fst.fst.prodMk continuous_snd))
    exact (isOpen_lt this continuous_const).union (isOpen_lt (continuous_fst.snd.mul this)
      (cr.comp (continuous_fst.fst.prodMk continuous_snd)))
  have hu : {(0,0)} ×ˢ (univ ×ˢ Metric.sphere 0 1) ⊆ U := by
    rintro ⟨s,p,x⟩ ⟨hs,_,hx⟩
    obtain rfl := mem_singleton_iff.mp hs
    simp [U, D, R]
    rcases (nr 0 p x).eq_or_lt with h|h
    · exact .inl (ker p x (by rintro rfl; simp at hx) h.symm)
    · exact .inr h
  obtain ⟨S,V,hS,_,hs,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ.prod (isCompact_sphere ..)) ho hu
  have hh := hS.mem_nhds (hs rfl)
  obtain ⟨t,ht,ht'⟩ := (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ (0,t) ∈ S from
    Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((tendsto_const_nhds.prodMk_nhds tendsto_id) hh))).exists
  refine ⟨t⁻¹,inv_pos.mpr ht, ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds) (hS.mem_nhds ht')] with a ha p x
  obtain rfl|hx := eq_or_ne x 0
  · have h₀ : d a p 0 = 0 := by simpa using hd a p 0 0
    simp only [h₀, norm_zero, ne_eq, not_false_eq_true, OfNat.ofNat_ne_zero, zero_pow,
      mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg _) (nr ..)
  have hn := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere 0 1 := by simp [y, norm_smul, hn.ne']
  have j : t * (t + d a p y) ≤ r a p y := by
    rcases hsub (show ((a,t),p,y) ∈ S ×ˢ V from ⟨ha,hv ⟨trivial,hy⟩⟩) with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_lt h)).trans (nr ..)
    · exact le_of_lt h
  rw [hd, hr] at j
  field_simp at j ⊢
  linarith only [j]

lemma letter_zero (i) : letter 0 i = cliff (ESU.leg i) := by
  rw [letter, valid_zero.inv, e_zero, inv_one]
  congr 1; funext j
  simp [Matrix.one_apply, ESU.leg, Pi.single_apply, eq_comm]

lemma charge_bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 0,
    ∀ s, charge a s ≤ C * ‖s‖^2 ∧ ‖s‖^2 ≤ C * charge a s := by
  let d (a : Gap) (_ : Unit) := charge a
  have cd : Continuous (fun x : Gap × Unit × Signal => d x.1 x.2.1 x.2.2) :=
    smooth_charge.continuous.comp (f := fun x : Gap × Unit × Signal => (x.1,x.2.2))
      (continuous_fst.prodMk continuous_snd.snd)
  have hd a p x (c : ℝ) : d a p (c • x) = c^2 * d a p x := by
    simp [d, charge, pow_two, mul_assoc]
  obtain ⟨C,c,hC⟩ := coerce d (fun _ _ s => ‖s‖^2) cd (continuous_snd.snd.norm.pow 2) hd
    (by intros; simp [norm_smul, mul_pow]) (fun _ _ _ => sq_nonneg _)
    (fun _ _ hx h => False.elim ((sq_pos_of_pos (norm_pos_iff.mpr hx)).ne' h))
  obtain ⟨K,k,hK⟩ := coerce (fun a p s => -d a p s) (fun _ _ _ => 0) cd.neg continuous_const
    (by intros; simp only [hd,mul_neg]) (by intros; rw [mul_zero]) (fun _ _ _ => le_rfl)
    (fun p s hs _ => by
      rw [neg_neg_iff_pos, show d 0 p s = pair s s by simp [d, charge, letter_zero, cliff_time]]
      exact Symbol.pdSpin.pos hs)
  refine ⟨max C K,lt_max_of_lt_left c, ?_⟩
  filter_upwards [hC,hK] with a hc hk s
  change d a () s ≤ _ ∧ _ ≤ _ * d a () s
  constructor
  · refine le_trans (b := C*‖s‖^2) ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ c
    linarith only [hc () s,sq_nonneg ‖s‖]
  · have j : ‖s‖^2 ≤ K * d a () s := by linarith only [hk () s]
    exact j.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans j) k))

def hit (a : Gap) (X : Grad) := ∑ j, letter a j (X j)

lemma K_row (X : Grad) (ht : X 0 = 0) (hh : hit 0 X = 0) (i) :
    ∑ j, K i j (X j) = -X i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl|⟨i,rfl⟩
  · simp [K_time, ht]
  have aux (r s : V 4) (hr : r 0 = 0) (hs : s 0 = 0) (x) :
      biv r s x = cliff r (cliff s x) - (r ⬝ᵥ s) • x := by
    rw [biv_apply]
    simp only [Symbol.cliff_apply, dotProduct, Fin.sum_univ_four]
    show _ = _
    vring_mod [hr,hs,r,s]
  have he (j) : K i.succ j (X j) = cliff (ESU.leg i.succ) (letter 0 j (X j)) -
      (if j = i.succ then X j else 0) := by
    rcases Fin.eq_zero_or_eq_succ j with rfl|⟨j,rfl⟩
    · simp [ht]
    rw [K, letter_zero, aux _ _ (by simp [ESU.leg]) (by simp [ESU.leg])]
    simp [ESU.leg, Pi.single_apply, eq_comm]
  simp_rw [he, Finset.sum_sub_distrib, ← map_sum]
  rw [← hit, hh]
  simp

def tilt (p : ESU) (x : Jet) (i : Fin 4) :=
  ∑ j, pr i j p • tilted p x j

def topRead (a : Gap) (x : Jet) := (x.1, hit a x.2, x.2 0)
def fullRead (a : Gap) (p : ESU) (x : Jet) := (x.1, hit a x.2, tilt p x)

lemma dens_neg (p x) (hx : x ≠ 0) (h : topRead 0 x = 0) : dens p x < 0 := by
  rcases x with ⟨v,X⟩
  change (v, hit 0 X, X 0) = (0,0,0) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,hh,ht⟩ := h
  have hpos : 0 < ∑ i, pair (X i) (X i) := by
    have : ∃ i, X i ≠ 0 := by
      by_contra! h
      exact hx (Prod.ext rfl (funext h))
    obtain ⟨i,hi⟩ := this
    exact Finset.sum_pos' (fun _ _ => Symbol.pdSpin.nonneg _)
      ⟨i, Finset.mem_univ i, Symbol.pdSpin.pos hi⟩
  simpa only [dens, tilted, map_zero, zero_apply, add_zero, ← map_sum, K_row X ht hh,
    map_neg, Finset.sum_neg_distrib, neg_lt_zero] using hpos

lemma full_read (p x) (h : fullRead 0 p x = 0) : x = 0 := by
  rcases x with ⟨v,X⟩
  change (v, hit 0 X, tilt p (v,X)) = (0,0,0) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,hh,ht⟩ := h
  let n := nu p
  let y := ∑ i, n i • X i
  have he (i) : X i = n i • y := by
    apply sub_eq_zero.mp
    simpa [tilt, tilted, pr, ESU.leg, Pi.single_apply, sub_smul, Finset.sum_sub_distrib,
      n, y, Finset.smul_sum, mul_smul] using congrFun ht i
  have ht₀ : X 0 = 0 := by rw [he, show n 0 = 0 from nu_zero p, zero_smul]
  have hy : -y = 0 := calc
    -y = ∑ i, n i • (∑ j, K i j (X j)) := by simp [K_row X ht₀ hh, y]
    _ = ∑ j, biv n (ESU.leg j) (X j) := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      simp_rw [K, ← smul_apply, ← sum_apply, biv_combo]
    _ = 0 := by
      simp_rw [he, map_smul]
      exact biv_n_n ..
  exact Prod.ext rfl (funext fun i => by change X i = 0; rw [he, neg_eq_zero.mp hy, smul_zero])

lemma tilted_smul (p) (x : Jet) (c : ℝ) (j) : tilted p (c • x) j = c • tilted p x j := by
  simp [tilted, smul_add]

lemma tilt_smul (p) (x : Jet) (c : ℝ) : tilt p (c • x) = c • tilt p x := by
  funext i
  simp [tilt, tilted_smul, smul_comm _ c, Finset.smul_sum]

lemma curve_smul (p) (x : Jet) (c : ℝ) (i j) : curve p (c • x) i j = c • curve p x i j := by
  simp only [curve, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
    smul_add, smul_comm c, Finset.smul_sum]

lemma dens_smul (p) (x : Jet) (c : ℝ) : dens p (c • x) = c^2 * dens p x := by
  simp [dens, tilted_smul, curve_smul, pow_two, Finset.mul_sum, mul_add, mul_assoc]

lemma hit_smul (a X) (c : ℝ) : hit a (c • X) = c • hit a X := by
  simp [hit, Finset.smul_sum]

lemma cont_hit : Continuous (fun x : Gap × Grad => hit x.1 x.2) := by
  have h := smooth_letter.continuous
  unfold hit
  fun_prop

section

variable [GeoExterior]

lemma cont_tilted (j) : Continuous (fun x : ESU × Jet => tilted x.1 x.2 j) := by
  have h := (stationary_hook j).smooth.continuous
  unfold tilted
  fun_prop

lemma cont_tilt : Continuous (fun x : ESU × Jet => tilt x.1 x.2) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    ((stationary_pr _ _).smooth.continuous.comp continuous_fst).smul (cont_tilted j)

lemma cont_curve (i j) : Continuous (fun x : ESU × Jet => curve x.1 x.2 i j) := by
  have h := (stationary_hook j).smooth.continuous
  have k := ((stationary_hook j).ed i).smooth.continuous
  unfold curve
  fun_prop

lemma cont_dens : Continuous (fun x : ESU × Jet => dens x.1 x.2) := by
  unfold dens
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h := cont_tilted j
  have k := cont_curve i j
  fun_prop

lemma slice_tilted (p : ESU) (x j) : tilted (0,p.2) x j = tilted p x j := by
  rw [tilted, tilted, (stationary_hook _).slice]

lemma slice_tilt (p : ESU) (x) : tilt (0,p.2) x = tilt p x := by
  funext i
  simp only [tilt, (stationary_pr ..).slice, slice_tilted p]

lemma slice_dens (p : ESU) (x) : dens (0,p.2) x = dens p x := by
  simp only [dens, curve, slice_tilted p, (stationary_hook _).slice,
    ((stationary_hook _).ed _).slice]

lemma top_bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 0, ∀ p x,
    ‖x‖^2 + C * dens p x ≤ C^2 * ‖topRead a x‖^2 := by
  have cd := cont_dens.comp (f := fun x : Gap × S3 × Jet => ((0,x.2.1),x.2.2))
    ((continuous_const.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
  dsimp only [Function.comp_def] at cd
  refine Exists.elim (coerce (fun _ q => dens (0,q)) (fun a _ x => ‖topRead a x‖^2)
    cd ?_ (fun _ _ => dens_smul _) ?_ (fun _ _ _ => sq_nonneg _) ?_) ?_
  · unfold topRead
    exact (continuous_snd.snd.fst.prodMk
      ((cont_hit.comp (f := fun x : Gap × S3 × Jet => (x.1,x.2.2.2))
        (continuous_fst.prodMk continuous_snd.snd.snd)).prodMk
        ((continuous_apply _).comp continuous_snd.snd.snd))).norm.pow _
  · intro a _ x t
    have e : topRead a (t • x) = t • topRead a x := by
      rw [topRead, Prod.smul_snd, hit_smul]
      rfl
    rw [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  · intro q x hx h0
    exact dens_neg _ _ hx (by simpa using h0)
  · rintro C ⟨c,h⟩
    refine ⟨C,c,h.mono fun _ ha p x => ?_⟩
    rw [← slice_dens]
    exact ha p.2 x

lemma full_bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 0, ∀ p x,
    ‖x‖^2 ≤ C^2 * ‖fullRead a p x‖^2 := by
  refine Exists.elim (coerce (fun _ _ _ => 0) (fun a q x => ‖fullRead a (0,q) x‖^2)
    continuous_const ?_ (by intros; rw [mul_zero]) ?_ (fun _ _ _ => sq_nonneg _) ?_) ?_
  · have ht := cont_tilt.comp (f := fun x : Gap × S3 × Jet => ((0,x.2.1),x.2.2))
      ((continuous_const.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    dsimp only [Function.comp_def] at ht
    unfold fullRead
    exact (continuous_snd.snd.fst.prodMk
      ((cont_hit.comp (f := fun x : Gap × S3 × Jet => (x.1,x.2.2.2))
        (continuous_fst.prodMk continuous_snd.snd.snd)).prodMk ht)).norm.pow _
  · intro a q x t
    have e : fullRead a (0,q) (t • x) = t • fullRead a (0,q) x := by
      rw [fullRead, Prod.smul_snd, hit_smul, tilt_smul]
      rfl
    rw [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  · intro q x hx h0
    exact (hx (full_read (0,q) _ (by simpa using h0))).elim
  · rintro C ⟨c,h⟩
    refine ⟨C,c,h.mono fun _ ha p x => ?_⟩
    simpa only [fullRead,mul_zero,add_zero,slice_tilt p] using ha p.2 x

end

section

variable [System]

structure Chosen : Prop extends Laws where
  fuel_bounds : ∃ C : ℝ, 0 < C ∧ ∀ a : Gap, ‖a‖ ≤ band →
    ∀ x, fuel a x ≤ C * ‖x‖^2 ∧ ‖x‖^2 ≤ C * fuel a x
  senses : ∃ C : ℝ, 0 < C ∧ ∀ a : Gap, ‖a‖ ≤ band →
    ∀ p x, ‖x‖^2 + C * dens p x ≤ C^2 * ‖topRead a x‖^2
  recovers : ∃ C : ℝ, 0 < C ∧ ∀ a : Gap, ‖a‖ ≤ band →
    ∀ p x, ‖x‖^2 ≤ C^2 * ‖fullRead a p x‖^2

end

section

variable [GeoExterior]

lemma exists_model : ∃ s : System, @Chosen s := by
  obtain ⟨C,c,h₁⟩ := charge_bounds
  obtain ⟨D,d₀,h₂⟩ := top_bounds
  obtain ⟨E,e₀,h₃⟩ := full_bounds
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  obtain ⟨r,hr,hl⟩ := (recipe_laws.and (Ioo_mem_nhdsGT hd)).exists
  let := recipe r
  have small {a : Gap} (ha : ‖a‖ ≤ band) : dist a 0 < δ := by
    rw [dist_zero_right]; exact ha.trans_lt hl.2
  exact ⟨recipe r, hr, ⟨C,c,fun _ ha => (h (small ha)).1⟩,
    ⟨D,d₀,fun _ ha => (h (small ha)).2.1⟩, ⟨E,e₀,fun _ ha => (h (small ha)).2.2⟩⟩

@[instance_reducible] def model : System := exists_model.choose

lemma model_ok : @Chosen model := exists_model.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Height.model

end

/-! ## Time current -/

variable [System]

def coeff (i : Fin 4) (a : ESU → Gap) (p : ESU) : Op := sym (a p) i

def current (a : ESU → Gap) (u : ESU → Signal) (i) (p : ESU) :=
  pair (u p) (coeff i a p (u p))

def leak (a : ESU → Gap) (u : ESU → Signal) (p : ESU) :=
  force a u p + force a u p + ∑ i, Ederiv i (coeff i a) p (u p)

namespace Laws
variable (h : Laws) {a : ESU → Gap} {u : ESU → Signal}
include h

lemma cm_coeff (ha : Cm ESU ∞ a) (i) : Cm ESU ∞ (coeff i a) :=
  (ha.postcomp h.smooth_sym).apply i

lemma cm_current (ha : Cm ESU ∞ a) (hu : Cm ESU ∞ u) (i) :
    Cm ESU ∞ (current a u i) :=
  cm_pair hu ((h.cm_coeff ha i).clm_apply hu)

lemma current_time (a u p) : current a u 0 p = fuel (a p) (u p) := by
  rw [h.fuel_eq, charge, current, coeff, h.sym_eq]

lemma cm_leak (ha : Cm ESU ∞ a) (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (leak a u) :=
  ((h.cm_force ha hu).add (h.cm_force ha hu)).add (Cm.sum fun i _ =>
    ((h.cm_coeff ha i).Ederiv i).clm_apply hu)

lemma current_divergence (ha : Cm ESU ∞ a) (hu : Cm ESU ∞ u) (p) :
    ∑ i, Ederiv i (current a u i) p = pair (u p) (leak a u p) := by
  rw [leak, map_add, map_add, force, map_sub, h.skew, sub_zero, dir, map_sum, map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold current
  rw [ed_pair hu ((h.cm_coeff ha i).clm_apply hu), ed_app (h.cm_coeff ha i) hu, map_add]
  have eq : pair (Ederiv i u p) (coeff i a p (u p)) = pair (u p) (coeff i a p (Ederiv i u p)) :=
    (Symbol.pdSpin.symm ..).trans (h.symmetry ..)
  rw [eq, add_comm (pair _ (Ederiv i (coeff i a) p _)), ← add_assoc]
  rfl

lemma current_wall (p : ESU) (hz : ESU.z p = 0) (ha : ‖a p‖ ≤ band)
    (hal : aligned p (a p)) (hw : Wall p (u p)) :
    ∑ i, nu p i * current a u i p = 0 :=
  h.wall_symbol (h.valid ha) hz hal hw

lemma topRead_jet (a : ESU → Gap) (u p) :
    topRead (a p) (jet u p) = (u p, dir a u p, Ederiv 0 u p) := by
  rw [dir, h.sym_eq]
  rfl

lemma fullRead_jet (a : ESU → Gap) (u p) :
    fullRead (a p) p (jet u p) = (u p, dir a u p, fun i => along i u p) := by
  rw [dir, h.sym_eq]
  rfl

end Laws

end ADS.Action.Height

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
