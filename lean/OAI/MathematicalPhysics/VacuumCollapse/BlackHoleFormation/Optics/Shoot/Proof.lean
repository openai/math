module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.RayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot.Stable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Shooting to scri: proofs

After `Route` and `Stable`, we finish the analysis of rays at scri.
This file contains:

* the contact identity up to the endpoint;
* chart differentials and reconstruction from slope;
* smoothness and contact in forward shooting;
* short backward fans, realizing arbitrary slope.

At the end we provide the `RayAPI` contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

noncomputable section
set_option autoImplicit false

namespace Optics.Shoot
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Kerr SmoothBranching.Bichar
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Contact identity up to scri

On smooth families of states occurring on rays, the canonical form
is invariant. This extends to the endpoint in families which admit a
smooth (jointly C¹ suffices) parametrization near the endpoint.
-/

section ContactSection

variable {c : Cyl} {k M : ℕ} {a : State4}

def wave (c : Cyl) (a : State4) : V 4 := cov c.g a.1 a.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback of the canonical form. -/
def pull (c : Cyl) (A : E → State4) (p v : E) : ℝ :=
  wave c (A p) ⬝ᵥ fderiv ℝ (place ∘ A) p v

variable {p : E} {A B : E → State4}

lemma pull_congr (h : A =ᶠ[𝓝 p] B) (v) : pull c A p v = pull c B p v := by
  rw [pull, pull, h.self_of_nhds, (h.fun_comp place).fderiv_eq]

lemma pull_ray
    (hr : ∀ᶠ q in 𝓝 p, Lives c.g (A q).1 (A q).2 (B q).1 ∧
      ray c.g (A q).1 (A q).2 (B q).1 = (B q).2)
    (ha : DifferentiableAt ℝ A p) (hb : DifferentiableAt ℝ B p) (v : E) :
    pull c B p v = pull c A p v := by
  obtain ⟨hl, he⟩ := hr.self_of_nhds
  have eq : (fun q ↦ event c.g (A q).1 (A q).2 (B q).1) =ᶠ[𝓝 p] place ∘ B := by
    filter_upwards [hr] with q h
    simp only [event, h.2, Function.comp_apply, place_def]
  have con := Lives.contact_comp (s := fun q ↦ (A q).1) (e := fun q ↦ (A q).2)
    (t := fun q ↦ (B q).1) hl ha.fst ha.snd hb.fst v
  have da := ha.hasFDerivAt
  rw [he, eq.fderiv_eq, da.fst.fderiv, da.snd.fderiv] at con
  rw [pull, pull, (place.hasFDerivAt.comp p da).fderiv]
  exact con

lemma wave_cd (hc : c.Good k M) (hm : place a ∈ c.dom) (hp : a.2.2 ≠ 0) :
    ContDiffAt ℝ 1 (wave c) a :=
  (cd_wav (hc.sliced hm) hp).comp (f := fun a : State4 ↦ (c.g (place a), a.2.2)) a
    (((hc.smooth _ hm).base.comp a place.contDiff.contDiffAt).prodMk contDiffAt_snd.snd)

variable {Z : ℝ → E → State4}

lemma pull_continuous
    (hz : ContDiffAt ℝ 1 (Function.uncurry Z) (0, p))
    (hw : ContinuousAt (wave c) (Z 0 p)) (v : E) :
    ContinuousAt (fun s ↦ pull c (Z s) p v) 0 := by
  have ha : ContinuousAt (fun s ↦ Z s p) 0 :=
    hz.continuousAt.comp (f := fun s ↦ (s, p)) (continuousAt_id.prodMk continuousAt_const)
  have hp := ContDiffAt.fderiv (f := fun s ↦ place ∘ Z s) (g := fun _ ↦ p) (m := 0)
    (place.contDiff.contDiffAt.comp (0, p) hz) contDiffAt_const (by simp)
  exact (hw.comp (f := fun s ↦ Z s p) ha).dotProduct
    (hp.continuousAt.clm_apply continuousAt_const)

/-- Contact to the endpoint via a smooth family of passes. -/
lemma pull_pass {y : E → ℝ} (hc : c.Good k M)
    (h : ∀ᶠ q in 𝓝 p, Pass c (A q) (y q) (fun s ↦ Z s q))
    (hy : 0 < y p) (hyc : ContinuousAt y p)
    (ha : DifferentiableAt ℝ A p) (hz : ContDiffAt ℝ 1 (Function.uncurry Z) (0, p))
    (v : E) :
    pull c (Z 0) p v = pull c A p v := by
  have hw : ContinuousAt (wave c) (Z 0 p) := by
    obtain ⟨r, hr, -, hb, -⟩ := h.self_of_nhds.report
    change finish r = Z 0 p at hb
    rw [← hb]
    exact (wave_cd hc hr.dst_mem (hr.mom_ne _ hr.right)).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq
    ((pull_continuous hz hw v).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    tendsto_const_nhds
  have hp : Tendsto (fun s ↦ (s, p)) (𝓝[>] (0 : ℝ)) (𝓝 (0, p)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [hp.eventually (hz.eventually (by simp)), Ioo_mem_nhdsGT hy] with s hs hsy
  apply pull_ray _ ha
  · exact (hs.differentiableAt one_ne_zero).comp (f := fun p ↦ (s, p)) p
      ((differentiableAt_const s).prodMk differentiableAt_id)
  · filter_upwards [h, hyc.eventually (le_mem_nhds hsy.2)] with q hq hsq
    exact hq.on_ray hc ⟨hsy.1, hsq⟩

lemma pull_initial (c : Cyl) (e v : Phase) :
    pull c (fun p ↦ (0, p)) e v = taut e v := by
  have hd := place.hasFDerivAt.comp e ((hasFDerivAt_const 0 e).prodMk (hasFDerivAt_id e))
  simp only [id_eq] at hd
  rw [pull, hd.fderiv]
  change wav _ e.2 ⬝ᵥ tx 0 v.1 = _
  rw [dot_tx_zero, sp_wav]
  rfl

lemma route_contact [Cyl.API] {τ e} (hc : c.Good k M) (hz : 0 ∈ c.times)
    (hr : ∀ᶠ p in 𝓝 e, Route (cfg c) M τ p)
    (hy : ContinuousAt (aperture (cfg c) M τ) e)
    (hv : ContDiffAt ℝ 1 (fun p ↦ view (cfg c) M τ p.2 p.1) (0, e)) (v) :
    pull c (result c) e v = taut e v := by
  have hp := hr.mono fun p h ↦ h.pass hc hz
  have eq := hp.mono fun p h ↦ (h.hit hc).2
  exact (pull_congr eq v).trans
    ((pull_pass (Z := fun s p ↦ view (cfg c) M τ p s) (A := fun p ↦ (0, p)) hc hp
      hr.self_of_nhds.pos hy ((differentiableAt_const _).prodMk differentiableAt_id) hv v).trans
        (pull_initial c e v))

end ContactSection

/-!
## Endpoint charts

We verify the face-chart properties and continuity under perturbation.
Null covectors normalized on the generator restrict to horizontal
functionals of the form dt minus slope. The slope determines the whole
covector, and we construct it smoothly for arbitrary slope.
-/

section ChartSection

abbrev Sky := ℝ × V 2

variable {c : Cyl} {k M : ℕ} {β : Bool} {q : Sky} {z p : V 4}

lemma two_le_k (hc : c.Good k M) : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hc.order

lemma one_le_pred (hc : c.Good k M) : (1 : ℕ∞ω) ≤ ↑(k - 1) := by
  exact_mod_cast (show 1 ≤ k - 1 by have := hc.order; omega)

lemma pred_add_one (hc : c.Good k M) : (↑(k - 1) : ℕ∞ω) + 1 ≤ k := by
  exact_mod_cast (show k - 1 + 1 ≤ k by have := hc.order; omega)

lemma pred_le (k : ℕ) : (↑(k - 1) : ℕ∞ω) ≤ k := by exact_mod_cast Nat.sub_le k 1

lemma param_unit (β) (u : V 2) : rad (sph.param β u) = 1 := by simp [rad, sph.param_unit]

lemma chart_depth (c : Cyl) (β) (q : Sky) : x (c.faceChart β q) = 0 :=
  c.x_face _ _ (param_unit ..)

section

variable {ι : Type} {l : Filter ι} {ci : ι → Cyl} (h : Cyl.Tends k M l ci c)
  (hz : 0 ∈ c.times) (β : Bool) (ht : q.1 ∈ c.times)
include h hz ht

lemma chart_tends :
    TendsCAt k l (fun i ↦ (ci i).faceChart β) (c.faceChart β) q := by
  have hf := h.face_c hz ht (Scri.ne_of_unit (param_unit β q.2))
  have i := tendsCAt_id (l := l) (n := (k : ℕ∞ω)) (x := q)
  have j := i.fst.prodMk (i.snd.post (sph.contDiff_param β _).contDiffAt)
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk j).andThen hf

lemma slope_tends (p : V 4) :
    TendsCAt ↑(k - 1) l (fun i a ↦ (ci i).slope β a.1 a.2)
      (fun a ↦ c.slope β a.1 a.2) (q, p) := by
  have hf := ((chart_tends h hz β ht).fderiv_right (pred_add_one h.limit)).fst' (y := p)
  let op (a : (Sky →L[ℝ] V 4) × V 4) : V 2 :=
    fun j ↦ -(a.2 ⬝ᵥ a.1 (0, Pi.single j 1))
  have cd (a) : ContDiffAt ℝ ↑(k - 1) op a :=
    contDiffAt_pi.mpr fun _ ↦
      (contDiffAt_snd.dotProduct (contDiffAt_fst.clm_apply contDiffAt_const)).neg
  exact (hf.prodMk tendsCAt_snd).post (cd _)

end

/-! ### Differential of the chart -/

def coordinates (c : Cyl) (β : Bool) (z : V 4) : Sky :=
  (z 0, sph.proj β (c.label 0 z))

section

variable (hc : c.Good k M) (hz : 0 ∈ c.times) (ht : 0 < q.1)
include hc hz ht

lemma chart_mem : c.faceChart β q ∈ c.dom :=
  hc.mem_dom (hc.up ht.le hz) (chart_depth ..)

lemma chart_cd : ContDiffAt ℝ 2 (c.faceChart β) q :=
  ((chart_tends (Cyl.Tends.const (l := pure ()) hc) hz β
    (hc.up ht.le hz)).contDiffAt).of_le (two_le_k hc)

lemma label_chart : c.label 0 (c.faceChart β q) = sph.param β q.2 :=
  hc.label_face hz (hc.up ht.le hz) (param_unit ..)

lemma coordinates_cd : ContDiffAt ℝ 2 (coordinates c β) (c.faceChart β q) := by
  have hn : sph.denom β (c.label 0 (c.faceChart β q)) ≠ 0 := by
    rw [label_chart hc hz ht, sph.denom_param]
    exact (sph.factor_pos _).ne'
  exact (contDiffAt_apply ..).prodMk ((sph.contDiffAt_proj β _ hn).comp _
    ((hc.label_c hz (chart_mem hc hz ht)).of_le (two_le_k hc)))

lemma chart_inverse :
    Function.LeftInverse (fderiv ℝ (coordinates c β) (c.faceChart β q))
      (fderiv ℝ (c.faceChart β) q) := by
  have e : coordinates c β ∘ c.faceChart β =ᶠ[𝓝 q] id := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with q h
    simp only [Function.comp_apply, coordinates, label_chart hc hz h, sph.proj_param]
    rfl
  have h := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp q ((coordinates_cd hc hz ht).differentiableAt (by decide))
    ((chart_cd hc hz ht).differentiableAt (by decide))] at h
  intro d
  exact DFunLike.congr_fun h d

lemma chart_gen : fderiv ℝ (c.faceChart β) q (1, 0) = c.gen (c.faceChart β q) := by
  have d := (chart_cd (β := β) hc hz ht).differentiableAt (by decide)
  have e := (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
  have a := d.hasFDerivAt.comp_hasDerivAt q.1 e
  have hr := hc.air.hasDerivAt_toFace hz (hc.up ht.le hz)
    (Scri.ne_of_unit (param_unit β q.2))
  exact a.unique hr

lemma chart_annihilate (d) :
    grad x (c.faceChart β q) ⬝ᵥ fderiv ℝ (c.faceChart β) q d = 0 := by
  have h := (chart_cd (β := β) hc hz ht).differentiableAt (by decide)
  have hx := differentiableAt_x (hc.depth_lt (chart_mem (β := β) hc hz ht))
  have eq : x ∘ c.faceChart β = Function.const _ 0 := funext (chart_depth c β)
  have e := fderiv_comp q hx h
  rw [eq, fderiv_const] at e
  rw [grad_dot]
  exact DFunLike.congr_fun e.symm d

omit hc hz ht in
lemma kernel_prop (hd : x z < 2) :
    (fderiv ℝ x z).toLinearMap.ker ≠ ⊤ := by
  intro h
  have e : fderiv ℝ x z (tx 0 (ang z)) = 0 :=
    show tx 0 (ang z) ∈ (fderiv ℝ x z).toLinearMap.ker from h ▸ trivial
  rw [fderiv_x hd, sp_tx, ← rad_sq, rad_ang hd] at e
  norm_num at e

lemma tangent (v) :
    grad x (c.faceChart β q) ⬝ᵥ v = 0 ↔
    ∃ d, fderiv ℝ (c.faceChart β) q d = v := by
  let L := (fderiv ℝ (c.faceChart β) q).toLinearMap
  let D := (fderiv ℝ x (c.faceChart β q)).toLinearMap
  have hle : L.range ≤ D.ker := by
    rintro _ ⟨d, rfl⟩
    have h := chart_annihilate (β := β) hc hz ht d
    rw [grad_dot] at h
    exact h
  have hk : Module.finrank ℝ D.ker < 4 := calc
    _ < Module.finrank ℝ (V 4) := Submodule.finrank_lt
      (kernel_prop (hc.depth_lt (chart_mem hc hz ht)))
    _ = 4 := by simp [V]
  have hinj : Function.Injective L := (chart_inverse hc hz ht).injective
  have he : L.range = D.ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.finrank_range_of_inj hinj, show Module.finrank ℝ Sky = 3 by simp [Sky, V]]
    exact Nat.le_of_lt_succ hk
  rw [grad_dot]
  change v ∈ D.ker ↔ v ∈ L.range
  rw [he]

end

/-! ### Covectors at scri -/

lemma dot_linear {n} (F : V n →L[ℝ] ℝ) (v) :
    (fun i ↦ F (Pi.single i 1)) ⬝ᵥ v = F v := by
  have h := grad_dot F 0 v
  change (fun i ↦ fderiv ℝ F 0 (Pi.single i 1)) ⬝ᵥ v = _ at h
  rwa [F.fderiv] at h

lemma pair (hc : c.Good k M) (hz : 0 ∈ c.times) (ht : 0 < q.1)
    (hp : c.Tip (c.faceChart β q) p) (d) :
    p ⬝ᵥ fderiv ℝ (c.faceChart β) q d = d.1 - c.slope β q p ⬝ᵥ d.2 := by
  let F := (dotProductB p).comp (fderiv ℝ (c.faceChart β) q)
  have h : F (1, 0) = 1 := by
    change p ⬝ᵥ fderiv ℝ (c.faceChart β) q (1, 0) = 1
    rw [chart_gen hc hz ht]
    exact hp.1
  let G := (-F).comp (ContinuousLinearMap.inr ℝ ℝ (V 2))
  have s : c.slope β q p ⬝ᵥ d.2 = - F (0, d.2) := dot_linear G d.2
  rw [s, sub_neg_eq_add]
  change F d = _
  conv_lhs => rw [show d = d.1 • ((1, 0) : Sky) + (0, d.2) by ext <;> simp]
  rw [map_add, map_smul, h, smul_eq_mul, mul_one]

def flux (c : Cyl) (z : V 4) : ℝ := Scri.normal c.g z 0

section

variable (hc : c.Good k M) (hm : z ∈ c.dom) (hx : x z = 0)
include hc hm hx

lemma flux_pos : 0 < flux c z := hc.forward z hm hx

lemma flux_pair (hn : p ⬝ᵥ c.gen z = 1) :
    bil (c.g z)⁻¹ p (grad x z) = flux c z := by
  have h : flux c z • c.gen z = Scri.normal c.g z := by
    exact smul_inv_smul₀ (flux_pos hc hm hx).ne' _
  change p ⬝ᵥ Scri.normal c.g z = _
  rw [← h, dotProduct_smul, hn, smul_eq_mul, mul_one]

lemma tip_dx (hp : c.Tip z p) :
    fderiv ℝ x z ((c.g z)⁻¹ *ᵥ p) = flux c z := by
  rw [← grad_dot]
  exact ((hc.sliced hm).isSymm.inv.bil_comm _ _).trans (flux_pair hc hm hx hp.1)

lemma tip_wave [Cyl.API] (hp : c.Tip z p) : Bichar.Wav (c.g z) p := by
  refine ⟨hp.2, ?_⟩
  by_contra! e
  have hg := hc.sliced hm
  have hca := hg.causal_iff.mpr ⟨((hg.bil_raise p p).trans hp.2).le, e⟩
  exact (flux_pos hc hm hx).not_ge ((tip_dx hc hm hx hp).symm.le.trans
    (hc.dx_nonpos hm hx hca))

lemma tip_unique {p'} (hp : c.Tip z p) (hp' : c.Tip z p')
    (he : ∀ v, grad x z ⬝ᵥ v = 0 → p ⬝ᵥ v = p' ⬝ᵥ v) : p = p' := by
  let g := (c.g z)⁻¹
  let w := g *ᵥ p + g *ᵥ p'
  have hw : grad x z ⬝ᵥ w ≠ 0 := by
    rw [grad_dot]
    dsimp only [w, g]
    rw [map_add, tip_dx hc hm hx hp, tip_dx hc hm hx hp']
    exact (add_pos (flux_pos hc hm hx) (flux_pos hc hm hx)).ne'
  have hew : p ⬝ᵥ w = p' ⬝ᵥ w := by
    rw [show w = g *ᵥ p + g *ᵥ p' from rfl, dotProduct_add, dotProduct_add]
    change bil g p p + bil g p p' = bil g p' p + bil g p' p'
    rw [show bil g p p = 0 from hp.2, show bil g p' p' = 0 from hp'.2, zero_add, add_zero]
    exact (hc.sliced hm).isSymm.inv.bil_comm _ _
  have hall (v) : p ⬝ᵥ v = p' ⬝ᵥ v := by
    let a := (grad x z ⬝ᵥ v) / (grad x z ⬝ᵥ w)
    have h := he (v - a • w) (by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self])
    simpa only [dotProduct_sub, dotProduct_smul, hew, sub_left_inj] using h
  ext i
  simpa using hall (Pi.single i 1)

end

lemma chart (hc : c.Good k M) (hz : 0 ∈ c.times) (β : Bool) (q : Sky) (ht : 0 < q.1) :
    c.ChartAt β q where
  cd := chart_cd hc hz ht
  gen := chart_gen hc hz ht
  inj := (chart_inverse hc hz ht).injective
  tangent := tangent hc hz ht
  pair := pair hc hz ht
  slope_inj hp hp' eq := by
    apply tip_unique hc (chart_mem hc hz ht) (chart_depth ..) hp hp'
    intro v hv
    obtain ⟨d, rfl⟩ := (tangent hc hz ht v).mp hv
    rw [pair hc hz ht hp, pair hc hz ht hp', eq]
  slope_cd p :=
    (slope_tends (Cyl.Tends.const (l := pure ()) hc) hz β
      (hc.up ht.le hz) p).contDiffAt.of_le (one_le_pred hc)

/-! ### Lifting a slope -/

/-- Nullify without changing the restriction to the tangent plane. -/
def correct (c : Cyl) (z p : V 4) : V 4 :=
  p - (bil (c.g z)⁻¹ p p / (2 * flux c z)) • grad x z

lemma correct_dot {v} (h : grad x z ⬝ᵥ v = 0) :
    correct c z p ⬝ᵥ v = p ⬝ᵥ v := by
  rw [correct, sub_dotProduct, smul_dotProduct, h, smul_zero, sub_zero]

lemma correct_tip (hc : c.Good k M) (hm : z ∈ c.dom) (hx : x z = 0)
    (hn : p ⬝ᵥ c.gen z = 1) :
    c.Tip z (correct c z p) := by
  refine ⟨(correct_dot ?_).trans hn, ?_⟩
  · rw [grad_dot]
    exact hc.air.gen_null hm.1 hx
  · have null : bil (c.g z)⁻¹ (grad x z) (grad x z) = 0 := by
      rw [bil, grad_dot]
      exact hc.null z hm hx
    rw [correct, bil_sub_self (hc.sliced hm).isSymm.inv, bil_smul_smul, null, mul_zero,
      bil_smul_right, flux_pair hc hm hx hn]
    have h := (flux_pos hc hm hx).ne'
    field_simp
    ring

lemma correct_cd (hc : c.Good k M) (hm : z ∈ c.dom) (hx : x z = 0) :
    ContDiffAt ℝ 1 (fun a ↦ correct c a.1 a.2) (z, p) := by
  have inv := ((hc.smooth _ hm).base.matrix_inv (hc.det_ne hm)).comp (z, p) contDiffAt_fst
  have gr := (contDiffAt_x (k := 1 + 1) (hc.depth_lt hm)).grad le_rfl
  have dg := gr.comp (z, p) contDiffAt_fst
  have fl : ContDiffAt ℝ 1 (fun a ↦ flux c a.1) (z, p) :=
    contDiffAt_pi.mp (inv.matrix_mulVec dg) 0
  have den := (contDiffAt_const (c := (2 : ℝ))).mul fl
  have num := contDiffAt_snd.dotProduct (inv.matrix_mulVec contDiffAt_snd)
  exact contDiffAt_snd.sub ((num.div den
    (mul_pos (by norm_num) (flux_pos hc hm hx)).ne').smul dg)

/-- Coordinate functional: restricts correctly on the face. -/
def preTip (c : Cyl) (β : Bool) (l : Cyl.FanBase) : V 4 :=
  fun i ↦
    let w := fderiv ℝ (coordinates c β) (c.faceChart β l.1) (Pi.single i 1)
    w.1 - l.2 ⬝ᵥ w.2

def liftTip (c : Cyl) (β : Bool) (l : Cyl.FanBase) : V 4 :=
  correct c (c.faceChart β l.1) (preTip c β l)

section
variable (hc : c.Good k M) (hz : 0 ∈ c.times) {l : Cyl.FanBase} (ht : 0 < l.1.1)
include hc hz ht

lemma preTip_pair (d) :
    preTip c β l ⬝ᵥ fderiv ℝ (c.faceChart β) l.1 d = d.1 - l.2 ⬝ᵥ d.2 := by
  let D := fderiv ℝ (coordinates c β) (c.faceChart β l.1)
  let F : Sky →L[ℝ] ℝ :=
    ContinuousLinearMap.fst .. - (dotProductB l.2).comp (ContinuousLinearMap.snd ..)
  exact (dot_linear (F.comp D) _).trans (congrArg F (chart_inverse hc hz ht d))

lemma lift_pair (d) :
    liftTip c β l ⬝ᵥ fderiv ℝ (c.faceChart β) l.1 d = d.1 - l.2 ⬝ᵥ d.2 :=
  (correct_dot (chart_annihilate hc hz ht d)).trans (preTip_pair hc hz ht d)

lemma lift_tip : c.Tip (c.faceChart β l.1) (liftTip c β l) := by
  apply correct_tip hc (chart_mem hc hz ht) (chart_depth ..)
  rw [← chart_gen hc hz ht, preTip_pair hc hz ht, dotProduct_zero, sub_zero]

lemma lift_slope : c.slope β l.1 (liftTip c β l) = l.2 := by
  ext i
  rw [Cyl.slope, lift_pair hc hz ht]
  simp

lemma lift_cd : ContDiffAt ℝ 1 (liftTip c β) l := by
  have hf := ((chart_cd (β := β) hc hz ht).of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).comp
    l contDiffAt_fst
  have hd := ((coordinates_cd hc hz ht).fderiv_right (m := 1) (by decide)).comp l hf
  have hp : ContDiffAt ℝ 1 (preTip c β) l := by
    apply contDiffAt_pi.mpr
    intro i
    have he := hd.clm_apply (contDiffAt_const (c := Pi.single i 1))
    exact he.fst.sub (contDiffAt_snd.dotProduct he.snd)
  exact (correct_cd hc (chart_mem hc hz ht) (chart_depth ..)).comp l (hf.prodMk hp)

end

end ChartSection

/-!
## Smooth shooting

At a launch, assuming outflow (needed for freedom to perturb), we prove
smoothness of all the shooting outputs, convergence for varying cylinders,
and the chart version of the contact identity.
-/

section SmoothSection

variable {c : Cyl} {k M : ℕ} {e : Phase}

section

/-- Read the terminal result as input to the power projection. -/
def port (c : Cyl) (e : Phase) :=
  polarIn (0, result c e)

lemma port_projects (hm : 0 < M) (h : c.Hit e) :
    Scri.OK M (port c e) ∧ Scri.projects M (port c e) = (c.shoot e).dst := by
  have hx : x (place (result c e)) = 0 := (c.shoot_spec h).dst
  have he := hx.trans (zero_pow hm.ne').symm
  exact ⟨polar_OK (0, result c e) he (hx.trans_lt (by norm_num)), polar_eq _ he⟩

variable [Cyl.API] {ι : Type} {l : Filter ι} {ci : ι → Cyl} (h : Cyl.Tends k M l ci c)
  (ho : c.Outflow) (hh : c.Hit e)
include h ho hh

lemma seen_metric :
    TendsCAt k l (fun i p ↦ (ci i).g ((ci i).shoot p).dst)
      (fun p ↦ c.g (c.shoot p).dst) e := by
  obtain ⟨hl, hi, r⟩ := stable h ho hh
  have hp : TendsCAt k l (fun i ↦ port (ci i)) (port c) e :=
    r.fst.prodMk (r.snd.fst.prodMk tendsCAt_fixed)
  obtain ⟨hok, he⟩ := port_projects h.limit.pos hh
  exact (hp.andThen (h.metric _ hok (he ▸ (c.shoot_spec hh).dst_mem)).fst).congr
    (hi.mono fun a b ↦ congrArg (ci a.1).g (port_projects h.limit.pos b).2)
    (hl.mono fun _ b ↦ congrArg c.g (port_projects h.limit.pos b).2)

lemma tends : Cyl.ShootTends k l ci c e := by
  obtain ⟨-, hi, r⟩ := stable h ho hh
  have hc := h.limit
  have hz := slice_zero hh
  have hs := c.shoot_spec hh
  have hm := hs.dst_mem
  have d : TendsCAt k l (fun i p ↦ ((ci i).shoot p).dst) (fun p ↦ (c.shoot p).dst) e :=
    r.clm place
  have ht : TendsCAt k l (fun i ↦ (ci i).time) c.time e := r.fst
  have hit : TendsCAt k l (fun i ↦ (ci i).hit) c.hit e :=
    d.andThen (label h hz hm)
  refine ⟨hi, ht, hit, fun β hn ↦ ?_⟩
  have q := ht.prodMk (hit.post (sph.contDiffAt_proj β _ hn))
  have g := seen_metric h ho hh
  have wv := (g.prodMk r.snd.snd).post (cd_wav (hc.sliced hm) (hs.mom_ne _ hs.right))
  have gen := (d.prodMk g).post (Scri.contDiffAt_genMap (hc.depth_lt hm)
    (hc.det_ne hm) (hc.forward _ hm hs.dst).ne')
  have w : TendsCAt k l (fun i p ↦ (ci i).weight ((ci i).shoot p))
      (fun p ↦ c.weight (c.shoot p)) e :=
    (wv.prodMk gen).post (contDiffAt_fst.dotProduct contDiffAt_snd)
  have ec := (w.inv (hs.weight_pos hc).ne').smul wv
  have sl := slope_tends h hz β (q := (c.time e, sph.proj β (c.hit e))) hm.1
    (c.endCov (c.shoot e))
  exact (q.of_le (pred_le k)).prodMk ((w.of_le (pred_le k)).prodMk
    (((q.prodMk ec).of_le (pred_le k)).andThen sl))

end

lemma smooth [Cyl.API] (hc : c.Good k M) (ho : c.Outflow) (hh : c.Hit e) :
    c.ShootAt k e := by
  have hs := c.shoot_spec hh
  have hz := slice_zero hh
  obtain ⟨τ, hr⟩ := route hc ho hh
  obtain ⟨near, hy, hv⟩ := hr.regular hc hz
  have hl := near.mono fun _ r ↦ ((r.pass hc hz).hit hc).1
  have ht := tends (Cyl.Tends.const (l := pure ()) hc) ho hh
  refine ⟨hl, ht.time.contDiffAt, ht.hit.contDiffAt,
    fun β hn ↦ (ht.shot β hn).contDiffAt, ?_⟩
  intro β hn v
  let q := (c.shot β e).1
  let d := (fderiv ℝ (c.shot β) e v).1
  have ch := chart hc hz β q (spec hc hs).pos
  have ds := ((ht.shot β hn).contDiffAt.of_le (one_le_pred hc)).differentiableAt one_ne_zero
  have df := (ch.cd.differentiableAt (by decide)).hasFDerivAt.comp e ds.hasFDerivAt.fst
  have he : c.faceChart β ∘ (fun p ↦ (c.shot β p).1) =ᶠ[𝓝 e] place ∘ result c := by
    have cd := (sph.contDiff_denom β 0).continuous.continuousAt.comp
      ht.hit.contDiffAt.continuousAt
    filter_upwards [hl, cd.eventually (eventually_ne_nhds hn)] with p hp hnp
    exact (spec hc (c.shoot_spec hp)).chart β hnp
  have de : fderiv ℝ (c.faceChart β) q d = fderiv ℝ (place ∘ result c) e v := by
    rw [← he.fderiv_eq, df.fderiv]; rfl
  have hp : c.Tip (c.faceChart β q) (c.endCov (c.shoot e)) := by
    rw [show c.faceChart β q = (c.shoot e).dst from he.self_of_nhds]
    exact tip hc hs.toEnds
  change c.weight (c.shoot e) * (d.1 - c.slope β q (c.endCov (c.shoot e)) ⬝ᵥ d.2) = _
  rw [← ch.pair hp, de, Cyl.endCov, smul_dotProduct, smul_eq_mul,
    mul_inv_cancel_left₀ (hs.weight_pos hc).ne']
  exact route_contact hc hz near hy hv v

end SmoothSection

/-!
## Backward fans

At an arbitrary positive-time endpoint and proposed slope, lift the
slope and use radial flow to give a short trace back into the cylinder,
realizing that slope. Verify the contact relation for these traces.
A rescaled integral formula gives the displacement divided by depth
with C¹ joint regularity.
-/

section FanSection

variable {c : Cyl} {k M : ℕ} {β : Bool}

/-- The derivative per unit depth is null, and metric-dual up to
positive scaling to the wave covector. -/
lemma perX_metric {u : Aug} (ha : RadialAt (cfg c) M u)
    (hc : c.Good k M) (hm : place u.2 ∈ c.dom)
    (hx : x (place u.2) = u.1 ^ M) :
    let g := c.g (place u.2)
    let w := place (perX (cfg c) M u)
    bil g w w = 0 ∧ ∃ a > 0, ∀ v, bil g w v = a * (wave c u.2 ⬝ᵥ v) := by
  intro g
  dsimp only
  have hg : Sliced g := hc.sliced hm
  rw [perX, map_smul, place_raw u hc hx hm ha.mom]
  let p := u.2.2.2
  have hp : p ≠ 0 := ha.mom
  have neg := aff_neg hg hp
  refine ⟨?_, _, mul_pos_of_neg_of_neg (inv_neg''.mpr ha.neg) (inv_neg''.mpr neg), fun v ↦ ?_⟩
  · exact (bil_smul_smul ..).trans (mul_eq_zero_of_right _ (tang_null hg hp))
  · have h : aff g p * bil g (tang g p) v = wave c u.2 ⬝ᵥ v := by
      rw [← bil_smul_left, ← raise_wav hg hp]
      exact hg.bil_raise_left _ _
    rw [bil_smul_left, mul_assoc, ← h, inv_mul_cancel_left₀ neg.ne]

section

variable (c) (M) (β)

/-- Terminal state for the fan. -/
def seed (l : Cyl.FanBase) : State4 :=
  (l.1.1, sp (c.faceChart β l.1), sp (liftTip c β l))

lemma seed_place (l) : place (seed c β l) = c.faceChart β l.1 := tx_sp (c.faceChart β l.1)

abbrev Panel := ℝ × Cyl.FanBase

/-- Follow radial flow from seed. -/
def trail (p : Panel) : State4 :=
  track (cfg c) M 0 (seed c β p.2) p.1

lemma trail_zero (l) : trail c M β (0, l) = seed c β l := Evolution.flow_self ..

/-- Would-be derivative per unit depth. -/
def step (p : Panel) : V 4 :=
  place (perX (cfg c) M (p.1, trail c M β p))

/-- Weighted average of the step. Used for the depth expansion
`position(y,l) = terminal position + y^M • coeff(y,l)`. -/
def coeff (p : Panel) : V 4 :=
  ∫ s in (0:ℝ)..1, powJac M s • step c M β (p.1 * s, p.2)

structure Valid (p : Panel) : Prop where
  base : 0 < p.2.1.1
  runs : Runs (cfg c) M 0 (seed c β p.2) p.1
  time : 0 < (trail c M β p).1

end

variable {l : Cyl.FanBase}
variable (hc : c.Good k M) (hz : 0 ∈ c.times)
include hc hz

omit hz in
lemma seed_depth : x (place (seed c β l)) = 0 ^ M := by
  rw [seed_place, chart_depth, zero_pow hc.pos.ne']

section

variable (ht : 0 < l.1.1)
include ht

lemma seed_cd : ContDiffAt ℝ 1 (seed c β) l :=
  contDiffAt_fst.fst.prodMk
    ((((chart_cd hc hz ht).of_le (by decide)).comp l contDiffAt_fst).sp.prodMk
      (lift_cd hc hz ht).sp)

variable [Cyl.API]

lemma fresh :
    RadialAt (cfg c) M (0, seed c β l) ∧ wave c (seed c β l) = liftTip c β l := by
  have hx := chart_depth c β l.1
  have hm := chart_mem (β := β) hc hz ht
  have hp := lift_tip (β := β) hc hz ht
  have hw := tip_wave hc hm hx hp
  have hg := hc.sliced hm
  have hn := hw.sp_ne hg
  have he := hw.eq hg
  have neg := aff_neg hg hn
  constructor
  · refine radial_at _ hc (seed_depth hc) ?_ hn ?_ ?_
    · exact (seed_place ..).symm ▸ hm
    · change x (place (seed c β l)) < _
      rw [seed_place, hx]; exact hc.w_pos
    · change fderiv ℝ x (place (seed c β l))
        (tang (c.g (place (seed c β l))) (sp (liftTip c β l))) < 0
      rw [seed_place]
      apply neg_of_mul_pos_right _ neg.le
      rw [← smul_eq_mul, ← map_smul, ← raise_wav hg hn, ← he, tip_dx hc hm hx hp]
      exact flux_pos hc hm hx
  · change wav (c.g (place (seed c β l))) _ = _
    rw [seed_place]
    exact he.symm

lemma valid_zero : Valid c M β (0, l) where
  base := ht
  runs := (radial_good ..).lives_refl (fresh hc hz ht).1
  time := by rw [trail_zero]; exact ht

end

section

variable {p : Panel} (ht : 0 < p.2.1.1)
  (hr : Runs (cfg c) M 0 (seed c β p.2) p.1)
include ht hr

lemma trail_cd : ContDiffAt ℝ 1 (trail c M β) p := by
  have cd := (radial_good ..).contDiffAt_flowMap hr le_rfl (by decide)
    (fun _ h ↦ (hr.sub h).at_end.field_cd)
  exact cd.comp (f := fun p : Panel ↦ (0, seed c β p.2, p.1)) p
    (contDiffAt_const.prodMk (((seed_cd hc hz ht).comp p contDiffAt_snd).prodMk contDiffAt_fst))

lemma step_cd : ContDiffAt ℝ 1 (step c M β) p :=
  place.contDiff.contDiffAt.comp p (hr.at_end.perX_cd.comp
    (f := fun p ↦ (p.1, trail c M β p)) p (contDiffAt_fst.prodMk (trail_cd hc hz ht hr)))

omit hc hz ht in
lemma trail_deriv :
    HasDerivAt (fun y ↦ place (trail c M β (y, p.2)))
      (powJac M p.1 • step c M β p) p.1 := by
  rw [step, ← map_smul]
  exact place.hasFDerivAt.comp_hasDerivAt p.1 hr.deriv

omit hc hz ht hr in
lemma shorter {s : ℝ} (hs : s ∈ uIcc 0 1) (y : ℝ) : y * s ∈ uIcc 0 y := by
  rw [uIcc_of_le zero_le_one] at hs
  rcases le_total 0 y with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg h hs.1, mul_le_of_le_one_right h hs.2⟩
  · rw [uIcc_of_ge h]
    exact ⟨by simpa using mul_le_mul_of_nonpos_left hs.2 h, mul_nonpos_of_nonpos_of_nonneg h hs.1⟩

def kernel (c : Cyl) (M : ℕ) (β : Bool) (a : Panel × ℝ) :=
  powJac M a.2 • step c M β (a.1.1 * a.2, a.1.2)

lemma kernel_cd (s) (hs : s ∈ uIcc 0 1) :
    ContDiffAt ℝ 1 (kernel c M β) (p, s) := by
  have hd := step_cd (p := (p.1 * s, p.2)) hc hz ht (hr.sub (shorter hs p.1))
  exact ((powJac_cd M).comp contDiff_snd).contDiffAt.smul
    (hd.comp (f := fun a : Panel × ℝ ↦ (a.1.1 * a.2, a.1.2)) (p, s)
      ((contDiffAt_fst.fst.mul contDiffAt_snd).prodMk contDiffAt_fst.snd))

lemma coeff_cd : ContDiffAt ℝ 1 (coeff c M β) p :=
  ContDiffAt.integral (a₀ := fun _ ↦ 0) (b₀ := fun _ ↦ 1)
    contDiffAt_const contDiffAt_const (kernel_cd hc hz ht hr) (by decide)

lemma fan_eq :
    c.fan M β (coeff c M β) p = place (trail c M β p) := by
  have hd (s) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (fun s ↦ place (trail c M β (p.1 * s, p.2)))
        ((p.1 ^ M) • kernel c M β (p, s)) s := by
    have d := (trail_deriv (p := (p.1 * s, p.2)) (hr.sub (shorter hs p.1))).scomp s
      ((hasDerivAt_id' s).const_mul p.1)
    have e : (p.1 ^ M) * powJac M s = p.1 * powJac M (p.1 * s) := by
      have he : p.1 ^ M = p.1 * p.1 ^ (M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hc.pos]
      rw [he, powJac, powJac, mul_pow]
      ring
    rw [mul_one, smul_smul] at d
    rw [kernel, smul_smul, e]
    exact d
  have hcont : ContinuousOn (fun s ↦ kernel c M β (p, s)) (uIcc 0 1) := fun s hs ↦
    ((kernel_cd hc hz ht hr s hs).continuousAt.comp (f := fun s ↦ (p, s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuousOn_const (c := p.1 ^ M)).smul hcont).intervalIntegrable)
  rw [intervalIntegral.integral_smul, mul_one, mul_zero, trail_zero, seed_place] at e
  exact (sub_eq_iff_eq_add'.mp e.symm).symm

end

omit hz in
lemma coeff_zero : coeff c M β (0, l) = step c M β (0, l) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun y _ ↦ pow_deriv M y)
    ((powJac_cd M (k := 0)).continuous.intervalIntegrable _ _)
  rw [one_pow, zero_pow hc.pos.ne', sub_zero] at e
  simp only [coeff, zero_mul, intervalIntegral.integral_smul_const, e, one_smul]

variable {p : Panel}

lemma Valid.near (h : Valid c M β p) : ∀ᶠ q in 𝓝 p, Valid c M β q := by
  have t := (trail_cd hc hz h.base h.runs).continuousAt.fst
  have s := ((seed_cd (β := β) hc hz h.base).comp p contDiffAt_snd).continuousAt
  have r := radial_good (cfg c) M
  have cl := (continuousAt_const.prodMk (s.prodMk continuousAt_fst)).eventually
    (r.isOpen_flowSet.mem_nhds h.runs)
  filter_upwards [continuousAt_snd.fst.fst.eventually (lt_mem_nhds h.base), cl,
    t.eventually (lt_mem_nhds h.time)] with q b r t
  exact ⟨b, r, t⟩

lemma Valid.eq (h : Valid c M β p) :
    c.fan M β (coeff c M β) =ᶠ[𝓝 p] place ∘ trail c M β :=
  (h.near hc hz).mono fun _ v ↦ fan_eq hc hz v.base v.runs

lemma Valid.pass (h : Valid c M β p) (hy : 0 < p.1) :
    Pass c (trail c M β p) p.1 (fun s ↦ trail c M β (s, p.2)) :=
  pass_of_runs hc hy (fun _ hs ↦ h.runs.sub (Icc_subset_uIcc hs)) (seed_depth hc)
    (hc.up h.time.le hz)

variable [Cyl.API]

lemma Valid.ray (h : Valid c M β p) (hy : 0 < p.1) :
    ∃ r, c.Ends r ∧ r.src = place (trail c M β p) ∧ r.dst = c.faceChart β p.2.1 ∧
      c.slope β p.2.1 (c.endCov r) = p.2.2 := by
  obtain ⟨r, hr, ha, hb, -⟩ := (h.pass hc hz hy).report
  rw [trail_zero] at hb
  have dst : r.dst = c.faceChart β p.2.1 :=
    (congrArg place hb).trans (seed_place ..)
  have w : c.wave r r.b = liftTip c β p.2 :=
    (congrArg (wave c) hb).trans (fresh hc hz h.base).2
  have hw : c.weight r = 1 := by
    rw [Cyl.weight, w, dst]
    exact (lift_tip hc hz h.base).1
  refine ⟨_, hr, congrArg place ha, dst, ?_⟩
  rw [Cyl.endCov, hw, inv_one, one_smul, w]
  exact lift_slope hc hz h.base

lemma Valid.contact (h : Valid c M β p) (hy : 0 < p.1) (d : Panel) :
    pull c (trail c M β) p d = d.2.1.1 - p.2.2 ⬝ᵥ d.2.1.2 := by
  let Z s (q : Panel) := trail c M β (s, q.2)
  have hp : ∀ᶠ q in 𝓝 p, Pass c (trail c M β q) q.1 (fun s ↦ Z s q) := by
    filter_upwards [h.near hc hz, continuousAt_fst.eventually (lt_mem_nhds hy)]
      with q v y using v.pass hc hz y
  have v := valid_zero (β := β) hc hz h.base
  have cd : ContDiffAt ℝ 1 (Function.uncurry Z) (0, p) :=
    (trail_cd hc hz v.base v.runs).comp (f := fun a : ℝ × Panel ↦ (a.1, a.2.2))
      (0, p) (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  have de := (trail_cd hc hz h.base h.runs).differentiableAt one_ne_zero
  rw [← pull_pass hc hp hy continuousAt_fst de cd d, pull]
  have e : place ∘ Z 0 = c.faceChart β ∘ fun q ↦ q.2.1 :=
    funext fun q ↦ (congrArg place (trail_zero ..)).trans (seed_place ..)
  have df := ((chart_cd (β := β) hc hz h.base).differentiableAt (by decide)).hasFDerivAt.comp p
    (hasFDerivAt_id p).snd.fst
  rw [e, df.fderiv, show Z 0 p = seed c β p.2 from trail_zero .., (fresh hc hz h.base).2]
  exact lift_pair hc hz h.base d.2.1

lemma Valid.fan_leg (h : Valid c M β p) (hy : 0 < p.1) :
    c.FanLeg M β (coeff c M β) p := by
  have df := (place.hasFDerivAt.comp p
    ((trail_cd hc hz h.base h.runs).differentiableAt one_ne_zero).hasFDerivAt)
  have dy : fderiv ℝ (place ∘ trail c M β) p (1, 0) = powJac M p.1 • step c M β p := by
    rw [df.fderiv]
    have dt := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have d := HasFDerivAt.comp_hasDerivAt p.1 df dt
    exact d.unique (trail_deriv h.runs)
  unfold Cyl.FanLeg
  rw [(h.eq hc hz).self_of_nhds, (h.eq hc hz).fderiv_eq]
  have hx := h.runs.constraint (seed_depth hc)
  refine ⟨hx, h.ray hc hz hy, ?_, ?_⟩
  · rw [dy]
    exact mul_neg_of_pos_of_neg (powJac_pos hc.pos hy) h.runs.at_end.perX_neg
  · have hm := (h.pass hc hz hy).mem (right_mem_Icc.mpr hy.le)
    obtain ⟨a, -, he⟩ := (perX_metric h.runs.at_end hc hm hx).2
    intro d hd
    have hc' : pull c (trail c M β) p d = 0 := by
      rw [h.contact hc hz hy, hd, sub_self]
    rw [dy, bil_smul_left]
    apply mul_eq_zero_of_right
    exact (he _).trans (mul_eq_zero_of_right a hc')

lemma fan_tip (ht : 0 < l.1.1) : c.FanTip β (coeff c M β) l := by
  obtain ⟨ha, hw⟩ := fresh (β := β) hc hz ht
  have hm : place (seed c β l) ∈ c.dom := by
    rw [seed_place]; exact chart_mem hc hz ht
  obtain ⟨hn, a, hp, he⟩ := perX_metric ha hc hm (seed_depth hc)
  unfold Cyl.FanTip
  rw [coeff_zero hc, step, trail_zero]
  -- rewrite metric point only
  rw [← seed_place c β l]
  refine ⟨ha.dxRate_perX, ha.perX_neg, hn, a, hp, fun d ↦ (he _).trans ?_⟩
  change a * (wave c (seed c β l) ⬝ᵥ fderiv ℝ (c.faceChart β) l.1 d) = _
  rw [hw, lift_pair hc hz ht]

lemma fan (β : Bool) : ∃ v, ∀ l : Cyl.FanBase, 0 < l.1.1 → c.Fan M β v l := by
  refine ⟨coeff c M β, fun l ht ↦ ?_⟩
  have h := valid_zero (β := β) hc hz ht
  exact ⟨coeff_cd hc hz h.base h.runs,
    (place.contDiff.contDiffAt.comp _ (trail_cd hc hz h.base h.runs)).congr_of_eventuallyEq
      (h.eq hc hz),
    fan_tip hc hz ht,
    (h.near hc hz).mono fun _ v ↦ v.fan_leg hc hz⟩

end FanSection

end Optics.Shoot

end

public section

namespace Optics

theorem Shoot.api [Cyl.API] : RayAPI where
  chart := Shoot.chart
  tip := Shoot.tip
  backward := Shoot.backward
  spec := Shoot.spec
  smooth := Shoot.smooth
  tends := Shoot.tends
  fan β hc hz := Shoot.fan hc hz β

end Optics

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Shoot.api
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
