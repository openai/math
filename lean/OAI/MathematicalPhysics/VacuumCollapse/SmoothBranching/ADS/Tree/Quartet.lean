module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIForward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseProbeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.TreeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIBulkTerms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Conic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec.Crossings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Axis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec.Cal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APISupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Wall term and cone kernel; conclusion of the exact quartic formula

Compare by integrating in matched coordinates. First evaluate one edge
in momentum space on the null tensor. Then open up the cone integral and
recognize two copies of the edge formula, for the two ends of the wall
propagator. All the integrands are explicit away from exceptional sets
of measure zero.

Finally we assemble the quartic theorem in `Quartet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

noncomputable section

section
namespace Conic
open scoped Extensions.Matrix RealArith

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory Plane
open scoped CartVolume FastComplex Real FastInstances.Normed

open Spec

/-! ## Disintegration of an edge -/

private theorem ae_edge_ext {f g : Mom → CM 3}
    (hf : IntegrableOn f region) (hg : IntegrableOn g region)
    (h : ∀ w : Mom → ℝ, Continuous w → (∀ x ∉ region, w x = 0) →
      (∫ p in region, w p • f p) = ∫ p in region, w p • g p) :
    ∀ᵐ p ∂(volume.restrict region), f p = g p := by
  suffices ∀ᵐ p ∂(volume.restrict region), (f-g) p = 0 from this.mono fun _ ↦ sub_eq_zero.mp
  rw [ae_restrict_iff' region_open.measurableSet]
  apply region_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.sub hg).locallyIntegrableOn
  intro w hw hc hs
  have hz : ∀ x ∉ region, w x = 0 :=
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hs hm)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := region)]
  · simp only [Pi.sub_apply, smul_sub]
    obtain ⟨c,hc⟩ := hw.continuous.bounded_above_of_compact_support hc
    have a := hw.continuous.aestronglyMeasurable (μ := volume.restrict region)
    rw [integral_sub, h _ hw.continuous hz, sub_self]
    · exact hf.integrable.bdd_smul c a (Eventually.of_forall hc)
    · exact hg.integrable.bdd_smul c a (Eventually.of_forall hc)
  exact fun x hx ↦ by rw [hz x hx, zero_smul]

private theorem pull {w : Pr → CM 3}
    (h : Integrable w) (e d σ : Bool) :
    let w' := fun z ↦ (1/(2*|z.2.1.1|)) • w (orbit e d z)
    IntegrableOn w' (chart σ) ∧ (∫ C in pool, w C) = ∫ z in chart σ, w' z := by
  rw [← image_orbit e d σ]
  exact transfer (meas_chart σ) (fun _ ↦ jac_orbit e d) (inj_orbit ..) h.integrableOn

section Sets

variable {X Y A : Type} [MeasureSpace X] [MeasureSpace Y] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {s : Set X} {t : Set Y} {f : X × Y → A}

private theorem int_left (h : IntegrableOn f (s ×ˢ t)) :
    IntegrableOn (fun x ↦ ∫ y in t, f (x,y)) s := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h.integral_prod_left

omit [NormedSpace ℝ A] in
private theorem int_ae (h : IntegrableOn f (s ×ˢ t)) :
    ∀ᵐ x ∂(volume.restrict s), IntegrableOn (fun y ↦ f (x,y)) t := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h.prod_right_ae

private theorem fubini (h : IntegrableOn f (s ×ˢ t)) :
    (∫ z in s ×ˢ t, f z) = ∫ x in s, ∫ y in t, f (x,y) :=
  setIntegral_prod _ h

end Sets

private theorem ortho_negate (e : Bool) : Ortho (negate e : Mom → Mom) := by
  cases e
  · exact Ortho.id
  · exact ⟨lin_negate _, fun x y ↦ by simp [pairing_pi]⟩

variable {a b c d : GravOsc}

section Edge
variable [AlgAPI]

private def bill (e k : Bool) (a c : GravOsc) (z : Chart) : CM 3 :=
  (1/(2*|z.2.1.1|)) • vertexAmp false true a c (orbit e k z)

private theorem edge_ae [SchAPI] (h : PairPatch a c) (e k σ) :
    ∀ᵐ p ∂(volume.restrict region),
      IntegrableOn (fun y ↦ bill e k a c (p,y)) (fiber σ ×ˢ angleBox) ∧
        edge a c (negate e p) = ∫ y in fiber σ ×ˢ angleBox, bill e k a c (p,y) := by
  have ht := h.test_vertex false true
  have hi : IntegrableOn (bill e k a c) (region ×ˢ fiber σ ×ˢ angleBox) :=
    (pull ht.integrable e k σ).1
  have o := ortho_negate e
  have he : IntegrableOn (fun p ↦ edge a c (negate e p)) region :=
    (o.mp.integrable_comp_of_integrable h.test_edge.integrable).integrableOn
  refine (int_ae hi).and (ae_edge_ext he (int_left hi) ?_)
  intro w hw hz
  let W (C) := w (negate e (transferMom C)) • vertexAmp false true a c C
  have ct : Continuous transferMom :=
    (qua_tang.continuous.comp continuous_fst).sub (qua_tang.continuous.comp continuous_snd)
  have iW : Integrable W :=
    ht.integrable_smul fun _ _ ↦ (hw.comp (o.continuous.comp ct)).continuousAt
  have pv : IsPush transferMom (vertexAmp false true a c) (edge a c) :=
    (sub_side false true).push ht
  have left : (∫ p in region, w p • edge a c (negate e p)) = ∫ C in pool, W C := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← o.integral,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [undo]
      exact (pv.dual _ (hw.comp o.continuous)).symm
    · intro C hC
      dsimp only [W]; rw [hz, zero_smul]
      exact fun h ↦ hC (by simpa [pool] using change_mem e h)
    exact fun p hp ↦ by rw [hz p hp, zero_smul]
  let V (z : Chart) := w z.1 • bill e k a c z
  have eq : (fun z ↦ (1/(2*|z.2.1.1|)) • W (orbit e k z)) =ᵐ[volume.restrict (chart σ)] V := by
    filter_upwards [ae_restrict_mem (meas_chart σ)] with z hz'
    dsimp only [W]; rw [tm_orbit e k hz', undo, smul_comm]; rfl
  have iV : IntegrableOn V (region ×ˢ fiber σ ×ˢ angleBox) :=
    (pull iW e k σ).1.integrable.congr eq
  rw [left, (pull iW e k σ).2, integral_congr_ae eq, chart, fubini iV]
  simp only [V, integral_smul]

end Edge

def lit (u : Col) := vec (polar u u)
def nullSq (u : Col) := vecMulVec (lit u) (lit u)

def toll (s : ℝ) : ℝ := 1 / (|s| * s^4)

def bite (a c : GravOsc) (C : Pr) : ℂ :=
  Grav.proj a C.1 * conj (Grav.proj c C.2)

def slice (e k) (a c) (p) (x : Fiber) :=
  toll x.1 • bite a c (attach e k p x)

def turnCost : ℂ := 2 * (2 * π : ℝ)^2

private theorem dot_scale (s : ℝ) (u) (B : CM 3) :
    dot (nullSq (s • u)) B = (s:ℂ)^4 * dot (nullSq u) B := by
  simp only [nullSq, lit, smul_polar, polar_smul, lin_vec.map_smul, smul_vecMulVec,
    vecMulVec_smul, (bil_pair.left _).map_smul, Complex.real_smul]
  ring

private theorem clear_phases {C : Pr} (h : Clear C) (t) : Clear (phases t C) where
  fst := by simpa [phases] using h.fst
  snd := by simpa [phases] using h.snd
  transverse := h.transverse.phase ..

private theorem proj_box (a x) :
    (∫ t in Set.Ioc (-π) π, Grav.twist t a x) = (2*π : ℝ) • Grav.proj a x := by
  rw [Grav.proj_apply_angle, angle, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

section
variable [AlgAPI]

private theorem vertexAmp_phases (a c t C) :
    vertexAmp false true a c (phases t C) =
      (Grav.twist t.1 a C.1 * conj (Grav.twist t.2 c C.2)) • vertex false true C := by
  rw [vertexAmp, vertex_phase, smul_smul]
  congr 1
  rw [show cis (4*(t.1-t.2)) = cis (t.1-t.2)^4 from cis_nat_mul .., sub_eq_add_neg, cis_add]
  change a (Spin.phase _ _) * conj (c (Spin.phase _ _)) * _ = _
  rw [Grav.twist, Grav.twist, map_mul, map_pow, conj_cis, mul_pow]
  ring

private theorem lit_attach {e k p x}
    (hs : x.1 ≠ 0) (h : Clear (attach e k p x)) :
    dot (nullSq (uFac e k p)) (vertex false true (attach e k p x)) = 4 / (x.1:ℂ)^4 := by
  rw [eq_div_iff (pow_ne_zero _ (by exact_mod_cast hs)), mul_comm, ← dot_scale,
    ← split_sub]
  exact vertex_null _ _ _ h.fst h.snd h.transverse

private theorem lit_bill (h : PairPatch a c) (e k p x t) (hs : x.1 ≠ 0) :
    dot (nullSq (uFac e k p)) (bill e k a c (p,x,t)) =
      2 * toll x.1 * (Grav.twist t.1 a (attach e k p x).1 *
        conj (Grav.twist t.2 c (attach e k p x).2)) := by
  dsimp only [bill, orbit]
  rw [vertexAmp_phases, (bil_pair.right _).map_smul, dot_smul]
  by_cases hh : Grav.twist t.1 a (attach e k p x).1 *
    conj (Grav.twist t.2 c (attach e k p x).2) = 0
  · simp [hh]
  rw [lit_attach hs]
  · rw [toll, Complex.real_smul]
    push_cast
    ring
  · rw [Grav.twist, Grav.twist, ← ne_eq, mul_ne_zero_iff, map_ne_zero_iff _ (starRingEnd ℂ).injective]
      at hh
    have ht : Clear (phases t (attach e k p x)) :=
      h.sub (show phases t (attach e k p x) ∈ _ from
        ⟨subset_tsupport _ (right_ne_zero_of_mul hh.1), subset_tsupport _ (right_ne_zero_of_mul hh.2)⟩)
    simpa using clear_phases ht (-t)

private theorem box (h : PairPatch a c) (e k p x) (hs : x.1 ≠ 0) :
    (∫ t in angleBox, dot (nullSq (uFac e k p)) (bill e k a c (p,x,t))) =
      turnCost * slice e k a c p x := by
  simp_rw [lit_bill h _ _ _ _ _ hs]
  let u t := Grav.twist t a (attach e k p x).1
  let v t := conj (Grav.twist t c (attach e k p x).2)
  rw [integral_const_mul, angleBox, Measure.volume_eq_prod,
    show (fun t : Ang ↦ _ * conj _) = (fun t ↦ u t.1 * v t.2) from rfl,
    setIntegral_prod_mul]
  dsimp only [u,v]
  rw [integral_conj, proj_box, proj_box]
  simp only [turnCost, slice, bite, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- Edge on the null tensor. -/
theorem lit_edge [SchAPI] (h : PairPatch a c) (e k σ) :
    ∀ᵐ p ∂(volume.restrict region),
      dot (nullSq (uFac e k p)) (edge a c (negate e p)) =
        turnCost * ∫ x in fiber σ, slice e k a c p x := by
  filter_upwards [edge_ae h e k σ] with p hp
  let L := (bil_pair.right (nullSq (uFac e k p))).clm
  have hi : IntegrableOn (fun y ↦ L (bill e k a c (p,y))) (fiber σ ×ˢ angleBox) :=
    L.integrable_comp hp.1.integrable
  rw [hp.2]
  change L _ = _
  rw [← L.integral_comp_comm hp.1.integrable, fubini hi, ← integral_const_mul]
  exact setIntegral_congr_fun (open_fiber σ).measurableSet
    fun _ hx ↦ box h _ _ _ _ (ray_ne hx.1)
end

/-! ## Wall propagator -/

private theorem cmink_lit (u) : cmink (lit u) (lit u) = 0 := by
  rw [lit, cmink_vec, mink_polar]; simp

private theorem factor_ortho {p} (hp : p ∈ region) (k) :
    cmink (vec p) (lit (factor k p)) = 0 := by
  rw [lit, cmink_vec]
  nth_rw 1 [← polar_factor hp k]
  rw [mink_polar]; simp

private theorem factor_inner {p} (hp : p ∈ region) :
    cmink (lit (factor false p)) (lit (factor true p)) =
      -2 * (root p:ℂ)^2 := by
  rw [lit, lit, cmink_vec, ← Complex.ofReal_pow, root_sq hp]
  norm_cast
  conv_rhs => rw [← polar_factor hp false]
  rw [minkSq, mink_polar, mink_polar]
  simp [wedge_comm (factor true p) (factor false p)]
  ring

private theorem propagator {p} (hp : p ∈ region) {B : CM 3} (hb : B.IsSymm)
    (A : CM 3) :
    dot A (response p B) =
      ∑ k : Bool, (1/(4 * root p) : ℝ) •
        (dot (nullSq (uFac false k p)) A * dot (nullSq (uFac true k p)) B) := by
  have hr : (root p:ℂ) ≠ 0 := by exact_mod_cast (root_pos hp).ne'
  have hn : cmink (lit (factor false p)) (lit (factor true p)) ≠ 0 := by
    rw [factor_inner hp]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  rw [response, transverse_polarized hp.1.ne' hb (factor_ortho hp false) (factor_ortho hp true)
    (cmink_lit _) (cmink_lit _) hn, factor_inner hp, ← root, dot_smul, dot_smul,
    dot_add, dot_smul, dot_smul, dot_comm A, dot_comm A, Fintype.sum_bool]
  simp [Complex.real_smul, uFac, nullSq]
  field_simp
  ring

abbrev Packet := Mom × Fiber × Fiber

def zone (σ : Bool) : Set Packet := region ×ˢ fiber σ ×ˢ fiber σ

def pairCost (a b c d) (k) (z : Packet) :=
  (1/(4*root z.1)) • (slice false k a c z.1 z.2.1 * slice true k b d z.1 z.2.2)

private theorem cost_slice (a b c d σ k p) :
    (∫ y in fiber σ ×ˢ fiber σ, pairCost a b c d k (p,y)) =
      (1/(4*root p)) •
        ((∫ x in fiber σ, slice false k a c p x) * ∫ x in fiber σ, slice true k b d p x) := by
  dsimp only [pairCost]
  rw [integral_smul, Measure.volume_eq_prod, setIntegral_prod_mul]

private theorem linear_ne {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    {f : X → ℝ} (hf : Lin f) (x : X) (hx : f x ≠ 0) :
    ∀ᵐ x ∂volume, f x ≠ 0 := by
  let K := LinearMap.ker hf.clm.toLinearMap
  have hk : K ≠ ⊤ := fun h ↦ hx (show x ∈ K by rw [h]; trivial)
  simpa [ae_iff] using! Measure.addHaar_submodule volume K hk

private theorem resp_region (A B : Mom → CM 3) :
    (∫ p in region, dot (A p) (response p (B p))) =
      ∫ p, dot (A p) (response p (B p)) := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [linear_ne lin_height (arr3 0 1 0) (by simp [height])] with p hp
  intro h
  have hn : minkSq p ≤ 0 := le_of_not_gt fun hh ↦ h ⟨hh,hp⟩
  simp [response, Real.sqrt_eq_zero_of_nonpos hn]

private theorem via_cost [SchAPI] [AlgAPI]
    (ha : PairPatch a c) (hb : PairPatch b d) (σ)
    (hi : ∀ k, IntegrableOn (pairCost a b c d k) (zone σ)) :
    turnCost ^ 2 * (∑ k, ∫ z in zone σ, pairCost a b c d k z) = wall a c b d := by
  let F k p := ∫ y in fiber σ ×ˢ fiber σ, pairCost a b c d k (p,y)
  have ih k : IntegrableOn (F k) region := int_left (hi k)
  have eq k : (∫ z in zone σ, pairCost a b c d k z) = ∫ p in region, F k p := fubini (hi k)
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun k _ ↦ (ih k).integrable), ← integral_const_mul, wall,
    ← resp_region _ (fun p ↦ edge b d (-p))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem region_open.measurableSet,
    ae_all_iff.mpr (fun k ↦ lit_edge ha false k σ),
    ae_all_iff.mpr (fun k ↦ lit_edge hb true k σ)] with p hp h₁ h₂
  rw [propagator hp (hb.edge_symm _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [negate_false, negate_true] at h₁ h₂
  rw [h₁, h₂]
  simp only [F, cost_slice, Complex.real_smul]
  ring

/-! ## Bridge coordinates

Use R > 0 (tangent half-angle), two imaginary columns b,c, and two
real columns n,m. The two edges have imaginary columns (b,c) and a
mate (b',c'), respectively. -/

abbrev Bridge := ImPair × ℝ × Col × Col

def spanSet : Set Bridge := Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ

private theorem span_open : IsOpen spanSet :=
  isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)

def mate (R : ℝ) (x : ImPair) : ImPair :=
  ((2⁻¹ : ℝ) • (R • (x.1+x.2) - R⁻¹ • (x.1-x.2)),
   (2⁻¹ : ℝ) • (- R • (x.1+x.2) - R⁻¹ • (x.1-x.2)))

private theorem mate_split (k p s t) (hs : s ≠ 0) :
    mate (s*t) (split false k p s) = split true k p t := by
  rw [mate, split_add, split_sub, split, _root_.mul_inv_rev, smul_smul,
    mul_comm s, mul_assoc, mul_inv_cancel₀ hs, mul_one, smul_smul,
    mul_assoc, inv_mul_cancel₀ hs, mul_one, neg_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hs, mul_one]
  simp only [uFac, vFac, Bool.false_eq_true, ↓reduceIte, smul_neg]
  apply Prod.ext <;> dsimp only <;> module

def bridgeCost (a b c d : GravOsc) (z : Bridge) : ℂ :=
  (1 / (2*z.2.1^5)) • (bite a c (aligned (z.1,z.2.2.1)) *
    bite b d (aligned (mate z.2.1 z.1,z.2.2.2)))

private theorem ae_wedge : ∀ᵐ x : ImPair ∂volume, wedge x.1 x.2 ≠ 0 := by
  have l : Lin (fun u : Col ↦ u 0) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (isOpen_ne_fun (bil_wedge.contDiff (n := 1)).continuous
      continuous_const).measurableSet
  filter_upwards [linear_ne l (arr2 1 0) one_ne_zero] with u hu
  exact linear_ne (bil_wedge.right u) (arr2 0 1) (by simpa [wedge] using hu)

private theorem ae_region : ∀ᵐ x ∂volume, diffMom x ∈ region := by
  have l : Lin (fun u : Col ↦ u 0) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hs : ∀ᵐ x : ImPair ∂volume, (x.1 - x.2) 0 ≠ 0 :=
    linear_ne (l.comp (Lin.fst.sub Lin.snd)) (arr2 1 0,0) (by simp)
  have ha : ∀ᵐ x : ImPair ∂volume, (x.1 + x.2) 0 ≠ 0 :=
    linear_ne (l.comp (Lin.fst.add Lin.snd)) (arr2 1 0,0) (by simp)
  filter_upwards [ae_wedge, hs, ha] with x hw h₁ h₂
  exact ⟨by rw [sq_diffMom]; positivity,
    by rw [diffMom_eq, height_polar]; exact mul_ne_zero h₁ h₂⟩

def matchUp (k : Bool) (z : Packet) : Bridge :=
  (split false k z.1 z.2.1.1, z.2.1.1 * z.2.2.1, z.2.1.2, z.2.2.2)

private theorem zone_open (σ) : IsOpen (zone σ) :=
  region_open.prod ((open_fiber _).prod (open_fiber _))

private theorem jac_match (k) {z σ} (hz : z ∈ zone σ) :
    Jac (matchUp k) z (1/(2*root z.1)) := by
  have a : Jac (fun z : Packet ↦ ((z.1,z.2.1.1),z.2.2.1,z.2.1.2,z.2.2.2)) z 1 := by
    apply Jac.iso
    · simp [Packet, Fiber, Module.finrank_prod]
    · intros; simp only [pairing_prod]; ring
  let g (x : (Mom × ℝ) × ℝ × Col × Col) := (x.1.2*x.2.1,x.2.2)
  have hs := ray_ne hz.2.1.1
  refine (a.then_do (Jac.skew (g := g) (s := |z.2.1.1| * 1)
    (jac_split hz.1 false k hs) (by unfold g; fun_prop) ?_)).val ?_
  · refine Jac.prod (f := fun r ↦ z.2.1.1*r) ?_ (Jac.id _)
    exact Jac.real (by simpa using (hasDerivAt_id' z.2.2.1).const_mul z.2.1.1)
  have hp := root_pos hz.1
  field_simp

private theorem ray_mul {σ s t} (hs : s ∈ ray σ) (ht : t ∈ ray σ) : 0 < s*t := by
  cases σ
  · exact mul_pos hs ht
  · exact mul_pos_of_neg_of_neg hs ht

private theorem ray_unique {σ τ s} (hs : s ∈ ray σ) (ht : s ∈ ray τ) : σ = τ := by
  cases σ <;> cases τ <;> simp [ray] at hs ht
  · rfl
  · exact False.elim (lt_asymm hs ht)
  · exact False.elim (lt_asymm hs ht)
  · rfl

private theorem inject_match {σ k τ l x y} (hx : x ∈ zone σ) (hy : y ∈ zone τ)
    (h : matchUp k x = matchUp l y) : (σ,k) = (τ,l) ∧ x = y := by
  have a := ray_ne hx.2.1.1
  have b := ray_ne hy.2.1.1
  obtain ⟨hs,hp,hn,hm⟩ : split false k x.1 x.2.1.1 = split false l y.1 y.2.1.1 ∧
      x.2.1.1 * x.2.2.1 = y.2.1.1 * y.2.2.1 ∧
      x.2.1.2 = y.2.1.2 ∧ x.2.2.2 = y.2.2.2 := by simpa [matchUp] using h
  have he : x.1 = y.1 := by
    simpa [split_diffMom hx.1 _ _ a, split_diffMom hy.1 _ _ b] using congrArg diffMom hs
  rw [he] at hs
  obtain ⟨ek,es⟩ := split_unique hy.1 b hs
  rw [es] at hp
  exact ⟨Prod.ext (ray_unique (es ▸ hx.2.1.1) hy.2.1.1) ek,
    Prod.ext he (Prod.ext (Prod.ext es hn) (Prod.ext (mul_left_cancel₀ b hp) hm))⟩

private theorem inj_match (σ k) : Set.InjOn (matchUp k) (zone σ) :=
  fun _ hx _ hy h ↦ (inject_match hx hy h).2

private def part (i : Bool × Bool) := matchUp i.2 '' zone i.1

private theorem part_sub (i) : part i ⊆ spanSet := by
  rintro _ ⟨_,h,rfl⟩
  exact ⟨trivial,ray_mul h.2.1.1 h.2.2.1,trivial⟩

private theorem part_cover : (⋃ i, part i) =ᵐ[volume] spanSet := by
  have ha : ∀ᵐ z : Bridge ∂volume, diffMom z.1 ∈ region :=
    Measure.quasiMeasurePreserving_fst.ae ae_region
  filter_upwards [ha] with z hz
  apply propext
  refine ⟨fun h ↦ Set.iUnion_subset part_sub h, ?_⟩
  intro h
  obtain ⟨k,s,hs,he⟩ := exists_split hz rfl
  have hR : 0 < z.2.1 := h.2.1
  obtain ⟨σ,h₁,h₂⟩ : ∃ σ, s ∈ ray σ ∧ z.2.1/s ∈ ray σ := by
    rcases hs.lt_or_gt with f|f
    · exact ⟨true, f, div_neg_of_pos_of_neg hR f⟩
    · exact ⟨false, f, div_pos hR f⟩
  refine Set.mem_iUnion.mpr ⟨(σ,k), (diffMom z.1,(s,z.2.2.1),z.2.1/s,z.2.2.2),
    ⟨hz,⟨h₁,trivial⟩,h₂,trivial⟩, Prod.ext he.symm
    (Prod.ext (mul_div_cancel₀ _ hs) rfl)⟩

private theorem price_eq (Q s t : ℝ) (hp : 0 < s*t) :
    1/(2*Q) * (1/(2*(s*t)^5)) = 1/(4*Q) * (toll s * toll t) := by
  have e : (s*t)^5 = (|s| * |t|)*(s^4*t^4) := by
    rw [← abs_mul, abs_of_pos hp]; ring
  simp only [toll, e, div_eq_mul_inv, mul_inv]
  ring

private theorem pair_cost_eq (k) {z σ} (hz : z ∈ zone σ) :
    (1/(2*root z.1)) • bridgeCost a b c d (matchUp k z) = pairCost a b c d k z := by
  dsimp only [bridgeCost, matchUp, pairCost, slice, attach]
  rw [mate_split _ _ _ _ (ray_ne hz.2.1.1), smul_smul,
    price_eq _ _ _ (ray_mul hz.2.1.1 hz.2.2.1)]
  simp only [Complex.real_smul, Complex.ofReal_mul]; ring

private theorem pair_integral (hi : IntegrableOn (bridgeCost a b c d) spanSet) (σ k) :
    IntegrableOn (pairCost a b c d k) (zone σ) ∧
      (∫ z in part (σ,k), bridgeCost a b c d z) = ∫ z in zone σ, pairCost a b c d k z := by
  obtain ⟨ih,eq⟩ := transfer (zone_open σ).measurableSet (fun _ ↦ jac_match k)
    (inj_match σ k) (hi.mono_set (part_sub (σ,k)))
  have e := (ae_restrict_mem (μ := volume) (zone_open σ).measurableSet).mono
    (fun _ ↦ pair_cost_eq (a := a) (b := b) (c := c) (d := d) k)
  exact ⟨ih.integrable.congr e, eq.trans (integral_congr_ae e)⟩

private theorem bridge_wall [SchAPI] [AlgAPI]
    (ha : PairPatch a c) (hb : PairPatch b d)
    (hi : IntegrableOn (bridgeCost a b c d) spanSet) :
    turnCost ^ 2 * (∫ z in spanSet, bridgeCost a b c d z) = 2 * wall a c b d := by
  have hm (i) : MeasurableSet (part i) :=
    (zone_open _).measurableSet.image_of_continuousOn_injOn
      (fun _ hx ↦ (jac_match _ hx).diff.continuousAt.continuousWithinAt) (inj_match ..)
  have hd : Pairwise (Disjoint on part) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hij (inject_match hx hy he.symm).1
  rw [← Measure.restrict_congr_set part_cover,
    integral_iUnion_fintype hm hd (fun i ↦ hi.mono_set (part_sub i)),
    Fintype.sum_prod_type, Finset.mul_sum]
  simp_rw [fun σ k ↦ (pair_integral hi σ k).2,
    fun σ ↦ via_cost ha hb σ (fun k ↦ (pair_integral hi σ k).1)]
  rw [Fintype.sum_bool, two_mul]

/-! ## Cone variables -/

open Spin

theorem hinge_cols (t n c m f) :
    hinge t (ofCols n c,ofCols m f) =
      (ofCols n (Real.cos t • c - Real.sin t • f),
       ofCols m (Real.sin t • c + Real.cos t • f)) := by
  have hp := Real.sin_sq_add_cos_sq (t/2)
  have hc : Real.cos t = Real.cos (t/2)^2 - Real.sin (t/2)^2 := by
    rw [sq, sq, ← Real.cos_add, add_halves]
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    rw [← Real.sin_two_mul]; ring_nf
  apply Prod.ext <;> apply asSpin_injective <;> funext i
  all_goals
    simp only [hinge, rot_y_fst, rot_y_snd, rot_x_fst, rot_x_snd,
      qa_arc, qb_arc, cis_zero, mul_one, neg_div, Real.cos_neg, Real.sin_neg]
    apply Complex.ext
    all_goals simp [asSpin_re, asSpin_im, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · rarith [hp * n i]
  · rarith
  · rarith [hp * m i]
  · rarith

def swing (R : ℝ) := 2 * Real.arctan R

def outLegs (n m c f : Col) : Pr := (ofCols n c,ofCols m f)

def shoot (z : Bridge) : ℝ × Pr :=
  (swing z.2.1, outLegs z.2.2.1 z.2.2.2 z.1.2 (mate z.2.1 z.1).2)

private theorem half_swing (R) :
    Real.cos (swing R / 2) ^ 2 = 1/(1+R^2) := by
  rw [swing, mul_div_cancel_left₀ _ (by norm_num), Real.cos_arctan, div_pow,
    one_pow, Real.sq_sqrt (by positivity)]

private theorem cos_swing (R) :
    Real.cos (swing R) = (1-R^2)/(1+R^2) := by
  have h := Real.cos_two_mul (swing R / 2)
  rw [show 2*(swing R / 2) = swing R by ring, half_swing] at h
  rw [h]; field_simp; ring

private theorem sin_swing (R) :
    Real.sin (swing R) = 2*R/(1+R^2) := by
  rw [swing, Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan,
    ← mul_div_assoc 2 R, div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt (by positivity)]

private theorem swung (n m) {R} (h : 0 < R) (x : ImPair) :
    hinge (swing R) (outLegs n m x.2 (mate R x).2) =
      outLegs n m x.1 (mate R x).1 := by
  rw [outLegs, hinge_cols, cos_swing, sin_swing, outLegs, mate]
  dsimp only
  congr 2 <;> funext i <;>
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] <;>
    field_simp <;> ring

private def costLen (R : ℝ) := -(R+R⁻¹)/2

private theorem mate_affine (R b c) :
    (mate R (b,c)).2 = costLen R • b + ((-R + R⁻¹)/2) • c := by
  dsimp only [mate, costLen]; module

private def spanPrice (z : Bridge) :=
  2 / (1 + z.2.1^2) * costLen z.2.1 ^ 2

private abbrev Deck := ℝ × Col × Col × Col

private theorem jac_shoot {z} (hz : z ∈ spanSet) : Jac shoot z (spanPrice z) := by
  rcases z with ⟨⟨b,c⟩,R,n,m⟩
  have h : 0 < R := hz.2.1
  have ja : Jac (fun z : Bridge ↦ ((z.2.1,z.1.2,z.2.2),z.1.1)) ((b,c),R,n,m) 1 := by
    apply Jac.iso
    · simp [Bridge, ImPair, Module.finrank_prod]
    · intros; simp only [pairing_prod]; ring
  have jb : Jac (fun z : Deck ↦ (swing z.1,z.2)) (R,c,n,m) (2 / (1 + R^2)) := by
    rw [← mul_one (2 / _)]
    refine Jac.prod ?_ (Jac.id _)
    have hd : HasDerivAt swing (2/(1+R^2)) R := by
      rw [div_eq_mul_inv]; exact (Real.hasDerivAt_arctan' R).const_mul 2
    exact (Jac.real hd).val (abs_of_pos (by positivity))
  let g (x : Deck × Col) := (mate x.1.1 (x.2,x.1.2.1)).2
  have gd : DifferentiableAt ℝ g ((R,c,n,m),b) := by
    dsimp only [g,mate]
    fun_prop (disch := exact h.ne')
  have jc : Jac (fun b ↦ g ((R,c,n,m),b)) b (costLen R ^ 2) := by
    simp only [g,mate_affine]
    exact ((Jac.smul _ _).add_const _).val (by simp [Col, V, sq_abs])
  have jd (z) : Jac (fun z : Deck × Col ↦
      (z.1.1,outLegs z.1.2.2.1 z.1.2.2.2 z.1.2.1 z.2)) z 1 := by
    apply Jac.iso
    · simp [Deck, Pr, Col, V, Module.finrank_prod]
    · intros; simp only [pairing_prod,outLegs,pair_cols]; ring
  exact ((ja.then_do (jb.skew gd jc)).then_do (jd _)).val
    (by rw [one_mul, mul_one])

def sectorSet : Set (ℝ × Pr) := Set.Ioo 0 π ×ˢ Set.univ

private theorem mate_bij {R} (h : 0 < R) (c) :
    Bijective (fun b ↦ (mate R (b,c)).2) := by
  simp only [mate_affine]
  let L := costLen R
  let x := ((-R+R⁻¹)/2) • c
  have hL : L ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
  refine ⟨fun _ _ he ↦ smul_right_injective _ hL (add_right_cancel he),
    fun y ↦ ⟨L⁻¹ • (y-x), ?_⟩⟩
  change L • _ + x = _
  rw [smul_smul, mul_inv_cancel₀ hL, one_smul, sub_add_cancel]

private theorem inj_shoot : Set.InjOn shoot spanSet := by
  rintro ⟨⟨b,c⟩,R,n,m⟩ hx ⟨⟨b',c'⟩,R',n',m'⟩ hy e
  simp only [shoot, swing, outLegs, Prod.mk.injEq] at e
  obtain ⟨he,h₁,h₂⟩ := e
  have hr : R = R' := by
    simpa using congrArg Real.tan (mul_left_cancel₀ (by norm_num) he)
  have hn : n = n' := by simpa using congrArg reCol h₁
  have hc : c = c' := by simpa using congrArg imCol h₁
  have hm : m = m' := by simpa using congrArg reCol h₂
  subst R' n' c' m'
  have hb := (mate_bij (show 0 < R from hx.2.1) c).1
    (show (mate R (b,c)).2 = (mate R (b',c)).2 from by simpa using congrArg imCol h₂)
  rw [hb]

private theorem shoot_image : shoot '' spanSet = sectorSet := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x,R,n,m⟩,hx,rfl⟩
    refine ⟨?_, trivial⟩
    have hr : 0 < Real.arctan R := Real.arctan_pos.mpr hx.2.1
    change 0 < 2*Real.arctan R ∧ 2*Real.arctan R < π
    exact ⟨by positivity, by rarith [Real.arctan_lt_pi_div_two R]⟩
  rintro ⟨t,C,D⟩ ⟨⟨ht,ht'⟩,_⟩
  change 0 < t at ht
  change t < π at ht'
  let R := Real.tan (t/2)
  have ht₂ : t/2 < π/2 := by rarith [ht']
  have hr : 0 < R := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ht₂
  obtain ⟨b,hb⟩ := (mate_bij hr (imCol C)).2 (imCol D)
  refine ⟨((b,imCol C),R,reCol C,reCol D), ⟨trivial,hr,trivial⟩, ?_⟩
  simp only [shoot, outLegs, hb, ofCols_reCol_imCol]
  rw [swing, Real.arctan_tan (by rarith [ht,ht']) ht₂]; ring_nf

def coneWeight (t : ℝ) : ℝ := 8/Real.sin t ^ 3 * Real.cos (t/2) ^ 8

def piece (f g : PairFn) (z : ℝ × Pr) :=
  coneWeight z.1 • (conj (g z.2) * f (hinge z.1 z.2))

private theorem span_price {z} (hz : z ∈ spanSet) :
    spanPrice z * coneWeight (swing z.2.1) = 1 / (2*z.2.1^5) := by
  have h : 0 < z.2.1 := hz.2.1
  rw [spanPrice, costLen, coneWeight, sin_swing,
    show Real.cos (swing z.2.1 / 2) ^ 8 = (_ ^2)^4 from (pow_mul _ 2 4),
    half_swing]
  field_simp
  ring

private def conePiece (a b c d) :=
  piece (projectCh (tensor a b)) (projectCh (tensor c d))

private theorem shoot_price {z} (hz : z ∈ spanSet) :
    spanPrice z • conePiece a b c d (shoot z) = bridgeCost a b c d z := by
  dsimp only [conePiece, shoot, piece]
  rw [projectCh_tensor, projectCh_tensor, smul_smul, span_price hz, swung _ _ hz.2.1]
  simp only [bridgeCost, tensor_apply, outLegs, bite, aligned, map_mul]
  congr 1
  ring

private theorem cone_wall [SchAPI] [AlgAPI]
    (ha : PairPatch a c) (hb : PairPatch b d)
    (hi : IntegrableOn (conePiece a b c d) sectorSet) :
    turnCost ^ 2 * (∫ z in sectorSet, conePiece a b c d z) = 2 * wall a c b d := by
  rw [← shoot_image] at hi ⊢
  obtain ⟨ih,eq⟩ := transfer span_open.measurableSet (fun _ ↦ jac_shoot) inj_shoot hi
  have e := (ae_restrict_mem (μ := volume) span_open.measurableSet).mono
    (fun _ ↦ shoot_price (a := a) (b := b) (c := c) (d := d))
  rw [eq, integral_congr_ae e]
  exact bridge_wall ha hb (ih.integrable.congr e)

/-! ## Localizing at the crossing -/

variable {f g : PairFn}

private structure Safe (f g : PairFn) : Prop where
  holds : ∃ (s t : Set Pr), Test s f ∧ Test t g ∧
    ∀ C ∈ s, ∀ D ∈ t, small C ≠ small D

private theorem patch_safe (h : Patch a b c d) :
    Safe (tensor a b) (tensor c d) :=
  ⟨_, _, h.ha.on_tsupport.tensor_mul h.hb.on_tsupport,
    h.hc.on_tsupport.tensor_mul h.hd.on_tsupport,
    fun _ hx _ hy ↦ small_ne (h.mk_good hx.1 hx.2 hy.1 hy.2)⟩

private theorem Safe.swap (h : Safe f g) : Safe (exchange f) g := by
  obtain ⟨s,t,hf,hg,hst⟩ := h.holds
  exact ⟨_,_,hf.pre Ortho.swap.equiv, hg, fun C hx D hy ↦ by
    rw [← small_swap C]; exact hst C.swap hx D hy⟩

private theorem Safe.sep (h : Safe f g) : Separated f g := by
  obtain ⟨s,t,hf,hg,hst⟩ := h.holds
  exact fun C D hC hD ↦ hst C (hf.sub (subset_tsupport _ hC)) D (hg.sub (subset_tsupport _ hD))

private theorem project_box {s} (hf : Test s f) :
    ∃ t : Set Pr, IsCompact t ∧ (∀ C ∉ t, projectCh f C = 0) ∧
      (∀ C ∈ t, ∃ D ∈ s, small C = small D) := by
  obtain ⟨k,hk,hμ⟩ := aeCompact_angles
  let p (x : Ang × Pr) := phases (-x.1) x.2
  have cp : Continuous p := continuous_phases.comp (continuous_fst.neg.prodMk continuous_snd)
  refine ⟨_, (hk.prod hf.compact).image cp, ?_, ?_⟩
  · intro C hC
    rw [projectCh, projectAs]
    apply integral_eq_zero_of_ae
    filter_upwards [hμ] with u hu
    change twist weights u f C = 0
    have h : f (phases u C) = 0 := by
      by_contra hh
      exact hC ⟨(u,phases u C), ⟨hu,subset_tsupport _ hh⟩, phases_neg_phases ..⟩
    rw [twist, h, mul_zero]
  · rintro _ ⟨⟨u,C⟩,hx,rfl⟩
    exact ⟨C,hf.sub hx.2,small_phases ..⟩

private theorem hinge_cont : Continuous (uncurry hinge) := by
  have a : Continuous (fun z : S3 × Pr ↦ (z.1.val,z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have b : Continuous (fun z : ℝ × Pr ↦ (z.1,(0:ℝ))) :=
    continuous_fst.prodMk continuous_const
  have c : Continuous (fun z : ℝ × Pr ↦ (-z.1,(0:ℝ))) :=
    continuous_fst.neg.prodMk continuous_const
  have cp d : Continuous (uncurry (rot d)) := by
    have h := ((bil_rotRaw d).contDiff (n := 1)).continuous.comp a
    exact h
  have x := (cp false).comp ((continuous_arc.comp b).prodMk continuous_snd)
  have y := (cp true).comp ((continuous_arc.comp c).prodMk x)
  exact y

variable [SchAPI]

private theorem Safe.sec (h : Safe f g) :
    IntegrableOn (piece (projectCh f) (projectCh g)) sectorSet := by
  obtain ⟨s,t,hf,hg,hst⟩ := h.holds
  obtain ⟨A,hA,ha,hsa⟩ := project_box hf
  obtain ⟨B,hB,hb,hsb⟩ := project_box hg
  let K := (Set.Icc 0 π ×ˢ B) ∩ uncurry hinge ⁻¹' A
  have ck : IsCompact K :=
    (isCompact_Icc.prod hB).inter_right (hA.isClosed.preimage hinge_cont)
  have gap (z) (hz : z ∈ K) : z.1 ∈ Set.Ioo 0 π := by
    obtain ⟨C,hC,e₁⟩ := hsa (hinge z.1 z.2) hz.2
    obtain ⟨D,hD,e₂⟩ := hsb z.2 hz.1.2
    have ne : small (hinge z.1 z.2) ≠ small z.2 := by rw [e₁,e₂]; exact hst _ hC _ hD
    exact ⟨hz.1.1.1.lt_of_ne (fun he ↦ ne (by simp [← he, hinge])),
      hz.1.1.2.lt_of_ne (fun he ↦ ne (by simp [he,hinge_pi]))⟩
  have hc : ContinuousOn (piece (projectCh f) (projectCh g)) K := by
    have cf := (rapid_projectCh hf.rapid).continuous
    have cg := (rapid_projectCh hg.rapid).continuous
    intro z hz
    have hs : Real.sin z.1 ≠ 0 := (Real.sin_pos_of_mem_Ioo (gap z hz)).ne'
    have cw : ContinuousAt (fun y : ℝ × Pr ↦ coneWeight y.1) z := by
      unfold coneWeight
      fun_prop (disch := exact pow_ne_zero _ hs)
    exact (cw.smul (((cg.comp continuous_snd).star.mul
      (cf.comp hinge_cont)).continuousAt)).continuousWithinAt
  refine (hc.integrableOn_compact ck).of_forall_sdiff_eq_zero
    (measurableSet_Ioo.prod MeasurableSet.univ) ?_
  intro z hz
  rw [piece]
  by_cases hm : z.2 ∈ B
  · have hn : hinge z.1 z.2 ∉ A :=
      fun h ↦ hz.2 ⟨⟨Set.Ioo_subset_Icc_self hz.1.1, hm⟩,h⟩
    rw [ha _ hn, mul_zero, smul_zero]
  · rw [hb _ hm, map_zero, zero_mul, smul_zero]

omit [SchAPI] in
private theorem piece_open (f g) :
    piece (project f) (projectCh g) =
      (2⁻¹:ℂ) • (piece (projectCh f) (projectCh g) +
        piece (projectCh (exchange f)) (projectCh g)) := by
  funext z
  simp only [piece, project, symmetrize, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Complex.real_smul]
  rw [projectCh_exchange]
  ring

private theorem form_piece (h : Safe f g) :
    form coneOp f g = 2⁻¹ *
      ((∫ z in sectorSet, piece (projectCh f) (projectCh g) z) +
       ∫ z in sectorSet, piece (projectCh (exchange f)) (projectCh g) z) := by
  have hi : IntegrableOn (piece (project f) (projectCh g)) sectorSet := by
    rw [piece_open]
    exact (h.sec.add h.swap.sec).integrable.smul _
  have eq : leafDensity (project f) (projectCh g) =
      fun t ↦ ∫ C in Set.univ, piece (project f) (projectCh g) (t,C) := by
    funext t
    simp only [piece, setIntegral_univ, integral_smul, leafDensity, leaf, coneWeight, smul_smul]
    rfl
  have ii : IntervalIntegrable (leafDensity (project f) (projectCh g)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le, eq]
    exact int_left hi
  obtain ⟨s,t,hf,hg,_⟩ := h.holds
  rw [form_cone hf.rapid hg.rapid h.sep ii, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, eq, ← fubini hi, piece_open, ← sectorSet]
  simp only [Pi.smul_apply, Pi.add_apply]
  rw [integral_smul,
    integral_add h.sec.integrable h.swap.sec.integrable, smul_eq_mul]

/-- On the good patches the wall term is a universal multiple of the
quartic from the cone operator. -/
theorem comparison [AlgAPI] (h : Patch a b c d) :
    wallTerm a b c d = turnCost ^ 2 * form coneOp (tensor a b) (tensor c d) := by
  have s := patch_safe h
  have t : Safe (tensor b a) (tensor c d) := by rw [← exchange_tensor]; exact s.swap
  rw [form_piece s, exchange_tensor, wallTerm]
  change _ = _ * (2⁻¹ * ((∫ z in sectorSet, conePiece a b c d z) +
    ∫ z in sectorSet, conePiece b a c d z))
  rw [mul_left_comm _ (2⁻¹), mul_add (turnCost ^ 2),
    cone_wall h.pair13 h.pair24 s.sec, cone_wall h.pair23 h.pair14 t.sec]
  ring

end Conic
end

section

open Matrix MeasureTheory Spec
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise CartVolume
open scoped FastComplex

/-! ## Putting the comparisons together -/

variable [SchAPI]

theorem cone_pair : IsPairOp coneOp := admissible_cone.pair

variable [MainAPI] [SecNorm] {K : PairOp}

section
variable [DistAPI] [AlgAPI] [BulkAPI]

open Axis

omit [SchAPI] [MainAPI] [SecNorm] [DistAPI] [BulkAPI] in
private theorem diff_eq (φ) :
    totalDiff φ = bulkTerm φ - ∑ s, axis s (φ ∘ quadFlips s) := by
  simp only [totalDiff, Axis.diff, Finset.sum_sub_distrib]
  rfl

/-- Bulk and wall decomposition gives the kernel on the good region.
The axis comparison uses the operator symmetries; then the Ward
identities extend the conclusion up to forward support. -/
private theorem support (h : IsPairOp K) (hr : Represents K actualB) :
    ∃ a b : ℂ, SameOn forwardᶜ (kernel (K - a • mainOp - b • coneOp)) 0 := by
  obtain ⟨cb,cw,actual⟩ := BulkAPI.decomp
  let a := cb / pref
  let b := cw * Conic.turnCost ^ 2 - a
  have m := MainAPI.pair_mainOp.op_smul a
  have c := cone_pair.op_smul b
  let L := K - a • mainOp - b • coneOp
  have hl : IsPairOp L := (h.op_sub m).op_sub c
  refine ⟨a,b,hl.wardSym.support (kernel_zero hl (c := cb) ?_)⟩
  suffices SameOn good (kernel L) (cb • totalDiff) from this
  refine (hl.kernel_obs.distOn _).ext_tile (dist_totalDiff.op_smul cb) isOpen_good ?_
  intro v w x y hv hw hx hy hs hn
  have patch : Patch v w x y := ⟨hv,hw,hx,hy,hs,hn⟩
  have hf := rapid_tensor hv.rapid hw.rapid
  have hg := rapid_tensor hx.rapid hy.rapid
  rw [hl.kernel_tile hf]
  unfold L
  rw [form_sub (h.op_sub m).toCRapOp c.toCRapOp hf hg,
    form_sub h.toCRapOp m.toCRapOp hf hg, form_smul, form_smul,
    ← quartic, ← hr hv.rapid hw.rapid hx.rapid hy.rapid,
    actual patch, Conic.comparison patch,
    sub_eq_iff_eq_add.mp (axis_formula patch.test hf hg),
    Pi.smul_apply, smul_eq_mul, diff_eq]
  rw [mul_add a, ← mul_assoc a pref, show a * pref = cb from div_mul_cancel₀ _ pref_ne]
  unfold b
  ring

end

/-! ## Calibration fixes both coefficients; reality -/

omit [SecNorm] in
theorem real_part (hh : Hermitian K) (q : ℝ) (d : ℂ)
    (eq : ∀ ⦃f⦄, Rapid f → K f = (q:ℂ) • mainOp f + d • project f)
    {f g} (hf : Rapid f) (hg : Rapid g) :
    form K f g = form (pairFormula q d.re) f g := by
  have exp (z : ℂ) {a b} (ha : Rapid a) (hb : Rapid b) :
      form ((q:ℂ) • mainOp + z • project) a b =
        q * form mainOp a b + z * form project a b := by
    rw [form_add (MainAPI.pair_mainOp.op_smul _).toCRapOp
      (isPairOp_project.op_smul _).toCRapOp ha hb, form_smul, form_smul]
  have both {a b} (ha : Rapid a) (hb : Rapid b) :
      form K a b = q * form mainOp a b + d * form project a b := by
    rw [← exp d ha hb, form, eq ha]; rfl
  rw [pairFormula, exp _ hf hg,
    show form K f g = (form K f g + conj (form K g f))/2 by rw [hh hf hg]; ring,
    both hf hg, both hg hf, map_add, map_mul, map_mul, Complex.conj_ofReal,
    ← MainAPI.herm_mainOp hf hg, ← hermitian_project hf hg, Complex.re_eq_add_conj]
  ring

variable [OptNorm] [ProbeAPI] [OscAPI]

omit [MainAPI] in
private theorem calibrated (hr : Represents K actualB) :
    IsCalibrated (quartic K) qOpt := by
  have e : probeEval actualB = probeEval (quartic K) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
      hr (Packet.state_high ..).rapid (Packet.state_low ..).rapid
        (Packet.state_high ..).rapid (Packet.state_low ..).rapid
  have h := ProbeAPI.calibrated
  unfold IsCalibrated ProbeLimit at *
  rwa [e] at h

variable [DistAPI] [AlgAPI] [BulkAPI] [Ward.BulkTheory]
    [KernelAPI] [ForwardAPI] [PacketAPI] [Pack.Bessel.Theory]

public theorem quartet_nonempty : Nonempty Quartet := by
  obtain ⟨L,r,h,hh⟩ := KernelAPI.represents Ward.BulkTheory.quartic
  obtain ⟨a,b,hs⟩ := support h r
  obtain ⟨_,_,d,eq⟩ := ForwardAPI.conclude h MainAPI.pair_mainOp cone_pair
    (calibrated r) Cal.main Cal.cone hs
  exact ⟨⟨d.re, fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
    (r h₁ h₂ h₃ h₄).trans (real_part hh qOpt d eq (rapid_tensor h₁ h₂) (rapid_tensor h₃ h₄))⟩⟩

/-- Exact operator formula for the AdS quartic.
Combines the diamond, kernel and calibration results. -/
@[expose, instance_reducible] public def quartet : Quartet := Classical.choice quartet_nonempty

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.quartet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
