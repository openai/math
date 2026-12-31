module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Top
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

/-!
# Energies and spatial differentiation

Common core for two sides of the exterior correction estimate:
`Torus` (propagation) and `Allocate` (nonlinear estimates).

We use the spacetime first jet, sliced and then differentiated
spatially, for measuring higher energies. Supports, shapes
suitable for tiling, energy operations, and pointwise estimates.
At the end, notation for the systems prolonging the wave equation
to spatial derivative tensors (`nabN`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open scoped Price
open Robust Wave Set Filter MeasureTheory Torus
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set (X 3)} {k n : ℕ}

/-! ## Energy -/

@[expose] public section

def Supported {F : Type} [Zero F] (D : Set (X 3)) (u : X 4 → F) : Prop :=
  ∀ x, X.tail x ∉ D → u x = 0

/-- Spacetime first jet. -/
abbrev J (u : X 4 → E) := jet u (pd 0 u)

/-- Spatial derivatives of spacetime jet. -/
abbrev beam (u : X 4 → E) (t : ℝ) (w : List (Fin 3)) :=
  pds w (slice (J u) t)

/-- Size of one component. -/
def bill (u : X 4 → E) (t : ℝ) (w : List (Fin 3)) : ℝ :=
  n2 (beam u t w)

/-- L² energy bound M, with derivatives charged at scale S. -/
def Energy (k : ℕ) (S : ℝ) (u : X 4 → E) (t M : ℝ) : Prop :=
  ∀ w : List (Fin 3), w.length ≤ k → bill u t w ≤ M * S ^ w.length

/-- Regularity throughout a slice. -/
abbrev Across (k : ℕ) (u : X 4 → E) (t : ℝ) :=
  ∀ x, CAt k u (X.cons t x)

/-- Support and slice regularity sufficient for order k energy. -/
structure AtSlice (D : Set (X 3)) (k : ℕ) (u : X 4 → E) (t : ℝ) : Prop where
  reg : Across (k+1) u t
  supp : Supported D u

end

/-! ### Jet calculus -/

public section
open Extensions

lemma Supported.germ {F : Type} [Zero F] {u : X 4 → F} (h : Supported D u)
    (hd : IsClosed D) {x : X 4} (hx : X.tail x ∉ D) :
    u =ᶠ[𝓝 x] 0 :=
  (X.continuous_tail.continuousAt.eventually (hd.isOpen_compl.mem_nhds hx)).mono h

omit [NormedSpace ℝ E] in
lemma Supported.slice {u : X 4 → E} (h : Supported D u) (t : ℝ) :
    Function.support (slice u t) ⊆ D := by
  intro x hx
  by_contra he
  exact hx (h (X.cons t x) (by simpa using he))

lemma Supported.pds {u : X 4 → E} (h : Supported D u) (hd : IsClosed D)
    (w : List (Fin 4)) : Supported D (pds w u) :=
  fun _ hx => (pds_congr w (h.germ hd hx)).trans (pds_zero _)

lemma Supported.smul {u : X 4 → E} (h : Supported D u) (c : ℝ) :
    Supported D (c • u) := by
  intro x hx
  rw [Pi.smul_apply, h x hx, smul_zero]

lemma J_germ {u v : X 4 → E} {x : X 4} (h : u =ᶠ[𝓝 x] v) :
    J u =ᶠ[𝓝 x] J v :=
  h.eventually_nhds.mono fun _ hy => jet_congr hy (pd_congr 0 hy)

section
variable (u : X 4 → E) (c t : ℝ) (w : List (Fin 3))

lemma J_smul : J (c • u) = c • J u := by
  funext x i
  match i with
  | none => rfl
  | some i =>
    rw [Pi.smul_apply, Pi.smul_apply, J, J, jet_pd, jet_pd, pd_const_real_smul]
    rfl

lemma slice_smul {F : Type} [SMul ℝ F] (u : X 4 → F) :
    slice (c • u) t = c • slice u t := rfl

lemma ydata_smul : ydata (c • u) t = c • ydata u t := by
  rw [ydata, pd_const_real_smul]
  rfl

lemma beam_smul : beam (c • u) t w = c • beam u t w := by
  rw [beam, J_smul, slice_smul, pds_const_real_smul]

lemma bill_smul : bill (c • u) t w = ‖c‖ * bill u t w := by
  rw [bill, beam_smul]
  exact norm2_smul _

end

lemma J_zero : J (0 : X 4 → E) = 0 := by simpa using J_smul (0 : X 4 → E) 0

lemma beam_zero (t : ℝ) (w : List (Fin 3)) : beam (0 : X 4 → E) t w = 0 := by
  simpa using beam_smul (0 : X 4 → E) 0 t w

section
variable {u v : X 4 → E} {x : X 4} {l : ℕ∞}

lemma cAt_J (h : CAt (l+1) u x) : CAt l (J u) x := h.jet (h.pd 0 le_rfl)

lemma J_some (u : X 4 → E) (i : Fin 4) : (fun x => J u x (some i)) = pd i u :=
  funext fun x => jet_pd u x i

lemma Supported.J (h : Supported D u) (hd : IsClosed D) : Supported D (J u) := by
  intro x hx
  rw [(J_germ (h.germ hd hx)).eq_of_nhds, J_zero]; rfl

lemma J_add (hu : CAt 1 u x) (hv : CAt 1 v x) : J (u+v) x = J u x + J v x :=
  (jet_congr EventuallyEq.rfl (pd_add 0 hu.diff1 hv.diff1)).trans (jet_add hu hv ..)

lemma J_sub (hu : CAt 1 u x) (hv : CAt 1 v x) : J (u-v) x = J u x - J v x := by
  rw [eq_sub_iff_add_eq, ← J_add (u := u - v) (hu.sub hv) hv, sub_add_cancel]

lemma J_pds (w : List (Fin 4)) (h : CAt (w.length+1) u x) :
    J (pds w u) x = pds w (J u) x := by
  funext i
  rw [← pds_apply w (cAt_J h) i]
  match i with
  | none => rfl
  | some i =>
    rw [J_some, J, jet_pd]
    change pds (i :: w) u x = pds w (pds [i] u) x
    rw [← pds_append]
    exact pds_perm (show ([i] ++ w).Perm _ from List.perm_append_comm) (by simpa using h)

end

lemma beam_congr {u v : X 4 → E} {t : ℝ} {x : X 3} (h : u =ᶠ[𝓝 (X.cons t x)] v)
    (w : List (Fin 3)) : beam u t w x = beam v t w x :=
  pds_congr w ((J_germ h).comp_tendsto (continuousAt_const.xcons continuousAt_id))

lemma Supported.beam {u : X 4 → E} (h : Supported D u) (hd : IsClosed D)
    (t : ℝ) (w : List (Fin 3)) {x : X 3} (hx : x ∉ D) : beam u t w x = 0 := by
  rw [beam_congr (h.germ hd (by simpa using hx)) w, beam_zero]; rfl

end

/-! ### Translation -/

@[expose] public def slide {F : Type} (z : X 4) (u : X 4 → F) (x : X 4) : F := u (x + z)

public lemma slice_slide {F : Type} (s t : ℝ) (u : X 4 → F) :
    slice (slide (X.cons s 0) u) t = slice u (t+s) := by
  funext x
  exact congrArg u (by ext i; cases i using Fin.cases <;> simp)

public lemma pd_slide (z : X 4) (u : X 4 → E) (i : Fin 4) :
    pd i (slide z u) = slide z (pd i u) :=
  pd_comp_add_right ..

public lemma pds_slide (z : X 4) (u : X 4 → E) (w : List (Fin 4)) :
    pds w (slide z u) = slide z (pds w u) :=
  pds_comp_add_right ..

public lemma J_slide (z : X 4) (u : X 4 → E) :
    J (slide z u) = slide z (J u) := by
  funext x i
  unfold J
  cases i with
  | none => rfl
  | some i =>
    change _ = jet _ _ _ _
    rw [jet_pd, jet_pd, pd_slide]
    rfl

/-! ### L² norms on compact sets -/

omit [NormedSpace ℝ E] in
public lemma n2_region {f : X 3 → E} (h : ∀ x, x ∉ D → f x = 0)
    (hd : MeasurableSet D) :
    n2 f = norm2 (volume.restrict D) f := by
  rw [← norm2_indicator hd]
  rw [indicator_eq_self.mpr (Function.support_subset_iff'.mpr h)]

omit [NormedSpace ℝ E] in
public lemma n2_components {F : Type} [NormedAddCommGroup F]
    {μ : Measure (X 3)} {f : X 3 → E} {ι : Type} [Fintype ι] (g : ι → X 3 → F)
    (hl : ∀ i, MemLp (g i) 2 μ)
    {C : ℝ} (hC : ∀ i, norm2 μ (g i) ≤ C)
    (h : ∀ x, ‖f x‖ ≤ ∑ i, ‖g i x‖) :
    norm2 μ f ≤ Fintype.card ι * C := by
  refine (norm2_mono_real (memLp_finsetSum _ fun i _ => (hl i).norm) h).trans ?_
  refine (norm2_sum_le' fun i _ => (hl i).norm).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ C
    (fun i _ => (norm2_norm (f := g i)).le.trans (hC i))

section
variable {f : X 3 → E}

public lemma pds_support (hd : CylDomain D) (hf : Function.support f ⊆ D) (w : List (Fin 3)) :
    Function.support (pds w f) ⊆ D := by
  intro x hx
  by_contra he
  have hz : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hd.compact.isClosed.isOpen_compl.mem_nhds he] with y hy
    exact not_not.mp (fun hh => hy (hf hh))
  exact hx ((pds_congr w hz).trans (pds_zero _))

end

/-! ### Slice calculus -/

section
variable {u v : X 4 → E} {t s M M' : ℝ} {w : List (Fin 3)}

namespace Across

public lemma lower (h : Across k u t) (hle : n ≤ k) : Across n u t :=
  fun x => (h x).lower (by exact_mod_cast hle)

public lemma cont (h : Across k u t) : ContDiff ℝ k (slice u t) :=
  contDiff_iff_contDiffAt.mpr fun x => cAt_slice (h x)

variable (h : Across (k+1) u t)
include h

public lemma pd_reg (i : Fin 4) : Across k (pd i u) t :=
  fun x => (h x).pd i (by simp)

public lemma Jreg : Across k (J u) t :=
  fun x => cAt_J ((h x).lower (by simp))

lemma beam_reg (hw : w.length ≤ k) (x : X 3) :
    CAt w.length (slice (J u) t) x :=
  cAt_slice (h.Jreg.lower hw x)

public lemma beam_cont (hw : w.length ≤ k) : Continuous (beam u t w) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((h.beam_reg hw x).pds w (l := 0) (by simp)).continuousAt

lemma proj (hw : w.length ≤ k) (i : Option (Fin 4)) :
    (fun x => beam u t w x i) = pds w (fun x => slice (J u) t x i) :=
  funext fun x => (pds_apply w (h.beam_reg hw x) i).symm

public lemma none_proj (hw : w.length ≤ k) :
    (fun x => beam u t w x none) = pds w (slice u t) :=
  h.proj hw none

public lemma time_proj (hw : w.length ≤ k) :
    (fun x => beam u t w x (some 0)) = pds w (slice (pd 0 u) t) :=
  h.proj hw (some 0)

public lemma space_proj (hw : w.length ≤ k) (i : Fin 3) :
    (fun x => beam u t w x (some i.succ)) = pds (w ++ [i]) (slice u t) := by
  rw [h.proj hw, pds_append]
  refine congrArg (pds w) (funext fun x => ?_)
  simpa [slice, J] using! (pds_slice [i] ((h x).lower (by simp))).symm

/-- Probe bounds control all spatial derivatives of the data. -/
public lemma bounds {μ : Measure (X 3)} {r : ℝ}
    (hl : ∀ w : List (Fin 3), w.length ≤ k → MemLp (beam u t w) 2 μ)
    (hr : ∀ w : List (Fin 3), w.length ≤ k → norm2 μ (beam u t w) ≤ r) :
    (∀ w : List (Fin 3), w.length ≤ k+1 → norm2 μ (pds w (slice u t)) ≤ r) ∧
    (∀ w : List (Fin 3), w.length ≤ k → norm2 μ (pds w (slice (pd 0 u) t)) ≤ r) := by
  have b (w : List (Fin 3)) (hw : w.length ≤ k) (i : Option (Fin 4)) :
      norm2 μ (fun x => beam u t w x i) ≤ r :=
    (norm2_mono (hl w hw) fun _ => norm_le_pi_norm _ _).trans (hr w hw)
  constructor
  · intro w hw
    induction w using List.reverseRecOn with
    | nil =>
      rw [← h.none_proj (by simp)]
      exact b _ (by simp) _
    | append_singleton w i =>
      have hm : w.length ≤ k := by simpa using hw
      rw [← h.space_proj hm]
      exact b _ hm _
  · intro w hw
    rw [← h.time_proj hw]
    exact b _ hw _

public lemma beam_to (hw : w.length ≤ k) :
    beam u t w = slice (pds (w.map Fin.succ) (J u)) t :=
  funext fun x => pds_slice w (h.Jreg.lower hw x)

public lemma beam_comm (hw : w.length ≤ k) :
    beam u t w = slice (J (pds (w.map Fin.succ) u)) t := by
  rw [h.beam_to hw]
  exact funext fun x => (J_pds _ ((h x).lower (by simp [hw]))).symm

lemma beam_sub (g : Across (k+1) v t) (hw : w.length ≤ k) :
    beam (u-v) t w = beam u t w - beam v t w := by
  rw [beam, show slice (J (u-v)) t = slice (J u) t - slice (J v) t from
    funext fun x => J_sub ((h x).lower (by simp)) ((g x).lower (by simp))]
  exact funext fun x => pds_sub w (h.beam_reg hw x) (g.beam_reg hw x)

end Across

public section

namespace AtSlice

lemma lower (h : AtSlice D k u t) (hn : n ≤ k) : AtSlice D n u t :=
  ⟨h.reg.lower (by omega), h.supp⟩

lemma beam_lp (h : AtSlice D k u t) (hd : CylDomain D) (hw : w.length ≤ k) :
    MemLp (beam u t w) 2 volume :=
  (h.reg.beam_cont hw).memLp_of_hasCompactSupport <| .of_support_subset_isCompact hd.compact
    (Function.support_subset_iff'.mpr fun _ => h.supp.beam hd.compact.isClosed t w)

lemma sliced (h : AtSlice D k u t) (hd : CylDomain D) : n2 (slice u t) ≤ bill u t [] :=
  norm2_mono (h.beam_lp hd (by simp)) fun x => norm_le_pi_norm (slice (J u) t x) none

end AtSlice

/-! ### Energy operations -/

namespace Energy

lemma low (h : Energy k s u t M) : bill u t [] ≤ M := by simpa using h [] (by simp)
lemma nonneg (h : Energy k s u t M) : 0 ≤ M := (norm2_nonneg ..).trans h.low

lemma lower (h : Energy k s u t M) (hn : n ≤ k) : Energy n s u t M :=
  fun w hw => h w (hw.trans hn)

lemma mono (h : Energy k s u t M) (hs : 0 ≤ s) (hle : M ≤ M') : Energy k s u t M' :=
  fun w hw => (h w hw).trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hs _))

lemma rescale {r : ℝ} (hM : 0 < M) :
    Energy k s (M⁻¹ • u) t r ↔ Energy k s u t (M*r) := by
  simp only [Energy, bill_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM, mul_assoc]

lemma sub (h : Energy k s u t M) (g : Energy k s v t M')
    (hu : AtSlice D k u t) (hv : AtSlice D k v t) (hd : CylDomain D) :
    Energy k s (u-v) t (M+M') := by
  intro w hw
  rw [bill, hu.reg.beam_sub hv.reg hw, add_mul]
  exact (norm2_sub_le (hu.beam_lp hd hw) (hv.beam_lp hd hw)).trans
    (add_le_add (h w hw) (g w hw))

lemma slide (r : ℝ) :
    Energy k s (Correct.slide (X.cons r 0) u) t M ↔ Energy k s u (t+r) M := by
  simp only [Energy, bill, beam, J_slide, slice_slide]

end Energy

end
end

public lemma finite_energy {I : Set ℝ} (hi : IsCompact I) {u : X 4 → E}
    (hd : CylDomain D) (hu : ∀ t ∈ I, AtSlice D k u t) {s : ℝ} (hs : 1 ≤ s) :
    ∃ M > 0, ∀ t ∈ I, Energy k s u t M := by
  suffices ∀ᶠ M in atTop, ∀ w ∈ hWords 3 k, ∀ t ∈ I, bill u t w ≤ M * s ^ w.length by
    obtain ⟨M, hm, h⟩ := ((eventually_gt_atTop 0).and this).exists
    exact ⟨M, hm, fun t ht _ hw => h _ (mem_hWords.mpr hw) t ht⟩
  rw [eventually_all_finset]
  intro w hw
  rw [mem_hWords] at hw
  have hc : ContinuousOn (fun z => slice (pds (w.map Fin.succ) (J u)) z.1 z.2) (I ×ˢ D) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have hj := ((hu t ht).reg.Jreg x).pds (w.map Fin.succ) (l := 0) (by simpa using hw)
    exact (hj.continuousAt.comp_of_eq X.continuous_cons.continuousAt rfl).continuousWithinAt
  obtain ⟨C, hC⟩ := (hi.prod hd.compact).exists_bound_of_continuousOn hc
  filter_upwards [eventually_ge_atTop (norm2 (volume.restrict D) (fun _ => C))] with M hM t ht
  refine le_trans ?_ (hM.trans
    (le_mul_of_one_le_right ((norm2_nonneg ..).trans hM) (one_le_pow₀ hs)))
  rw [bill, n2_region (fun _ => (hu t ht).supp.beam hd.compact.isClosed _ _)
    hd.compact.measurableSet, (hu t ht).reg.beam_to hw]
  exact norm2_mono_ae (memLp_compact hd.compact continuousOn_const)
    ((ae_restrict_mem hd.compact.measurableSet).mono fun x hx =>
      (hC (t, x) ⟨ht, hx⟩).trans (le_abs_self _))

/-! ## Comparing with torus Sobolev norms -/

@[expose] public def cubeVol : Measure (X 3) := volume.restrict (cube 3)

lemma cubeVol_eq : cubeVol = volIn (cube 3) := by
  rw [volIn, interior_cube]
  exact Measure.restrict_congr_set (cube_ae_ball _)

omit [NormedSpace ℝ E] in
public lemma cube_eq {f g : X 3 → E} (hd : CylDomain D) (he : EqOn f g (cube 3))
    (hz : ∀ x, x ∉ D → g x = 0) : norm2 cubeVol f = n2 g := by
  rw [n2_region (D := cube 3) (fun x hx => hz x (fun h => hx (interior_subset (hd.cube h))))
    (measurableSet_cube _)]
  exact norm2_congr_ae ((ae_restrict_mem (measurableSet_cube _)).mono he)

section
variable [FiniteDimensional ℝ E] {f : X 3 → E}

public lemma has_torus (hf : Per f) (hc : ContDiff ℝ n f) : Has n f := by
  have e (r : ℝ) : slice (f ∘ X.tail) r = f := funext fun x => by simp [slice]
  rw [← e 0]
  exact (hPath_slice (fun _ _ => (hc.comp X.contDiff_tail).contDiffAt)
    (fun r _ => by rw [e]; exact hf)).has _ (mem_univ _)

lemma cube_pds (hf : Has n f) (hc : ContDiff ℝ n f)
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    norm2 cubeVol (pds w f) = lpNorm (wpds (cube 3) w f) 2 (volIn (cube 3)) := by
  have h := (hf.hOn (isBounded_cube 3)).mem
  rw [← h.pds_eq hw (fun _ _ => hc.contDiffAt.of_le (by exact_mod_cast hw)),
    cubeVol_eq, norm2_eq_lpNorm (h.lp_wpds hw).aestronglyMeasurable]

variable (E) in
public lemma hnorm_in (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X 3 → E}, Has n f → ContDiff ℝ n f →
      ∀ {r : ℝ}, (∀ w : List (Fin 3), w.length ≤ n → norm2 cubeVol (pds w f) ≤ r) →
        hnorm n f ≤ C * r := by
  refine ⟨writeCost 3 n * Real.sqrt (hWords 3 n).card,
    mul_nonneg (writeCost_nonneg ..) (Real.sqrt_nonneg _), ?_⟩
  intro f hf hc r hr
  rw [mul_assoc]
  refine hf.hnorm_le.trans (mul_le_mul_of_nonneg_left ?_ (writeCost_nonneg ..))
  exact hNorm_bound _ _ _ fun w hw => (cube_pds hf hc w hw).ge.trans (hr w hw)

variable (E) in
public lemma hnorm_out (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X 3 → E}, Has n f → ContDiff ℝ n f →
      ∀ w : List (Fin 3), w.length ≤ n → norm2 cubeVol (pds w f) ≤ C * hnorm n f := by
  obtain ⟨R, hR⟩ := (isBounded_cube 3).subset_closedBall 0
  refine ⟨Module.finrank ℝ E * readCost 3 n R,
    mul_nonneg (by positivity) (readCost_nonneg ..), ?_⟩
  intro f hf hc w hw
  rw [cube_pds hf hc w hw]
  exact (lpNorm_wpds_le _ _ hw).trans (hf.bd.hNorm_le hR)

/-! ### Sobolev embedding after tiling -/

variable (E) in
lemma bd_torus (hd : CylDomain D) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X 3 → E}, Function.support f ⊆ D → ContDiff ℝ n f →
      ∀ {r : ℝ}, (∀ w : List (Fin 3), w.length ≤ n → n2 (pds w f) ≤ r) →
        Bd n (roll f) (C*r) := by
  obtain ⟨C, hC, h⟩ := hnorm_in E n
  refine ⟨C, hC, ?_⟩
  intro f hf hc r hr
  have hs : HasCompactSupport f := .of_support_subset_isCompact hd.compact hf
  have hd' := contDiff_roll hs hc
  have hr' := has_torus (per_roll f) hd'
  refine hr'.bd.mono (h hr' hd' ?_)
  intro w hw
  rw [pds_roll hs _ (hc.of_le (by exact_mod_cast hw))]
  have hs := pds_support hd hf w
  have hp := hs.trans (hd.cube.trans interior_subset)
  rw [cube_eq hd (roll_eqOn_cube hp) (fun _ hx => not_not.mp fun hh => hx (hs hh))]
  exact hr w hw

variable (E) in
public lemma embed_sup (hd : CylDomain D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X 3 → E}, Function.support f ⊆ D → ContDiff ℝ 2 f →
      ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
        (∀ w : List (Fin 3), w.length ≤ 1 → n2 (pds w f) ≤ r) →
        (∀ w : List (Fin 3), w.length ≤ 2 → n2 (pds w f) ≤ r*s) →
          ∀ x, ‖f x‖ ≤ C*r*s^(0.6 : ℝ) := by
  obtain ⟨a, ha, h₁⟩ := bd_torus E hd 1
  obtain ⟨b, hb, h₂⟩ := bd_torus E hd 2
  let t : ℝ := (1 - 0.6) * ((1 : ℕ) : ℝ) + 0.6 * ((2 : ℕ) : ℝ)
  have ht := embedCost_nonneg 3 0 t
  refine ⟨embedCost 3 0 t * a^(1 - (0.6 : ℝ)) * b^(0.6 : ℝ), by positivity, ?_⟩
  intro f hf hc r s hr hs h1 h2 x
  by_cases hz : f x = 0
  · rw [hz, norm_zero]; positivity
  have hp := hf.trans (hd.cube.trans interior_subset)
  rw [← roll_eqOn_cube hp (hp hz)]
  refine ((Bd.interp (θ := 0.6) (h₁ hf (hc.of_le (by norm_num)) h1)
    (h₂ hf hc h2) (by norm_num) (by norm_num)).eval (by norm_num) x).trans ?_
  change embedCost 3 0 t * _ ≤ _
  price +logs only [hr, hs, ha, hb, ht]

end

/-! ### Pointwise estimate via order one energy -/

variable (E) in
public lemma point_energy [FiniteDimensional ℝ E] (hd : CylDomain D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t M : ℝ} {u : X 4 → E},
      1 ≤ s → AtSlice D 1 u t → Energy 1 s u t M →
        ∀ x, ‖u (X.cons t x)‖ ≤ C*M*s^(0.6 : ℝ) := by
  obtain ⟨C, hC, h⟩ := embed_sup E hd
  refine ⟨C, hC, ?_⟩
  intro s t M u hs hu he
  have hb (n : ℕ) (hn : n ≤ 1) (w : List (Fin 3)) (hw : w.length ≤ n+1) :
      n2 (pds w (slice u t)) ≤ M*s^n :=
    ((hu.lower hn).reg.bounds (fun _ hi => hu.beam_lp hd (hi.trans hn))
      (fun _ hi => (he _ (hi.trans hn)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hi) he.nonneg))).1 w hw
  exact h (hu.supp.slice _) hu.reg.cont he.nonneg (by price)
    (by simpa using hb 0 (by decide)) (by simpa using hb 1 le_rfl)

/-! ## Wave residual after spatial differentiation -/

variable {ι : Type} [Fintype ι]

@[expose] public section

def err (A : LinearEq ι) (u : X 4 → ι → ℝ) : X 4 → ι → ℝ :=
  fun x => (A x).lhs u x

def nab (u : X 4 → ι → ℝ) : X 4 → (Fin 3 × ι) → ℝ :=
  fun x i => pd i.1.succ u x i.2

/-- Tensor of d spatial derivatives. -/
def nabN (u : X 4 → ι → ℝ) : (d : ℕ) → X 4 → Aux ι d → ℝ
  | 0 => u
  | d+1 => nab (nabN u d)

/-- Corresponding wave residual. -/
abbrev billEq [DecidableEq ι] (D : Set (X 3)) (A : LinearEq ι) (u : X 4 → ι → ℝ)
    (d : ℕ) (t : ℝ) : ℝ :=
  norm2 (volume.restrict D) (slice (err (liftN d A) (nabN u d)) t)

end

variable {u : X 4 → ι → ℝ} {x : X 4}

public lemma cAt_nab {n : ℕ∞} (h : CAt (n+1) u x) : CAt n (nab u) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (h.pd i.1.succ le_rfl) i.2

public lemma pd_nab (h : CAt 2 u x) (i : Fin 4) :
    pd i (nab u) x = nab (pd i u) x := by
  funext a
  rw [← pd_apply i (cAt_nab (n := 1) h).diff1]
  simp only [nab]
  rw [pd_apply i (h.pd _ (l := 1) le_rfl).diff1, pd_comm _ _ h]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct
