module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Shelf
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Unfolding

Weighted lattice-pair sum integrated against shaded test differential.
Dirichlet expansion times angular integral. Strategy:

* Majorant against the differential on the wide sector ⇒ absolute summability with integrals.
* Group by signed determinant; parity folds +/− and support kills 0.
* For fixed positive determinant sweep each term back to angle/log-radius.
* At fixed angle and radius, organise swept terms by right-SL reps.
  Unity partition removes cutoff for each rep-orbit. By absolute integrability,
  we can integrate this cutoff-free finite sum and get the original contribution
  at this determinant.
* Sweeping the angular kernel gives gobo times radial derivative,
  so FTC reduces to the assumed radial endpoints.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open Set MeasureTheory
open Complex (I)
open scoped Real

def rows : Mat ℤ ≃ (Row ℤ × Row ℤ) where
  toFun A := (A 0,A 1)
  invFun p := Matrix.of ![p.1,p.2]
  left_inv := by intro A; ext i j; fin_cases i <;> rfl
  right_inv := by intro; rfl

def tip (A : Mat ℤ) : Mat ℤ := rows.symm (-A 0,A 1)

lemma det_tip (A : Mat ℤ) : (tip A).det = -A.det := by
  rw [← box_row, ← box_row A]
  exact box_neg_left _ _

lemma tip_tip (A : Mat ℤ) : tip (tip A) = A :=
  rows.injective (Prod.ext (neg_neg _) rfl)

variable {D : ℕ}

abbrev Bin (D : ℕ) (d : ℤ) := {p : Label D × Mat ℤ // p.2.det = d}


def tipped (D : ℕ) (d : ℤ) : Bin D d ≃ Bin D (-d) where
  toFun p := ⟨(p.val.1, tip p.val.2), by simp [det_tip, p.property]⟩
  invFun p := ⟨(p.val.1, tip p.val.2), by simp [det_tip, p.property]⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (tip_tip _))
  right_inv _ := Subtype.ext (Prod.ext rfl (tip_tip _))

lemma Bin.pos {d : ℕ} (p : Bin D d) (hd : 0 < d) : 0 < p.val.2.det := by
  rw [p.property]; exact_mod_cast hd

lemma heap_pos {d : ℕ} (hd : 0 < d) (A : Heap d) : 0 < A.val.det := by
  rw [A.property]; exact_mod_cast hd

def swingMark {d : ℕ} (A : Heap d) (M : Label D) (γ : Mob) : Bin D d :=
  ⟨(tag γ⁻¹ M,(swing A γ).val), (swing A γ).property⟩

lemma Covers.marked {d} {ι : Type} {R : ι → Heap d} (h : Covers R) :
    Function.Bijective (fun p : ι × Label D × Mob => swingMark (R p.1) p.2.1 p.2.2) := by
  constructor
  · rintro ⟨i,M,γ⟩ ⟨j,N,δ⟩ e
    have h₁ : tag γ⁻¹ M = tag δ⁻¹ N := congrArg (fun p => p.val.1) e
    have h₂ : (swing (R i) γ).val = (swing (R j) δ).val := congrArg (fun p => p.val.2) e
    obtain ⟨rfl,rfl⟩ : i = j ∧ γ = δ :=
      Prod.mk.inj (@h.1 (i,γ) (j,δ) (Subtype.ext h₂))

    exact Prod.ext rfl (Prod.ext (mul_right_cancel h₁) rfl)
  · rintro ⟨⟨M,A⟩,hA⟩
    obtain ⟨⟨i,γ⟩,e⟩ := h.2 ⟨A,hA⟩
    refine ⟨(i,tag γ M,γ), Subtype.ext (Prod.ext ?_ (congrArg Subtype.val e))⟩
    change tag γ⁻¹ (tag γ M) = M
    simp [tag]

lemma integral_band {f : ℂ → ℂ} {g : ℝ → ℂ} (hf : IntegrableOn f band)
    (h : ∀ θ ∈ Ioo 0 π, ∃ F, Jump F (g θ) ∧
      ∀ x : ℝ, HasDerivAt (F ∘ Real.exp) (f (x + θ*I)) x) :
    (∫ u in band, f u) = ∫ θ in Ioo 0 π, g θ := by
  let e := Complex.measurableEquivRealProd.symm
  have e_app (x θ) : e (x,θ) = x + θ*I :=
    (Complex.re_add_im _).symm
  have hm : MeasurePreserving e (volume.prod (volume.restrict (Ioo 0 π)))
      (volume.restrict band) := by
    have h' : MeasurePreserving e (volume.prod volume) volume :=
      Complex.volume_preserving_equiv_real_prod.symm _
    have p : e ⁻¹' band = univ ×ˢ Ioo 0 π := by
      ext ⟨x,θ⟩; simp [band, e_app]
    simpa only [p,← Measure.prod_restrict,Measure.restrict_univ] using
      h'.restrict_preimage open_band.measurableSet
  have hi := (hm.integrable_comp hf.1).mpr hf
  simp only [Function.comp_def] at hi
  rw [← hm.integral_comp e.measurableEmbedding, integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_left_ae, ae_restrict_mem measurableSet_Ioo] with θ hθ ht
  obtain ⟨F,⟨b,h₁,h₂⟩,hd⟩ := h θ ht
  rw [integral_of_hasDerivAt_of_tendsto _ hθ (h₁.comp Real.tendsto_exp_atBot_nhdsGT)
      (h₂.comp Real.tendsto_exp_atTop), add_sub_cancel_left]
  simpa only [Function.comp_apply,e_app]


open Sector (dome dome_sum)

structure Surf (n : ℕ) (K : Label D → ℂ → ℂ) where
  q : Label D → ℂ → ℂ
  diff (M z) : z ∈ sky → DifferentiableAt ℝ (K M) z
  run (M z) : z ∈ sky → ∀ v, fderiv ℝ (K M) z v = prism n v * q M z
  rapid (M) : Hasty (univ : Set Unit) (fun _ => q M)
  cov (γ : Mob) (M) (z) : z ∈ sky →
    fderiv ℝ (K (tag γ M) ∘ mz ↑γ) z = fderiv ℝ (K M) z

variable {K : Label D → ℂ → ℂ} {n : ℕ} (S : Surf n K) (C : ChartTable D)

lemma Surf.jiblet {α : Type*} (M) (T : Set α) :
    Hasty T (fun _ z => jiblet n z.im (S.q M z)) :=
  ((S.rapid M).comp (fun _ => ()) (mapsTo_univ ..)).mul_left
    ((Puffy.const _).mul Puffy.inv_im)

/-- A term with table coefficient. -/
def grain (s : ℂ) (M : Label D) (z : ℂ) (A : Mat ℤ) :=
  fleck C M A * pennon n s z (S.q M z) (A 0) (A 1)

def dust (s : ℂ) (p : Label D × Mat ℤ) (z : ℂ) :=
  dome z * grain S C s p.1 z p.2

def heapTotal (s : ℂ) (d : ℤ) :=
  ∑' p : Bin D d, ∫ z in sky, dust S C s p.val z

local instance : Countable (Mat ℤ) := rows.injective.countable

section
variable [NeZero D]

private lemma puffy_fleck (M : Label D) : Puffy univ (fun A _ => fleck C M A) := by
  obtain ⟨b,hb⟩ := (finite_range (fun p => ‖C M p.1 p.2‖ : Tile D × Tile D → ℝ)).bddAbove
  exact Puffy.bounded b (fun _ _ => aestronglyMeasurable_const)
    fun A _ _ _ => hb ⟨(tile D (A 0),tile D (A 1)),rfl⟩

private lemma puffy_rows {f : Row ℤ → ℂ → ℂ} (h : Puffy univ f) (i) :
    Puffy univ (fun A : Mat ℤ => f (A i)) :=
  h.comp (fun A : Mat ℤ => A i) (mapsTo_univ ..)

private lemma summable_rows {f : Row ℤ → ℝ} (h : Summable f) (p : ∀ v, 0 ≤ f v) :
    Summable (fun A : Mat ℤ => f (A 0) * f (A 1)) :=
  rows.summable_iff.mpr (h.mul_of_nonneg h p p)

lemma dust_unit {s : ℂ} (hs : 2 < s.re) (M : Label D) :
    Bulk sky (fun A => dust S C s (M,A)) := by
  have hp (i j) := puffy_rows (puffy_pin j (by linarith : 0 ≤ s.re)) i
  have hb := summable_rows (grit_summable hs) (fun _ => (grit_pos ..).le)
  refine (congrArg (Bulk sky) (funext fun A => funext fun z => ?_)).mpr (dome_bulk hb
    ((((S.jiblet M _).mul (hp 0 (port n))).mul (hp 1 (stern n))).mul_left (puffy_fleck C M)))
  have h₀ : (grit s.re (A 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (grit_pos ..).ne'
  have h₁ : (grit s.re (A 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (grit_pos ..).ne'
  simp only [dust,grain,pennon_eq,Complex.ofReal_mul]
  have alg (a b c d e f g : ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
      a * (b * (c*d*e)) = a * (f*g * (b * (c * (d/f) * (e/g)))) := by field_simp
  exact alg _ _ _ _ _ _ _ h₀ h₁


lemma dust_bulk {s : ℂ} (hs : 2 < s.re) : Bulk sky (dust S C s) :=
  Bulk.prod (dust_unit S C hs)

lemma heapTotal_hasSum {s : ℂ} (hs : 2 < s.re)
    {F : Label D → ℂ → ℂ}
    (h : ∀ M z, z ∈ sky → HasSum (grain S C s M z) (F M z)) :
    HasSum (heapTotal S C s) (paint F) := by
  have hc (M) := ((dust_unit S C hs M).close open_sky.measurableSet
    (fun z hz => (h M z hz).mul_left (dome z : ℂ))).2
  simp_rw [paint, ← dome_sky]
  exact (flatten hc).tsum_fiberwise (fun p => p.2.det)

end
variable {C}

lemma heapTotal_dark {d : ℕ} (h : ∀ M (A : Heap d), fleck C M A.val = 0)
    (s) :
    heapTotal S C s d = 0 := by
  have e (p : Bin D d) : fleck C p.val.1 p.val.2 = 0 :=
    h _ ⟨_,p.property⟩
  simp [heapTotal,dust,grain,e]

lemma heapTotal_zero (h : Blows n C) (s) :
    heapTotal S C s 0 = 0 := by
  apply heapTotal_dark (d:=0)
  intro M A
  refine h.support _ _ _ ?_
  rw [box_cast,box_row,A.property]
  simp


lemma dust_tip (h : Blows n C) (s M A z) :
    dust S C s (M,tip A) z = dust S C s (M,A) z := by
  have h₀ : tip A 0 = -A 0 := rfl
  have h₁ : tip A 1 = A 1 := rfl
  simp only [dust,grain,fleck,h₀,h₁,map_neg,h.neg_left,pennon_neg]
  rw [mul_mul_mul_comm, negOne_pow_self, one_mul]

lemma heapTotal_neg (h : Blows n C) (s d) :
    heapTotal S C s (-d) = heapTotal S C s d := by
  unfold heapTotal
  rw [← (tipped D d).tsum_eq]
  exact tsum_congr fun p => congrArg (fun f : ℂ → ℂ => ∫ z in sky, f z)
    (funext (dust_tip S h s _ _))

lemma fleck_mul (h : Blows n C) (A M) (γ : Mob) :
    fleck C (tag γ⁻¹ M) (A * γ) = fleck C M A := by
  have e (i) : (A * γ) i = A i ᵥ* γ := rfl
  rw [fleck,fleck,tag,map_inv,map_inv,inv_inv,e,e,tile_vecMul,tile_vecMul,h.cov]

variable {d : ℕ} {u : ℂ}

def drift (C : ChartTable D) (s : ℂ) (p : Bin D d) :=
  sweep p.val.2 (dust S C s p.val)

def foil (n d : ℕ) (s : ℂ) (θ : ℝ) :=
  -((d : ℂ)^(-(s : ℂ))) * gobo n s θ

lemma drift_eq (hd : 0 < d) (hu : u ∈ band) (s) (p : Bin D d) :
    drift S C s p u = dome (strand p.val.2 u) *
      (foil n d s u.im * (fleck C p.val.1 p.val.2 * run (K p.val.1) p.val.2 u)) := by
  rw [drift,sweep,dust,grain,← mul_smul_comm,← mul_smul_comm,
    pennon_strand n s _ (p.pos hd) hu, p.property, Int.cast_natCast, foil, run,
    S.run _ _ (strand_pos (p.pos hd) hu)]
  ring

lemma drift_swing (hd : 0 < d) (hu : u ∈ band) (h : Blows n C)
    (s) (A : Heap d) (M : Label D) (γ : Mob) :
    drift S C s (swingMark A M γ) u =
      dome (mz ↑(γ⁻¹) (strand A.val u)) *
        (foil n d s u.im * (fleck C M A.val * run (K M) A.val u)) := by
  rw [drift_eq S hd hu]
  simp only [swingMark, swing]
  rw [strand_mul (heap_pos hd A) γ hu,fleck_mul h,
    run_mul (heap_pos hd A) (S.diff _) γ hu (S.cov γ⁻¹ M)]


lemma drift_hasSum (hd : 0 < d) (hu : u ∈ band) (h : Blows n C)
    (s) (A : Heap d) (M : Label D) :
    HasSum (fun γ => drift S C s (swingMark A M γ) u)
      (foil n d s u.im * (fleck C M A.val * run (K M) A.val u)) := by
  simp_rw [drift_swing S hd hu h]
  have hs := (Equiv.inv Mob).hasSum_iff.mpr
    (dome_sum (strand_pos (heap_pos hd A) hu))
  have hc := Complex.ofRealCLM.hasSum hs
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using!
    hc.mul_right (foil n d s u.im * (fleck C M A.val * run (K M) A.val u))

variable [NeZero D]
variable {ι : Type} [Fintype ι] {R : ι → Heap d}

def jets (C : ChartTable D) (K : Label D → ℂ → ℂ) (R : ι → Heap d) (u : ℂ) :=
  ∑ i, ∑ M, fleck C M (R i).val * run (K M) (R i).val u

lemma jets_hasSum (hd : 0 < d) (hu : u ∈ band) (h : Blows n C)
    (hR : Covers R) (s) :
    HasSum (fun p : Bin D d => drift S C s p u)
      (foil n d s u.im * jets C K R u) := by
  rw [← (Equiv.ofBijective _ hR.marked).hasSum_iff]
  simp only [jets, Finset.mul_sum]
  exact flatten (fun i => flatten (drift_hasSum S hd hu h s (R i)))


def ramp (C : ChartTable D) (K : Label D → ℂ → ℂ) (R : ι → Heap d) (θ r : ℝ) :=
  ∑ i, ∑ M, fleck C M (R i).val * K M (mz (R i).val.adjugate (ray θ r))

include S in
lemma jets_deriv (hd : 0 < d) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (x : ℝ) :
    HasDerivAt (ramp C K R θ ∘ Real.exp) (jets C K R (x + θ*I)) x := by
  have e (x : ℝ) : ray θ (Real.exp x) = Complex.exp (x + θ*I) := by
    rw [ray,Complex.exp_add,Complex.ofReal_exp]
  simp only [Function.comp_def,ramp,jets,e]
  exact .fun_sum fun i _ => .fun_sum fun M _ =>
    (run_deriv (heap_pos hd (R i)) (S.diff M) x hθ).const_mul _

lemma jets_integral (hd : 0 < d) (h : Blows n C) (hR : Covers R)
    {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun u => foil n d s u.im * jets C K R u) band ∧
    (∫ u in band, foil n d s u.im * jets C K R u) = heapTotal S C s d := by
  have hb : Bulk band (drift S C s : Bin D d → _) :=
    ((dust_bulk S C (s := s) hs).restrict Subtype.val_injective).swept (fun p => Bin.pos p hd)
  obtain ⟨hi,hj⟩ := hb.close open_band.measurableSet
    (fun u hu => jets_hasSum S hd hu h hR s)
  refine ⟨hi, ?_⟩
  rw [← hj.tsum_eq]
  exact tsum_congr fun p => integral_sweep (p.pos hd) _


def rosette (n : ℕ) (s : ℂ) := ∫ θ in Ioo 0 π, gobo n s θ

lemma heapTotal_nat {a : ℕ → ℂ} (h : Wind n C K a) {s : ℂ} (hs : 2 < s.re) (d : ℕ) :
    heapTotal S C s d = -rosette n s * a d / (d : ℂ)^(s : ℂ) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have hne : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [heapTotal_zero S h.toBlows, Complex.zero_cpow hne]
  rcases h.radial d hd with ⟨dark,zero⟩ | ⟨ι,_,R,hR,hr⟩
  · rw [heapTotal_dark S dark, zero, mul_zero, zero_div]
  obtain ⟨hi,he⟩ := jets_integral S hd h.toBlows hR hs
  rw [← he, integral_band (g := fun θ => foil n d s θ * a d) hi]
  · simp only [foil,rosette,integral_mul_const,integral_const_mul,Complex.cpow_neg]
    ring
  intro θ hθ
  have hJ : Jump (ramp C K R θ) (a d) := hr θ hθ
  refine ⟨_, hJ.const_mul _, fun x => ?_⟩
  rw [show ((x:ℂ) + θ*I).im = θ by simp]
  exact (jets_deriv S hd hθ x).const_mul _


/-- The unfolding formula. -/
theorem wind_unfold {a : ℕ → ℂ} (h : Wind n C K a) {s : ℂ} (hs : 2 < s.re)
    {F : Label D → ℂ → ℂ} (hF : ∀ M z, z ∈ sky → HasSum (grain S C s M z) (F M z)) :
    HasSum (fun d : ℕ => -2 * rosette n s * a d / (d : ℂ)^(s : ℂ)) (paint F) := by
  have ht := (heapTotal_hasSum S C (s := s) hs hF).nat_add_neg
  rw [heapTotal_zero S h.toBlows, add_zero] at ht
  convert! ht using 1
  ext1 d
  rw [heapTotal_neg S h.toBlows, heapTotal_nat S h hs]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
