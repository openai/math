module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Copy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.ArithmeticGeometry.Langlands.IntegerMap

/-!
# Copying a die

Absolute error on a p-faced die on one axial shell yields a
copy estimate by the rational case of W's save box theorem.
First convert profiles using the order-one rule.


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open ArithmeticGeometry.Langlands

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false


variable {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]

section
variable [Reading.BranchLaws] {p : Nat.Primes} {X : Type} [Fintype X]

lemma mem_branch_one (σ : K →+* Cp p) (y : X → 𝓞 K) (d : ℝ) (a : X → AinfC p) :
    a ∈ ((Stylus.branch p σ 1).read y).ball d ↔
    Grade (∑ i, (Ainf.theta p (Cp p) (a i) : Cp p) * σ (y i)) d := by
  change _ ∈ (Reading.branch ..).ball _ ↔ _
  rw [Reading.branch_one _ _ (fun i => integerMap σ (y i))
      (fun i => AinfOrder.eval_right ..), Reading.mem_physical]
  simp [finsum_eq_sum_of_fintype]

lemma adjust {σ : K →+* Cp p} {τ : H →+* Cp p} {y : X → 𝓞 K} {z : X → 𝓞 H}
    {d} (c : Cp p) (h : ∀ i, Grade (τ (z i) - c * σ (y i)) d) :
    ∃ r, ((Stylus.branch p σ 1).read y).ball r ≤
      ((Stylus.branch p τ 1).read z).ball d := by
  obtain ⟨e,he⟩ := exists_grade c
  refine ⟨d-e, fun a ha => ?_⟩
  rw [mem_branch_one] at ha ⊢
  have k := he.mul ha
  rw [add_sub_cancel .., Finset.mul_sum] at k
  have aux {x y : Cp p} (h : Grade y d) (e : Grade (x-y) d) : Grade x d := by
    simpa using e.add h
  refine aux k ?_
  rw [← Finset.sum_sub_distrib]
  refine grade_sum fun i _ => ?_
  rw [mul_left_comm c,← mul_sub]
  simpa using (grade_zero_iff.mpr (show ‖(Ainf.theta p (Cp p) (a i) : Cp p)‖ ≤ 1 from
    (Ainf.theta p (Cp p) (a i)).property)).mul (h i)

end

namespace View

variable [VerticalSystem] [SaveAPI] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {w : View V} {s : Raster V L}

lemma adjust_deep {σ : K →+* Cp w.p} {τ : H →+* Cp w.p}
    {y : L → 𝓞 K} {z : L → 𝓞 H} {d} {q}
    (hy : ∀ r, w.Deep s (.branch w.p σ 1) q r y)
    (hz : w.Home s (info z))
    (c : Cp w.p) (h : ∀ i, Grade (τ (z i) - c * σ (y i)) d) :
    w.Deep s (.branch w.p τ 1) q d z := by
  let f i := (y i,z i)
  let x := Set.rangeFactorization f
  let Y (i : Set.range f) := i.val.1
  let Z (i : Set.range f) := i.val.2
  let := Fintype.ofFinite (Set.range f)
  obtain ⟨r,b⟩ := adjust (y := Y) (z := Z) (σ := σ) (τ := τ) (d := d) c (by
    rintro ⟨_,i,rfl⟩; exact h i)
  have hx : w.Home s (info x) :=
    (((hy r).home.sup hz).mono ((info_le_sup f _ _).mpr (fun _ _ e k => Prod.ext e k))).range
  refine ⟨hz,?_⟩
  have k := (hy r).bound
  rw [show y = Y ∘ x from rfl,depth_comp _ _ _ hx] at k
  rw [show z = Z ∘ x from rfl,depth_comp _ _ _ hx,
      (w.spectrum s).le_profile (Stylus.valid ..)]
  exact nonpos_iff_eq_zero.mp ((Capacity.anti _ b).trans_eq
    (((w.spectrum s).le_profile (Stylus.valid ..)).mp k))

def Qbasis : Module.Basis Unit ℤ (𝓞 ℚ) :=
  (Module.Basis.singleton Unit ℤ).map
    Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv.symm

omit [VerticalSystem] [SaveAPI] in
lemma Qbasis_repr (z : ℤ) (i) : Qbasis.repr (z : 𝓞 ℚ) i = z := by
  simp [Qbasis]

def die (w : View V) := Stylus.branch w.p (algebraMap ℚ (Cp w.p)) 1

def Roll (w : View V) (s : Raster V L) (o : Pole) (a d : ℝ) (z : L → ℤ) :=
  w.Home s (info z) ∧ ∀ ⦃q⦄, q ∈ inside o a (w.p.val*a) →
    w.Deep s w.die q d (fun i => (z i : 𝓞 ℚ))

variable {P : Palette} {o : Pole} {a d : ℝ} {z : L → ℤ}

lemma Tag.roll {y} (hy : w.Tag s P o a (w.p.val*a) 1 y)
    (hz : w.Home s (info z))
    (c : Cp w.p) (h : ∀ i, Grade (z i - c * w.emb P (y i)) d) :
    w.Roll s o a d z := by
  refine ⟨hz, fun _ hq => adjust_deep (hy.deep hq) (hz.comp _) c ?_⟩
  simpa


lemma forward {D fee : ℝ} (hz : w.Home s (info z)) (ha : 0 < a)
    (hz' : ∀ l, z l ∈ Set.Ico 0 (w.p.val : ℤ)) {g}
    (dg : KeepsTotal (slab o.axis a (w.p.val*a)) g fee)
    (h : ∀ᵐ q ∂Λ Plane, q ∈ slab o.axis a (w.p.val*a) →
      ENNReal.ofReal (D*o.v q) - w.depth s w.die (fun i => (z i : 𝓞 ℚ)) q ≤ g q) :
    w.Covers s (dot (V.ap.site (D • o.axis)) (info z)) fee := by
  let x := Set.rangeFactorization z
  let y (i : Set.range z) := (i.val : 𝓞 ℚ)
  have box : ∀ j, ∃ c : ℤ, ∀ i, Qbasis.repr (y i) j ∈ Set.Ico c (c+w.p.val) := by
    refine fun j => ⟨0, ?_⟩
    rintro ⟨_,l,rfl⟩
    simpa [y,Qbasis_repr] using hz' l
  refine ⟨dg.clears.nonneg,?_⟩
  rw [gap_dot, ← dg.clears.eq]
  refine (w.window.save_box hz.range.held _ _ (axis_ne o) ha
    (algebraMap ℚ (Cp w.p)) Qbasis 1 w.p.prop.ne_zero (by simp)
    y box x (fun _ _ e => Subtype.ext (Int.cast_injective e))).trans
    (lintegral_mono_ae ((ae_restrict_iff' measurableSet_slab).mpr ?_))
  filter_upwards [h] with q hq sq
  have k := hq sq
  change _ - w.depth s w.die (y ∘ x) q ≤ g q at k
  rw [depth_comp _ _ _ hz.range] at k
  rw [real_inner_smul_left, o.inner_axis]
  simpa [w.p_log.ne'] using! k

omit [SaveAPI] in
lemma Roll.inside {D} (h : w.Roll s o a d z) (hD : 0 ≤ D)
    {q} (sq : q ∈ slab o.axis a (w.p.val*a)) :
    ENNReal.ofReal (D*o.v q) - w.depth s w.die (fun i => (z i : 𝓞 ℚ)) q ≤
      ENNReal.ofReal (D*o.v q-d) := by
  rcases le_or_gt (o.v q) 0 with hz | hz
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hD hz)]
  simp only [slab,o.inner_axis,abs_of_pos hz, Set.mem_ofPred_eq] at sq
  refine tsub_le_iff_right.mpr ?_
  nth_rw 1 [← sub_add_cancel (D * _) d]
  exact (ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl (h.2 ⟨hz,sq⟩).bound)


lemma Roll.quiet (h : w.Roll s o a d z) (ha : 0 < a) (hd : 0 < d)
    (hz : ∀ l, z l ∈ Set.Ico 0 (w.p.val : ℤ)) :
    w.Quiet s o (info z) := by
  let D := d / (w.p.val*a)
  have hp := mul_pos (zero_lt_one.trans w.p_gt) ha
  have hD : 0 < D := div_pos hd hp
  apply h.1.quiet hD
  apply forward h.1 ha hz (g := fun _ => 0)
    ⟨measurable_const,by simp; exact ⟨by simp,by simp⟩⟩
  refine .of_forall fun q sq => (h.inside hD.le sq).trans ?_
  have qle : o.v q ≤ w.p.val*a := by
    simpa only [o.inner_axis] using (le_abs_self _).trans sq.2.le
  rw [ENNReal.ofReal_of_nonpos]
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left qle hD.le).trans_eq
    (div_mul_cancel₀ _ hp.ne'))

end View

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
