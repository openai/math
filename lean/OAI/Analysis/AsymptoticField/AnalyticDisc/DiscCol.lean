module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.NI

/-!
# Disc criterion in the scale calculus

On open sets stable under small directional shifts, there is an exact
equivalence of all-order symbol estimates with bounded line-disc tests:

* Nearly-internal maps satisfying line-disc bounds are regular (finite
  dimensional source) with CJet bounds on all tested directions.
* For regular maps CJet bounds throughout the region imply line-disc
  bounds. Here we use the nearly-internal Taylor theorem.

Consequently, in tracking all-order symbol estimates through iterative
constructions one may often separate three checks: near-internality;
preservation of the open-disc property; and zeroth-order bounds.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticDisc

open Filter Topology Set
open scoped FastNormed

variable [Scale]

/-! ## Scalar coefficients on derivatives -/

namespace BDisc

/-- Coefficient of the derivative. -/
lemma dcoeff_deriv {f : 𝓡 → 𝓡} {A} (hf : BDisc f A) (n : ℕ) :
    dcoeff (deriv f) n = (n + 1) * dcoeff f (n + 1) := by
  induction n generalizing f with
  | zero => simp [dcoeff_one]
  | succ n ih =>
    let g := dslope f 0
    have hg : BDisc g A := hf.dslope_zero
    have he x (hx : ‖x‖ < 1) : deriv f x = g x + x • deriv g x := by
      have d := ((hasDerivAt_id' x).mul (hg.differentiableAt hx).hasDerivAt).add_const (f 0)
      simpa only [one_mul, smul_eq_mul] using (d.congr_of_eventuallyEq
        (f₁ := f) (Eventually.of_forall fun y =>
          (eq_add_of_sub_eq (smul_dslope_zero f y).symm))).deriv
    rw [dcoeff_congr he, hg.dcoeff_add (BDisc.id.smul hg.deriv_disc),
      hg.deriv_disc.dcoeff_id_smul, ih hg, dcoeff_succ f]
    change _ = _ * dcoeff g (n + 1)
    push_cast
    rw [add_comm, ← add_one_mul]

/-- Succ coefficient on an analytic line. -/
lemma dcoeff_line {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {p v : X} {f : X → 𝓡} {A} (h : BDisc (fun t : 𝓡 => f (p + t • v)) A)
    (diff : Differentiable 𝓡 f) (n : ℕ) :
    dcoeff (fun t : 𝓡 => f (p + t • v)) (n + 1) =
      (n + 1 : 𝓡)⁻¹ * dcoeff (fun t : 𝓡 => dirDerivWithin univ v f (p + t • v)) n := by
  have e : deriv (fun t : 𝓡 => f (p + t • v)) =
      (fun t : 𝓡 => dirDerivWithin univ v f (p + t • v)) := by
    funext t
    have ht : HasDerivAt (fun s => p + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add p
    exact (hasDerivAt_dirDerivWithin_comp (diff _) ht).deriv
  rw [← e, h.dcoeff_deriv, inv_mul_cancel_left₀]
  exact_mod_cast Nat.succ_ne_zero n

end BDisc

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {U P : Set X} {A : ℝ}

/-! ## Regularity and jet bounds from line bounds

For near-internality, approximate the first derivative uniformly by
evaluation of the divided difference off zero.
-/

theorem BDisc.ni_deriv_zero {f : X → 𝓡 → Y}
    (hf : ∀ x ∈ U, BDisc (f x) A)
    (hni : ∀ t : 𝓡, ‖t‖ < 1 → NearlyInternalOn (fun x => f x t) U) :
    NearlyInternalOn (fun x => deriv (f x) 0) U := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine ni_limit_secant (A := A) hni fun x hx t ht => ?_
  simpa using (hf x hx).norm_sub_sub_deriv_le ht (y := 0) (by simp)

namespace DiscMap

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {f : X → Y}

theorem ni_fderiv_apply (hf : DiscMap 𝓡 U P f A) (h : DiscRegion 𝓡 U P)
    (hni : NearlyInternalOn f U) {v : X} (hv : v ∈ P) :
    NearlyInternalOn (fun x => fderiv 𝓡 f x v) U := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have d : NearlyInternalOn (fun x => lineDeriv 𝓡 f x v) U :=
    BDisc.ni_deriv_zero (fun x hx => hf hx hv) (fun t ht =>
      hni.comp (NearlyInternalOn.id.add
        (NearlyInternalOn.const (t • v))) fun _ hx => h.add_smul hx hv ht)
  exact d.congr fun _ hx => (hf.differentiableAt h hx).lineDeriv_eq_fderiv.symm

theorem exists_cds (hf : DiscMap 𝓡 U P f A)
    (h : DiscRegion 𝓡 U P) (hni : NearlyInternalOn f U) (vs : List X) :
    ∃ B, DiscMap 𝓡 U P (cds univ vs f) B ∧ NearlyInternalOn (cds univ vs f) U := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  induction vs with
  | nil => exact ⟨A, hf, hni⟩
  | cons v vs ih =>
    obtain ⟨B, hg, hgni⟩ := ih
    obtain ⟨s, hs⟩ := (absorbent_nhds_zero (𝕜 := 𝓡) h.nhds v).exists
    obtain ⟨w, hw, rfl⟩ := hs (mem_singleton v)
    rw [cds]
    unfold dirDerivWithin
    simp only [fderivWithin_univ, map_smul]
    exact ⟨_, (hg.fderiv_apply h hw).const_smul s,
      (NearlyInternalOn.const s).smul (hg.ni_fderiv_apply h hgni hw)⟩

theorem regOn [FiniteDimensional 𝓡 X] (hf : DiscMap 𝓡 U P f A)
    (h : DiscRegion 𝓡 U P) (hni : NearlyInternalOn f U) : RegularOn f U := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine (regularOn_iff_cds h.isOpen.uniqueDiffOn).mpr fun vs => ?_
  obtain ⟨_, hg, hgni⟩ := hf.exists_cds h hni vs
  have e : EqOn (cds U vs f) (cds univ vs f) U := fun _ hx =>
    cds_of_mem_nhds (h.isOpen.mem_nhds hx) _
  exact ⟨hgni.congr e,
    fun _ hx => ((hg.congr h e.symm).differentiableAt h hx).differentiableWithinAt⟩

theorem cjet [FiniteDimensional 𝓡 X] (hf : DiscMap 𝓡 U P f A)
    (h : DiscRegion 𝓡 U P) (hni : NearlyInternalOn f U) {x} (hx : x ∈ U) :
    JetBound P f x A := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine ⟨(hf.regOn h hni).regAt (h.isOpen.mem_nhds hx), fun vs hvs => ?_⟩
  have hh : DiscMap 𝓡 U P (cds univ vs f) A := by
    induction vs with
    | nil => exact hf
    | cons v vs ih =>
      change DiscMap 𝓡 U P (fun x => fderivWithin 𝓡 (cds univ vs f) univ x v) A
      simp only [fderivWithin_univ]
      exact (ih (fun _ hv => hvs _ (List.mem_cons_of_mem _ hv))).fderiv_apply h (hvs v (by simp))
  exact hh.norm_le h hx

end DiscMap

end

/-! ## The Taylor continuation of a jet

Bounded derivatives at a point define a disc by Taylor's formula.
Along a short segment with uniform bounds, even one-sided, this disc
represents the original function.
-/

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

def taylorDisc (a : ℕ → Y) (t : 𝓡) : Y :=
  ∑' k, (t ^ k / k.factorial) • a k

variable {a : ℕ → Y} {A : ℝ}

private theorem term_bound (ha : ∀ k, ‖a k‖ ≤ A) (t : 𝓡) (k : ℕ) :
    ‖(t ^ k / k.factorial) • a k‖ ≤ ‖t‖ ^ k * A := by
  rw [norm_smul, norm_div, norm_pow, norm_natCast_col (Nat.factorial_ne_zero _), div_one]
  exact mul_le_mul_of_nonneg_left (ha k) (pow_nonneg (norm_nonneg _) _)

theorem hasSum_taylorDisc [CompleteSpace Y] (ha : ∀ k, ‖a k‖ ≤ A)
    {t : 𝓡} (ht : ‖t‖ < 1) :
    HasSum (fun k => (t ^ k / k.factorial) • a k) (taylorDisc a t) :=
  (((summable_geometric_of_lt_one (norm_nonneg _) ht).mul_right A).of_norm_bounded
    (term_bound ha t)).hasSum

theorem bDisc_taylorDisc [CompleteSpace Y] [IsUltrametricDist Y]
    (ha : ∀ k, ‖a k‖ ≤ A) : BDisc (taylorDisc a) A := by
  refine BDisc.of_pointwise_limit
    (F := fun s : Finset ℕ => fun t : 𝓡 => ∑ k ∈ s, (t ^ k / k.factorial) • a k)
    (.of_forall fun s => ?_) (l := atTop) (fun _ ht => hasSum_taylorDisc ha ht)
  simp only [div_eq_mul_inv, mul_smul]
  exact BDisc.sum ((norm_nonneg _).trans (ha 0)) fun k _ =>
    BDisc.monomial _ (by simpa using term_bound ha 1 k)
end

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

def lineTaylor (f : X → Y) (x v : X) : 𝓡 → Y :=
  taylorDisc fun k => cds univ (List.replicate k v) f x

variable {f : X → Y} {S : Set X} {x v : X} {A : ℝ}

theorem RegOn.lineTaylor_eq (hf : RegularOn f S) (hs : IsOpen S)
    {t : 𝓡} (ht : ‖t‖ < 1) (hm : ∀ s ∈ uIcc 0 t, x + s • v ∈ S)
    (h : ∀ s ∈ uIcc 0 t, ∀ k, ‖AsymptoticField.cds univ (List.replicate k v) f (x + s • v)‖ ≤ A) :
    lineTaylor f x v t = f (x + t • v) := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have hb := h 0 left_mem_uIcc
  simp only [zero_smul, add_zero] at hb
  exact tendsto_nhds_unique (hasSum_taylorDisc hb ht).tendsto_sum_nat
    (hf.tendsto_taylor_open hs ht hm h)

omit [ModelVectorSpace X X₀] in
theorem CJet.lineTaylor {P} (h : JetBound P f x A) (hv : v ∈ P) :
    BDisc (lineTaylor f x v) A := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  exact bDisc_taylorDisc fun _ =>
    h.bound _ fun _ hw => (List.mem_replicate.mp hw).2.symm ▸ hv

end

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {U P : Set X} {A : ℝ}

/-- Nearly-internal Taylor criterion on the open unit disc. -/
theorem BDisc.of_deriv (f : ℕ → 𝓡 → Y)
    (hni : ∀ i, NearlyInternalOn (f i) {x | ‖x‖ < 1})
    (hd : ∀ i x, ‖x‖ < 1 → HasDerivAt (f i) (f (i + 1) x) x)
    (hb : ∀ i x, ‖x‖ < 1 → ‖f i x‖ ≤ A) :
    BDisc (f 0) A := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have hz := fun i => hb i 0 (by simp)
  refine (bDisc_taylorDisc hz).congr fun t ht => ?_
  refine tendsto_nhds_unique (hasSum_taylorDisc hz ht).tendsto_sum_nat ?_
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).mul_const A
  rw [zero_mul] at lim
  have sub : uIcc 0 t ⊆ {x | ‖x‖ < 1} := fun s hs => (dc_norm_step hs).trans_lt ht
  exact squeeze_norm_sub lim fun n => ni_taylor_le f (fun i => (hni i).mono sub)
    (fun i s hs => (hd i s (sub hs)).hasDerivWithinAt)
    (fun s hs => hb n s (sub hs))

section

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {f : X → Y}

/-- It suffices to test jets along the line itself. -/
theorem BDisc.of_cjet_line' (hu : IsOpen U) (hf : RegularOn f U) {x v : X} (hv : v ∈ P)
    (hm : ∀ t : 𝓡, ‖t‖ < 1 → x + t • v ∈ U)
    (hj : ∀ t : 𝓡, ‖t‖ < 1 → JetBound P f (x + t • v) A) :
    BDisc (fun t : 𝓡 => f (x + t • v)) A := by
  have hj0 : JetBound P f x A := by simpa using hj 0 (by simp)
  refine (CJet.lineTaylor hj0 hv).congr fun t ht => ?_
  have small {s} (hs : s ∈ uIcc 0 t) := (dc_norm_step hs).trans_lt ht
  exact RegOn.lineTaylor_eq hf hu ht (fun _ hs => hm _ (small hs))
    (fun s hs _ => (hj s (small hs)).bound _ fun _ hw => (List.mem_replicate.mp hw).2.symm ▸ hv)

/-- Regular CJet bounds imply a disc bound on a line. -/
theorem BDisc.of_cjet_line (hu : IsOpen U) (hf : RegularOn f U)
    (hj : ∀ x ∈ U, JetBound P f x A)
    {x v : X} (hv : v ∈ P)
    (hm : ∀ t : 𝓡, ‖t‖ < 1 → x + t • v ∈ U) :
    BDisc (fun t : 𝓡 => f (x + t • v)) A :=
  of_cjet_line' hu hf hv hm (fun t ht => hj _ (hm t ht))

theorem DiscMap.of_cjet (h : DiscRegion 𝓡 U P) (hf : RegularOn f U)
    (hj : ∀ x ∈ U, JetBound P f x A) : DiscMap 𝓡 U P f A :=
  fun _ hx _ hv => BDisc.of_cjet_line h.isOpen hf hj hv (fun _ ht => h.add_smul hx hv ht)

end

/-! ## Summation and integration

Closely parallel proofs via linear domination (`BDisc.dominated`),
using the fact that the finite linear combinations are still NI.
No need to know anything a priori about derivatives.
-/

/-- Integration preserves uniformly bounded discs. -/
theorem BDisc.ci {f : 𝓡 → 𝓡 → Y} {a b : 𝓡}
    (hf : ∀ t ∈ uIcc a b, BDisc (fun x => f x t) A)
    (hni : ∀ x, ‖x‖ < 1 → NearlyInternalOn (f x) (uIcc a b)) :
    BDisc (fun x => intervalIntegral a b (f x)) (‖b - a‖ * A) := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine BDisc.dominated (fun i : uIcc a b => hf i.1 i.2) (norm_nonneg _) ?_
  intro n y hy c r _ h
  have hs (i) (_ : i ∈ Finset.univ) :
      NearlyInternalOn (fun t => c i • f (y i) t) (uIcc a b) :=
    (NearlyInternalOn.const _).smul (hni _ (hy i))
  simp_rw [← intervalIntegral_smul (hni _ (hy _))]
  rw [← intervalIntegral_sum hs]
  exact norm_intervalIntegral_le (NearlyInternalOn.sum hs) fun t ht => h ⟨t, ht⟩

theorem BDisc.isum {f : 𝓡 → 𝓡 → Y} {a b : 𝓡}
    (hf : ∀ t ∈ irange a b, BDisc (fun x => f x t) A)
    (hni : ∀ x, ‖x‖ < 1 → NearlyInternalOn (f x) (irange a b)) :
    BDisc (fun x => isum a b (f x)) (‖isize a b‖ * A) := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine BDisc.dominated (fun i : irange a b => hf i.1 i.2) (norm_nonneg _) ?_
  intro n y hy c r _ h
  have hs (i) (_ : i ∈ Finset.univ) :
      NearlyInternalOn (fun t => c i • f (y i) t) (irange a b) :=
    (NearlyInternalOn.const _).smul (hni _ (hy i))
  simp_rw [← isum_smul (hni _ (hy _))]
  rw [← isum_finsetSum hs]
  exact norm_isum_bound (NearlyInternalOn.sum hs) fun t ht => h ⟨t, ht⟩

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem regularOn_cjet_isum {U P : Set X} (h : DiscRegion 𝓡 U P)
    {a b : 𝓡} {f : X → 𝓡 → Y} {A : ℝ}
    (hni : NearlyInternalOn (fun p => f p.1 p.2) (U ×ˢ irange a b))
    (hr : ∀ k ∈ irange a b, RegularOn (fun x => f x k) U)
    (hj : ∀ k ∈ irange a b, ∀ x ∈ U, JetBound P (fun y => f y k) x A) :
    RegularOn (fun x => isum a b (f x)) U ∧
    ∀ x ∈ U, JetBound P (fun y => isum a b (f y)) x (‖isize a b‖ * A) := by
  have hd : DiscMap 𝓡 U P (fun x => isum a b (f x)) (‖isize a b‖ * A) := by
    intro x hx v hv
    refine BDisc.isum (fun k hk => ?_) (fun t ht => ?_)
    · exact DiscMap.of_cjet h (hr k hk) (hj k hk) hx hv
    · exact hni.comp ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
        (fun _ hk => ⟨h.add_smul hx hv ht, hk⟩)
  have ni : NearlyInternalOn (fun x => isum a b (f x)) U := NearlyInternalOn.isum hni
  exact ⟨hd.regOn h ni, fun _ hx => hd.cjet h ni hx⟩

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
