module

public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.RingTheory.Frobenius.FieldExtension
public import OAI.RingTheory.Frobenius.OrthonormalBasis

/-!
# The Frobenius tower in one coordinate

Fix a p-independent family `Y` of codimension one and iterate the operation
`D ↦ Dᵖ(Y)`. The intersection has p-basis `Y`. A unit whose residue is
missing at the next stage gives an extra coordinate. If such units and their
p-th powers persist along the tower, asymptotic orthogonality on the remaining
coordinates gives an orthonormal p-basis at a finite stage.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

variable {Z : Type*} [NormedField Z]
variable {p : ℕ} [Fact p.Prime] [CharP Z p]
variable {ι : Type*} [Finite ι]
variable {y : ι → Z} {D E : Subfield Z}

/-- A p-independent tuple in `D` with one element fewer than a p-basis. -/
structure CodimensionOneBasis (p : ℕ) (y : ι → Z) (D : Subfield Z) : Prop where
  mem : ∀ i, y i ∈ D
  independent : IsPIndependent p (fun i => (⟨_, mem i⟩ : D))
  rank : pRank p D = Nat.card (Option ι)

/-- The subfield `E = Dᵖ(y)` obtained by retaining all but one p-basis coordinate. -/
structure FrobeniusStep (p : ℕ) (y : ι → Z) (D E : Subfield Z) : Prop
    extends CodimensionOneBasis p y D where
  le : E ≤ D
  iff_mem (x : D) :
    (x : Z) ∈ E ↔ x ∈ pField p (Set.range (fun i => (⟨_, mem i⟩ : D)))

theorem CodimensionOneBasis.finiteDimensional_of_pow_mem (s : CodimensionOneBasis p y D)
    [Fact (E ≤ D)] (h : ∀ x ∈ D, x ^ p ∈ E) :
    FiniteDimensional E D := by
  let R := (frobenius D p).fieldRange
  obtain ⟨_, hx⟩ := exists_isPBasis s.rank
  have := hx.spanning.finite_over_frobenius
  let : Algebra R E :=
    ((D.subtype.comp R.subtype).codRestrict E (by
      rintro ⟨_, x, rfl⟩; exact h _ x.property)).toAlgebra
  have : IsScalarTower R E D := .of_algebraMap_eq fun x => rfl
  exact Module.Finite.of_restrictScalars_finite R E D

namespace FrobeniusStep
variable (s : FrobeniusStep p y D E)
include s

omit [Fact p.Prime] [CharP Z p] in
theorem pow_mem {x : Z} (h : x ∈ D) : x ^ p ∈ E :=
  (s.iff_mem ((⟨x, h⟩ : D) ^ p)).mpr (pow_mem_pField ..)

theorem finiteDimensional [Fact (E ≤ D)] : FiniteDimensional E D :=
  s.finiteDimensional_of_pow_mem (fun _ => s.pow_mem)

theorem codimensionOneBasis : CodimensionOneBasis p y E where
  mem i := (s.iff_mem ⟨_, s.mem i⟩).mpr (subset_pField ⟨i, rfl⟩)
  independent := .of_map (Subfield.inclusion s.le) s.independent (Subfield.inclusion s.le).injective
  rank := by
    have : Fact (E ≤ D) := ⟨s.le⟩
    have := s.finiteDimensional
    exact (pRank_eq_of_finite p E D).symm.trans s.rank

theorem pBasis (a : D) (ha : (a : Z) ∉ E) :
    IsPBasis p (Option.elim' a (fun i => (⟨_, s.mem i⟩ : D))) :=
  (s.independent.option (mt (s.iff_mem a).mpr ha)).isPBasis s.rank.le

theorem exists_expansion {a x : Z} (ha : a ∈ D) (hn : a ∉ E) (hx : x ∈ D) :
    ∃ c : Fin p → Z, (∀ i, c i ∈ E) ∧ ∑ i, c i * a ^ i.val = x := by
  obtain ⟨d, hd⟩ := (s.pBasis ⟨a, ha⟩ hn).spanning ⟨x, hx⟩
  rw [pSum_option_elim'] at hd
  replace hd := congrArg D.subtype hd
  simp only [map_sum, map_mul, map_pow] at hd
  exact ⟨_, fun i => (s.iff_mem _).mpr (mem_pField_range.mpr ⟨_, rfl⟩), hd⟩

omit [CharP Z p] in
theorem le_subring {R : Subring Z} (hy : ∀ i, y i ∈ R) (hp : ∀ x ∈ D, x ^ p ∈ R) :
    E.toSubring ≤ R := fun _ hx =>
  pField_le_subring (S := R.comap D.subtype) (fun x => hp _ x.property)
    (Set.range_subset_iff.mpr hy) ((s.iff_mem ⟨_, s.le hx⟩).mp hx)

end FrobeniusStep

/-- The descending tower `A (i+1) = (A i)ᵖ(y)`, with `y` of codimension one at each step. -/
structure FrobeniusTower (p : ℕ) (y : ι → Z) (A : ℕ → Subfield Z) : Prop where
  step (m : ℕ) : FrobeniusStep p y (A m) (A (m + 1))

theorem CodimensionOneBasis.exists_tower (s : CodimensionOneBasis p y D) :
    ∃ A, FrobeniusTower p y A ∧ A 0 = D := by
  let S := {F // CodimensionOneBasis p y F}
  have ex (d : S) : ∃ e : S, FrobeniusStep p y d.val e.val := by
    let F := pField p (Set.range fun i => (⟨_, d.property.mem i⟩ : d.val))
    have h : FrobeniusStep p y d.val (F.map d.val.subtype) := by
      refine ⟨d.property, ?_, fun x => ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩⟩
      · rintro _ ⟨x, -, rfl⟩; exact x.property
      rintro ⟨z, hz, e⟩
      exact (Subtype.ext e : z = x) ▸ hz
    exact ⟨⟨_, h.codimensionOneBasis⟩, h⟩
  choose f hf using ex
  let a : ℕ → S := Nat.rec ⟨D, s⟩ fun _ d => f d
  exact ⟨fun i => (a i).val, ⟨fun i => hf (a i)⟩, rfl⟩

namespace FrobeniusTower
variable {A : ℕ → Subfield Z} (l : FrobeniusTower p y A)
include l

omit [Fact p.Prime] [CharP Z p] in
theorem antitone : Antitone A := antitone_nat_of_succ_le fun i => (l.step i).le

omit [Fact p.Prime] [CharP Z p] in
theorem mem (i) : y i ∈ ⨅ m, A m := Subfield.mem_iInf.mpr fun m => (l.step m).mem i

omit [Fact p.Prime] [CharP Z p] in
theorem pow_mem {x : Z} (hx : x ∈ A 0) (m) : x ^ p ^ m ∈ A m := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ, pow_mul]; exact (l.step m).pow_mem ih

theorem finiteDimensional (m : ℕ) : ∀ [Fact (A m ≤ A 0)], FiniteDimensional (A m) (A 0) := by
  induction m with
  | zero => intro; exact FiniteDimensional.finiteDimensional_self _
  | succ m ih =>
    intro
    have : Fact (A m ≤ A 0) := ⟨l.antitone (Nat.zero_le _)⟩
    have : Fact (A (m + 1) ≤ A m) := ⟨(l.step m).le⟩
    have := (l.step m).finiteDimensional
    exact FiniteDimensional.trans _ (A m) _

theorem pBasis_iInf : IsPBasis p (fun i => (⟨_, l.mem i⟩ : ↥(⨅ m, A m))) := by
  let z := Subfield.inclusion (iInf_le A 0)
  rw [isPBasis_iff]
  refine ⟨.of_map z (l.step 0).independent z.injective, fun x => ?_⟩
  choose b hb using fun m => mem_pField_range.mp
    (((l.step m).iff_mem (Subfield.inclusion (iInf_le A m) x)).mp (iInf_le A (m + 1) x.property))
  have hm (e) : (b 0 e : Z) ∈ ⨅ m, A m := Subfield.mem_iInf.mpr fun m => by
    let j := Subfield.inclusion (l.antitone (Nat.zero_le m))
    have hx := congrArg j (hb m)
    rw [map_pSum] at hx
    rw [(l.step 0).independent ((hb 0).trans hx.symm)]
    exact (b m e).property
  refine ⟨fun e => ⟨_, hm e⟩, z.injective ?_⟩
  rw [map_pSum]; exact hb 0

end FrobeniusTower

/-- An integral element of `D` whose residue is absent from the residue field of `E`. -/
structure ResidueWitness (D E : Subfield Z) (z : Z) : Prop where
  mem : z ∈ D
  norm_le_one : ‖z‖ ≤ 1
  one_le_norm_sub : ∀ a ∈ E, 1 ≤ ‖z - a‖

namespace ResidueWitness
variable {z : Z} (t : ResidueWitness D E z)
include t

theorem norm : ‖z‖ = 1 := le_antisymm t.norm_le_one (by simpa using t.one_le_norm_sub 0 E.zero_mem)

theorem notMem : z ∉ E := fun h => (t.one_le_norm_sub z h).not_gt (by simp)

variable [IsUltrametricDist Z]

/-- The powers are orthogonal: use independence in the residue field. -/
theorem norm_coeff_le (hp : z ^ p ∈ E) {c : Fin p → Z} (hc : ∀ i, c i ∈ E) (i) :
    ‖c i‖ ≤ ‖∑ j, c j * z ^ j.val‖ := by
  let f := ContractiveHom.ofIsometry E.subtype isometry_subtype_coe
  let R := (ResidueRing.map f).fieldRange
  have hin (x : Z) (hx : x ∈ E) : residue x ∈ R :=
    ⟨_, (residue_map_of_isometry f isometry_subtype_coe ⟨x, hx⟩).symm⟩
  have hz : residue z ∉ R := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx, rfl⟩ := exists_residue u
    exact (t.one_le_norm_sub x x.property).not_gt
      ((residue_eq_residue t.norm_le_one hx).mp ((residue_map f hx).trans hu).symm)
  have h := linearIndependent_of_notMem_of_pow_mem hz (residue_pow' z p ▸ hin _ hp)
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => ‖c j‖
  apply (hk i).trans
  by_contra! hlt
  have hk0 := (norm_nonneg _).trans_lt hlt
  let d j := (c k)⁻¹ * c j
  have hd (j) : ‖d j‖ ≤ 1 := by simpa [d, inv_mul_le_iff₀ hk0] using hk j
  have ha : ‖∑ j, d j * z ^ j.val‖ < 1 := by
    unfold d
    simpa [mul_assoc, ← Finset.mul_sum, inv_mul_lt_iff₀ hk0] using hlt
  have he : ∑ j, residue (d j) * residue z ^ j.val = 0 := by
    rw [← (residue_eq_zero ha.le).mpr ha, residue_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← residue_pow' z, ← residue_mul (hd j) (by simp [t.norm])]
    · exact fun j _ => by simpa [t.norm] using hd j
  have hz := Fintype.linearIndependent_iff.mp h
    (fun j => ⟨residue (d j), hin _ (E.mul_mem (E.inv_mem (hc k)) (hc j))⟩) he k
  exact (residue_ne_zero.mpr (show ‖d k‖ = 1 by simp [d, hk0.ne'])) (congrArg Subtype.val hz)

end ResidueWitness

variable [IsUltrametricDist Z]

/-- If a subring contains the residue witness and contains the unit ball
from the next stage, it contains the unit ball from this stage too. -/
theorem FrobeniusStep.unitBall_subset (s : FrobeniusStep p y D E) {z : Z} (t : ResidueWitness D E z)
    {R : Subring Z} (hr : z ∈ R) (h : ∀ x ∈ E, ‖x‖ ≤ 1 → x ∈ R) :
    ∀ x ∈ D, ‖x‖ ≤ 1 → x ∈ R := by
  rintro x hx hx'
  obtain ⟨c, hc, rfl⟩ := s.exists_expansion t.mem t.notMem hx
  exact R.sum_mem fun i _ =>
    R.mul_mem (h _ (hc i) ((t.norm_coeff_le (s.pow_mem t.mem) hc i).trans hx')) (R.pow_mem hr _)

section MonomialNormBound

variable {κ : Type*} [Finite κ]

/-- Coefficient bound for a normalized family on a subfield. -/
def MonomialNormBound (p : ℕ) (b : κ → Z) (D : Subfield Z) (r : ℝ) : Prop :=
  ∀ c : (κ → Fin p) → Z, (∀ e, c e ∈ D) → ∀ e, ‖c e ^ p‖ ≤ r * ‖pSum p b c‖

omit [Fact p.Prime] [CharP Z p] [IsUltrametricDist Z] in
theorem monomialNormBound_iff {g : κ → D} (hg : ∀ i, ‖g i‖ = 1) (r : ℝ) :
    MonomialNormBound p (fun i => (g i : Z)) D r ↔ PMonomialBound p g r := by
  unfold PMonomialBound
  simp only [norm_mul, norm_pMonomial_eq_one hg, mul_one]
  simp_rw [show ∀ x : D, ‖x‖ = ‖D.subtype x‖ from fun _ => rfl, map_pow, map_pSum]
  exact ⟨fun h c => h _ (fun e => (c e).property), fun h c hc => h fun e => ⟨_, hc e⟩⟩

variable {b : κ → Z}

omit [Fact p.Prime] [CharP Z p] [IsUltrametricDist Z] in
theorem FrobeniusStep.pSum_mem (s : FrobeniusStep p y D E) (hb : ∀ i, b i ∈ E)
    {c : (κ → Fin p) → Z} (hc : ∀ e, c e ∈ D) : pSum p b c ∈ E := by
  let := Fintype.ofFinite (κ → Fin p)
  let := Fintype.ofFinite κ
  rw [pSum_eq]
  refine E.sum_mem fun e _ => E.mul_mem (s.pow_mem (hc e)) ?_
  rw [pMonomial_eq]
  exact E.prod_mem (fun i _ => E.pow_mem (hb i) _)

/-- Transport a coefficient bound to the preceding stage, provided a
residue witness remains a witness after taking its p-th power. Expand the coefficients in powers of
the residue witness. In each part use the bound from the next stage; these parts
recombine orthogonally since the p-th power is again a residue witness. -/
theorem FrobeniusStep.monomialNormBound (s : FrobeniusStep p y D E) {F : Subfield Z} (s' : FrobeniusStep p y E F)
    {z : Z} (t : ResidueWitness D E z) (t' : ResidueWitness E F (z ^ p)) (hb : ∀ i, b i ∈ F)
    {r : ℝ} (hr : 0 ≤ r) (h : MonomialNormBound p b E r) :
    MonomialNormBound p b D r := by
  intro c hc e
  choose d hd hd' using fun i => s.exists_expansion t.mem t.notMem (hc i)
  let d' j i := d i j
  have eq : c = ∑ j : Fin p, z ^ j.val • d' j := by
    funext i
    rw [Finset.sum_apply, ← hd']
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [← hd', eq, sum_pow_char, pSum_sum]
  simp only [pSum_smul, pow_right_comm z _ p, mul_comm ((z ^ p) ^ _)]
  refine Ultrametric.sum (mul_nonneg hr (norm_nonneg _)) (fun j _ => ?_)
  rw [mul_pow, norm_mul, norm_pow (z ^ _), norm_pow z, t.norm, one_pow, one_pow, mul_one]
  exact (h (d' j) (fun i => hd i j) e).trans (mul_le_mul_of_nonneg_left
    (t'.norm_coeff_le (s'.pow_mem t'.mem) (fun k => s'.pSum_mem hb (fun i => hd i k)) j) hr)

/-- Adjoining the missing residue coordinate preserves the unit bound. -/
theorem FrobeniusStep.monomialNormBound_adjoin (s : FrobeniusStep p y D E)
    {z : Z} (t : ResidueWitness D E z) (hb : ∀ i, b i ∈ E)
    (h : MonomialNormBound p b D 1) : MonomialNormBound p (Option.elim' z b) D 1 := by
  intro c hc e
  obtain ⟨j, i, rfl⟩ : ∃ j i, e = Option.elim' j i :=
    ⟨e none, e ∘ some, by funext k; cases k <;> rfl⟩
  apply (h (fun k => c (Option.elim' j k)) (fun _ => hc _) i).trans
  rw [one_mul, one_mul, pSum_option_elim']
  exact t.norm_coeff_le (s.pow_mem t.mem) (fun _ => s.pSum_mem hb (fun _ => hc _)) j

open Filter

/-- Lifting from intersection to stage: given residue witnesses stabilizing at
and beyond the stage, asymptotic orthogonality for the smaller tuple
becomes exact orthogonality, and one may add a residue witness. -/
theorem FrobeniusTower.orthonormalPBasis {A : ℕ → Subfield Z} (l : FrobeniusTower p y A) {m : ℕ}
    {g : ι → A m} {a : A m} (t : ResidueWitness (A m) (A (m + 1)) a)
    (ht : ∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p))
    (hg : ∀ i, ‖g i‖ = 1) (hgm : ∀ j i, (g i : Z) ∈ A j)
    (hgb : ∀ r : ℝ, 1 < r → ∀ᶠ j in atTop, MonomialNormBound p (fun i => (g i : Z)) (A j) r) :
    IsOrthonormalPBasis p (Option.elim' a g) := by
  have he (r : ℝ) (hr : 1 < r) : MonomialNormBound p (fun i => (g i : Z)) (A m) r := by
    obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop m).and (hgb r hr)).exists
    induction n, hn using Nat.le_induction with
    | base => exact hn'
    | succ j hj ih =>
      obtain ⟨_, hz, hz'⟩ := ht j hj
      exact ih ((l.step j).monomialNormBound (l.step _) hz hz' (hgm _) (zero_le_one.trans hr.le) hn')
  have hu (i) : ‖Option.elim' a g i‖ = 1 := by cases i with
    | none => exact t.norm
    | some i => exact hg i
  have h : PMonomialBound p (Option.elim' a g) 1 := by
    rw [← monomialNormBound_iff hu, show (fun i => (Option.elim' a g i).val) =
      Option.elim' a.val (fun i => (g i : Z)) by funext i; cases i <;> rfl]
    refine (l.step m).monomialNormBound_adjoin t (hgm _) fun c hc e => ?_
    exact ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _)
      (mem_of_superset (self_mem_nhdsWithin (s := Set.Ioi 1)) fun r hr => he r hr c hc e)
  exact ⟨(h.independent fun i => norm_ne_zero_iff.mp ((hu i).symm ▸ one_ne_zero)).isPBasis
    (l.step m).rank.le, h, hu⟩

end MonomialNormBound

end OAI.AlgebraicGeometry.Resolution.Arcs
