import OAI.Algebra.ArcAlgebra.ColorFiltration
import OAI.Algebra.Graded.KoszulDuality.HochschildComplex

/-!
The multiplicative filtration on coloring functions defines graded categories on Dyck words and
balanced words.
-/

/-! Cell basis, filtered and in symbols. -/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Graded.KoszulDuality
open scoped Classical

/-- Will follow from the existence of web sectors. -/
class HasMultiplicativeFiltration : Prop where
  law : MultiplicativeFiltration

variable {n : ℕ} {x y z p : Word} {q r : ℤ} {f g : Raw}

lemma Filtered.mul [HasMultiplicativeFiltration] (hf : Filtered n x y q f)
    (hg : Filtered n y z r g) :
    Filtered n x z (q+r) (f*g) := HasMultiplicativeFiltration.law hf hg

/-- Normalized half-cell with last support value p. -/
def vertexFunction (n : ℕ) (x p : Word) : Raw :=
  (extendedUnit n x p p)⁻¹ • baseFunction n x p

lemma vertexFunction_filtered (h : AdmissibleLabel n x p) :
    Filtered n x p (flips n x p) (vertexFunction n x p) :=
  .smul _ (.base h.extendedWidth_eq.le)

lemma vertexFunction_pivot (h : AdmissibleLabel n x p) : vertexFunction n x p p = 1 := by
  have s : CommonLabel n x p p := ⟨h, h.balanced.admissibleLabel⟩
  simp [vertexFunction, baseFunction, s]

@[ext]
structure BasisArrow (n : ℕ) (x y : Word) where
  p : Word
  commonLabel : CommonLabel n x y p

instance : Finite (BasisArrow n x y) := by
  let := finiteBalanced n
  exact Finite.of_injective
    (fun a => (⟨a.p, a.commonLabel.1.balanced⟩ : {p // Balanced n p}))
    (fun _ _ e => BasisArrow.ext (congrArg (fun t : {p // Balanced n p} => t.val) e))

namespace BasisArrow

def Q (a : BasisArrow n x y) := arrowDegree n x y a.p

def basisFunction (a : BasisArrow n x y) := vertexFunction n x a.p * vertexFunction n y a.p

def swap (a : BasisArrow n x y) : BasisArrow n y x := ⟨a.p, a.commonLabel.symm⟩

lemma swap_Q (a : BasisArrow n x y) : a.swap.Q = a.Q := arrowDegree_swap

lemma swap_basisFunction (a : BasisArrow n x y) :
    a.swap.basisFunction = a.basisFunction := mul_comm ..

def unit (hx : Balanced n x) : BasisArrow n x x := ⟨_, hx.admissibleLabel, hx.admissibleLabel⟩

lemma unit_Q (hx : Balanced n x) : (unit hx).Q = 0 := by simp [Q, unit, arrowDegree]

lemma unit_basisFunction (hx : Balanced n x) : (unit hx).basisFunction = baseFunction n x x := by
  simpa [unit, basisFunction, vertexFunction, extendedUnit_self hx.admissibleLabel] using
    (Filtered.self (n := n) (x := x)).left_id

lemma filtered_of_degree [HasMultiplicativeFiltration] (a : BasisArrow n x y) :
    Filtered n x y a.Q a.basisFunction :=
  (vertexFunction_filtered a.commonLabel.1).mul (vertexFunction_filtered a.commonLabel.2).swap

lemma pivot (a : BasisArrow n x y) : a.basisFunction a.p = 1 := by
  simp [basisFunction, vertexFunction_pivot a.commonLabel.1, vertexFunction_pivot a.commonLabel.2]

lemma below {a : BasisArrow n x y} (ne : a.basisFunction p ≠ 0) : AdmissibleLabel n a.p p :=
  ((vertexFunction_filtered a.commonLabel.1).commonLabel (left_ne_zero_of_mul ne)).2

lemma triangular {a b : BasisArrow n x y} (le : area n a.p ≤ area n b.p) :
    a.basisFunction b.p = if a = b then 1 else 0 := by
  split
  next e => subst b; exact pivot _
  next ne =>
    by_contra! h
    have d := below h
    exact le.not_gt (d.dominates.lt d.balancedSource d.balanced fun e => ne (BasisArrow.ext e.symm))

end BasisArrow

abbrev ArrowCoefficients (n : ℕ) (x y : Word) := Coefficients (BasisArrow n x y)

def expandBasis : ArrowCoefficients n x y →ₗ[ℂ] Raw where
  toFun v := extend v BasisArrow.basisFunction
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

@[scoped simp] lemma expandBasis_basisVec (a : BasisArrow n x y) :
    expandBasis ⌜a⌝ = a.basisFunction :=
  extend_basisVec ..

variable {v w : ArrowCoefficients n x y}

lemma expandBasis_apply : expandBasis v p = ⨍ₘ a ← v, a.basisFunction p :=
  extend_post _ _ (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p)

lemma expandBasis_last {a : BasisArrow n x y}
    (h : SupportedOn v fun b => area n b.p ≤ area n a.p) :
    expandBasis v a.p = v a := by
  rw [expandBasis_apply, extend_congr (g := fun b => if b = a then 1 else 0)
    (fun b hb => BasisArrow.triangular (h b hb))]
  simpa using extend_singleton v (fun _ => (1 : ℂ)) a

lemma expandBasis_ext (h : ∀ a : BasisArrow n x y, expandBasis v a.p = expandBasis w a.p) :
    v = w := by
  by_contra! ne
  have s : (v-w).support.Nonempty := by
    by_contra! e; exact ne (by simpa [sub_eq_zero] using e)
  obtain ⟨a, ha, last⟩ := Finset.exists_max_image _ (fun b => area n b.p) s
  apply Finsupp.mem_support_iff.mp ha
  rw [←expandBasis_last (fun b hb => last b (Finsupp.mem_support_iff.mpr hb)),
    map_sub, Pi.sub_apply, h, sub_self]

private lemma expandBasis_exists (f : Raw) (s : Finset (BasisArrow n x y)) :
    ∃ v : ArrowCoefficients n x y, (SupportedOn v fun a => a ∈ s) ∧
      ∀ a ∈ s, expandBasis v a.p = f a.p := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0, .zero, by simp⟩
  obtain ⟨a, ha, low⟩ := Finset.exists_min_image _ (fun b => area n b.p) hne
  obtain ⟨v, hv, eq⟩ := ih _ (Finset.erase_ssubset ha)
  refine ⟨v + (f a.p - expandBasis v a.p) • ⌜a⌝,
    (hv.mono fun _ => Finset.mem_of_mem_erase).add (.smul _ (.basisVec ha)), ?_⟩
  intro b hb
  simp only [map_add, map_smul, expandBasis_basisVec, Pi.add_apply, Pi.smul_apply,
    BasisArrow.triangular (low b hb), smul_eq_mul]
  split
  next e => subst b; ring
  next ne => rw [mul_zero, add_zero, eq b (Finset.mem_erase.mpr ⟨Ne.symm ne, hb⟩)]

private lemma expandBasis_onto (f : Raw) :
    ∃ v : ArrowCoefficients n x y, ∀ a : BasisArrow n x y, expandBasis v a.p = f a.p := by
  let := Fintype.ofFinite (BasisArrow n x y)
  obtain ⟨v, _, eq⟩ := expandBasis_exists f (Finset.univ : Finset (BasisArrow n x y))
  exact ⟨v, fun a => eq a (Finset.mem_univ _)⟩

def coefficients (n : ℕ) (x y : Word) : Raw →ₗ[ℂ] ArrowCoefficients n x y where
  toFun f := (expandBasis_onto f).choose
  map_add' f g := expandBasis_ext fun _ => by
    rw [map_add, Pi.add_apply, (expandBasis_onto _).choose_spec,
      (expandBasis_onto _).choose_spec, (expandBasis_onto _).choose_spec]
    rfl
  map_smul' z f := expandBasis_ext fun _ => by
    rw [map_smul, Pi.smul_apply, (expandBasis_onto _).choose_spec, (expandBasis_onto _).choose_spec]
    rfl

lemma expandBasis_coefficients_at (a : BasisArrow n x y) :
    expandBasis (coefficients n x y f) a.p = f a.p := (expandBasis_onto _).choose_spec _

@[scoped simp] lemma coefficients_expandBasis : coefficients n x y (expandBasis v) = v :=
  expandBasis_ext fun _ => expandBasis_coefficients_at _

lemma filtered_expandBasis [HasMultiplicativeFiltration] (h : SupportedOn v fun a => a.Q ≤ q) :
    Filtered n x y q (expandBasis v) := by
  change extend v BasisArrow.basisFunction ∈ filteredPiece n x y q
  rw [extend_eq]
  change ∑ a ∈ v.support, v a • a.basisFunction ∈ _
  exact Submodule.sum_mem _ (fun a ha =>
    (a.filtered_of_degree.mono (h a (Finsupp.mem_support_iff.mp ha))).smul _)

lemma basis_filter [HasMultiplicativeFiltration] (h : Filtered n x y q f) :
    (SupportedOn (coefficients n x y f) fun a => a.Q ≤ q) ∧ expandBasis (coefficients n x y f) =
      f := by
  let := Fintype.ofFinite (BasisArrow n x y)
  obtain ⟨v, hv, eq⟩ := expandBasis_exists f
    (Finset.univ.filter (fun a : BasisArrow n x y => a.Q ≤ q))
  have onq := hv.mono (q := fun a => a.Q ≤ q) fun a ha => (Finset.mem_filter.mp ha).2
  have e : expandBasis v = f :=
    sub_eq_zero.mp (((filtered_expandBasis onq).sub h).interpolate fun p hp le =>
      sub_eq_zero.mpr (eq ⟨p, hp⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le⟩)))
  rw [←e, coefficients_expandBasis]
  exact ⟨onq, rfl⟩

/-- Leading term as vector in cell coordinates. -/
def gradedCoefficients (n : ℕ) (x y : Word) (q : ℤ) : Raw →ₗ[ℂ] ArrowCoefficients n x y where
  toFun f := (coefficients n x y f).filter (fun a => a.Q = q)
  map_add' _ _ := by rw [map_add,Finsupp.filter_add]
  map_smul' _ _ := by
    ext a
    simp [Finsupp.filter_apply]

lemma gradedCoefficients_at (a : BasisArrow n x y) :
    gradedCoefficients n x y q f a = if a.Q = q then coefficients n x y f a else 0 :=
      Finsupp.filter_apply ..

lemma on_gradedCoefficients : SupportedOn (gradedCoefficients n x y q f) fun a => a.Q = q := by
  intro a ne; rw [gradedCoefficients_at] at ne; split at ne
  · assumption
  · contradiction

lemma gradedCoefficients_expandBasis (h : SupportedOn v fun a => a.Q = q) :
    gradedCoefficients n x y q (expandBasis v) = v := by
  ext a; rw [gradedCoefficients_at, coefficients_expandBasis]
  split
  · rfl
  · exact Eq.symm (of_not_not (fun e => by exact absurd (h a e) (by assumption)))

lemma gradedCoefficients_basisFunction (a : BasisArrow n x y) :
    gradedCoefficients n x y a.Q a.basisFunction = ⌜a⌝ := by
  rw [←expandBasis_basisVec, gradedCoefficients_expandBasis (.basisVec rfl)]

lemma gradedCoefficients_unit (hx : Balanced n x) :
    gradedCoefficients n x x 0 (baseFunction n x x) = ⌜BasisArrow.unit hx⌝ := by
  rw [←BasisArrow.unit_basisFunction hx, ←BasisArrow.unit_Q hx, gradedCoefficients_basisFunction]

lemma Filtered.gradedCoefficients_zero [HasMultiplicativeFiltration] (h : Filtered n x y q f)
    (lt : q < r) :
    gradedCoefficients n x y r f = 0 := by
  ext a; rw [gradedCoefficients_at]
  split
  · by_contra! e
    have := (basis_filter h).1 a e
    omega
  · rfl

lemma Filtered.error [HasMultiplicativeFiltration] (h : Filtered n x y q f) :
    Filtered n x y (q-1) (f - expandBasis (gradedCoefficients n x y q f)) := by
  nth_rw 1 [←(basis_filter h).2]
  rw [←map_sub]
  refine filtered_expandBasis fun a ne => ?_
  rw [Finsupp.sub_apply, gradedCoefficients_at] at ne
  split at ne
  · exact (ne (sub_self _)).elim
  · rw [sub_zero] at ne
    have := (basis_filter h).1 a ne
    omega

lemma Filtered.low_of_gradedCoefficients [HasMultiplicativeFiltration] (h : Filtered n x y q f)
    (e : gradedCoefficients n x y q f = 0) :
    Filtered n x y (q-1) f := by simpa [e] using h.error

/-- Factor a symbol map through leading terms. -/
lemma transfer [HasMultiplicativeFiltration] {V : Type} [AddCommGroup V] [Module ℂ V]
    (m : BasisArrow n x y → V) (L : Raw →ₗ[ℂ] V)
    (basis : ∀ a : BasisArrow n x y, a.Q = q → m a = L a.basisFunction)
    (low : ∀ g, Filtered n x y (q-1) g → L g = 0)
    (h : Filtered n x y q f) :
    extend (gradedCoefficients n x y q f) m = L f := by
  have := low _ h.error
  rw [map_sub, sub_eq_zero] at this
  rw [this]
  unfold expandBasis
  change _ = L (extend _ _)
  rw [extend_post]
  exact extend_congr (fun a ha => basis _ (on_gradedCoefficients a ha))

lemma gradedCoefficients_map [HasMultiplicativeFiltration] {n' : ℕ} {x' y' : Word}
    (L : Raw →ₗ[ℂ] Raw) (s : ℤ → ℤ)
    (low : ∀ g, Filtered n x y (q-1) g → Filtered n' x' y' (s q - 1) (L g))
    (h : Filtered n x y q f) :
    (⨍ₘ a ← gradedCoefficients n x y q f, gradedCoefficients n' x' y' (s a.Q) (L a.basisFunction)) =
      gradedCoefficients n' x' y' (s q) (L f) :=
  transfer _ ((gradedCoefficients n' x' y' (s q)).comp L)
    (by intro _ e; rw [e]; rfl)
    (fun g hg => (low g hg).gradedCoefficients_zero (by omega)) h

def composeBasis (a : BasisArrow n x y) (b : BasisArrow n y z) : ArrowCoefficients n x z :=
  gradedCoefficients n x z (a.Q + b.Q) (a.basisFunction * b.basisFunction)

lemma composeBasis_r [HasMultiplicativeFiltration] (a : BasisArrow n x y) (h : Filtered n y z q f) :
    extend (gradedCoefficients n y z q f) (composeBasis a) =
      gradedCoefficients n x z (a.Q + q) (a.basisFunction * f) := by
  exact gradedCoefficients_map (LinearMap.mulLeft ℂ a.basisFunction) (fun s => a.Q + s)
    (fun g hg => (a.filtered_of_degree.mul hg).mono (by omega)) h

lemma composeBasis_l [HasMultiplicativeFiltration] (b : BasisArrow n y z) (h : Filtered n x y q f) :
    (⨍ₘ a ← gradedCoefficients n x y q f, composeBasis a b) =
      gradedCoefficients n x z (q + b.Q) (f * b.basisFunction) :=
  gradedCoefficients_map (LinearMap.mulRight ℂ b.basisFunction) (fun s => s + b.Q)
    (fun g hg => (hg.mul b.filtered_of_degree).mono (by omega)) h

lemma composeBasis_m [HasMultiplicativeFiltration] (hf : Filtered n x y q f)
    (hg : Filtered n y z r g) :
    (⨍ₘ a ← gradedCoefficients n x y q f, ⨍ₘ b ← gradedCoefficients n y z r g, composeBasis a b) =
      gradedCoefficients n x z (q+r) (f*g) := by
  simp only [composeBasis_r _ hg]
  exact gradedCoefficients_map (LinearMap.mulRight ℂ g) (fun s => s + r)
    (fun k hk => (hk.mul hg).mono (by omega)) hf

lemma composeBasis_assoc [HasMultiplicativeFiltration] {w : Word} (a : BasisArrow n x y)
    (b : BasisArrow n y z) (c : BasisArrow n z w) :
    (⨍ₘ d ← composeBasis a b, composeBasis d c) = extend (composeBasis b c) (composeBasis a) := by
  rw [composeBasis, composeBasis_l c (a.filtered_of_degree.mul b.filtered_of_degree), composeBasis,
      composeBasis_r a (b.filtered_of_degree.mul c.filtered_of_degree),
    add_assoc, mul_assoc]

lemma composeBasis_unit_l [HasMultiplicativeFiltration] (hx : Balanced n x) (a : BasisArrow n x y) :
    composeBasis (BasisArrow.unit hx) a = ⌜a⌝ := by
  rw [composeBasis, BasisArrow.unit_Q, BasisArrow.unit_basisFunction, zero_add,
      a.filtered_of_degree.left_id, gradedCoefficients_basisFunction]

lemma composeBasis_unit_r [HasMultiplicativeFiltration] (hy : Balanced n y) (a : BasisArrow n x y) :
    composeBasis a (BasisArrow.unit hy) = ⌜a⌝ := by
  rw [composeBasis, BasisArrow.unit_Q, BasisArrow.unit_basisFunction, add_zero, mul_comm,
      a.filtered_of_degree.swap.left_id, gradedCoefficients_basisFunction]

lemma extend_swap [HasMultiplicativeFiltration] (h : Filtered n x y q f) :
    (⨍ₘ a ← gradedCoefficients n x y q f, ⌜a.swap⌝) = gradedCoefficients n y x q f :=
  transfer _ (gradedCoefficients n y x q) (fun a e => by
    rw [←e, ←a.swap_Q, ←a.swap_basisFunction, gradedCoefficients_basisFunction])
    (fun _ g => g.swap.gradedCoefficients_zero (by omega)) h

lemma composeBasis_swap [HasMultiplicativeFiltration] (a : BasisArrow n x y)
    (b : BasisArrow n y z) :
    (⨍ₘ c ← composeBasis a b, ⌜c.swap⌝) = composeBasis b.swap a.swap := by
  rw [composeBasis, composeBasis, extend_swap (a.filtered_of_degree.mul b.filtered_of_degree),
      BasisArrow.swap_Q, BasisArrow.swap_Q,
    BasisArrow.swap_basisFunction, BasisArrow.swap_basisFunction, mul_comm, add_comm]

/-- A family of corners closed under insertion and the cap recursion. -/
structure StableFamily where
  point : ℕ → Word → Prop
  balanced {n : ℕ} {x : Word} : point n x → Balanced n x
  mem_insertPair_iff {n i : ℕ} {x : Word} (hi : i ≤ 2*n) : point (n+1) (insertPair i false x) ↔ point n x
  labelReduction {n i : ℕ} {y z : Word} {d : Word → Bool} : LabelReduction n i y z d → point (n+1) y → point n z

abbrev full : StableFamily where
  point := Balanced
  balanced h := h
  mem_insertPair_iff := balanced_insertPair
  labelReduction b _ := b.balanced

abbrev dyckFamily : StableFamily where
  point := DyckPath
  balanced := DyckPath.balanced
  mem_insertPair_iff := dyckPath_insertPair
  labelReduction b hy := by
    obtain ⟨_, hz, _, b'⟩ := dyckPath_labelReduction hy b.index_le b.avoids
    exact b.unique b' ▸ hz

/-- Vertex types. -/
@[ext]
structure FamilyWord (t : StableFamily) (n : ℕ) where
  val : Word
  mem : t.point n val

lemma FamilyWord.balanced {t} (a : FamilyWord t n) : Balanced n a.val := t.balanced a.mem

instance {t} : Finite (FamilyWord t n) := by
  let := finiteBalanced n
  exact Finite.of_injective (fun a => (⟨a.val, a.balanced⟩ : {x // Balanced n x}))
    (fun _ _ e => FamilyWord.ext (congrArg (fun a : {x // Balanced n x} => a.val) e))

abbrev Dyck (n : ℕ) := FamilyWord dyckFamily n

abbrev BalancedWord (n : ℕ) := FamilyWord full n

def includeFamily (t : StableFamily) (n : ℕ) : FamilyWord t n ↪ BalancedWord n where
  toFun a := ⟨a.val, a.balanced⟩
  inj' _ _ e := FamilyWord.ext (congrArg (fun a : BalancedWord n => a.val) e)

abbrev familyCategory [HasMultiplicativeFiltration] (t : StableFamily) (n : ℕ) :
    PositiveCategory (FamilyWord t n) where
  A i j := BasisArrow n i.val j.val
  q := BasisArrow.Q
  comp := composeBasis
  one i := BasisArrow.unit i.balanced
  left a := composeBasis_unit_l _ a
  right a := composeBasis_unit_r _ a
  assoc := composeBasis_assoc
  qcomp _ _ := on_gradedCoefficients
  qone i := BasisArrow.unit_Q i.balanced
  nonneg _ := arrowDegree_nonneg
  homologyIso a e := FamilyWord.ext ((a.commonLabel.free e).1.symm.trans (a.commonLabel.free e).2)
  unique a e := BasisArrow.ext (a.commonLabel.free e).1

/-- Cell basis `PositiveCategory`, complete cups. -/
abbrev dyckCategory [HasMultiplicativeFiltration] (n : ℕ) : PositiveCategory (Dyck n) :=
  familyCategory dyckFamily n

/-- Cell basis `PositiveCategory`, extended algebra. -/
abbrev balancedCategory [HasMultiplicativeFiltration] (n : ℕ) : PositiveCategory (BalancedWord n) :=
  familyCategory full n

end

end OAI.Algebra.ArcAlgebra
