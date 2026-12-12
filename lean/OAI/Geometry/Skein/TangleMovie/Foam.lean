import OAI.Geometry.Skein.Lee.QuarterTurn

/-!
After removing the red facets of a foam, sum over checkerboard colorings of the remaining
components, weighted by Euler characteristic and dot count.
-/

namespace OAI.Geometry.Skein.TangleMovie.Foam

noncomputable section
open scoped Matrix BigOperators Classical
open Lee Lee.Complexes Lee.Complexes.Matching

/-- Our square root of 2. -/
def sqrtTwo : ℂ := leeRoot true

def traceRoot : Color → ℂ
  | true => 1
  | false => -Complex.I

def dotValue (c : Color) := sign c / 2

@[simp] lemma sqrtTwo_mul_self : sqrtTwo * sqrtTwo = 2 := by
  simp only [sqrtTwo, leeRoot_sq, sign_true, mul_one]

@[simp] lemma sqrtTwo_ne_zero : sqrtTwo ≠ 0 := leeRoot_ne_zero _

@[simp] lemma traceRoot_mul_leeRoot (c) : traceRoot c * leeRoot c = sqrtTwo := by
  cases c <;> simp [traceRoot, leeRoot, ← mul_assoc, sqrtTwo]

@[simp] lemma traceRoot_sq (c) : traceRoot c ^ 2 = sign c := by
  cases c <;> simp only [traceRoot, sign_true, sign_false, neg_sq, Complex.I_sq, one_pow]

@[simp] lemma traceRoot_ne_zero (c) : traceRoot c ≠ 0 :=
  left_ne_zero_of_mul (by rw [traceRoot_mul_leeRoot c]; exact sqrtTwo_ne_zero)

@[simp] lemma traceRoot_zpow_two (c) : traceRoot c ^ (2 : ℤ) = sign c := traceRoot_sq _

lemma sqrtTwo_div_leeRoot (c) : sqrtTwo / leeRoot c = traceRoot c := by
  rw [← traceRoot_mul_leeRoot c, mul_div_cancel_right₀ _ (leeRoot_ne_zero c)]

@[simp] lemma sign_zpow_two (c) : (sign c) ^ (2 : ℤ) = 1 := by cases c <;> norm_num

def dotCount (b : Bool) : ℕ := if b then 1 else 0

lemma sqrtTwo_mul_factor (b c : Color) :
    sqrtTwo * factor b c = traceRoot c * sign c ^ dotCount b := by
  cases b
  · simp [dotCount, ←sqrtTwo_div_leeRoot, div_eq_mul_inv]
  simp only [factor, dotCount, ite_true, pow_one, ←sqrtTwo_div_leeRoot]; ring

@[simp] lemma dotDegree_eq (b) : 2 * (dotCount b : ℤ) - 1 = dotDegree b := by cases b <;> decide

@[ext]
structure Charge where
  negativeRelEuler : ℤ
  redRelEuler : ℤ
  whiteRedRelEuler : ℤ
  negativeDots : ℤ

namespace Charge

def facetPhase (s : Charge) :=
  Complex.I ^ (s.negativeRelEuler + s.redRelEuler) * (-1 : ℂ) ^ s.whiteRedRelEuler

def phase (s : Charge) : ℂ := s.facetPhase * (-1 : ℂ) ^ s.negativeDots

@[simp] lemma phase_ne_zero (s) : phase s ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (zpow_ne_zero _ (by simp)))
    (zpow_ne_zero _ (by simp))

instance : Zero Charge := ⟨⟨0, 0, 0, 0⟩⟩

instance : Add Charge :=
  ⟨fun s t => ⟨s.negativeRelEuler+t.negativeRelEuler, s.redRelEuler+t.redRelEuler,
        s.whiteRedRelEuler+t.whiteRedRelEuler, s.negativeDots+t.negativeDots⟩⟩

lemma phase_add (s t : Charge) : (s+t).phase = s.phase * t.phase := by
  show (phase ⟨s.negativeRelEuler+t.negativeRelEuler, s.redRelEuler+t.redRelEuler,
        s.whiteRedRelEuler+t.whiteRedRelEuler, s.negativeDots+t.negativeDots⟩ = _)
  simp only [phase, facetPhase, zpow_add₀ Complex.I_ne_zero, zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp)]
  ring

end Charge

/-- P indexes connected components of the erasure. -/
@[ext]
structure ComponentData (P : Type) where
 charge : Charge
 euler : P → ℤ
 dots : P → ℕ

/-- Rectangular term (keep boundary) incl dots. The `CompatiblePair` is the restriction of
component colouring to ports (source-bottom i, target-top j, sides). -/
@[ext]
structure OpenFoam {A B : Type} (M N : Matching A B) (P : Type) extends ComponentData P where
 boundary : CompatiblePair M N P

variable {A B P : Type} {M N : Matching A B}
variable [Fintype A] [Fintype P]

namespace ComponentData
variable (F : ComponentData P)

def closedDegree : ℤ := ∑ p, (-F.euler p + 2 * F.dots p)

def colorWeight (x : Colors P) : ℂ :=
  ∏ p, traceRoot (x p) ^ F.euler p * dotValue (x p) ^ F.dots p
/-- Closed evaluation. -/
def eval : ℂ :=
   F.charge.phase * ∑ x, F.colorWeight x
/-- For a closed erased surface. -/
def HasClosedGenus : Prop := ∀ p, ∃ g : ℕ, F.euler p = 2 - 2*g

end ComponentData

def boundaryTrace (a : Colors A) := ∏ i : A, traceRoot (a i)

lemma boundaryTrace_mul_boundaryFactor (a : Colors A) :
    boundaryTrace a * boundaryFactor a = sqrtTwo ^ Fintype.card A := by
  unfold boundaryTrace boundaryFactor; rw [←Finset.prod_mul_distrib]; simp

@[simp] lemma boundaryTrace_ne_zero (a : Colors A) : boundaryTrace a ≠ 0 :=
   Finset.prod_ne_zero_iff.mpr (by simp)

namespace OpenFoam
variable (F : OpenFoam M N P)

def degree := F.closedDegree + Fintype.card A

abbrev boundaryColor (x : Colors P) : CompatiblePair M N Bool := F.boundary.recolor x

variable {C : Type}

def componentMap (c : (M.pairSystem N).Coordinates C) : C → P :=
  (c.equiv P).symm F.boundary

omit [Fintype A] [Fintype P] in
lemma boundaryColor_eq (c : (M.pairSystem N).Coordinates C) (x : Colors P) :
    c.equiv Bool (x ∘ F.componentMap c) = F.boundaryColor x := by
  refine (ColoringSystem.NaturalEquiv.natural c x (F.componentMap c)).trans ?_
  unfold componentMap; erw [Equiv.apply_symm_apply]; rfl

/-- Bare erased Euler condition. -/
def HasGenusAt [Fintype C] (c : (M.pairSystem N).Coordinates C) : Prop :=
    ∀ p, ∃ g : ℕ, F.euler p =
      2 - 2*g - (∑ i : C, if F.componentMap c i = p then (1 : ℤ) else 0)

def HasGenus : Prop :=
    ∀ (C : Type) [_h : Fintype C] (c : (M.pairSystem N).Coordinates C), F.HasGenusAt c

omit [Fintype A] [Fintype P] in
theorem hasGenusAt_iff [Fintype C] (c : (M.pairSystem N).Coordinates C) :
    F.HasGenusAt c ↔ F.HasGenus := by
  refine ⟨?_, fun h => h C c⟩
  intro h D hu k p
  obtain ⟨g, d⟩ := h p
  let z := c.coordinateEquiv k
  have a : F.componentMap c ∘ z = F.componentMap k := by
    apply (k.equiv P).injective
    change k.equiv P ((c.equiv P).symm F.boundary ∘ c.coordinateEquiv k) =
      k.equiv P ((k.equiv P).symm F.boundary)
    erw [ColoringSystem.Coordinates.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨g, ?_⟩
  rw [d, ← Equiv.sum_comp z, ← a]
  rfl

/-- Sum over bare surface colors. -/
def matrix : StateMatrix M N :=
 extendByZero M N fun d =>
   F.charge.phase / boundaryTrace d.source.L *
     (∑ x, if F.boundaryColor x = d then F.colorWeight x else 0)

lemma matrix_mem_weighted : F.matrix ∈ supportedMaps M N := supported_extendByZero _

lemma matrix_entry (d : CompatiblePair M N Bool) :
    F.matrix d.target d.source =
       F.charge.phase / boundaryTrace d.source.L *
        (∑ x, if F.boundaryColor x = d then F.colorWeight x else 0) :=
    extendByZero_apply (x := _) ⟨d.left_eq, d.right_eq⟩

end OpenFoam

end

end OAI.Geometry.Skein.TangleMovie.Foam

/-!
## Homogeneous Hom test over ℂ[4T]

Encode homogeneous terms by their values at 4T=1 and their degree.
-/

namespace OAI.Geometry.Skein.TangleMovie.Foam

noncomputable section
open scoped Matrix BigOperators Classical
open Lee Lee.Complexes Lee.Complexes.Matching

attribute [-simp] sign_of_ne
open Lee.ModFour

def IsParameterDegree (p : ℤ) := ∃ n : ℕ, p = 4 * (n : ℤ)

lemma isParameterDegree_iff (p : ℤ) : IsParameterDegree p ↔ 0 ≤ p ∧ 4 ∣ p := by
  unfold IsParameterDegree; constructor
  · rintro ⟨n, rfl⟩; omega
  · rintro h; exact ⟨(p/4).toNat, by omega⟩

lemma IsParameterDegree.add {p q : ℤ} (h : IsParameterDegree p) (w : IsParameterDegree q) :
    IsParameterDegree (p+q) := by
  rw [isParameterDegree_iff] at h w ⊢
  omega

lemma isParameterDegree_sum {P : Type} [Fintype P] {q : P→ℤ} (h : ∀p, IsParameterDegree (q p)) :
    IsParameterDegree (∑p, q p) := by
  suffices ∀ s : Finset P, IsParameterDegree (∑p ∈ s, q p) from this _
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact ⟨0, rfl⟩
  | @insert p s h' ih => rw [Finset.sum_insert h']; exact (h p).add ih

variable {A B C D : Type} [Fintype A] {M N : Matching A B}

namespace DiskBasis
variable (c : (M.pairSystem N).Coordinates C)
-- Encoding and inverse.

def normalizedEntries : StateMatrix M N →ₗ[ℂ] Amplitude (Colors C) where
  toFun f := c.pull (Matching.normalizedEntry f)
  map_add' _ _ := funext fun _ => add_div ..
  map_smul' _ _ := funext fun _ => mul_div_assoc ..

lemma normalizedEntries_apply (f : StateMatrix M N) (x) :
    normalizedEntries c f x = f ((c.equiv Bool x : CompatiblePair M N Bool).target)
      ((c.equiv Bool x : CompatiblePair M N Bool).source) / boundaryFactor
        ((c.equiv Bool x : CompatiblePair M N Bool).source.L) :=
  rfl

abbrev ofNormalizedEntries (g : Amplitude (Colors C)) : StateMatrix M N :=
  extendByZero M N fun d => boundaryFactor d.source.L * g ((c.equiv Bool).symm d)

@[simp] lemma normalizedEntries_ofNormalizedEntries (g : Amplitude (Colors C)) :
    normalizedEntries c (ofNormalizedEntries c g) = g := by
  ext x
  rw [normalizedEntries_apply]
  let d : CompatiblePair M N Bool := c.equiv Bool x
  change extendByZero M N _ d.target d.source / boundaryFactor d.source.L = _
  rw [extendByZero_apply ⟨d.left_eq, d.right_eq⟩]
  change boundaryFactor d.source.L * g ((c.equiv Bool).symm d) / boundaryFactor d.source.L = g x
  rw [show (c.equiv Bool).symm d = x from Equiv.symm_apply_apply ..]; field_simp

lemma boundaryFactor_mul_normalizedEntries (f : StateMatrix M N) (x) :
    boundaryFactor ((c.equiv Bool x : CompatiblePair M N Bool).source.L) * normalizedEntries c f x =
      f ((c.equiv Bool x : CompatiblePair M N Bool).target)
        ((c.equiv Bool x : CompatiblePair M N Bool).source) := by
  erw [normalizedEntries_apply]; field_simp

variable {f g : StateMatrix M N}

theorem ext_normalizedEntries (hf : f ∈ supportedMaps M N) (hg : g ∈ supportedMaps M N)
    (e : normalizedEntries c f = normalizedEntries c g) : f = g := by
  ext j i
  by_cases a : SameEnds i j
  · let d : CompatiblePair M N Bool := ⟨_, _, a.1, a.2⟩
    obtain ⟨x, k⟩ := (c.equiv Bool).surjective d
    change f d.target d.source = g d.target d.source
    rw [show d = c.equiv Bool x from k.symm, ← boundaryFactor_mul_normalizedEntries c f,
        ← boundaryFactor_mul_normalizedEntries c g, e]
  rw [hf _ _ a, hg _ _ a]

variable [Fintype C]

def degree (_c : (M.pairSystem N).Coordinates C) (a : Colors C) := Lee.degree a + Fintype.card A

def basisMatrix (a : Colors C) : StateMatrix M N := ofNormalizedEntries c (monomial a)

lemma basisMatrix_mem_weighted (a) : basisMatrix c a ∈ supportedMaps M N := by
  unfold basisMatrix ofNormalizedEntries; exact supported_extendByZero _

@[simp] lemma normalizedEntries_basisMatrix (a) :
    normalizedEntries c (basisMatrix c a) = monomial a :=
  normalizedEntries_ofNormalizedEntries ..

def coeff (a : Colors C) : StateMatrix M N →ₗ[ℂ] ℂ := (Lee.coeff a).comp (normalizedEntries c)

lemma coeff_apply (a : Colors C) (f : StateMatrix M N) :
    DiskBasis.coeff c a f = Lee.coeff a (normalizedEntries c f) := rfl

lemma eq_zero_of_coeff_eq_zero {f : StateMatrix M N} (g : f ∈ supportedMaps M N)
    (t : ∀ a, DiskBasis.coeff c a f = 0) :
    f = 0 := by
  apply ext_normalizedEntries c g ((supportedMaps M N).zero_mem)
  rw [map_zero, ←monomial_expansion (normalizedEntries c f)]
  exact Finset.sum_eq_zero
    (fun a _ => by rw [show Lee.coeff a (normalizedEntries c f) = 0 from t a, zero_smul])

theorem sum_coeff_smul (hf : f ∈ supportedMaps M N) :
    ∑ a, DiskBasis.coeff c a f • basisMatrix c a = f := by
  apply ext_normalizedEntries c ((supportedMaps M N).sum_mem
      (fun a _ => (supportedMaps M N).smul_mem _ (basisMatrix_mem_weighted c a))) hf
  rw [map_sum]; simp [DiskBasis.coeff_apply, monomial_expansion]

lemma mem_filtration_iff {q : ℤ} {f : StateMatrix M N} :
    f ∈ filteredMaps M N q ↔ f ∈ supportedMaps M N ∧ ∀ a, q < DiskBasis.degree c a →
      DiskBasis.coeff c a f = 0 := by
  rw [mem_filteredMaps_iff, ColoringSystem.knownFiltration c]
  congr! 1
  change normalizedEntries c f ∈ filtration C _ ↔ _
  rw [filtration_iff]
  simp_rw [DiskBasis.degree, DiskBasis.coeff_apply]
  exact forall_congr' fun _ => imp_congr (by omega) .rfl

variable (b : (M.pairSystem N).Coordinates D) [Fintype D]

lemma coeff_reindex (f) (a : Colors C) :
    DiskBasis.coeff c a f = DiskBasis.coeff b (a ∘ c.coordinateEquiv b) f := by
  let e : Colors C ≃ Colors D := (Equiv.arrowCongr (c.coordinateEquiv b) (Equiv.refl Color)).symm
  rw [DiskBasis.coeff_apply, DiskBasis.coeff_apply, Lee.coeff_apply, Lee.coeff_apply]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have i : e x = x ∘ c.coordinateEquiv b := rfl
  refine congrArg₂ (· * ·) (monomial_reindex (c.coordinateEquiv b) (fun i => !(a i)) x).symm ?_
  rw [i, normalizedEntries_apply, normalizedEntries_apply, ColoringSystem.Coordinates.natural]

end DiskBasis

variable {q : ℤ} {f g : StateMatrix M N}

/-- Strict homogeneous polynomial-lattice class test. -/
def IsPolynomialAt (q : ℤ) (f : StateMatrix M N) : Prop :=
  f ∈ supportedMaps M N ∧
  ∀ (C : Type) [_h : Fintype C] (c : (M.pairSystem N).Coordinates C)
    (a : Colors C), DiskBasis.coeff c a f ≠ 0 → IsParameterDegree (q - DiskBasis.degree c a)

theorem isPolynomialAt_iff_coeff [Fintype C] (c : (M.pairSystem N).Coordinates C) :
    IsPolynomialAt q f ↔
  f ∈ supportedMaps M N ∧ ∀ (a : Colors C), DiskBasis.coeff c a f ≠ 0 → IsParameterDegree
    (q - DiskBasis.degree c a) := by
  constructor
  · exact fun h => ⟨h.1, h.2 C c⟩
  intro h
  refine ⟨h.1, ?_⟩
  intro D _ b a i
  rw [DiskBasis.coeff_reindex _ c] at i
  have t := h.2 (a ∘ b.coordinateEquiv c) i
  unfold DiskBasis.degree at *
  rwa [degree_reindex] at t

section
variable [Finite B]

omit [Finite B] in
theorem isPolynomialAt_iff [DecidableEq A] (P : Decomposition M) (Q : Decomposition N) :
    IsPolynomialAt q f ↔ f ∈ filteredMaps M N q ∧ Homogeneous P Q q f := by
  rw [homogeneous_filtered_iff, isPolynomialAt_iff_coeff (ClosedColoring.componentCoordinates P Q)]
  simp_rw [DiskBasis.degree]
  refine and_congr Iff.rfl <| forall_congr' fun a => imp_congr ?_ ?_
  · simp only [DiskBasis.coeff_apply]
    rw [show DiskBasis.normalizedEntries (ClosedColoring.componentCoordinates P Q) f =
        normalizedValues P Q f from rfl]
    congr! 3
  unfold IsParameterDegree
  exact exists_congr fun i => by omega

omit [Finite B] in
lemma IsPolynomialAt.mem_filtration (h : IsPolynomialAt q f) : f ∈ filteredMaps M N q :=
   ((isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mp h).1

lemma IsPolynomialAt.mul {O : Matching A B} {g : StateMatrix N O} {p} (b : IsPolynomialAt q f)
    (t : IsPolynomialAt p g) :
    IsPolynomialAt (p+q) (g*f) := by
  have u := (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mp b
  have v' := (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mp t
  exact (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mpr
    ⟨VerticalComposition.filtered u.1 v'.1, Homogeneous.mul _ (Decomposition.choose N) _ u.2 v'.2⟩

end

-- Linear operations conveniently via module.
def polynomialSpace (M N : Matching A B) (q : ℤ) : Submodule ℂ (StateMatrix M N) where
 carrier := {f | IsPolynomialAt q f}
 zero_mem' := ⟨Submodule.zero_mem _,fun C _ c a h => False.elim <| h (map_zero _)⟩
 smul_mem' r _ f := by
    refine ⟨(supportedMaps M N).smul_mem r f.1, ?_⟩
    intro C _ c a h
    exact f.2 C c a fun k => h (by rw [map_smul, k, smul_zero])
 add_mem' {g h} u w := by
    refine ⟨(supportedMaps M N).add_mem u.1 w.1, ?_⟩
    intro C _ c a x
    by_cases e : DiskBasis.coeff c a g = 0
    · exact w.2 C c a fun d => x (by rw [map_add, e, d, add_zero])
    exact u.2 C c a e

lemma isPolynomialAt_zero (M N : Matching A B) (q) : IsPolynomialAt q (0 : StateMatrix M N) :=
  (polynomialSpace M N q).zero_mem

lemma IsPolynomialAt.smul (u : IsPolynomialAt q f) (r : ℂ) : IsPolynomialAt q (r • f) :=
  (polynomialSpace M N q).smul_mem _ u

lemma IsPolynomialAt.add_parameter_degree {k} (u : IsPolynomialAt q f) (t : IsParameterDegree k) :
    IsPolynomialAt (q+k) f := by
  refine ⟨u.1, fun C _ c a h => ?_⟩
  rw [add_comm q, add_sub_assoc]
  exact t.add (u.2 C c a h)

lemma IsPolynomialAt.add (u : IsPolynomialAt q f) (v : IsPolynomialAt q g) :
    IsPolynomialAt q (f+g) :=
  (polynomialSpace M N q).add_mem u v

theorem mem_lower_filtration_iff [Finite B] (u : IsPolynomialAt q f) :
    f ∈ filteredMaps M N (q-1) ↔ IsPolynomialAt (q-4) f := by
  let b := Matching.orbitCoordinates M N
  rw [DiskBasis.mem_filtration_iff b, isPolynomialAt_iff_coeff b]
  simp only [ne_eq]
  constructor
  · rintro ⟨w, i⟩
    refine ⟨w, fun a h => ?_⟩
    have k := (isParameterDegree_iff _).mp (u.2 _ b a h)
    have j := mt (i a) h
    rw [isParameterDegree_iff]; omega
  rintro ⟨w, i⟩
  refine ⟨w, fun a h => ?_⟩
  by_contra z
  have k := (isParameterDegree_iff _).mp (i a z)
  omega

end

end OAI.Geometry.Skein.TangleMovie.Foam

/-! ## Push components together, constraints on closed evaluation -/

namespace OAI.Geometry.Skein.TangleMovie.Foam

noncomputable section
open scoped Matrix BigOperators Classical
open Lee Lee.Complexes Lee.Complexes.Matching

attribute [-simp] sign_of_ne

namespace ComponentData
variable {P Q : Type}

instance : Add (ComponentData P) := ⟨fun F G => ⟨F.charge+G.charge, F.euler+G.euler, F.dots+G.dots⟩⟩

variable [Fintype P] [Fintype Q]

omit [Fintype P] in
@[simp] lemma charge_add (F G : ComponentData P) : (F+G).charge = F.charge + G.charge := rfl

lemma closedDegree_add (F G : ComponentData P) :
    (F+G).closedDegree = F.closedDegree + G.closedDegree := by
 unfold closedDegree; rw [← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun p _ => ?_
 change -(F.euler p+G.euler p) + (2 : ℤ)*↑(F.dots p+G.dots p) = _
 omega

lemma colorWeight_add (F G : ComponentData P) (x) :
    (F+G).colorWeight x = F.colorWeight x * G.colorWeight x := by
 unfold colorWeight; rw [← Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun p _ => ?_
 change traceRoot (x p) ^ (F.euler p+G.euler p) * dotValue (x p) ^ (F.dots p+G.dots p) = _
 rw [zpow_add₀ (traceRoot_ne_zero _), pow_add]
 ring

variable (f : P → Q)

def pushforward (F : ComponentData P) (f : P→Q) : ComponentData Q where
  charge := F.charge
  euler q := ∑ p, if f p = q then F.euler p else 0
  dots q := ∑ p, if f p = q then F.dots p else 0

omit [Fintype Q] in
@[simp] lemma charge_pushforward (F : ComponentData P) : (F.pushforward f).charge = F.charge := rfl

lemma closedDegree_pushforward (F : ComponentData P) :
    (F.pushforward f).closedDegree = F.closedDegree := by
  unfold closedDegree pushforward
  simp_rw [← Finset.sum_neg_distrib, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h (a : ℤ) (b : ℕ) (q : Prop) [Decidable q] :
      -(if q then a else 0) + (2 : ℤ) * ↑(if q then b else 0) =
      if q then -a+(2:ℤ)*b else 0 := by split<;>simp
  simp_rw [h]
  simp

lemma zpow_sum {P : Type}[Fintype P] {v : ℂ} (a : P→ℤ) (w : v ≠ 0) :
    v ^ ∑ p, a p = ∏ p, v ^ a p := by
  suffices ∀s : Finset P, v ^ ∑ p ∈ s, a p = ∏ p ∈ s, v ^ a p from this _
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert p s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,zpow_add₀ w,ih]

lemma colorWeight_pushforward (F : ComponentData P) (x) :
    (F.pushforward f).colorWeight x = F.colorWeight (x ∘ f) := by
  unfold colorWeight pushforward
  simp_rw [zpow_sum _ (traceRoot_ne_zero _), ←Finset.prod_pow_eq_pow_sum, ←Finset.prod_mul_distrib]
  rw [Finset.prod_comm]
  have h (a : ℤ) (b : ℕ) (q : Prop) [Decidable q] (u v : ℂ) :
      u ^ (if q then a else 0) * v ^ (if q then b else 0) =
      if q then u^a * v^b else 1 := by split <;> simp
  simp_rw [h]
  simp

/-- Phase-only adjustments. -/
def ofCharge (P : Type) (s : Charge) : ComponentData P where
  charge := s
  euler _ := 0
  dots _ := 0

@[simp] lemma closedDegree_ofCharge (s : Charge) : (ofCharge P s).closedDegree = 0 := by
  simp [ofCharge, closedDegree]

@[simp] lemma colorWeight_ofCharge (x) (s : Charge) : (ofCharge P s).colorWeight x = 1 := by
  simp [ofCharge, colorWeight]

omit [Fintype P] in
@[simp] lemma charge_ofCharge (s) : (ofCharge P s).charge = s := rfl

lemma isParameterDegree_component (d g : ℕ)
    (e : (∑ c, traceRoot c ^ (2 - 2*(g : ℤ)) * dotValue c ^ d) ≠ 0) :
    IsParameterDegree (-(2-2*(g : ℤ)) + 2*d) := by
  have i : ((d : ℤ) + 1 - g) % 2 = 0 := by
    by_contra h
    have a : 1 - (g:ℤ) + d = 1 + 2*((1-g+(d:ℤ))/2) := by omega
    have y (c : Color) :
        traceRoot c ^ (2 - 2*(g : ℤ)) * dotValue c ^ d = sign c / 2^d := by
      unfold dotValue
      rw [div_pow, ←mul_div_assoc,
        show 2-2*(g:ℤ) = 2*(1-(g:ℤ)) from by ring,
        zpow_mul, traceRoot_zpow_two, ← zpow_natCast (a := sign c), ← zpow_add₀ (sign_ne_zero c),
        a, zpow_add₀ (sign_ne_zero c), zpow_mul, sign_zpow_two]
      simp
    exact e (by rw [Fintype.sum_bool, y, y, ←add_div, sign_true, sign_false]; ring)
  rw [isParameterDegree_iff]; omega

theorem isParameterDegree_of_eval_ne_zero {F : ComponentData P} (h : F.HasClosedGenus)
    (e : F.eval ≠ 0) :
    IsParameterDegree F.closedDegree := by
  unfold eval colorWeight at e
  have t := Fintype.prod_sum (fun (p : P) c => traceRoot c ^ F.euler p * dotValue c ^ F.dots p)
  change _ = ∑ x : Colors P, _ at t
  rw [← t] at e
  exact isParameterDegree_sum fun p => by
    obtain ⟨g, k⟩ := h p
    have i := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul e) p (Finset.mem_univ _)
    dsimp at i ⊢
    rw [k] at i ⊢
    exact isParameterDegree_component _ _ i

end ComponentData

variable {P Q R : Type}

structure GluesColorings (f : P → R) (g : Q → R) (S : Colors P → Colors Q → Prop) : Prop where
  compatible (x : Colors R) : S (x ∘ f) (x ∘ g)
  injective : Function.Injective (fun x : Colors R => (x ∘ f, x ∘ g))
  exists_lift (u w) : S u w → ∃ x : Colors R, x ∘ f = u ∧ x ∘ g = w

variable [Fintype P] [Fintype Q] [Fintype R]

lemma GluesColorings.sum_eq {f : P→R} {g : Q→R} {S} (k : GluesColorings f g S)
    (u : Colors R → ℂ) (w : Colors P → Colors Q → ℂ)
    (c : ∀ x, u x = w (x ∘ f) (x ∘ g)) :
    ∑ x, u x = ∑ x, ∑ y, if S x y then w x y else 0 := by
  let z (t : Colors P × Colors Q) := if S t.1 t.2 then w t.1 t.2 else 0
  apply Eq.trans _ (Fintype.sum_prod_type z)
  let i := fun x : Colors R => (x ∘ f, x ∘ g)
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.image i Finset.univ))]
  · rw [Finset.sum_image k.injective.injOn]
    exact Finset.sum_congr rfl fun x _=> by simp [c,z,k.compatible]
  intro b _ e
  exact ite_eq_right fun h => by
    obtain ⟨x, l, r⟩ := k.exists_lift _ _ h
    exact e (Finset.mem_image.mpr ⟨x, by simp, Prod.ext l r⟩)

end

end OAI.Geometry.Skein.TangleMovie.Foam
