module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Schur
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Weyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Plane.Null

/-!
# From Schur conditions to a pocket minor

Mend high equations to target precision, representing low
column effects exactly in the Weyl image algebra. Apply Weyl
perturbation lemma and plane calculation, account for prices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open MvPolynomial
namespace Schur

universe u
variable {Row Col d R : Type} [CommRing R]
variable {I : Type u} (M : I → Model Row Col d R)

/-! ## Image algebra -/

abbrev Ops := ∀ i, AddMonoid.End (M i).Signal

/-- We reason abstractly with an image algebra; first prove
it exists. -/
structure Realization [DecidableEq d] where
  W : Type u
  [ring : Ring W]
  [algebra : Algebra R W]
  x : MvPolynomial d R →ₐ[R] W
  D : MvPolynomial d R →ₐ[R] W
  pair : Weyl.Pair x D
  act (i : I) : W →+* AddMonoid.End (M i).Signal
  coef (i : I) (r : R) : act i (algebraMap R W r) = (M i).coef r
  coord (i : I) (j : d) : act i (x (X j)) = (M i).x j
  diff (i : I) (j : d) : act i (D (X j)) = (M i).diff j

attribute [instance] Realization.ring Realization.algebra

lemma realize [DecidableEq d] (h : ∀ i, (M i).Relations) :
    Nonempty (Realization M) := by
  let C : R →+* Ops M := RingHom.pi (fun i => (M i).coef)
  let t : d → Ops M := fun j i => (M i).x j
  let z : d → Ops M := fun j i => (M i).diff j
  let A := Subring.closure (Set.range C ∪ (Set.range t ∪ Set.range z))
  let c := C.codRestrict A (fun _ => Subring.subset_closure (Or.inl ⟨_, rfl⟩))
  let x (j : d) : A := ⟨t j, Subring.subset_closure (Or.inr (Or.inl ⟨_, rfl⟩))⟩
  let D (j : d) : A := ⟨z j, Subring.subset_closure (Or.inr (Or.inr ⟨_, rfl⟩))⟩
  have gen (P : A → Prop) (pc : ∀ r, P (c r)) (px : ∀ i, P (x i)) (pd : ∀ i, P (D i))
      (add : ∀ a b, P a → P b → P (a+b))
      (mul : ∀ a b, P a → P b → P (a*b)) :
      ∀ w, P w := by
    have neg (a : A) (pa : P a) : P (-a) := by
      simpa only [map_neg, map_one, neg_one_mul] using mul _ _ (pc (-1)) pa
    rintro ⟨w, hw⟩
    refine Subring.closure_induction (p := fun w h => P ⟨w,h⟩) ?_ ?_ ?_
      (fun _ _ _ _ => add _ _) (fun _ _ => neg _) (fun _ _ _ _ => mul _ _) hw
    · rintro _ (⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩)
      · exact pc _
      · exact px _
      · exact pd _
    · simpa only [map_zero] using! pc 0
    · simpa only [map_one] using! pc 1
  let : Algebra R A := c.toAlgebra' fun r => by
    refine gen (Commute (c r)) (fun _ => (Commute.all _ _).map c)
      ?_ ?_ (fun _ _ => Commute.add_right) (fun _ _ => Commute.mul_right)
    · intro j
      exact Subtype.ext (funext fun i => (h i).cx r j)
    · intro j
      exact Subtype.ext (funext fun i => (h i).cd r j)
  obtain ⟨x', hx⟩ := Weyl.fromPoly (R := R) x
    (fun j k => Subtype.ext (funext fun i => (h i).xx j k))
  obtain ⟨D', hD⟩ := Weyl.fromPoly (R := R) D
    (fun j k => Subtype.ext (funext fun i => (h i).dd j k))
  refine ⟨{
    W := A
    x := x'
    D := D'
    pair := ?_
    act := fun i => (Pi.evalRingHom _ i).comp A.subtype
    coef := fun _ _ => rfl
    coord := fun _ _ => by rw [hx]; rfl
    diff := fun _ _ => by rw [hD]; rfl
  }⟩
  constructor
  · intro j k
    rw [hx, hD]
    refine Subtype.ext (funext fun i => ?_)
    have hd := (h i).dx j k
    split <;> split at hd <;> first | exact hd | contradiction
  · simp only [hx, hD]
    exact gen

end Schur
namespace Model
variable {Row Col d R : Type} [CommRing R]

/-- Precision H high correction. -/
def close (m : Model Row Col d R) : ℕ → m.High → m.Cmd
  | 0 => fun _ => 0
  | H+1 => fun g =>
      m.mend g + close m H (g - m.high (m.mend g))

/-- Low column, corrected for high residual. -/
def column (m : Model Row Col d R) (H : ℕ) (j : Col) (v : m.Signal) :=
  m.seed j v - close m H (m.high (m.seed j v))

end Model

namespace Schur
universe u
variable {Row Col d R : Type} [CommRing R]
variable {I : Type u} {M : I → Model Row Col d R} {R₀ : Type} [CommRing R₀]

/-! ## Identification of effective low system -/

section
variable [DecidableEq d]
variable (V : Realization M)

lemma coherent {f} (hf : Coherent M f) :
    ∃ w : V.W, ∀ i v, f i v = V.act i w v := by
  induction hf with
  | coef r =>
    exact ⟨_, fun i v => congrArg (· v) (V.coef i r).symm⟩
  | x j =>
    exact ⟨_, fun i v => congrArg (· v) (V.coord i j).symm⟩
  | diff j =>
    exact ⟨_, fun i v => congrArg (· v) (V.diff i j).symm⟩
  | add hf hg ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁; obtain ⟨b, hb⟩ := ih₂
    exact ⟨a+b, fun _ _ => by dsimp only; rw [ha, hb, map_add]; rfl⟩
  | comp hf hg ih₁ ih₂ =>
    obtain ⟨a, ha⟩ := ih₁; obtain ⟨b, hb⟩ := ih₂
    exact ⟨a*b, fun _ _ => by dsimp only; rw [ha, hb, map_mul]; rfl⟩

variable {A : Matrix Row Col (MvPolynomial (Option d) R₀)}
  {base : R₀ →+* R} {τ ζ : R}
  {Hi : (∀ i, (M i).Signal → (M i).High) → Prop}
  (h : Schur M A base τ ζ Hi)
include h

lemma close_coherent {g} (hg : Hi g) (r : Row) (H : ℕ) :
    ∃ w : V.W, ∀ i v, (M i).low r ((M i).close H (g i v)) =
      (M i).coef τ (V.act i w v) := by
  induction H generalizing g with
  | zero =>
    exact ⟨0, fun i v => by simp [Model.close]⟩
  | succ H ih =>
    obtain ⟨f, hf, hm⟩ := h.mend_low hg r
    obtain ⟨w, hw⟩ := coherent V hf
    obtain ⟨w', hw'⟩ := ih (h.mend_high hg)
    exact ⟨w+w', fun _ _ => by rw [Model.close, map_add, hm, hw, hw', map_add, ← map_add]; rfl⟩

lemma system (φ : MvPolynomial (Option d) R₀ →+* V.W)
    (hc : ∀ r, φ (C r) = algebraMap R V.W (base r))
    (hx : ∀ j, φ (X (some j)) = V.D (X j))
    (hz : φ (X none) = algebraMap R V.W ζ)
    (H : ℕ) :
    ∃ T : Matrix Row Col V.W, ∀ i r j v,
      (M i).low r ((M i).column H j v) =
        V.act i ((A.map φ + τ • T) r j) v := by
  have cell (r : Row) (j : Col) :
      ∃ w : V.W, ∀ i v,
        (M i).low r ((M i).column H j v) =
          V.act i (φ (A r j) + τ • w) v := by
    obtain ⟨f, hf, hseed⟩ := h.seed_low j r
    obtain ⟨w, hw⟩ := coherent V hf
    obtain ⟨w', hw'⟩ := h.close_coherent V (h.seed_high j) r H
    refine ⟨w-w', fun i v => ?_⟩
    specialize hseed i ((V.act i).comp φ)
      (fun r => by rw [RingHom.comp_apply, hc, V.coef])
      (fun j => by rw [RingHom.comp_apply, hx, V.diff])
      (by rw [RingHom.comp_apply, hz, V.coef])
    rw [Model.column, map_sub, hseed, hw, hw', add_sub_assoc, ← map_sub,
      map_add, Algebra.smul_def, map_mul, V.coef, map_sub (V.act i)]
    rfl
  choose T hT using cell
  exact ⟨Matrix.of T, fun i r j => hT r j i⟩

/-! ## Plane input and perturbation -/

variable [Fintype Row] [DecidableEq Row] [Fintype Col]

/-- The result needed from the perturbation calculation:
an explicit low system, along with a precision payment
of a scalar by this system. -/
def Paid (H : ℕ) (τ δ : R) : Prop :=
  ∃ (U : Matrix Row Col V.W),
    (∀ i r j v, (M i).low r ((M i).column H j v) = V.act i (U r j) v) ∧
    ∃ B F, δ • (1 : Matrix Row Row V.W) = U * B + τ^H • F

omit h [Fintype Row] in
lemma Paid.mul {H : ℕ} {δ : R} (p : Paid V H τ δ) (r : R) :
    Paid V H τ (δ*r) := by
  obtain ⟨U, eU, B, F, eq⟩ := p
  refine ⟨U, eU, r • B, r • F, ?_⟩
  rw [mul_comm, mul_smul, eq, smul_add, Matrix.mul_smul, smul_comm r]

lemma perturb [Fintype d] [Algebra ℚ R] {e : R₀} {m : ℕ}
    (powers : ∀ j : Option d, ∃ B, A * B =
      (C e * X j ^ m) • (1 : Matrix Row Row (MvPolynomial (Option d) R₀)))
    (H : ℕ) :
    ∃ (a : ℕ) (b : R),
      let k := m * Fintype.card (Row × (d → Fin m))
      Paid V H τ (base e ^ a * ζ ^ k + τ*b) := by
  let φ := V.D.toRingHom.comp
    (eval₂Hom (C.comp base) (fun j : Option d => j.elim (C ζ) X))
  have hc (r) : φ (C r) = algebraMap R V.W (base r) := by
    rw [RingHom.comp_apply, eval₂Hom_C]
    exact V.D.commutes _
  have hx (j) : φ (X (some j)) = V.D (X j) := by
    rw [RingHom.comp_apply, eval₂Hom_X']
    rfl
  have hz : φ (X none) = algebraMap R V.W ζ := by
    rw [RingHom.comp_apply, eval₂Hom_X']
    exact V.D.commutes _
  obtain ⟨T, hT⟩ := h.system V φ hc hx hz H
  let U := A.map φ + τ • T
  have paid (j : Option d) : ∃ B F,
      base e • Matrix.scalar Row (φ (X j) ^ m) = U*B + τ • F := by
    obtain ⟨B, hB⟩ := powers j
    refine ⟨B.map φ, -(T*B.map φ), ?_⟩
    rw [Matrix.add_mul, Matrix.smul_mul, smul_neg, add_neg_cancel_right,
      ← Matrix.map_mul, hB]
    ext
    rw [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul,
      map_pow, hc, Matrix.one_apply, Algebra.smul_def]
    split <;> simp
  have spatial (j) : ∃ B F,
      base e • Matrix.scalar Row (V.D (X j ^ m)) = U*B + τ • F := by
    rw [map_pow, ← hx]
    exact paid _
  have axial : ∃ B F, (base e * ζ^m) • (1 : Matrix Row Row V.W) = U*B + τ • F := by
    rw [mul_smul, Algebra.smul_def (ζ^m), mul_one]
    simpa only [hz, ← map_pow] using! paid none
  obtain ⟨a, b, B, F, eq⟩ := Weyl.perturb V.pair U τ ζ (base e) m H spatial axial
  exact ⟨a, b, U, hT, B, F, eq⟩

end

/-! ## Fee accounting on whole families

We use challenges: to show there's a uniform c in the conclusion,
simply take as index the type of *all* challenges, and solve
with bounds up to limited charges. -/

structure Trial (M : I → Model Row Col d R) (δ : R) where
  i : I
  loss : ℝ
  nonneg : 0 ≤ loss
  opens : (M i).Opens δ loss
  p : ℝ
  f : Row → (M i).Signal
  g : (M i).High
  feeF : ∀ r, f r ∈ (M i).feeS.pays p
  feeG : g ∈ (M i).feeH.pays p

section
variable {J : Type u}
  {S T : J → Type} [∀ j, AddCommGroup (S j)] [∀ j, AddCommGroup (T j)]
  {fee : ∀ j, Fees (S j)} {q p : J → ℝ}

def Bound (fee : ∀ j, Fees (S j)) (q p : J → ℝ) (f : ∀ j, S j) (c : ℝ) : Prop :=
  ∀ j, f j ∈ (fee j).pays (p j - c*q j)

lemma Bound.more {f : ∀ j, S j} {c d : ℝ} (hf : Bound fee q p f c)
    (hq : ∀ j, 0 ≤ q j) (hcd : c ≤ d) :
    Bound fee q p f d :=
  fun j => (fee j).mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hcd (hq j)) _) (hf j)

/-- Bounds with some uniform charge. -/
def limited (fee : ∀ j, Fees (S j)) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (p : J → ℝ) : AddSubgroup (∀ j, S j) where
  carrier := {f | ∃ c, Bound fee q p f c}
  zero_mem' := ⟨0, fun _ => AddSubgroup.zero_mem _⟩
  neg_mem' := by
    rintro _ ⟨c, hf⟩
    exact ⟨c, fun _ => AddSubgroup.neg_mem _ (hf _)⟩
  add_mem' := by
    rintro _ _ ⟨a, hf⟩ ⟨b, hg⟩
    exact ⟨max a b, fun _ => AddSubgroup.add_mem _
      (hf.more hq (le_max_left ..) _) (hg.more hq (le_max_right ..) _)⟩

lemma limited_anti {hq : ∀ j, 0 ≤ q j} :
    Antitone (limited fee q hq) := by
  rintro p r h _ ⟨c, hf⟩
  exact ⟨c, fun j => (fee j).mono (sub_le_sub_right (h j) _) (hf j)⟩

lemma limited_map {hq : ∀ j, 0 ≤ q j} {f : ∀ j, S j} {g : ∀ j, T j}
    {fee' : ∀ j, Fees (T j)} {r : J → ℝ}
    (hf : f ∈ limited fee q hq p) {c : ℝ}
    (h : ∀ j a, f j ∈ (fee j).pays (p j - a) →
      g j ∈ (fee' j).pays (r j - a - c*q j)) :
    g ∈ limited fee' q hq r := by
  obtain ⟨b, hf⟩ := hf
  exact ⟨b+c, fun j => by rw [add_mul, ← sub_sub]; exact h _ _ (hf j)⟩

lemma eventual {hq : ∀ j, 0 ≤ q j} {f}
    (hf : f ∈ limited fee q hq p) :
    ∀ᶠ c in Filter.atTop, Bound fee q p f c := by
  obtain ⟨b, hf⟩ := hf
  exact Filter.eventually_atTop.mpr ⟨b, fun _ h => hf.more hq h⟩

end

section
variable {δ : R}

namespace Trial

abbrev q (j : Trial M δ) := (M j.i).q

abbrev low :=
  limited (fun j : Trial M δ => (M j.i).feeS) q (fun _ => Model.q_nonneg _)
abbrev high :=
  limited (fun j : Trial M δ => (M j.i).feeH) q (fun _ => Model.q_nonneg _)
abbrev cmd :=
  limited (fun j : Trial M δ => (M j.i).feeC) q (fun _ => Model.q_nonneg _)

def gain (r : Trial M δ → ℝ) (H : ℕ) (j : Trial M δ) :=
  r j + H*(M j.i).t

lemma gain_mono {r s : Trial M δ → ℝ} (h : r ≤ s) (H : ℕ) :
    gain r H ≤ gain s H :=
  fun j => add_le_add_left (h j) _

lemma enough [Finite Row] {H : ℕ}
    (u : ∀ j : Trial M δ, (M j.i).Cmd)
    (hu : u ∈ cmd (p - loss))
    (hl : ∀ r, (fun j => (M j.i).low r (u j) - j.f r) ∈ low (gain (p - loss) H))
    (hh : (fun j => (M j.i).high (u j) - j.g) ∈ high (gain (p - loss) H)) :
    ∃ c, Key M δ H c := by
  obtain ⟨c, ⟨hu, hh⟩, hl⟩ :=
    (((eventual hu).and (eventual hh)).and
      (Filter.eventually_all.mpr (fun r => eventual (hl r)))).exists
  refine ⟨c, fun i b hb op a f g hf hg => ?_⟩
  let j : Trial M δ := ⟨i, b, hb, op, a, f, g, hf, hg⟩
  have eq : a + (H*(M i).t - (b+c*(M i).q)) =
      gain (p-loss) H j - c*q j := by
    change _ = a - b + H*(M i).t - c*(M i).q
    ring
  rw [eq, ← sub_sub]
  exact ⟨u j, hu j, fun r => hl r j, hh j⟩

lemma initialF (r : Row) :
    (fun j : Trial M δ => j.f r) ∈ low p :=
  ⟨0, fun j => by rw [zero_mul, sub_zero]; exact j.feeF r⟩
lemma initialG :
    (fun j : Trial M δ => j.g) ∈ high p :=
  ⟨0, fun j => by rw [zero_mul, sub_zero]; exact j.feeG⟩

lemma divide {y : ∀ j : Trial M δ, (M j.i).Signal} (hy : y ∈ low p) :
    ∃ v ∈ low (p-loss), ∀ j, (M j.i).coef δ (v j) = y j := by
  obtain ⟨c, hy⟩ := hy
  choose v hv eq using fun j : Trial M δ => j.opens _ _ (hy j)
  exact ⟨v, ⟨c, fun j => by rw [Pi.sub_apply, sub_right_comm]; exact hv j⟩, eq⟩

end Trial

open Trial

variable [DecidableEq d]
variable {A : Matrix Row Col (MvPolynomial (Option d) R₀)}
  {base : R₀ →+* R} {τ ζ : R}
  {Hi : (∀ i, (M i).Signal → (M i).High) → Prop}
  (h : Schur M A base τ ζ Hi)
  {r : Trial M δ → ℝ}
include h

lemma seed_ok (k : Col) {z} (hz : z ∈ low r) :
    (fun j : Trial M δ => (M j.i).seed k (z j)) ∈ cmd r := by
  obtain ⟨_, hb⟩ := h.bounds
  exact limited_map hz (fun _ _ => (hb _).seed _ _ _)

lemma high_ok {z} (hz : z ∈ cmd r) :
    (fun j : Trial M δ => (M j.i).high (z j)) ∈ high r := by
  obtain ⟨_, hb⟩ := h.bounds
  exact limited_map hz (fun _ _ => (hb _).high _ _)

lemma low_ok (k : Row) {z} (hz : z ∈ cmd r) :
    (fun j : Trial M δ => (M j.i).low k (z j)) ∈ low r := by
  obtain ⟨_, hb⟩ := h.bounds
  exact limited_map hz (fun _ _ => (hb _).low _ _ _)

lemma mend_ok {z} (hz : z ∈ high r) :
    (fun j : Trial M δ => (M j.i).mend (z j)) ∈ cmd r := by
  obtain ⟨_, hb⟩ := h.bounds
  exact limited_map hz (fun _ _ => (hb _).mend _ _)

lemma close_ok (H : ℕ) {z} (hz : z ∈ high r) :
    (fun j : Trial M δ => (M j.i).close H (z j)) ∈ cmd r := by
  induction H generalizing z with
  | zero => exact (cmd _).zero_mem
  | succ H ih =>
    have u := h.mend_ok hz
    exact (cmd _).add_mem u (ih ((high _).sub_mem hz (h.high_ok u)))

lemma close_error (H : ℕ) {z} (hz : z ∈ high r) :
    (fun j : Trial M δ => (M j.i).high ((M j.i).close H (z j)) - z j) ∈ high (gain r H) := by
  induction H generalizing z r with
  | zero =>
    rw [show gain r 0 = r by funext j; simp [gain]]
    exact (high _).sub_mem (h.high_ok (h.close_ok 0 hz)) hz
  | succ H ih =>
    obtain ⟨c, hb⟩ := h.bounds
    have step :
        (fun j : Trial M δ => z j - (M j.i).high ((M j.i).mend (z j))) ∈ high (gain r 1) := by
      refine limited_map (c := c) hz (fun j a hy => ?_)
      rw [← neg_sub _ (z j), gain, Nat.cast_one, one_mul, add_sub_right_comm]
      exact AddSubgroup.neg_mem _ ((hb _).error _ _ hy)
    rw [show gain r (H+1) = gain (gain r 1) H by
      funext j; simp only [gain, Nat.cast_add, Nat.cast_one]; ring]
    simpa only [Model.close, map_add, sub_sub_eq_add_sub, add_comm] using ih step

lemma column_ok (k : Col) (H : ℕ) {z} (hz : z ∈ low r) :
    (fun j : Trial M δ => (M j.i).column H k (z j)) ∈ cmd r :=
  (cmd _).sub_mem (h.seed_ok k hz) (h.close_ok H (h.high_ok (h.seed_ok k hz)))

lemma column_high (k : Col) (H : ℕ) {z} (hz : z ∈ low r) :
    (fun j : Trial M δ => (M j.i).high ((M j.i).column H k (z j))) ∈ high (gain r H) := by
  have neg := (high _).neg_mem (h.close_error H (h.high_ok (h.seed_ok k hz)))
  convert neg using 1
  funext j
  rw [Model.column, map_sub, Pi.neg_apply, neg_sub]

variable (V : Realization M)

lemma act_ok (w : V.W) (z) (hz : z ∈ low r) :
    (fun j : Trial M δ => V.act j.i w (z j)) ∈ low r := by
  obtain ⟨_, hb⟩ := h.bounds
  revert w z
  refine V.pair.generate _ ?_ ?_ ?_ ?_ ?_
  · intro a z hz
    obtain ⟨_, ha⟩ := h.cheap a
    simp only [V.coef]
    exact limited_map hz (fun _ _ => ha _ _ _)
  · intro a z hz
    simp only [V.coord]
    exact limited_map hz (fun _ _ => (hb _).x _ _ _)
  · intro a z hz
    simp only [V.diff]
    exact limited_map hz (fun _ _ => (hb _).diff _ _ _)
  · intro a b ha hb z hz
    simp only [map_add]
    exact (low _).add_mem (ha _ hz) (hb _ hz)
  · intro a b ha hb z hz
    simp only [map_mul]
    exact ha _ (hb _ hz)

lemma tau_pow (H : ℕ) {z} (hz : z ∈ low r) :
    (fun j : Trial M δ => (M j.i).coef (τ^H) (z j)) ∈ low (gain r H) := by
  induction H with
  | zero =>
    rw [show gain r 0 = r by funext j; simp [gain]]
    simpa only [pow_zero, map_one] using! hz
  | succ H ih =>
    simp only [pow_succ', map_mul]
    obtain ⟨c, hb⟩ := h.bounds
    refine limited_map (c := c) ih (fun j a hy => ?_)
    have eq : gain r (H+1) j - a = gain r H j - a + (M j.i).t := by
      simp only [gain, Nat.cast_add, Nat.cast_one]; ring
    rw [eq]
    exact (hb _).tau _ _ hy

/-- Low target can be issued up to precision H, at price r,
leaving high rows quiet up to the same precision. -/
def Issued (r : Trial M δ → ℝ) (H : ℕ)
    (z : Row → ∀ j : Trial M δ, (M j.i).Signal) : Prop :=
  ∃ u ∈ cmd r,
    (∀ i, (fun j : Trial M δ => (M j.i).low i (u j) - z i j) ∈ low (gain r H)) ∧
    (fun j : Trial M δ => (M j.i).high (u j)) ∈ high (gain r H)

omit h [DecidableEq d] in
lemma issued_sum {α : Type} [Fintype α] {H : ℕ} {z : α → _}
    (hz : ∀ a, Issued r H (z a)) : Issued r H (∑ a, z a) := by
  choose u hu hl hh using hz
  refine ⟨∑ a, u a, AddSubgroup.sum_mem _ (fun _ _ => hu _), ?_, ?_⟩
  · intro i
    convert AddSubgroup.sum_mem (low _) (t := Finset.univ) (fun a _ => hl a i) using 1
    funext j
    simp only [Finset.sum_apply, map_sum, Finset.sum_sub_distrib]
  · convert AddSubgroup.sum_mem (high _) (t := Finset.univ) (fun a _ => hh a) using 1
    funext j
    simp only [Finset.sum_apply, map_sum]

omit h [DecidableEq d] in
lemma Issued.approx {H : ℕ} {z z'} (hz : Issued r H z)
    (hd : ∀ i, z' i - z i ∈ low (gain r H)) :
    Issued r H z' := by
  obtain ⟨u, hu, hl, hh⟩ := hz
  refine ⟨u, hu, ?_, hh⟩
  intro i
  convert (low _).sub_mem (hl i) (hd i) using 1
  funext j
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

variable [Fintype Col] [DecidableEq Row] {H : ℕ}

lemma issue_one (paid : Paid V H τ δ) (k : Row) {y} (hy : y ∈ low (p (M := M) (δ := δ))) :
    Issued (p-loss) H (fun i j => if i = k then y j else 0) := by
  obtain ⟨U, hU, B, F, eq⟩ := paid
  obtain ⟨v, hv, hd⟩ := Trial.divide hy
  let z (a : Col) (i : Row) (j : Trial M δ) :=
    V.act j.i (U i a) (V.act j.i (B a k) (v j))
  have hz (a) : Issued (p-loss) H (z a) := by
    have hb := h.act_ok V (B a k) v hv
    refine ⟨_, h.column_ok a H hb, ?_, h.column_high a H hb⟩
    intro i
    simp only [hU, z, sub_self]
    exact (low _).zero_mem
  apply (issued_sum hz).approx
  intro i
  convert h.tau_pow H (h.act_ok V (F i k) v hv) using 1
  funext j
  simp only [Pi.sub_apply, Finset.sum_apply]
  have e := congrFun (congrFun eq i) k
  apply sub_eq_iff_eq_add'.mpr
  calc
    _ = V.act j.i ((δ • (1 : Matrix Row Row V.W)) i k) (v j) := by
      rw [Matrix.smul_apply, Matrix.one_apply]
      split
      · rw [Algebra.smul_def, mul_one, V.coef, hd]
      · rw [smul_zero, map_zero]; rfl
    _ = _ := by
      rw [e, Matrix.add_apply, map_add, Matrix.smul_apply, Algebra.smul_def, map_mul,
        V.coef, Matrix.mul_apply, map_sum]
      let ev : AddMonoid.End (M j.i).Signal →+ (M j.i).Signal :=
        { toFun := fun a => a (v j), map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev (_ + _) = _
      rw [map_add, map_sum]
      simp only [map_mul]
      rfl

lemma issue [Fintype Row] (paid : Paid V H τ δ)
    {y : Row → ∀ j : Trial M δ, (M j.i).Signal} (hy : ∀ i, y i ∈ low p) :
    Issued (p-loss) H y := by
  convert issued_sum (fun k => h.issue_one V paid k (hy k)) using 1
  funext i j
  simp [Finset.sum_apply]

lemma key [Fintype Row] (paid : Paid V H τ δ) :
    ∃ c, Key M δ H c := by
  have hgap : p (M := M) (δ := δ) - loss ≤ p :=
    fun j => sub_le_self _ j.nonneg
  let v (j : Trial M δ) := (M j.i).close H j.g
  have hv : v ∈ cmd p := h.close_ok H initialG
  obtain ⟨u, hu, hl, hh⟩ := h.issue V paid (fun i =>
    (low _).sub_mem (initialF i) (h.low_ok i hv))
  apply Trial.enough _ ((cmd _).add_mem hu (limited_anti hgap hv))
  · intro i
    convert hl i using 1
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, map_add, sub_sub_eq_add_sub]
  · convert (high _).add_mem hh
      (limited_anti (gain_mono hgap H) (h.close_error H initialG)) using 1
    funext j
    rw [Pi.add_apply, map_add, add_sub_assoc]
    rfl

end

/-! ## Result -/

/-- Schur-parametrix theorem. Some fixed ζ-power works for the
given plane matrix/reference. Then for any family of Schur
problems and desired precision, one can choose a denominator

* serving as key (as does any multiple),
* reducing mod τ to that ζ-power times an element equal to one
  at reference.

That we can serve any multiple is useful when clearing
denominators from probe formulas later. -/
public theorem parametrix [Fintype Row] [Fintype Col] [Fintype d] [DecidableEq d]
    [Algebra ℚ R] [Algebra ℂ R₀]
    {A : Matrix Row Col (MvPolynomial (Option d) R₀)}
    {ref : R₀ →ₐ[ℂ] ℂ}
    (plane : Plane ref A) (base : R₀ →+* R) (τ ζ : R) :
    ∃ k : ℕ, ∀ {I : Type u} (M : I → Model Row Col d R) {Hi : _},
      Schur M A base τ ζ Hi → ∀ H : ℕ,
        ∃ (e : R₀) (b : R), ref e = 1 ∧
          ∀ δ, base e * ζ^k + τ*b ∣ δ → ∃ c, Key M δ H c := by
  classical
  obtain ⟨m, e, he, powers⟩ := Plane.powers plane
  refine ⟨m * Fintype.card (Row × (d → Fin m)), ?_⟩
  intro I M Hi h H
  obtain ⟨V⟩ := realize M h.relations
  obtain ⟨a, b, paid⟩ := h.perturb V powers H
  refine ⟨e^a, b, by rw [map_pow, he, one_pow], ?_⟩
  rw [map_pow]
  rintro _ ⟨r, rfl⟩
  exact h.key V (Paid.mul V paid r)

end Schur

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor
