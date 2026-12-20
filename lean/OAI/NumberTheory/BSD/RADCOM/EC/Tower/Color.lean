module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.QField

/-!
# Curve colors and coefficients

There are two colors, E and M; we think of two elliptic curves, E arbitrary
and M a particular auxiliary CM curve (possibly the same as E).
Colors decorate axes of matrices. We always use different colors even if
the two curves coincide. The canonical axes for the division tower are
`ℕ`, colored E on evens and M on odds.

`QMat.Graded`: entries vanish across colors, and within each color lie
in a specified set of coefficients. Particular cases:

* `QMat.Allowed`: canonical axes; ℚ on E and ℚ(i) on M. Used for actual
  widths and substitutions on the division tower.
* `QMat.Tint`: same with ℝ, ℂ. Used for limiting widths.
* `QMat.Integral`: on given axes; ℤ or ℤ[i] (the latter requires M and an
  additional flag). Used at ordinary elliptic levels.
* `QMat.Ray` and `QMat.TintRay`: for rows of a given color, on canonical
  axes.
* `QMat.Colored`: on given axes; all quaternion coefficients.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

inductive Color
  | E
  | M
deriving DecidableEq, Inhabited

instance : Fintype Color := ⟨{.E, .M}, by rintro (_|_) <;> simp⟩

/-- Canonical color of a natural-number axis. -/
def color (i : ℕ) : Color := if i % 2 = 0 then .E else .M

@[simp] lemma color_zero : color 0 = .E := rfl
@[simp] lemma color_one : color 1 = .M := rfl


/-- Axis of a given color. -/
def Color.axis (c : Color) (n : ℕ) : ℕ :=
  match c with
  | .E => 2 * n
  | .M => 2 * n + 1

@[simp] lemma color_axis (c : Color) (n : ℕ) : color (c.axis n) = c := by
  cases c <;> simp [Color.axis, color, Nat.add_mod]

@[simp] lemma Color.axis_div_two (c : Color) (n : ℕ) : c.axis n / 2 = n := by
  cases c <;> unfold Color.axis <;> dsimp <;> omega

@[simp] lemma axis_color (i : ℕ) : (color i).axis (i / 2) = i := by
  unfold color
  split <;> simp only [Color.axis] <;> omega

instance (c : Color) : Infinite {i : ℕ // color i = c} :=
  Infinite.of_injective (fun n => ⟨c.axis n, color_axis _ _⟩) <| by
    intro n m h
    exact (c.axis_div_two n).symm.trans
      ((congrArg (fun i => i.val / 2) h).trans (c.axis_div_two m))

/-- Subring of ℍ closed under adjoint. -/
structure QSubring extends Subring ℍ where
  star_mem' : ∀ {q}, q ∈ carrier → star q ∈ carrier

namespace QSubring

instance : SetLike QSubring ℍ where
  coe K := K.carrier
  coe_injective := by
    rintro ⟨F, h⟩ ⟨G, k⟩ he
    have : F = G := SetLike.ext' he
    cases this; rfl

instance : PartialOrder QSubring := .ofSetLike QSubring ℍ

instance : SubringClass QSubring ℍ where
  one_mem S := S.one_mem'
  zero_mem S := S.zero_mem'
  add_mem {S} := S.add_mem'
  neg_mem {S} := S.neg_mem'
  mul_mem {S} := S.mul_mem'

instance : StarMemClass QSubring ℍ where
  star_mem := @star_mem'

end QSubring

def qInt : QSubring where
  toSubring := (Int.castRingHom ℍ).range
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (star_intCast _).symm⟩

def qIntI : QSubring where
  carrier := {x | ∃ a b : ℤ, ↑a + ↑b * qi = x}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩; exact ⟨a+c, b+d, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩; exact ⟨-a, -b, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a*c-b*d, a*d+b*c, by ext <;> simp⟩
  star_mem' := by
    rintro _ ⟨a,b,rfl⟩; exact ⟨a, -b, by ext <;> simp⟩

lemma mem_qInt {x : ℍ} : x ∈ qInt ↔ ∃ a : ℤ, ↑a = x := Iff.rfl

lemma mem_qIntI {x : ℍ} : x ∈ qIntI ↔ ∃ a b : ℤ, ↑a + ↑b * qi = x := Iff.rfl

lemma qInt_le (F : QSubring) : qInt ≤ F := by
  rintro _ ⟨x,rfl⟩; exact intCast_mem _ _

@[simp] lemma qi_mem_qIntI : qi ∈ qIntI := mem_qIntI.mpr ⟨0,1,by simp⟩

lemma qInt_subset_qRat : (qInt : Set ℍ) ⊆ qRat := by
  rintro _ ⟨x,rfl⟩; exact intCast_mem _ _

lemma qIntI_subset_qRatI : (qIntI : Set ℍ) ⊆ qRatI := by
  rintro _ ⟨x,y,rfl⟩
  exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) qi_mem_qRatI)

namespace Color

open scoped Classical in
def intCoeff (gauss : Prop) (c : Color) : QSubring :=
  match c with
  | .E => qInt
  | .M => if gauss then qIntI else qInt

def coeff : Color → QField
  | .E => qRat
  | .M => qRatI

def tintCoeff : Color → QField
  | .E => qReal
  | .M => qComplex

variable {g : Prop}

@[simp] lemma intCoeff_E (g : Prop) : intCoeff g E = qInt := rfl
lemma intCoeff_M (hg : g) : intCoeff g M = qIntI := by simp [intCoeff,hg]

lemma intCoeff_of_not (hg : ¬g) (c) : intCoeff g c = qInt := by
  cases c <;> simp [intCoeff,hg]

@[simp] lemma intCoeff_true_M : intCoeff True M = qIntI := intCoeff_M trivial
@[simp] lemma intCoeff_false (c) : intCoeff False c = qInt := intCoeff_of_not not_false c

@[simp] lemma coeff_E : coeff E = qRat := rfl
@[simp] lemma coeff_M : coeff M = qRatI := rfl
@[simp] lemma tintCoeff_E : tintCoeff E = qReal := rfl
@[simp] lemma tintCoeff_M : tintCoeff M = qComplex := rfl

lemma intCoeff_mono {g h : Prop} (gh : g → h) (c) : intCoeff g c ≤ intCoeff h c := by
  by_cases hg : g
  · have : g = h := propext ⟨gh, fun _ => hg⟩
    rw [this]
  · rw [intCoeff_of_not hg]; apply qInt_le

lemma intCoeff_subset (c) : (intCoeff g c : Set ℍ) ⊆ c.coeff := by
  refine Set.Subset.trans (intCoeff_mono (h := True) (fun _ => trivial) c) ?_
  cases c
  · exact qInt_subset_qRat
  · rw [intCoeff_true_M]; exact qIntI_subset_qRatI

lemma coeff_le_tintCoeff (c : Color) : c.coeff ≤ c.tintCoeff := by
  cases c
  · exact qRat_le _
  · exact qRatI_le_qComplex

lemma coeff_le_qRatI (c : Color) : c.coeff ≤ qRatI := by
  cases c
  · exact qRat_le _
  · exact le_refl _

lemma qReal_le_tintCoeff (c : Color) : qReal ≤ c.tintCoeff := by
  cases c
  · exact le_refl _
  · exact qReal_le_qComplex

lemma tintCoeff_le_qComplex (c : Color) : c.tintCoeff ≤ qComplex := by
  cases c
  · exact qReal_le_qComplex
  · exact le_refl _

end Color

namespace QMat

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

/-- Entries vanish across colors; in each color belong to `K` of that color. -/
structure Graded (A : QMat ι κ) (K : C → S) (c : ι → C) (d : κ → C) : Prop where
  color ⦃i j⦄ : A i j ≠ 0 → c i = d j
  mem (i j) : A i j ∈ K (c i)

/-- Entries vanish across colors (no coefficient condition). -/
abbrev Colored (A : QMat ι κ) (c : ι → C) (d : κ → C) : Prop :=
  A.Graded (fun _ => (⊤ : QField)) c d

/-- Integral coefficients. Gaussian allowed only for color M if `gauss` holds. -/
abbrev Integral (A : QMat ι κ) (gauss : Prop) (c : ι → Color) (d : κ → Color) : Prop :=
  A.Graded (Color.intCoeff gauss) c d

/-- Coefficients for division tower. -/
abbrev Allowed (A : QMat ℕ ℕ) : Prop := A.Graded Color.coeff color color

/-- Coefficients for division tower, extending to real scalars. -/
abbrev Tint (A : QMat ℕ ℕ) : Prop := A.Graded Color.tintCoeff color color

/-- Row with division tower coefficients and given color (zero permitted). -/
abbrev Ray (x : QRow ℕ) (c : Color) : Prop :=
  x.Graded Color.coeff (fun _ => c) color

/-- Row with real-extended division tower coefficients and given color (zero permitted). -/
abbrev TintRay (x : QRow ℕ) (c : Color) : Prop :=
  x.Graded Color.tintCoeff (fun _ => c) color

namespace Graded

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : QMat ι κ}

lemma mono {S' : Type} [SetLike S' ℍ] {K' : C → S'}
    (h : A.Graded K c d) (hle : ∀ i, (K i : Set ℍ) ⊆ K' i) :
    A.Graded K' c d :=
  ⟨h.color, fun i j => hle _ (h.mem i j)⟩

lemma colored (h : A.Graded K c d) : A.Colored c d :=
  ⟨h.color, fun _ _ => trivial⟩

lemma coeff {c : ι → Color} {d : κ → Color}
    {g : Prop} (h : A.Integral g c d) : A.Graded Color.coeff c d :=
  h.mono Color.intCoeff_subset

lemma tint {c : ι → Color} {d : κ → Color}
    (h : A.Graded Color.coeff c d) : A.Graded Color.tintCoeff c d :=
  h.mono Color.coeff_le_tintCoeff

lemma entriesIn {S' : Type} [SetLike S' ℍ] {F : S'}
    (h : A.Graded K c d) (hle : ∀ i, (K i : Set ℍ) ⊆ F) : A.EntriesIn F :=
  fun i j => hle _ (h.mem i j)

lemma eq_zero (h : A.Graded K c d) {i j} (hne : c i ≠ d j) : A i j = 0 :=
  not_ne_iff.mp (fun nz => hne (h.color nz))

variable [SubringClass S ℍ]

lemma mem' (h : A.Graded K c d) (i j) : A i j ∈ K (d j) := by
  by_cases he : c i = d j
  · rw [← he]; exact h.mem i j
  · rw [h.eq_zero he]; exact zero_mem _

lemma adj [StarMemClass S ℍ] (h : A.Graded K c d) : A.adj.Graded K d c :=
  ⟨fun _ _ nz => (h.color (star_ne_zero.mp nz)).symm, fun i j => star_mem (h.mem' j i)⟩

lemma zero : (0 : QMat ι κ).Graded K c d :=
  ⟨fun _ _ h => (h rfl).elim, fun _ _ => zero_mem _⟩

lemma add (ha : A.Graded K c d) (hb : B.Graded K c d) : (A+B).Graded K c d := by
  refine ⟨?_, fun i j => add_mem (ha.mem i j) (hb.mem i j)⟩
  intro i j nz
  by_contra h
  exact nz (by rw [add_apply, ha.eq_zero h, hb.eq_zero h, add_zero])

lemma neg (h : A.Graded K c d) : (-A).Graded K c d :=
  ⟨fun _ _ nz => h.color (neg_ne_zero.mp nz), fun i j => neg_mem (h.mem i j)⟩

lemma sub (ha : A.Graded K c d) (hb : B.Graded K c d) : (A-B).Graded K c d := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Additive subgroup with given grading. -/
def addSubgroup (K : C → S) (c : ι → C) (d : κ → C) :
    AddSubgroup (QMat ι κ) where
  carrier := {A | A.Graded K c d}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

lemma sum {α : Type*} {s : Finset α} {f : α → QMat ι κ}
    (h : ∀ i ∈ s, (f i).Graded K c d) : (∑ i ∈ s, f i).Graded K c d :=
  (addSubgroup K c d).sum_mem h

lemma nsmul (h : A.Graded K c d) (n : ℕ) : (n • A).Graded K c d :=
  (addSubgroup K c d).nsmul_mem h n

lemma zsmul (h : A.Graded K c d) (n : ℤ) : (n • A).Graded K c d :=
  (addSubgroup K c d).zsmul_mem h n

lemma smul_of_mem (h : A.Graded K c d) {r : ℝ} (hr : ∀ i, (r : ℍ) ∈ K (c i)) :
    (r • A).Graded K c d := by
  refine ⟨fun i j nz => h.color ?_, fun i j => ?_⟩
  · exact fun hz => nz (by rw [smul_apply, hz, smul_zero])
  · rw [smul_apply, Algebra.smul_def]
    exact mul_mem (hr i) (h.mem i j)

lemma smul {c : ι → Color} {d : κ → Color}
    (h : A.Graded Color.tintCoeff c d) (r : ℝ) :
    (r • A).Graded Color.tintCoeff c d :=
  h.smul_of_mem fun _ => Color.qReal_le_tintCoeff _ (coe_mem_qReal r)

lemma rat_smul {F : C → QField} (h : A.Graded F c d) (r : ℚ) :
    (r • A).Graded F c d := by
  refine ⟨fun i j nz => h.color ?_, fun i j => ?_⟩
  · exact fun hz => nz (by rw [rat_smul_apply, hz, smul_zero])
  · rw [rat_smul_apply, Rat.smul_def]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (h.mem i j)

lemma mul {γ : Type} {E : QMat κ γ} {e : γ → C}
    (ha : A.Graded K c d) (he : E.Graded K d e) :
    (A * E).Graded K c e := by
  constructor
  · intro i j nz
    obtain ⟨k,hk⟩ : ∃ k, A i k * E k j ≠ 0 := by
      by_contra! h
      exact nz (by rw [mul_apply]; simp [h])
    exact (ha.color (left_ne_zero_of_mul hk)).trans (he.color (right_ne_zero_of_mul hk))
  · intro i j
    rw [mul_apply]
    obtain ⟨s,hs⟩ := A.exists_cols
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => hs (left_ne_zero_of_mul hk))]
    refine sum_mem fun k _ => ?_
    by_cases h : c i = d k
    · exact mul_mem (ha.mem i k) (h.symm ▸ he.mem k j)
    · rw [ha.eq_zero h, zero_mul]; exact zero_mem _

lemma single {i j} (h : c i = d j) {x : ℍ} (hx : x ∈ K (c i)) :
    (single i j x).Graded K c d := by
  classical
  constructor
  · intro k l nz
    rw [single_apply] at nz
    split at nz
    · next h' => rw [h'.1, h'.2]; exact h
    · exact (nz rfl).elim
  · intro k l
    rw [single_apply]
    split
    · next h' => rw [h'.1]; exact hx
    · exact zero_mem _

lemma unitRow (i : ι) : (unitRow i).Graded K (fun _ => c i) c := by
  apply single
  · rfl
  · exact one_mem _

lemma unitCol (i : ι) : (unitCol i).Graded K c (fun _ => c i) := by
  apply single
  · rfl
  · exact one_mem _

omit [SubringClass S ℍ] in
lemma scalar {x : ℍ} {a : C} (hx : x ∈ K a) :
    (scalar x).Graded K (fun _ => a) (fun _ => a) :=
  ⟨fun _ _ _ => rfl, fun _ _ => hx⟩

lemma diagId (s : Finset ι) : (diagId s).Graded K c c := by
  classical
  constructor
  · intro i j nz
    rw [diagId_apply] at nz
    split at nz
    · next h => rw [h.2]
    · exact (nz rfl).elim
  · intro i j
    rw [diagId_apply]; split
    · exact one_mem _
    · exact zero_mem _

lemma select [Finite ι] {f : ι → κ} (hf : ∀ i, d (f i) = c i) :
    (select f).Graded K c d := by
  classical
  constructor
  · intro i j nz
    rw [select_apply] at nz
    split at nz
    · next h => rw [← h, hf]
    · exact (nz rfl).elim
  · intro i j
    rw [select_apply]; split
    · exact one_mem _
    · exact zero_mem _

lemma one [Finite ι] : (1 : QMat ι ι).Graded K c c :=
  select (f := id) fun _ => rfl

end Graded

end QMat
end OAI.NumberTheory.BSD.RADCOM
