module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs

/-!
# Graded Hermitian matrices; width predicates

* `HMat.Graded`, `Integral`, `Colored`, `Allowed`, `Tint`: per `QMat` counterparts.
* `HMat.Standard`: integral and off-diagonal even.
* `HMat.Doubled`: even (half integral in the sense "half of the matrix is integral").
* `HMat.Width`: allowed and supported on given axes.
* `HMat.Step`: rank-one direction for pencils.

API here: basic graded closure. See `WidthBasic` etc for more.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

namespace HMat

/-- Entries vanish across colors; in each color belong to `K` of that color. -/
def Graded (A : HMat ι) (K : C → S) (c : ι → C) : Prop :=
  A.mat.Graded K c c

/-- Entries vanish across colors (no coefficient condition). -/
abbrev Colored (A : HMat ι) (c : ι → C) : Prop :=
  A.Graded (fun _ => (⊤ : QField)) c

/-- Integral coefficients. Gaussian allowed only for color M if `gauss` holds. -/
abbrev Integral (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop :=
  A.Graded (Color.intCoeff gauss) c

/-- Coefficients for division tower. -/
abbrev Allowed (A : HMat ℕ) : Prop := A.Graded Color.coeff color

/-- Coefficients for division tower, extending to real scalars. -/
abbrev Tint (A : HMat ℕ) : Prop := A.Graded Color.tintCoeff color

/-- Widths permitted by ordinary standard line API. -/
structure Standard (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  integral : A.Integral gauss c
  offdiag ⦃i j⦄ : i ≠ j → (2:ℝ)⁻¹ • A i j ∈ Color.intCoeff gauss (c i)

/-- All coefficients even. -/
structure Doubled (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  half : ((2:ℝ)⁻¹ • A).Integral gauss c

/-- Division tower width on given axes (may have any sign). -/
structure Width (A : HMat ℕ) (s : Finset ℕ) : Prop where
  allowed : A.Allowed
  «on» : A.On s

/-- Division tower width for a rank-one step (zero width permitted). -/
def Step (A : HMat ℕ) : Prop :=
  ∃ (c : Color) (u : QRow ℕ) (q : ℚ), u.Ray c ∧ 0 < q ∧ A = q • u.sq

end HMat

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : HMat ι}

namespace HMat.Graded

lemma mat (h : A.Graded K c) : A.mat.Graded K c c := h

lemma mem (h : A.Graded K c) (i j) : A i j ∈ K (c i) := h.mat.mem i j

lemma color (h : A.Graded K c) ⦃i j⦄ (nz : A i j ≠ 0) : c i = c j := h.mat.color nz

lemma mono {S' : Type} [SetLike S' ℍ] {K' : C → S'}
    (h : A.Graded K c) (hle : ∀ i, (K i : Set ℍ) ⊆ K' i) :
    A.Graded K' c := h.mat.mono hle

lemma colored (h : A.Graded K c) : A.Colored c := h.mat.colored

lemma coeff {c : ι → Color} {g : Prop} (h : A.Integral g c) :
    A.Graded Color.coeff c := h.mat.coeff

lemma tint {c : ι → Color} (h : A.Graded Color.coeff c) :
    A.Graded Color.tintCoeff c := h.mat.tint

lemma entriesIn {S' : Type} [SetLike S' ℍ] {F : S'}
    (h : A.Graded K c) (hle : ∀ i, (K i : Set ℍ) ⊆ F) : A.EntriesIn F :=
  h.mat.entriesIn hle

lemma rat_smul {F : C → QField} (h : A.Graded F c) (r : ℚ) :
    (r • A).Graded F c := h.mat.rat_smul r

lemma smul {c : ι → Color} (h : A.Graded Color.tintCoeff c) (r : ℝ) :
    (r • A).Graded Color.tintCoeff c := h.mat.smul r

lemma scalar {x : ℝ} {a : C} (hx : (x:ℍ) ∈ K a) :
    (scalar x).Graded K (fun _ => a) := QMat.Graded.scalar hx

lemma width {A : HMat ℕ} {s} (h : A.Allowed) (hs : A.On s) : A.Width s := ⟨h,hs⟩

variable [SubringClass S ℍ]

lemma zero : (0 : HMat ι).Graded K c := QMat.Graded.zero

lemma add (ha : A.Graded K c) (hb : B.Graded K c) : (A+B).Graded K c := ha.mat.add hb.mat

lemma neg (h : A.Graded K c) : (-A).Graded K c := h.mat.neg

lemma sub (ha : A.Graded K c) (hb : B.Graded K c) : (A-B).Graded K c := ha.mat.sub hb.mat

lemma sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Graded K c) : (∑ i ∈ s, f i).Graded K c := by
  rw [Graded, mat_sum]
  exact QMat.Graded.sum fun i hi => (h i hi).mat

lemma nsmul (h : A.Graded K c) (n : ℕ) : (n • A).Graded K c := h.mat.nsmul n

lemma zsmul (h : A.Graded K c) (n : ℤ) : (n • A).Graded K c := h.mat.zsmul n

lemma smul_of_mem (h : A.Graded K c) {r : ℝ} (hr : ∀ i, (r : ℍ) ∈ K (c i)) :
    (r • A).Graded K c := h.mat.smul_of_mem hr

lemma diagId (s : Finset ι) : (diagId s).Graded K c := QMat.Graded.diagId s

lemma one [Finite ι] : (1 : HMat ι).Graded K c := QMat.Graded.one

variable [StarMemClass S ℍ]

lemma pull {P : QMat ι κ} (ha : A.Graded K c) (hp : P.Graded K c d) :
    (A.pull P).Graded K d := (hp.adj.mul ha.mat).mul hp

lemma push {P : QMat κ ι} (ha : A.Graded K c) (hp : P.Graded K d c) :
    (A.push P).Graded K d := (hp.mul ha.mat).mul hp.adj

lemma select [Finite κ] {f : κ → ι} (ha : A.Graded K c) (hf : ∀ i, c (f i) = d i) :
    (A.select f).Graded K d := ha.push (.select hf)

lemma restr (ha : A.Graded K c) (s : Finset ι) :
    (A.restr s).Graded K (fun i => c i) := by
  unfold HMat.restr
  exact ha.select (fun _ => rfl)

end HMat.Graded

variable [SubringClass S ℍ]

lemma QMat.Graded.diag [Finite ι] {x : ι → ℍ} (hx : ∀ i, x i ∈ K (c i)) :
    (diag x).Graded K c c := by
  classical
  constructor
  · intro i j nz
    rw [diag_apply] at nz
    split at nz
    · next h => rw [h]
    · exact (nz rfl).elim
  · intro i j
    rw [diag_apply]; split
    · exact hx i
    · exact zero_mem _

lemma HMat.Graded.diag [Finite ι] {x : ι → ℝ} (hx : ∀ i, (x i : ℍ) ∈ K (c i)) :
    (diag x).Graded K c := QMat.Graded.diag hx

variable [StarMemClass S ℍ] {M : QMat ι κ}

lemma QMat.Graded.sq (h : M.Graded K c d) : M.sq.Graded K d := h.adj.mul h

lemma QMat.Graded.cov (h : M.Graded K c d) : M.cov.Graded K c := h.mul h.adj

lemma QMat.Graded.herm {F : C → QField} {M : QMat ι ι} (h : M.Graded F c c) :
    M.herm.Graded F c := by
  rw [HMat.Graded, HMat.mat_herm]
  apply (h.add h.adj).smul_of_mem
  intro i
  simp only [Quaternion.coe_inv]
  exact inv_mem (ofNat_mem _ _)

end OAI.NumberTheory.BSD.RADCOM
