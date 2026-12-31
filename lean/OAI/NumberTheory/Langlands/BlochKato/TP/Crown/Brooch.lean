module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Lace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Solos
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Wise

/-!
# Brooch: inserting mode solutions into packet solutions

Weave with the real intertwining matrices on vertex slot coefficients.
This gives an insertion for our joint observations.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CX REC Scale

section

variable {P J L : Type} [Fintype P] [Fintype J] [Fintype L]
  [DecidableEq P] [DecidableEq J] [DecidableEq L]
  {c : P → Matrix J L ℝ} {t : P → Matrix L J ℝ}
  (split : ∀ i j, t i * c j = if i = j then 1 else 0)

include split

private lemma fills_out (size : Fintype.card P * Fintype.card L = Fintype.card J) :
    ∑ i, c i * t i = 1 := by
  let a : Matrix (P × L) J ℝ := Matrix.of fun p j ↦ t p.1 p.2 j
  let b : Matrix J (P × L) ℝ := Matrix.of fun j p ↦ c p.1 j p.2
  have ab : a * b = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    change (t i * c j) u v = _
    by_cases h : i = j <;> simp [split, Matrix.one_apply, h]
  let e : P × L ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_prod, size])
  rw [← (Matrix.mul_eq_one_comm_of_equiv e).mp ab]
  ext j k
  rw [Matrix.sum_apply, Matrix.mul_apply (M := b), Fintype.sum_prod_type]
  rfl

private lemma intertwine_back (cover : ∑ i, c i * t i = 1)
    {u : Matrix J J ℝ} {v : P → Matrix L L ℝ}
    (h : ∀ i, u * c i = c i * v i) (i : P) :
    v i * t i = t i * u := by
  suffices eq : v i * t i * (1 : Matrix J J ℝ) = t i * u * (1 : Matrix J J ℝ) by simpa using eq
  rw [← cover, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (v i), split, Matrix.mul_assoc (t i), h, ← Matrix.mul_assoc, split]
  by_cases hi : i = j <;> simp [hi]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {A : Aura K} {h : A.Sound R} {p : ℕ} [Fact p.Prime]
  {S : Finset (Place ℚ)} {l : LieQuotient K}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

abbrev Orb.τ (f : Orb h l S) := MUL.coefSteady (h.coef f.I)

/-- Solution space for a rotor. -/
abbrev Orb.book (f : Orb h l S) (v : Rotor K p J) (η : ℝ) (B : Set ℕ)
    (D : Shift (HD f.I K)) :=
  REC.Volume S η B (f.fleet.roll v) f.spin D

theorem Orb.braids [PaletteAPI K] {q : ℕ} [Fact q.Prime] [DecidableEq I]
    (f : Orb h l S) {v : Rotor K p J} {u : Rotor K q I} {C : Matrix J I ℝ}
    (vs : v.Sound) (vl : v.Lesser l) (us : u.Sound) (ul : u.Lesser l)
    (eq : ∀ z, v.X z * C = C * u.X z) :
    Moves f.τ S f.spin (f.fleet.roll v) (f.fleet.roll u) C :=
  moves _ _ _ (cardWise (h.nation p f.I).xUse)
    (f.works.intertwine vs vl us ul eq)
    (fun z ↦ (h.row f.I).coef_const_stirs (h.stir f.I) z _)

variable {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {m : I → Mode c J}

/-- Mode insertion by coefficient matrices, at **each** raw solution variant.
It's an actual isomorphism if the modes account for full dimension. -/
def Orb.Weaves (f : Orb h c.q S) (m : I → Mode c J) : Prop :=
  ∀ η B D, ∃ g : (∀ i, f.book (m i).R η B D) →ₗ[A.Z.R] f.book c.R η B D,
    Lace f.τ (fun i ↦ (m i).ins) g ∧
    (Fintype.card I * Fintype.card J = Fintype.card (Δ × ι) → Function.Surjective g)

variable [DecidableEq I] [PaletteAPI K]

theorem Orb.weave (f : Orb h c.q S) (legal : c.Legal.{0}) (solo : Solos m) :
    f.Weaves m := by
  have eq i := (solo.good i).intertwine
  have ins i := f.braids legal.sound legal.lesser
    (solo.good i).sound (solo.good i).lesser (eq i)
  intro η B D
  obtain ⟨g, hg⟩ := lace (η := η) (A := B) (d := D) ins solo.split
  refine ⟨g, hg, fun size ↦ ?_⟩
  have cover := fills_out solo.split size
  exact hg.surjective (fun i ↦ f.braids (solo.good i).sound (solo.good i).lesser
    legal.sound legal.lesser (fun z ↦ intertwine_back solo.split cover (fun j ↦ eq j z) i)) cover

theorem brooch (legal : c.Legal.{0}) (solo : Solos m) (a : Axes A.b) (f : Orb h c.q S) :
    (f.gaze a c.R).Insertion (fun i ↦ f.gaze a (m i).R) := by
  obtain ⟨_, lace', _⟩ := f.weave legal solo 0.06 a.J 0
  exact lace'.insertion a.x a.y

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
