module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Pair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice


structure Term where
  c : ℤ
  i : Fin 4
  j : Fin 4
  k : Fin 4
  l : Fin 4

abbrev Quartic := List Term

variable {R T : Type} [CommRing R] [CommRing T]

def value (q : Quartic) (x : Fin 4 → R) : R :=
  q.foldr (fun m z => (m.c : R) * x m.i * x m.j * x m.k * x m.l + z) 0

@[simp] theorem value_nil (x : Fin 4 → R) : value [] x = 0 := rfl
@[simp] theorem value_cons (m : Term) (q : Quartic) (x : Fin 4 → R) :
    value (m :: q) x = m.c * x m.i * x m.j * x m.k * x m.l + value q x := rfl

theorem value_map (q : Quartic) (f : R →+* T) (x : Fin 4 → R) :
    value q (f ∘ x) = f (value q x) := by
  induction q <;> simp [*]

theorem value_smul (q : Quartic) (c : R) (x : Fin 4 → R) :
    value q (c • x) = c ^ 4 * value q x := by
  induction q with
  | nil => simp
  | cons m q ih =>
    simp only [value_cons, ih, Pi.smul_apply, smul_eq_mul]
    ring

def surfaceForm : Quartic :=
  [⟨-4, 0, 1, 1, 1⟩,
   ⟨-4, 0, 1, 1, 2⟩,
   ⟨1, 1, 1, 3, 3⟩,
   ⟨-2, 1, 2, 2, 3⟩,
   ⟨-4, 0, 1, 2, 2⟩,
   ⟨-2, 0, 1, 2, 3⟩,
   ⟨4, 0, 0, 1, 2⟩,
   ⟨-2, 0, 0, 1, 3⟩,
   ⟨-4, 0, 0, 0, 1⟩,
   ⟨1, 2, 2, 2, 2⟩,
   ⟨-2, 0, 2, 2, 2⟩,
   ⟨3, 0, 0, 2, 2⟩,
   ⟨-4, 0, 2, 3, 3⟩,
   ⟨-4, 0, 0, 2, 3⟩,
   ⟨-2, 0, 0, 0, 2⟩,
   ⟨-4, 0, 0, 0, 3⟩,
   ⟨-3, 0, 0, 0, 0⟩]

def deltaForm : Fin 4 → Quartic :=
  ![[⟨4, 1, 1, 1, 1⟩,
     ⟨4, 1, 1, 1, 2⟩,
     ⟨4, 1, 1, 2, 2⟩,
     ⟨-16, 0, 1, 1, 2⟩,
     ⟨-4, 0, 1, 1, 3⟩,
     ⟨-8, 0, 0, 1, 1⟩,
     ⟨4, 1, 2, 2, 2⟩,
     ⟨-8, 0, 1, 2, 2⟩,
     ⟨-4, 1, 2, 3, 3⟩,
     ⟨-8, 0, 1, 2, 3⟩,
     ⟨-4, 0, 0, 1, 2⟩,
     ⟨-32, 0, 0, 1, 3⟩,
     ⟨-24, 0, 0, 0, 1⟩,
     ⟨8, 2, 2, 2, 3⟩,
     ⟨-4, 0, 2, 2, 3⟩,
     ⟨16, 0, 0, 2, 2⟩,
     ⟨-8, 0, 0, 2, 3⟩,
     ⟨-16, 0, 0, 0, 2⟩,
     ⟨4, 0, 3, 3, 3⟩,
     ⟨4, 0, 0, 3, 3⟩,
     ⟨4, 0, 0, 0, 3⟩,
     ⟨4, 0, 0, 0, 0⟩],
    [⟨8, 1, 1, 1, 2⟩,
     ⟨4, 1, 1, 1, 3⟩,
     ⟨16, 0, 1, 1, 1⟩,
     ⟨4, 1, 1, 2, 2⟩,
     ⟨8, 1, 1, 2, 3⟩,
     ⟨12, 0, 1, 1, 2⟩,
     ⟨8, 0, 1, 1, 3⟩,
     ⟨4, 0, 0, 1, 1⟩,
     ⟨12, 1, 2, 2, 3⟩,
     ⟨40, 0, 1, 2, 2⟩,
     ⟨16, 0, 1, 2, 3⟩,
     ⟨-24, 0, 0, 1, 2⟩,
     ⟨4, 1, 3, 3, 3⟩,
     ⟨8, 0, 1, 3, 3⟩,
     ⟨12, 0, 0, 1, 3⟩,
     ⟨32, 0, 0, 0, 1⟩,
     ⟨-4, 2, 2, 2, 2⟩,
     ⟨20, 0, 2, 2, 2⟩,
     ⟨4, 2, 2, 3, 3⟩,
     ⟨16, 0, 2, 2, 3⟩,
     ⟨-8, 0, 0, 2, 2⟩,
     ⟨12, 0, 2, 3, 3⟩,
     ⟨-8, 0, 0, 2, 3⟩,
     ⟨-12, 0, 0, 0, 2⟩,
     ⟨4, 0, 0, 3, 3⟩,
     ⟨24, 0, 0, 0, 3⟩,
     ⟨28, 0, 0, 0, 0⟩],
    [⟨-8, 1, 1, 1, 3⟩,
     ⟨-12, 0, 1, 1, 1⟩,
     ⟨12, 1, 1, 2, 2⟩,
     ⟨-4, 1, 1, 2, 3⟩,
     ⟨-24, 0, 1, 1, 2⟩,
     ⟨-8, 0, 0, 1, 1⟩,
     ⟨8, 1, 2, 2, 2⟩,
     ⟨-4, 0, 1, 2, 2⟩,
     ⟨-24, 0, 1, 2, 3⟩,
     ⟨-8, 0, 0, 1, 2⟩,
     ⟨-4, 0, 1, 3, 3⟩,
     ⟨-24, 0, 0, 1, 3⟩,
     ⟨-44, 0, 0, 0, 1⟩,
     ⟨4, 2, 2, 2, 2⟩,
     ⟨4, 2, 2, 2, 3⟩,
     ⟨-16, 0, 2, 2, 2⟩,
     ⟨-8, 0, 2, 2, 3⟩,
     ⟨16, 0, 0, 2, 2⟩,
     ⟨4, 2, 3, 3, 3⟩,
     ⟨-4, 0, 0, 2, 3⟩,
     ⟨-24, 0, 0, 0, 2⟩,
     ⟨-12, 0, 0, 3, 3⟩,
     ⟨-24, 0, 0, 0, 3⟩,
     ⟨-4, 0, 0, 0, 0⟩],
    [⟨-3, 1, 1, 1, 1⟩,
     ⟨-8, 1, 1, 1, 2⟩,
     ⟨-2, 1, 1, 2, 2⟩,
     ⟨-16, 1, 1, 2, 3⟩,
     ⟨8, 0, 1, 1, 3⟩,
     ⟨22, 0, 0, 1, 1⟩,
     ⟨-8, 1, 2, 2, 2⟩,
     ⟨-12, 1, 2, 2, 3⟩,
     ⟨-8, 0, 1, 2, 2⟩,
     ⟨4, 0, 1, 2, 3⟩,
     ⟨24, 0, 0, 1, 2⟩,
     ⟨8, 0, 1, 3, 3⟩,
     ⟨36, 0, 0, 1, 3⟩,
     ⟨8, 0, 0, 0, 1⟩,
     ⟨-1, 2, 2, 2, 2⟩,
     ⟨-8, 2, 2, 2, 3⟩,
     ⟨-4, 0, 2, 2, 2⟩,
     ⟨-2, 2, 2, 3, 3⟩,
     ⟨-8, 0, 2, 2, 3⟩,
     ⟨-20, 0, 0, 2, 2⟩,
     ⟨16, 0, 0, 2, 3⟩,
     ⟨44, 0, 0, 0, 2⟩,
     ⟨1, 3, 3, 3, 3⟩,
     ⟨-2, 0, 0, 3, 3⟩,
     ⟨-8, 0, 0, 0, 3⟩,
     ⟨-13, 0, 0, 0, 0⟩]]

def S (k : Fin 4 → R) : R := value surfaceForm k
def δ (k : Fin 4 → R) : Fin 4 → R := fun i => value (deltaForm i) k

theorem S_map (f : R →+* T) (k : Fin 4 → R) : S (f ∘ k) = f (S k) :=
  value_map _ f k

theorem δ_map (f : R →+* T) (k : Fin 4 → R) : δ (f ∘ k) = f ∘ δ k :=
  funext fun _ => value_map _ f k

theorem S_smul (c : R) (k : Fin 4 → R) : S (c • k) = c ^ 4 * S k :=
  value_smul _ c k

theorem δ_smul (c : R) (k : Fin 4 → R) : δ (c • k) = c ^ 4 • δ k :=
  funext fun _ => value_smul _ c k

def ori (R : Type) [CommRing R] : Fin 4 → R := ![0, 0, 0, 1]
def rim (x : R) : Fin 4 → R := ![0, 1, x, x ^ 2]
def fourth (p : PairPt R) : R := p.a ^ 2 - p.s ^ 3 + p.s * p.t - p.s - 1
def mainVec (p : PairPt R) : Fin 4 → R := ![1, p.s, p.t, fourth p]

theorem ori_map (f : R →+* T) : ori T = f ∘ ori R := by
  funext i
  fin_cases i <;> simp [ori]

theorem rim_map (f : R →+* T) (x : R) : rim (f x) = f ∘ rim x := by
  funext i
  fin_cases i <;> simp [rim]

theorem fourth_map (f : R →+* T) (p : PairPt R) : fourth (p.map f) = f (fourth p) := by
  simp [fourth]

theorem mainVec_map (f : R →+* T) (p : PairPt R) :
    mainVec (p.map f) = f ∘ mainVec p := by
  funext i
  fin_cases i <;> simp [mainVec, fourth_map]

theorem S_boundary (s t r : R) : S ![0, s, t, r] = (s * r - t ^ 2) ^ 2 := by
  simp [S, surfaceForm]
  ring

theorem S_ori : S (ori R) = 0 := by simp [ori, S_boundary]
theorem S_rim (x : R) : S (rim x) = 0 := by simp [rim, S_boundary]

theorem δ_ori : δ (ori R) = ori R := by
  rw [ori_map (Int.castRingHom R), δ_map]
  suffices δ (ori ℤ) = ori ℤ by rw [this]
  funext i
  fin_cases i <;> decide

theorem four_dvd_δ (k : Fin 4 → ℤ) (i : Fin 4) (hi : i ≠ 3) : 4 ∣ δ k i := by
  suffices ∀ q : Quartic, (∀ m ∈ q, (4 : ℤ) ∣ m.c) → (4 : ℤ) ∣ value q k by
    refine this (deltaForm i) ?_
    fin_cases i
    · decide
    · decide
    · decide
    · exact (hi rfl).elim
  intro q
  induction q with
  | nil => simp
  | cons m q ih =>
    intro h
    simp only [List.forall_mem_cons] at h
    rw [value_cons]
    exact dvd_add ((((h.1.mul_right _).mul_right _).mul_right _).mul_right _) (ih h.2)

def Prim (k : Fin 4 → ℤ) : Prop := ∀ p : ℕ, p.Prime → ∃ i, ¬ (p : ℤ) ∣ k i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice
