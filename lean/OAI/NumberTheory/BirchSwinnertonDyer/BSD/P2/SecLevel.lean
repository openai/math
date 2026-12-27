module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecBasic

/-!
# Field of coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

variable {F L : Level}

lemma Pencil.AtLevel.times {P : Pencil} (hP : P.AtLevel F) (m n u) :
    P.times m n u ∈ F.toIntermediateField := by
  by_cases h : P.times m n u = 0
  · rw [h]; exact zero_mem _
  obtain ⟨v, rfl⟩ := P.exists_shift_of_times_ne_zero h
  rw [P.times_shift]; exact hP ..

namespace Sec

variable {ι : Type} {P : ι → Pencil} {s t : Sec P}

def AtLevel (s : Sec P) (F : Level) : Prop :=
  ∀ m, s.coeff m ∈ F.toIntermediateField

theorem eventually_atLevel (s : Sec P) : ∀ᶠ F in atTop, s.AtLevel F :=
  eventually_finsupp_level _

namespace AtLevel

theorem mono (hs : s.AtLevel F) (h : F ≤ L) : s.AtLevel L :=
  fun m => h (hs m)

theorem zero : (0 : Sec P).AtLevel F := by simp [AtLevel]

theorem single {m} {a} (ha : a ∈ F.toIntermediateField) : (single P m a).AtLevel F := by
  intro n
  rw [coeff_single]
  rcases eq_or_ne n m with rfl | h
  · simpa
  · rw [Finsupp.single_eq_of_ne h]; exact zero_mem _

theorem ofMon {m} : (ofMon P m).AtLevel F := single (one_mem _)
theorem one : (1 : Sec P).AtLevel F := ofMon
theorem gen {i g} : (gen P i g).AtLevel F := ofMon
theorem X {i} : (X P i).AtLevel F := ofMon
theorem Y {i} : (Y P i).AtLevel F := ofMon

theorem add (hs : s.AtLevel F) (ht : t.AtLevel F) : (s + t).AtLevel F := by
  intro m; simpa using add_mem (hs m) (ht m)
theorem neg (hs : s.AtLevel F) : (-s).AtLevel F := by
  intro m; simpa using neg_mem (hs m)
theorem sub (hs : s.AtLevel F) (ht : t.AtLevel F) : (s - t).AtLevel F := by
  intro m; simpa using sub_mem (hs m) (ht m)
theorem smul (hs : s.AtLevel F) {a} (ha : a ∈ F.toIntermediateField) :
    ((a : Qbar) • s).AtLevel F := by
  intro m; simpa using mul_mem ha (hs m)

theorem sum {I : Type*} {T : Finset I} {f : I → Sec P} (h : ∀ i ∈ T, (f i).AtLevel F) :
    (∑ i ∈ T, f i).AtLevel F :=
  Finset.sum_induction f (·.AtLevel F) (fun _ _ => add) zero h

variable [Finite ι]

theorem tensor {v : ∀ i, (P i).Mon →₀ Qbar} (h : ∀ i m, v i m ∈ F.toIntermediateField) :
    (tensor P v).AtLevel F := by
  let := Fintype.ofFinite ι
  intro m; rw [coeff_tensor]; exact prod_mem (fun i _ => h i _)

theorem algebraMap {a} (ha : a ∈ F.toIntermediateField) :
    (algebraMap Qbar (Sec P) a).AtLevel F := by
  rw [Algebra.algebraMap_eq_smul_one]; exact one.smul ha

variable (hP : ∀ i, (P i).AtLevel F)
include hP

theorem mul (hs : s.AtLevel F) (ht : t.AtLevel F) : (s*t).AtLevel F := by
  rw [mul_def]
  exact sum fun m _ => sum fun n _ =>
    smul (tensor fun i => (hP i).times _ _) (mul_mem (hs m) (ht n))

theorem pow (hs : s.AtLevel F) (k : ℕ) : (s ^ k).AtLevel F := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hP hs

theorem prod {I : Type*} {T : Finset I} {f : I → Sec P} (h : ∀ i ∈ T, (f i).AtLevel F) :
    (∏ i ∈ T, f i).AtLevel F :=
  Finset.prod_induction f (·.AtLevel F) (fun _ _ => mul hP) one h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sec.AtLevel
