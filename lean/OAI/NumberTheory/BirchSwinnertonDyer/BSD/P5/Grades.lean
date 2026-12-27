module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
open CategoryTheory Depth Depth.RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Finset Real

/-- Each factor has stages from zero up to the exact operation. There is
also a fixed input mask (no hypothesis on it or on commutativity here). -/
structure Grades {C : Type*} [Category* C] [Preadditive C] (J : Type) (X : C) where
  top : ℕ
  stage : J → ℕ → End X
  zero : ∀ j, stage j 0 = 0
  mask : End X

namespace Grades

variable {J : Type} {C : Type*} [Category* C] [Preadditive C] {X : C}

variable [Fintype J]

def total (d : J → ℕ) : ℕ := ∑ j, d j

variable (g : Grades J X)

def raw (d : J → ℕ) : End X :=
  nprod univ (fun j => g.stage j (d j)) * g.mask

def full : End X := g.raw (fun _ => g.top)

def band (d : J → ℕ) : End X :=
  nprod univ (fun j => g.stage j (d j + 1) - g.stage j (d j)) * g.mask

abbrev Indices := J → Fin g.top

def level {n : ℕ} (d : J → Fin n) (j : J) : ℕ := d j

lemma decompose [DecidableEq J] :
    g.full = ∑ d : g.Indices, g.band (level d) := by
  have tel j : g.stage j g.top =
      ∑ n : Fin g.top, (g.stage j (n+1) - g.stage j n) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => g.stage j (n+1) - g.stage j n),
       sum_range_sub, g.zero, sub_zero]
  unfold full raw
  simp_rw [tel]
  rw [nprod_sum, sum_mul]
  rfl

/-! ### Re-expanding a band -/

def bump (d : J → ℕ) (b : J → Bool) (j : J) : ℕ := if b j then d j + 1 else d j

lemma total_bump_le (d : J → ℕ) (b : J → Bool) :
    total (bump d b) ≤ total d + Fintype.card J := by
  simpa [total,sum_add_distrib] using
    sum_le_sum (s := univ) (f := bump d b) (g := fun j => d j + 1) (fun _ _ => by
      unfold bump; split <;> omega)

def signed (mask : End X) (f : J → End X) (b : J → Bool) : End X :=
  nprod univ (fun j => if b j then f j else -f j) * mask

lemma signed_pm (mask : End X) (f : J → End X) (b : J → Bool) :
    signed mask f b = nprod univ f * mask ∨
    signed mask f b = -(nprod univ f * mask) := by
  unfold signed nprod
  generalize (univ : Finset J).toList = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,mul_assoc]
    rcases ih with ih | ih <;> rw [ih] <;> split <;> simp

def cheapTerm (d : J → ℕ) (b : J → Bool) : End X :=
  signed g.mask (fun j => g.stage j (bump d b j)) b

lemma cheapTerm_pm (d : J → ℕ) (b : J → Bool) :
    g.cheapTerm d b = g.raw (bump d b) ∨ g.cheapTerm d b = -(g.raw (bump d b)) :=
  signed_pm ..

lemma band_cheap [DecidableEq J] (d : J → ℕ) :
    g.band d = ∑ b, g.cheapTerm d b := by
  have eq j :
      g.stage j (d j + 1) - g.stage j (d j) =
        ∑ z : Bool, let a := g.stage j (if z then d j + 1 else d j)
                    if z then a else -a := by simp [sub_eq_add_neg]
  unfold band
  simp_rw [eq]
  rw [nprod_sum,sum_mul]
  rfl

/-! ### Discarding high total degree -/

abbrev Low (L : ℝ) := {d : g.Indices // (total (level d) : ℝ) ≤ L}

def skim [DecidableEq J] (L : ℝ) : End X :=
  ∑ d : g.Low L, g.band (level d.1)

private lemma sum_decay [DecidableEq J] (p : g.Indices → Prop) [DecidablePred p] :
    ∑ d : Subtype p, (3/4:ℝ) ^ total (level d.val) ≤ 4 ^ Fintype.card J := by
  calc
    _ ≤ ∑ d : g.Indices, (3/4:ℝ) ^ total (level d) := by
      rw [←Fintype.sum_subtype_add_sum_subtype p]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
    _ = ∏ _j : J, ∑ m : Fin g.top, (3/4:ℝ) ^ m.val := by
      rw [Fintype.prod_sum]
      simp only [total, prod_pow_eq_pow_sum]
      rfl
    _ ≤ _ := by
      rw [prod_const, card_univ]
      apply pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
      rw [Fin.sum_univ_eq_sum_range (fun n => (3/4:ℝ)^n), geom_sum_eq (by norm_num)]
      rw [div_le_iff_of_neg (by norm_num)]
      linarith [show 0 ≤ (3/4:ℝ)^g.top by positivity]

private def α : ℝ := -log (3/4)

private lemma α_pos : 0 < α :=
  neg_pos.mpr (log_neg (by norm_num) (by norm_num))

private lemma weight (n : ℕ) : (3/4:ℝ)^n = exp (-α * n) := by
  rw [α,neg_neg,mul_comm, exp_nat_mul,exp_log (by norm_num)]

private lemma count [DecidableEq J] (L : ℝ) :
    Fintype.card (g.Low L) ≤ (4:ℝ)^Fintype.card J * exp (α * L) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (g.sum_decay (fun d => (total (level d) : ℝ) ≤ L)) (exp_pos _).le)
  rw [sum_mul]
  simpa using (sum_le_sum (s := univ (α := g.Low L)) (f := fun _ => (1:ℝ))
    (g := fun d => _ ) (fun d _ =>
      show (1:ℝ) ≤ (3/4:ℝ)^total (level d.1) * exp (α*L) by
        rw [weight,←exp_add,one_le_exp_iff]
        linarith [mul_le_mul_of_nonneg_left d.property α_pos.le]))

private lemma tail [DecidableEq J] [RankCat C] (L : ℝ) {R : ℝ} (pos : 0 ≤ R)
    (rank : ∀ d, (∀ j, d j < g.top) → ‖g.band d‖ ≤ R * (1/2)^total d) :
    ‖g.full - g.skim L‖ ≤ R * 4^Fintype.card J * exp (-α * L) := by
  let p (d : g.Indices) := (total (level d) : ℝ) ≤ L
  have eq : g.full - g.skim L = ∑ d : {d // ¬p d}, g.band (level d.val) := by
    rw [sub_eq_iff_eq_add',g.decompose]
    exact (Fintype.sum_subtype_add_sum_subtype p (fun d => g.band (level d))).symm
  rw [eq]
  rw [mul_right_comm R]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (g.sum_decay fun d => ¬p d) (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [mul_assoc]
  refine (rank (level d.val) (fun j => (d.val j).isLt)).trans (mul_le_mul_of_nonneg_left ?_ pos)
  calc
    _ ≤ ((3/4:ℝ)*(3/4))^total (level d.val) := by gcongr; norm_num
    _ ≤ _ := by
      rw [mul_pow]
      gcongr
      rw [weight, exp_le_exp]
      exact mul_le_mul_of_nonpos_left (not_le.mp d.property).le (neg_nonpos.mpr α_pos.le)

end Grades
namespace Grades

/-! ### Uniform version -/

variable {I : Type} {u : I → ℝ}

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {J : I → Type} [∀ i, Fintype (J i)] {X : I → C}
variable {base : I → ℝ}

theorem compression (g : ∀ i, Grades (J i) (X i))
    (card : Lin u (fun i => Fintype.card (J i)))
    (A : I → ℝ) (pos : ∀ i, 0 ≤ A i) (cost : ExpLin u A)
    (rank : ∀ i d, (∀ j, d j < (g i).top) → ‖(g i).band d‖ ≤ |base i| * A i * (1/2)^total d)
    (M : ℝ) :
    ∃ (K : I → Type) (_ : ∀ i, Fintype (K i))
      (d : ∀ z : Sigma K, J z.1 → ℕ),
      ExpLin u (fun i => Fintype.card (K i)) ∧
      Lin (fun z : Sigma K => u z.1) (fun z => total (d z)) ∧
      ∀ i, ‖(g i).full - ∑ k, (g i).band (d ⟨i,k⟩)‖ ≤ |base i| * exp (-M * pace (u i)) := by
  classical
  obtain ⟨B,hB⟩ := allocation (cost.mul (expLin_pow card 4)) M
  let L i := (B/α) * pace (u i)
  have budget : Lin u L := (lin_pace u).const_mul _
  let K i := (g i).Low (L i)
  refine ⟨K,inferInstance,fun z => level z.2.val,?_,?_,?_⟩
  · refine ((expLin_pow card 4).mul (budget.const_mul α).exp).of_le' fun i => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    apply count
  · refine (budget.comp Sigma.fst).of_le' fun z => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact z.2.property
  · intro i
    refine ((g i).tail _ (mul_nonneg (abs_nonneg _) (pos i)) (rank i)).trans ?_
    have arg : -α * L i = -B * pace (u i) := by
      dsimp only [L]
      field_simp [α_pos.ne']
    rw [arg, mul_assoc |base i|, mul_assoc |base i|]
    exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)

end Grades
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
