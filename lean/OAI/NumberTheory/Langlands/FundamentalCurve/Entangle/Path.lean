module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Symmetrize

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι j : Type}

/-- An embedding in one block: plus sign, minus sign, or diagonal. -/
structure Route where
  blk : Fin 2
  dir : Option (Fin 2)

/-- One of the four sign lanes. -/
abbrev Lane := Fin 2 × Fin 2

def route (g : Lane) : Route := ⟨g.1,some g.2⟩
def diagonal : Route := ⟨1,none⟩



namespace Route
variable (a : Route)

def vec : (ι → ℝ) →ₗ[ℝ] (Signed ι → ℝ) :=
  a.dir.elim diagVec atSign

lemma vec_apply (x : ι → ℝ) (i) :
    a.vec x i = if a.dir = none ∨ a.dir = some i.1 then x i.2 else 0 := by
  unfold vec
  cases a.dir <;> simp [diagVec_apply,atSign_apply,eq_comm]

@[simp] lemma signedMap_vec [Fintype j] (C : Matrix ι j ℝ) (x) :
    signedMap C *ᵥ a.vec x = a.vec (C *ᵥ x) := by
  unfold vec; cases a.dir <;> simp

def atV (x : ι → ℝ) : ST ι := probe a.blk (a.vec x)
def both (x y : ι → ℝ) : ST ι := mix a.blk (a.vec x) (a.vec y)

@[simp] lemma atV_zero : a.atV (0 : ι → ℝ) = 0 := by simp [atV]
@[simp] lemma atV_neg (x : ι → ℝ) : a.atV (-x) = a.atV x := by simp [atV]


variable (x y : ι → ℝ)

@[simp] lemma atV_smul (r : ℝ) : a.atV (r • x) = r^2 • a.atV x := by simp [atV]
lemma atV_add :
    a.atV (x+y) = a.atV x + a.atV y + (2:ℝ) • a.both x y := by
  rw [atV,map_add,probe_add]; rfl
lemma atV_sub :
    a.atV (x-y) = a.atV x + a.atV y - (2:ℝ) • a.both x y := by
  rw [atV,map_sub,probe_sub]; rfl

@[simp] lemma both_smul1 (r : ℝ) : a.both (r • x) y = r • a.both x y := by simp [both]
@[simp] lemma both_smul2 (r : ℝ) : a.both x (r • y) = r • a.both x y := by simp [both]

def part [DecidableEq ι] (P : Finset ι) : ST ι := ∑ i ∈ P, a.atV (spike i)

variable [Fintype ι] [Fintype j]

omit [Fintype ι] in
@[simp] lemma turn_atV (C : Matrix ι j ℝ) z :
    turn C (a.atV z) = a.atV (C *ᵥ z) := by simp [atV]

omit [Fintype ι] in
@[simp] lemma turn_both (C : Matrix ι j ℝ) u v :
    turn C (a.both u v) = a.both (C *ᵥ u) (C *ᵥ v) := by simp [both]

lemma atV_mem : a.atV x ∈ tests _ := probe_mem _ _

def total (ι : Type) [Fintype ι] [DecidableEq ι] : ST ι := a.part Finset.univ
def avg (ι : Type) [Fintype ι] [DecidableEq ι] : ST ι :=
  (Fintype.card ι : ℝ)⁻¹ • a.total ι

variable [DecidableEq ι] [DecidableEq j]

lemma part_mem (P : Finset ι) : a.part P ∈ tests _ := by
  induction P using Finset.induction_on with
  | empty => simpa [part] using (tests_cone (Signed ι)).zero
  | @insert i P h ih =>
    rw [part,Finset.sum_insert h]
    exact (tests_cone _).add (a.atV_mem _) ih

lemma total_mem : a.total ι ∈ tests _ := a.part_mem _

lemma avg_mem : a.avg ι ∈ tests _ :=
  (tests_cone _).smul (by positivity) a.total_mem

omit [Fintype ι] in
lemma turn_posts_total (f : j ↪ ι) :
    turn (posts f) (a.total j) = a.part (Finset.univ.map f) := by
  simp [total,part]

lemma part_compl (P : Finset ι) : a.part P + a.part Pᶜ = a.total ι :=
  Finset.sum_add_sum_compl P _

lemma total_apply (b) (p q : Signed ι) : a.total ι b p q =
    if (b = a.blk ∧ (a.dir = none ∨ a.dir = some p.1) ∧
      (a.dir = none ∨ a.dir = some q.1)) ∧ p.2=q.2 then 1 else 0 := by
  by_cases h : b = a.blk
  · simp [total,part,atV,probe,h,Matrix.sum_apply,vecMulVec_apply,vec_apply]
    simp only [← ite_and]; congr 1; apply propext; tauto
  · simp [total,part,atV,probe,h]

lemma central_total : Central (a.total ι) := by
  intro Q hQ
  have he := mul_eq_one_comm.mp ((frame_iff _).mp hQ)
  have col (i j) : (Q *ᵥ spike i) j = Q j i := by simp [mulVec]
  ext b p q
  rw [a.total_apply,total,part,map_sum]
  simp only [turn_atV]
  simp only [atV, Finset.sum_apply, probe_apply]
  by_cases h : b = a.blk
  · simp only [ite_eq_left h,Matrix.sum_apply,vecMulVec_apply,vec_apply,col]
    by_cases h1 : a.dir = none ∨ a.dir = some p.1
    · by_cases h2 : a.dir = none ∨ a.dir = some q.1
      · simpa [h,h1,h2,Matrix.mul_apply,one_apply] using congrFun (congrFun he p.2) q.2
      · simp [h,h1,h2]
    · simp [h,h1]
  · simp [h]

lemma central_avg : Central (a.avg ι) := a.central_total.smul _

end Route

variable [Fintype ι] [DecidableEq ι]

lemma sum_lane_total : (∑ g, (route g).total ι) = 1 := by
  ext b ⟨d,i⟩ ⟨e,j⟩
  rw [Finset.sum_apply,Matrix.sum_apply,Finset.sum_eq_single (b,d)]
  · simp [Route.total_apply,route,one_apply]
  · rintro ⟨a,f⟩ _ h
    by_cases ha : b=a
    · have hf : f ≠ d := fun hfd => h (by simp [ha,hfd])
      simp [Route.total_apply,route,hf]
    · simp [Route.total_apply,route,ha]
  · simp

def overall (ι : Type) [Fintype ι] [DecidableEq ι] : ST ι :=
  (Fintype.card ι : ℝ)⁻¹ • 1

lemma sum_lane_avg : (∑ g, (route g).avg ι) = overall ι := by
  simp [Route.avg,overall,← Finset.smul_sum,sum_lane_total]

lemma central_overall : Central (overall ι) := central_one.smul _

lemma tests_sum {ι I : Type} [Fintype ι] {s : Finset I} {f : I → Test ι}
    (h : ∀ i ∈ s, f i ∈ tests _) : ∑ i ∈ s, f i ∈ tests _ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tests_cone ι).zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]; exact (tests_cone _).add h.1 (ih h.2)

lemma overall_mem : overall ι ∈ tests _ := by
  rw [←sum_lane_avg]; exact tests_sum fun _ _ => Route.avg_mem _

lemma lane_sub_mem (g : Lane) : overall ι - (route g).avg ι ∈ tests _ := by
  rw [←sum_lane_avg, ← Finset.sum_erase_eq_sub (h:=Finset.mem_univ g)]
  exact tests_sum fun _ _ => Route.avg_mem _

lemma diagonal_sub_mem : (2:ℝ) • overall ι - diagonal.avg ι ∈ tests _ := by
  let P := route (1,0)
  let M := route (1,1)
  have hd : (2:ℝ) • (P.avg ι + M.avg ι) - diagonal.avg ι ∈ tests _ := by
    simp only [Route.avg]
    rw [← smul_add,smul_comm (2:ℝ),←smul_sub]
    apply (tests_cone _).smul (by positivity)
    simp only [Route.total,Route.part, ←Finset.sum_add_distrib,Finset.smul_sum,
        ←Finset.sum_sub_distrib]
    apply tests_sum
    intro i _
    let x := spike i
    change _ - probe 1 (diagVec x) ∈ tests _
    rw [diagVec_eq,probe_add]
    change (2:ℝ) • (probe 1 (atSign 0 x) + probe 1 (atSign 1 x)) - _ ∈ tests _
    convert probe_mem 1 (atSign 0 x - atSign 1 x) using 1
    rw [probe_sub]
    module
  have he : overall ι =
      ((route (0,0)).avg ι + (route (0,1)).avg ι) + (P.avg ι + M.avg ι) := by
    rw [←sum_lane_avg]
    convert Fintype.sum_prod_type (fun g => (route g).avg ι) using 1
    simp only [Fin.sum_univ_two]; rfl
  rw [he,smul_add,add_sub_assoc]
  exact (tests_cone _).add ((tests_cone _).smul (by norm_num)
    ((tests_cone _).add (Route.avg_mem _) (Route.avg_mem _))) hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
