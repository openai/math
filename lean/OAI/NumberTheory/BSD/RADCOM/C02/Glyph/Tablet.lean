module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Stencil

/-! # Literal toolkit -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology
open scoped Classical
namespace Glyph

variable {K : Type} [Field K] {I J L : Slots} {n D : ℕ}

abbrev Src (c : Code K I n) := {i : I // c.src i}
abbrev Square (n D) (K : Type) := Matrix (Word n D) (Word n D) K
abbrev Vec (n D) (K : Type) := Word n D → K

def brick (c : Code K I n) (D) (i j : I) : Square n D K :=
  Matrix.of fun x y => c.mat D (i,x) (j,y)

lemma brick_from {c : Code K I n} {i j : I} (hi : c.src i) :
    brick c D i j = 0 := by
  ext x y
  by_contra h
  exact Bool.false_ne_true ((c.support D (i,x) (j,y) h).1.symm.trans hi)

lemma brick_to {c : Code K I n} {i j : I} (hj : c.src j = false) :
    brick c D i j = 0 := by
  ext x y
  by_contra h
  exact Bool.false_ne_true (hj.symm.trans (c.support D (i,x) (j,y) h).2)

def Solution (c : Code K I n) (x : I → Vec n D K) : Prop :=
  ∀ i, c.src i = false → x i = ∑ j, (brick c D i j).mulVec (x j)

lemma literal_solution {c : Code K I n} {x : Ix I n D → K} :
    x ∈ c.literal D ↔ Solution c (Function.curry x) := by
  have b (i : I) (t : Word n D) :
      (c.mat D).mulVec x (i,t) =
        (∑ j, (brick c D i j).mulVec (Function.curry x j)) t := by
    rw [Finset.sum_apply]
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_prod_type]
    rfl
  change (c.eqns D).mulVec x = 0 ↔ _
  rw [Code.eqns, Matrix.sub_mulVec, sub_eq_zero]
  constructor
  · intro h i hi
    funext t
    rw [← b, ← h, Matrix.mulVec_diagonal]
    simp [hi, Function.curry]
  · intro h
    funext ⟨i,t⟩
    rw [Matrix.mulVec_diagonal, b]
    cases hi : c.src i
    · rw [← h i hi]
      simp [Function.curry]
    · simp [brick_from hi]

lemma solution_unique {c : Code K I n} {x y : I → Vec n D K}
    (hx : Solution c x) (hy : Solution c y) (e : ∀ i, c.src i → x i = y i) :
    x = y := by
  funext i
  cases hi : c.src i
  · rw [hx i hi, hy i hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hj : c.src j
    · simp [brick_to hj]
    · rw [e j hj]
  · exact e i hi

lemma solution_zero (c : Code K I n) : Solution (D := D) c 0 := by
  intro i _
  simp

lemma literal_finrank (c : Code K I n) (D) :
    Module.finrank K (c.literal D) = Fintype.card (Src c) * Fintype.card (Word n D) := by
  let f : (c.literal D) →ₗ[K] Src c → Vec n D K :=
    { toFun := fun x i => Function.curry x.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e := solution_unique (literal_solution.mp x.2) (literal_solution.mp y.2)
        fun i hi => congrFun h ⟨i, hi⟩
      exact Subtype.ext (funext fun ⟨i,t⟩ => congrFun (congrFun e i) t)
    · intro a
      let b (j) := if h : c.src j then a ⟨j,h⟩ else 0
      let x (i) := if c.src i then b i else ∑ j, (brick c D i j).mulVec (b j)
      have hx : Solution c x := by
        intro i hi
        rw [show x i = ∑ j, (brick c D i j).mulVec (b j) from ite_eq_right (by simp [hi])]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases hj : c.src j
        · simp [brick_to hj]
        · rw [show x j = b j from ite_eq_left hj]
      refine ⟨⟨Function.uncurry x, literal_solution.mpr hx⟩, ?_⟩
      funext i
      change x i = a i
      simp [x, b, i.property]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype]
  simp [Vec]

/-- Axes. -/
def axes (K : Type) [Field K] (I : Slots) (n) (s : I → Bool) : Code K I n where
  src := s
  mat _ := 0
  support _ _ _ h := (h rfl).elim
  integral _ _ _ := isIntegral_zero
  fee := 0
  nonneg := le_rfl
  bound _ _ _ _ := by simp

lemma axes_solution {s : I → Bool} {x : I → Vec n D K} :
    Solution (axes K I n s) x ↔ ∀ i, s i = false → x i = 0 := by
  have : ∀ i j, brick (axes K I n s) D i j = 0 := by intros; ext; rfl
  simp [Solution, this]
  rfl

abbrev perp (c : Code K I n) := axes K I n (fun i => !(c.src i))

lemma literal_perp (c : Code K I n) (D) :
    c.literal D ⊓ (perp c).literal D = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  have e := solution_unique (literal_solution.mp hx.1) (solution_zero _)
    fun i hi => axes_solution.mp (literal_solution.mp hx.2) i (by simp [hi])
  change x = 0
  exact funext fun ⟨i,t⟩ => congrFun (congrFun e i) t

lemma solution_two {c : Code K .two n} (hs : c.src = Bool.not) (x : Bool → Vec n D K) :
    Solution c x ↔ x true = (brick c D true false).mulVec (x false) := by
  have ht : c.src true = false := by simp [hs]
  change (∀ i : Bool, c.src i = false →
    x i = ∑ j : Bool, (brick c D i j).mulVec (x j)) ↔ _
  simp [hs, brick_to ht]

lemma sum_brick {e : J × I ≃ L} {c : J → Code K I n} {u : Code K L n}
    (h : Code.Sum e c u) (j i j' i') :
    brick u D (e (j,i)) (e (j',i')) = if j = j' then brick (c j) D i i' else 0 := by
  ext
  unfold brick
  rw [Matrix.of_apply, h.mat]
  split <;> rfl

lemma sum_solution {e : J × I ≃ L} {c : J → Code K I n} {u : Code K L n}
    (h : Code.Sum e c u) (x : L → Vec n D K) :
    Solution u x ↔ ∀ j, Solution (c j) (fun i => x (e (j,i))) := by
  unfold Solution
  rw [← e.forall_congr_right, Prod.forall]
  refine forall_congr' fun j => forall_congr' fun i => ?_
  rw [h.src, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · simp [sum_brick h]
  · intro j' h'
    simp [sum_brick h, Ne.symm h']

lemma make_sum (e : J × I ≃ L) (c : J → Code K I n) : ∃ u, Code.Sum e c u := by
  let f := ∑ j, (c j).fee
  let s (x : L) := (c (e.symm x).1).src (e.symm x).2
  let M (D) : Matrix (Ix L n D) (Ix L n D) K := Matrix.of fun a b =>
    if (e.symm a.1).1 = (e.symm b.1).1
      then (c (e.symm a.1).1).mat D ((e.symm a.1).2,a.2) ((e.symm b.1).2,b.2)
      else 0
  refine ⟨⟨s,M,?_,?_,f, Finset.sum_nonneg fun j _ => (c j).nonneg, ?_⟩, ?_⟩
  · intro D a b
    unfold M s; rw [Matrix.of_apply]
    split
    · rename_i h; rw [← h]
      exact (c _).support _ _ _
    · simp
  · intro D a b
    unfold M; rw [Matrix.of_apply]
    split
    · exact (c _).integral ..
    · exact isIntegral_zero
  · intro D a b σ
    unfold M; rw [Matrix.of_apply]
    split
    · refine le_trans ((c _).bound ..) (Real.exp_le_exp.mpr ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.single_le_sum (fun j _ => (c j).nonneg) (Finset.mem_univ _)
    · simp [(Real.exp_pos _).le]
  · constructor
    · simp [s]
    · simp [M]

/-- Restricting to one source. -/
def thin (c : Code K I n) (j : I) (hj : c.src j) : Code K I n where
  src k := decide (k = j)
  mat D := Matrix.of fun a b => if b.1 = j then c.mat D a b else 0
  fee := c.fee
  nonneg := c.nonneg
  support D a b := by
    rw [Matrix.of_apply]
    split
    · rename_i h
      intro e
      have z : a.1 ≠ j := fun h' => by simpa [h', hj] using (c.support D a b e).1
      simp [z, h]
    · simp
  integral D a b := by
    rw [Matrix.of_apply]; split
    · exact c.integral ..
    · exact isIntegral_zero
  bound D a b σ := by
    rw [Matrix.of_apply]; split
    · exact c.bound ..
    · simp [(Real.exp_pos _).le]

variable {c : Code K I n} {j : I} {hj : c.src j} {x : I → Vec n D K}

lemma thin_entry (hx : Solution (thin c j hj) x) (i : I) (hi : i ≠ j) :
    x i = (brick c D i j).mulVec (x j) := by
  have e (k) : brick (thin c j hj) D i k = if k = j then brick c D i k else 0 := by
    ext; simp [brick, thin]; split <;> rfl
  rw [hx i (by simp [thin, hi]), Fintype.sum_eq_single j]
  · simp [e]
  · intro k hk; simp [e, hk]

lemma thin_zero (hx : Solution (thin c j hj) x) (k : I) (hk : k ≠ j) (hs : c.src k) :
    x k = 0 := by
  rw [thin_entry hx k hk]
  simp [brick_from hs]

lemma of_thin (hx : Solution (thin c j hj) x) : Solution c x := by
  intro i hi
  rw [Fintype.sum_eq_single j]
  · exact thin_entry hx i fun h => by simp [h, hj] at hi
  · intro k hk
    cases hs : c.src k
    · simp [brick_to hs]
    · simp [thin_zero hx k hk hs]

lemma card_word (n D : ℕ) : Fintype.card (Word n D) = (D ^ 2) ^ n := by
  induction n with
  | zero => simp [Word]
  | succ n ih =>
    change Fintype.card (Block D × Word n D) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, pow_succ' _ n]

end Glyph
end OAI.NumberTheory.BSD.RADCOM.Graph
