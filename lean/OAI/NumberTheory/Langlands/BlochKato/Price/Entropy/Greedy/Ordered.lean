module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rectangle
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy.Cost.MergeCost
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Laws

/-!
# Ordered rectangular independence
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy

open Finset
open scoped Classical Ac

variable {C : Ac.{0}} [Tensor C] {r : Rank C} {I J : Type} [Fintype I] [Fintype J]

@[expose] public section

structure Sheet (r : Rank C) (I : Type) [Fintype I] where
  X : C
  Y : I → C
  rows : Rows X Y
  z : I → ℝ
  nn : 0 ≤ z
  pos : 0 < entropy r rows z

def cross (a : Sheet r I) (b : Sheet r J) : Sheet r (I × J) where
  X := _
  Y := _
  rows := joint a.rows b.rows
  z := grid a.z b.z
  nn := grid_nonneg a.nn b.nn
  pos := ((rectangle r _ _).product a.nn b.nn).symm ▸ mul_pos a.pos b.pos

def D (a : Sheet r I) := rho r a.rows a.z

def Support (a : Sheet r I) (p : I → ℝ) :=
  0 ≤ p ∧ (∑ i, p i = 1) ∧
  ∀ t, 0 ≤ t → p ⬝ᵥ t ≤ entropy r a.rows (a.z * t) / entropy r a.rows a.z

def Leading [Preorder I] (a : Sheet r I) (p : I → ℝ) :=
  Support a p ∧ ∀ x, Monotone x → D a x = p ⬝ᵥ x

end

variable (a : Sheet r I) (b : Sheet r J) (p : I → ℝ) (q : J → ℝ)

def ratio (t) := entropy r a.rows (a.z * t) / entropy r a.rows a.z

lemma shape : Shape (ratio a) := (entropy_shape ..).normalize a.nn
lemma one : ratio a 1 = 1 := by unfold ratio; rw [mul_one, div_self a.pos.ne']
lemma eqn : D a = change (ratio a) 1 :=
  funext fun _ => ((entropy_shape ..).change_normalize a.nn _).symm

def cost : Cost I where
  D := D a
  const c := by
    rw [eqn]
    have h := (shape a).change_radial 1 c
    rw [one, mul_one, show c • (1 : I → ℝ) = fun _ => c from
      funext fun _ => mul_one _] at h
    exact h
  mono := by rw [eqn]; exact (shape a).change_mono 1
  scale hc x := by rw [eqn, (shape a).change_scale 1 hc]
  add x y := by rw [eqn]; exact (shape a).change_add 1 x y
  sub x y := by rw [eqn, add_comm]; exact (shape a).change_sub 1 x y

lemma support : Support a p ↔ (cost a).Feasible p := by
  constructor
  · rintro ⟨nn, h, j⟩
    have d x (hx : 0 ≤ x) : p ⬝ᵥ x ≤ D a x := by
      have l : RightD (fun t => 1 + t * (p ⬝ᵥ x)) (p ⬝ᵥ x) := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (p ⬝ᵥ x)).const_add 1).hasDerivWithinAt
          (s := Set.Ioi 0)
      rw [eqn]
      refine rightD_le l ((shape a).line ..) (by simp [one]) ?_
      intro t ht
      have hp : 0 ≤ 1 + t • x :=
        fun i => add_nonneg zero_le_one (mul_nonneg ht.le (hx i))
      have e : p ⬝ᵥ 1 = 1 := by simpa [dotProduct]
      have r := j _ hp
      rw [dotProduct_add, e, dotProduct_smul] at r
      exact r
    apply Cost.feasible_of_event nn h
    intro S
    rw [← Cost.bit_mass]
    exact d _ (fun i => by dsimp [bit]; split <;> simp)
  · intro h
    refine ⟨h.nn, h.one, fun t _ => (h t).trans ?_⟩
    change D a t ≤ ratio a t
    rw [eqn]
    exact (shape a).change_le ..

omit [Fintype I] in
lemma flag (S : Finset I) : Binary (bit S) := fun i => by unfold bit; split <;> simp

lemma pair : Cost.Pair (cost a) (cost b) (cost (cross a b)) where
  meet S T := by
    change D _ (bit _) = _
    have e : bit (S ×ˢ T) = grid (bit S) (bit T) := by
      ext; simp [bit, grid]; split_ifs <;> tauto
    rw [e]
    exact ((rectangle r _ _).events a.nn b.nn a.pos b.pos (flag S) (flag T)).1
  join S T := by
    change D _ (bit _) = _
    have e : bit (Cost.full S ∪ univ ×ˢ T) =
        (bit S ∘ Prod.fst) ⊔ (bit T ∘ Prod.snd) := by
      ext; simp [bit, Cost.full]; split_ifs <;> simp_all
    rw [e]
    exact ((rectangle r _ _).events a.nn b.nn a.pos b.pos (flag S) (flag T)).2

lemma leading [Preorder I] : Leading a p ↔
    (cost a).Feasible p ∧ (cost a).Best p := by
  unfold Leading
  rw [support]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h, fun S g => ?_⟩
    have m : Monotone (bit S) := by
      intro i j l
      have := @g i j l
      simp [bit]; split_ifs <;> simp_all
    exact ((k _ m).trans (Cost.bit_mass ..)).le
  · exact fun ⟨h, c⟩ => ⟨h, c.opt h⟩

public theorem supports :
    IsCompact {p | Support a p} ∧ Convex ℝ {p | Support a p} := by
  simp only [support]
  constructor
  · have closed : IsClosed {p | (cost a).Feasible p} := by
      unfold Cost.Feasible
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
    refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset closed ?_
    intro p (h : (cost a).Feasible p)
    refine ⟨h.nn, fun i => ?_⟩
    exact (single_le_sum (f := p) (fun j _ => h.nn j) (mem_univ i)).trans_eq h.one
  · intro x hx y hy c d hc hd e v
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hx v) hc)
      (mul_le_mul_of_nonneg_left (hy v) hd)).trans ?_
    rw [← add_mul, e, one_mul]

public theorem maximum (x : I → ℝ) :
    IsGreatest ((fun p => p ⬝ᵥ x) '' {p | Support a p}) (D a x) := by
  simp only [support]
  obtain ⟨y, hy, k⟩ := (cost a).maximizing x
  exact ⟨⟨y, hy, k.symm⟩, by rintro _ ⟨z, h, rfl⟩; exact h _⟩

public theorem level_tight (x : I → ℝ) (h : Support a p) (eq : D a x = p ⬝ᵥ x) (d : ℝ) :
    D a (fun i => if d ≤ x i then 1 else 0) =
      p ⬝ᵥ (fun i => if d ≤ x i then 1 else 0) := by
  rw [support] at h
  rw [show (fun i => if d ≤ x i then 1 else (0 : ℝ)) = bit (Cost.level x d) from
    funext fun _ => by simp [bit, Cost.level]]
  exact (cost a).tight (Cost.expect h.nn h.one) h x eq d

public theorem levels (x : I → ℝ) (c : ℕ → ℝ) (n)
    (sorted : Monotone c) (cover : ∀ i, ∃ j ≤ n, c j = x i) :
    D a x = c 0 + ∑ j ∈ range n, (c (j + 1) - c j) *
      D a (fun i => if c (j + 1) ≤ x i then 1 else 0) := by
  let F j := D a (fun i => max (x i) (c j)) - c j
  have step j : (c (j + 1) - c j) *
      D a (fun i => if c (j + 1) ≤ x i then 1 else 0) = F j - F (j + 1) := by
    rw [eq_sub_iff_add_eq, add_comm]
    have hole i : c j < x i → c (j + 1) ≤ x i := by
      obtain ⟨k, _, e⟩ := cover i
      rw [← e]
      intro h
      have lt : j < k := lt_of_not_ge fun l => h.not_ge (sorted l)
      exact sorted lt
    rw [show (fun i => if c (j + 1) ≤ x i then 1 else (0 : ℝ)) =
      bit (Cost.level x (c (j + 1))) from funext fun _ => by simp [bit, Cost.level]]
    exact ((cost a).step x (sorted j.le_succ) hole).symm
  simp only [step]
  rw [sum_range_sub' F]
  have e : (fun i => max (x i) (c 0)) = x := by
    ext i
    obtain ⟨j, _, eq⟩ := cover i
    exact max_eq_left ((sorted (Nat.zero_le _)).trans_eq eq)
  have f : (fun i => max (x i) (c n)) = fun _ => c n := by
    ext i
    obtain ⟨j, hj, eq⟩ := cover i
    exact max_eq_right (eq.symm.trans_le (sorted hj))
  unfold F
  rw [e, f, show D a (fun _ => c n) = c n from (cost a).const _]
  ring

public theorem product (h : Support a p) (k : Support b q) :
    Support (cross a b) (grid p q) := by
  rw [support] at *
  exact (pair a b).product h k

public theorem product_leading [LinearOrder I] [Preorder J]
    (h : Leading a p) (k : Leading b q) :
    Leading (cross a b) (grid p q) := by
  rw [leading] at *
  exact ⟨(pair a b).product h.1 k.1, (pair a b).best h.1 h.2 k.2⟩

public theorem strict_leading [LinearOrder I] {x : I → ℝ} (m : StrictMono x)
    (h : Support a p) (eq : D a x = p ⬝ᵥ x) : Leading a p := by
  rw [support] at h
  rw [leading]
  exact ⟨h, h.best m eq⟩

public theorem order_choice [LinearOrder I] :
    (∃ x : I → ℝ, StrictMono x) ∧ ∃! p, Leading a p := by
  obtain ⟨x, m⟩ := Cost.exists_strict I
  simp only [leading]
  obtain ⟨y, h, k⟩ := (cost a).maximizing x
  have g := h.best m k
  exact ⟨⟨x, m⟩, y, ⟨h, g⟩, fun z t => t.2.unique t.1 g h⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Greedy
