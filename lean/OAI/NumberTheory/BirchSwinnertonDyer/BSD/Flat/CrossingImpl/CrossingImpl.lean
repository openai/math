module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CrossingImpl.Gadget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Crossing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind

/-! Joint convexity by induction on moving legs and halving the mixed
coefficient. As in H, but arbitrary interpolation fraction, no need
for the interpolations to extend to geodesics, and the asymptotic
shifted two-cut crossing lemma (also used for CAT(0)) doubles as the
single-leg decomposition in place of the exterior^k construction.
We apply the latter lemma with auxiliary wire rate sufficiently large
that the cut rates shifted by any pair of opposite costs plus ε satisfy
the strict quadratic inequality. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace CrossingImpl

open Set _root_.Filter Filter Topology
open scoped Classical

variable [Field K]

section

/-- Placements with fixed auxiliary legs at every position. -/
private def fixed (v : Q → P) : Q ⊕ P → P := Sum.elim v id

private def slot (q : Q) (x : Q → P) (a : P) : Q → P := Function.update x q a

@[simp] private theorem here (q : Q) (x : Q → P) (a : P) :
    slot q x a q = a := Function.update_self ..

@[simp] private theorem same (q : Q) (x : Q → P) :
    slot q x (x q) = x := Function.update_eq_self ..

private theorem elsewhere {p q : Q} (hne : p ≠ q) (x : Q → P) (a : P) :
    slot q x a p = x p := Function.update_of_ne hne ..

variable (F : TF P K)

private def cost (t : Ten (Q ⊕ P) K) (x : Q → P) : ℝ :=
  F.real (t.push (fixed x))

private def Bid (f : (Q → P) → ℝ) : Prop :=
  ∃ (t : Ten (Q ⊕ P) K) (r b : ℝ), 0 < r ∧ ∀ x, f x = r * cost F t x + b

private theorem cost_null {t : Ten (Q ⊕ P) K} (h : ¬t.NZ) (x : Q → P) :
    cost F t x = 0 := F.real_eq_zero h

private theorem cost_eq {t : Ten (Q ⊕ P) K} {x y : Q → P}
    (h : ∀ q, F.dist (x q) (y q) = 0) : cost F t x = cost F t y :=
  congrArg (fun G => TF.real G t) (F.pull_eq (fixed x) (fixed y)
    (by rintro (q|p); exact h q; exact F.dist_self p))

private theorem bid (t : Ten (Q ⊕ P) K) (ht : t.NZ) (q : Q) (l r : P)
    (z : Q → P) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Bool, ∃ f, Bid F f ∧ cost F t z < f z + ε ∧
      ∀ x a b, F.dist (side s l r) a + F.dist (side s r l) b + F.dist a b ≤ F.dist l r →
        f (slot q x b) ≤ cost F t (slot q x a) + side s c (-c) * F.dist a b := by
  obtain ⟨s,w,⟨u,k,d,hk,e⟩,h,step⟩ :=
    winner F t ht (.inl q) (.inr l) (.inr r) (fixed z) c (show 0 < ε/3 by positivity)
  refine ⟨s,fun x => w (fixed x) - ε/3, ⟨u,k,d-ε/3,hk,?_⟩, ?_, ?_⟩
  · intro x; dsimp only [cost]; rw [e]; ring
  · unfold cost; linarith only [h,hε]
  intro x a b hd
  have hb := step (fixed (slot q x a)) (fixed (slot q x b)) (by
    rintro (p|p) h
    · have hp : p ≠ q := fun h' => h (by rw [h'])
      exact (elsewhere hp ..).trans (elsewhere hp ..).symm
    · rfl)
  simp only [fixed,Sum.elim_inl, Sum.elim_inr,id_eq,here] at hb
  exact sub_le_iff_le_add.mpr (hb hd)

/-- Convexity along one leg, with positive endpoint distance. -/
private theorem one (t : Ten (Q ⊕ P) K) (q : Q) (z : Q → P) (l r : P)
    (a : ℝ) (hl : F.dist l (z q) = a * F.dist l r)
    (hr : F.dist r (z q) = (1-a) * F.dist l r) (hd : 0 < F.dist l r) :
    cost F t z ≤ (1-a)*cost F t (slot q z l) + a*cost F t (slot q z r) := by
  by_cases ht : ¬ t.NZ
  · simp [cost_null F ht]
  let c := (cost F t (slot q z r) - cost F t (slot q z l)) / F.dist l r
  have e : c * F.dist l r = _ := div_mul_cancel₀ _ hd.ne'
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨s,f,_,h,step⟩ := bid F t (not_not.mp ht) q l r z c hε
  refine h.trans_le (add_le_add ?_ le_rfl)
  cases s
  · have h := step z l (z q) (by simp only [side_false,TF.dist_self,hl,hr]; linarith)
    rw [same,side_false,hl,mul_left_comm c a,e] at h
    linarith
  · have h := step z r (z q) (by simp only [side_true,TF.dist_self,hl,hr]; linarith)
    rw [same,side_true,hr,neg_mul,mul_left_comm c,e] at h
    linarith

private def corners (q : Q) (x y : Q → P) (a b : ℝ) (f : (Q → P) → ℝ) :=
  (1-a-b) * f x + (a-b) * f y +
    b * (f (slot q x (y q)) + f (slot q y (x q)))

private def Good (q : Q) (x y z : Q → P) (a b : ℝ) : Prop :=
  ∀ t, cost F t z ≤ corners q x y a b (cost F t)

private theorem corners_bid {q : Q} {x y z : Q → P} {a b : ℝ}
    (h : Good F q x y z a b) {f} (hf : Bid F f) :
    f z ≤ corners q x y a b f := by
  obtain ⟨t,r,d,hr,e⟩ := hf
  rw [e]
  apply (add_le_add (mul_le_mul_of_nonneg_left (h t) hr.le) le_rfl).trans_eq
  unfold corners
  simp_rw [e]
  ring

private theorem halve {q : Q} {x y z : Q → P} {a b : ℝ}
    (hd : 0 < F.dist (x q) (y q))
    (hb : 0 ≤ b) (hb₁ : b ≤ 1-a) (hb₂ : b ≤ a)
    (h : Good F q x y z a b) :
    Good F q x y z a (b/2) := by
  intro t
  by_cases ht : ¬ t.NZ
  · simp [corners,cost_null F ht]
  let X := slot q x (y q)
  let Y := slot q y (x q)
  -- Balance the two possible savings on the off-diagonal pair.
  let g := cost F t
  let c := ((g X - g x) + (g y - g Y)) / 2 / F.dist (x q) (y q)
  have e : c * F.dist (x q) (y q) = _ := div_mul_cancel₀ _ hd.ne'
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨s,f,hf,hz,step⟩ := bid F t (not_not.mp ht) q (x q) (y q) z c hε
  refine hz.trans_le (add_le_add ((corners_bid F h hf).trans ?_) le_rfl)
  have left (w) : f (slot q w (x q)) ≤ g (slot q w (x q)) := by
    simpa using step w (x q) (x q) (by cases s <;> simp [F.dist_comm (y q) (x q)])
  have right (w) : f (slot q w (y q)) ≤ g (slot q w (y q)) := by
    simpa using step w (y q) (y q) (by cases s <;> simp)
  have hx : f x ≤ g x := by simpa using left x
  have hy : f y ≤ g y := by simpa using right y
  have pair : f X + f Y ≤ (g X + g Y + g x + g y) / 2 := by
    cases s
    · have p := step x (x q) (y q) (by simp)
      rw [same,side_false,e] at p
      change f X ≤ g x + _ at p
      linarith only [p,show f Y ≤ g Y from left y]
    · have p := step y (y q) (x q) (by simp [F.dist_comm (y q) (x q)])
      rw [same,side_true,F.dist_comm (y q),neg_mul,e] at p
      change f Y ≤ g y + _ at p
      linarith only [p,show f X ≤ g X from right x]
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb₁))
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb₂)))
      (mul_le_mul_of_nonneg_left pair hb)).trans_eq
  simp only [corners,X,Y,g]
  ring

private theorem halve_limit {q : Q} {x y z : Q → P} {a : ℝ}
    (hd : 0 < F.dist (x q) (y q))
    (ha : a ∈ Icc (0:ℝ) 1)
    (h : Good F q x y z a (a*(1-a))) :
    Good F q x y z a 0 := by
  let b := a*(1-a)
  have hb : 0 ≤ b := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
  have all (n : ℕ) : Good F q x y z a (b/2^n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ, show b/(2^n*2) = b/2^n/2 by ring]
      have hb' := div_le_self hb (one_le_pow₀ (n := n) (show (1:ℝ) ≤ 2 by norm_num))
      exact halve F hd (by positivity)
        (hb'.trans (by unfold b; nlinarith [sq_nonneg (1-a)]))
        (hb'.trans (by unfold b; nlinarith [sq_nonneg a])) ih
  intro t
  have cont : Continuous (fun v => corners q x y a v (cost F t)) := by
    unfold corners
    fun_prop
  exact ge_of_tendsto' ((cont.tendsto 0).comp (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))) (fun n => all n t)

private theorem joint (s : Finset Q) (x y z : Q → P)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hx : ∀ p, F.dist (x p) (z p) = a * F.dist (x p) (y p))
    (hy : ∀ p, F.dist (y p) (z p) = (1-a) * F.dist (x p) (y p))
    (hs : ∀ p ∉ s, F.dist (x p) (y p) = 0) :
    ∀ t, cost F t z ≤ (1-a)*cost F t x + a*cost F t y := by
  induction s using Finset.induction generalizing x y z with
  | empty =>
    intro t
    simp only [Finset.notMem_empty] at hs
    rw [cost_eq F (x := x) (y := z) (by simp [hx,hs]),
        cost_eq F (x := y) (y := z) (by simp [hy,hs])]
    exact le_of_eq (by ring)
  | @insert q s _ ih =>
    have rest (p : Q) (hne : p ≠ q) (hp : p ∉ s) := hs p (by simp [hne,hp])
    rcases (F.dist_nonneg (x q) (y q)).eq_or_lt with hd|hd
    · exact ih x y z hx hy (by
        intro p hp
        by_cases h : p = q
        · rw [h,← hd]
        · exact rest p h hp)
    suffices init : Good F q x y z a (a * (1-a)) from
      fun t => by simpa [corners] using halve_limit F hd ha init t
    intro t
    have edge (r) := ih (slot q x r) (slot q y r) (slot q z r)
      (by intro p; by_cases h : p = q; simp [h]; simp [elsewhere h,hx])
      (by intro p; by_cases h : p = q; simp [h]; simp [elsewhere h,hy])
      (by intro p hp; by_cases h : p = q; simp [h]; simp [elsewhere h,rest p h hp]) t
    apply (one F t q z (x q) (y q) a (hx q) (hy q) hd).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (edge (x q)) (sub_nonneg.mpr ha.2))
      (mul_le_mul_of_nonneg_left (edge (y q)) ha.1)).trans_eq
    rw [same,same]
    unfold corners
    ring

end

theorem convex (F : TF P K) (t : Ten Q K) (x y z : Q → P)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : ∀ q, F.dist (x q) (z q) ≤ r * F.dist (x q) (y q))
    (hy : ∀ q, F.dist (z q) (y q) ≤ (1-r) * F.dist (x q) (y q)) :
    F.real (t.push z) ≤ (1-r)*F.real (t.push x) + r*F.real (t.push y) := by
  have eq (p) : F.dist (x p) (z p) = r * F.dist (x p) (y p) ∧
      F.dist (y p) (z p) = (1-r) * F.dist (x p) (y p) := by
    rw [F.dist_comm (y p)]
    constructor <;> linarith only [hx p,hy p,F.dist_triangle (x p) (z p) (y p)]
  let clip (w : Q → P) (p) := if p ∈ t.support then w p else z p
  have same (w) : cost F (t.push Sum.inl) (clip w) = F.real (t.push w) := by
    unfold cost
    rw [Ten.push_push]
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact (F.abs_real_push_sub t t.on_support (clip w) w).trans_eq
      (Finset.sum_eq_zero fun p hp => by simp [clip,hp])
  rw [← same, ← same, ← same]
  refine joint F t.support _ _ _ hr ?_ ?_ ?_ _
  · intro p; by_cases h : p ∈ t.support <;> simp [clip,h,(eq p).1]
  · intro p; by_cases h : p ∈ t.support <;> simp [clip,h,(eq p).2]
  · intro p hp; simp [clip,hp]

theorem crossing [PseudoMetricSpace P] (F : TF P K) (h : F.Realizes) :
    CAT.CrossingIneq P := by
  unfold TF.Realizes at h
  intro t u p q ht hu hp hq hc x x' y y' a b c d
  simpa only [h] using price_crossing F x x' y y' a b c d ht hu hp hq hc

end CrossingImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
