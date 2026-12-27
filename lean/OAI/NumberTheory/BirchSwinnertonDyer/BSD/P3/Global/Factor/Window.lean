module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Links


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor

open SharedCat

universe r
variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {S : Series σ} {a b c : Block I}
variable {d : Block I}
variable {p u p' : Set I} {i j k m : ℤ}

abbrev Total (S : Series σ) (a b : Block I) :=
  ∀ i, Batch S a (S.col b i)

variable {x h : Total S a b}

/-- Boundary from degree −1. -/
def drop : Total S a b →+ Total S a b where
  toFun h j := mv (S.md b (j-1) j) (h (j-1)) + V (h j)
  map_zero' := funext fun j => by
    change mv (S.md b (j-1) j) (0 : Batch S a (S.col b (j-1))) + V 0 = 0
    rw [map_zero, map_zero, zero_add]
  map_add' _ _ := by ext1; simp only [Pi.add_apply,map_add]; abel

lemma drop_eq (h : Total S a b) (i j : ℤ) (e : i+1=j) :
    drop h j = mv (S.md b i j) (h i) + V (h j) := by
  rw [show i = j-1 by omega]
  rfl

structure Closed (p u : Set I) (m : ℤ) (x : Total S a b) : Prop where
  at_station : Station a b p u
  mem (i : ℤ) : x i ∈ room p u i
  cycle (i j : ℤ) (e : i+1=j) (hj : j ≤ m) :
    mv (S.md b i j) (x i) = V (x j)

def Deep (k : ℤ) (x : Total S a b) : Prop :=
  ∀ i, i < k → x i = 0

def Fits (p u : Set I) (h : Total S a b) : Prop :=
  ∀ i, h i ∈ room p u (i+1)

def Filt (p u : Set I) (k : ℤ) (x : Total S a b) : Prop :=
  ∃ h, Fits p u h ∧ Deep k (x - drop h)

lemma Closed.subtract (hx : Closed p u m x) (hh : Fits p u h) :
    Closed p u m (x - drop h) := by
  have g := hx.at_station
  refine ⟨g, fun j => sub_mem (hx.mem j) (add_mem ?_ ?_), ?_⟩
  · apply g.active.mv_mem (S.md_supp _ _ _)
    simpa using hh (j-1)
  · exact fun l => (hh j l).diff g.sub rfl
  · intro i j e hj
    have sq : V (V (h j)) = 0 :=
      funext fun l => (hh j l).square g.off.symm
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,map_sub,hx.cycle i j e hj,
      drop_eq h (i-1) i (by omega), drop_eq h i j e, map_add,map_add,
      mv_mv,S.md_md,mv_zero,g.active.V_mv (S.md_supp _ _ _) (hh i),sq,zero_add,add_zero]

lemma undo (hx : Filt p u k (x - drop h)) (hh : Fits p u h) :
    Filt p u k x := by
  obtain ⟨w,hw,d⟩ := hx
  exact ⟨h+w,fun _ => add_mem (hh _) (hw _),by rwa [map_add, ← sub_sub]⟩

lemma filt_zero (pos : S.Positive) (x : Total S a b) : Filt p u 0 x :=
  ⟨0, fun _ => zero_mem _, fun i hi => funext fun j =>
    ((S.below b i (hi.trans_le (pos b))).false j).elim⟩

/-! ## The second-page diagonal -/

/-- Column of a cycle deep enough gives a cycle for the path test. -/
def Closed.entry (hx : Closed p u m x) (hk : k < m) (deep : Deep k x) :
    PathCycle (deck S a) S k b where
  page := page S a p u k
  safe := hx.at_station.active.safe
  x := x k
  mem := ⟨hx.mem k,show V (x k) = 0 by
    rw [← hx.cycle (k-1) k (by omega) hk.le, deep (k-1) (by omega), map_zero]⟩
  diff := ⟨x (k+1),hx.mem _, (hx.cycle k _ rfl (by omega)).symm⟩

/-- If zero on that page, advance one column. -/
lemma Deep.advance (deep : Deep k x)
    (zero : ∃ y, y ∈ (page S a p u k).Hi _ ∧
      x k - mv (S.md b (k-1) k) y ∈ (page S a p u k).Lo _) :
    Filt p u (k+1) x := by
  obtain ⟨y,⟨hy,hv⟩,z,hz,e⟩ := zero
  change V y = 0 at hv
  let w : Total S a b := Pi.single (k-1) y + Pi.single k z
  have l : w (k-1) = y := by simp [w,Pi.single_eq_of_ne]
  have r : w k = z := by simp [w]
  have n i (h : i ≠ k-1) (h' : i ≠ k) : w i = 0 := by
    simp [w,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']
  refine ⟨w, fun i => ?_,fun i hi => ?_⟩
  · by_cases e : i=k
    · subst i; exact r ▸ hz
    by_cases f : i=k-1
    · subst i; rw [l,sub_add_cancel]; exact hy
    rw [n i f e]; exact zero_mem _
  · rw [Pi.sub_apply,drop_eq w (i-1) i (by omega)]
    by_cases f : i=k
    · subst i
      rw [l, r]
      exact sub_eq_zero.mpr (eq_sub_iff_add_eq'.mp e).symm
    rw [deep i (by omega),n (i-1) (by omega) (by omega),map_zero, zero_add]
    by_cases g : i=k-1
    · subst i; rw [l,hv,sub_self]
    rw [n i g f,map_zero,sub_self]

/-! ## Comparison along the path -/

def push (T : S.Move b c) : Total S a b →+ Total S a c where
  toFun x i := mv (T.mat i) (x i)
  map_add' _ _ := funext fun _ => map_add ..
  map_zero' := funext fun _ => map_zero _

lemma push_apply (T : S.Move b c) (x : Total S a b) (i) :
    push T x i = mv (T.mat i) (x i) := rfl

lemma push_trans (T : S.Move b c) (U : S.Move c d) (x : Total S a b) :
    push (T.trans U) x = push U (push T x) :=
  funext fun i => (mv_mv (U.mat i) (T.mat i) (x i)).symm

lemma Deep.push (deep : Deep k x) (T : S.Move b c) : Deep k (push T x) := by
  intro i hi
  rw [push_apply,deep i hi,map_zero]

structure Flow (a : Block I) (p u p' u' : Set I) (T : S.Move b c) : Prop where
  station : Station a c p' u'
  carries {i k : ℤ} {x : Batch S a (S.col b i)} (hx : x ∈ room p u k) :
    mv (T.mat i) x ∈ room p' u' k ∧ V (mv (T.mat i) x) = mv (T.mat i) (V x)

namespace Flow

variable {T : S.Move b c} {u' : Set I} (f : Flow a p u p' u' T)
include f

lemma closed (hx : Closed p u m x) : Closed p' u' m (push T x) where
  at_station := f.station
  mem i := (f.carries (hx.mem i)).1
  cycle i j e hj := by
    rw [push_apply,push_apply,(f.carries (hx.mem j)).2, ← hx.cycle i j e hj,
      mv_mv,mv_mv,T.comm]

lemma boundary (hh : Fits p u h) :
    Fits p' u' (push T h) ∧ push T (drop h) = drop (push T h) := by
  refine ⟨fun i => (f.carries (hh i)).1, funext fun j => ?_⟩
  rw [push_apply,drop_eq h (j-1) j (by omega),map_add,
    drop_eq _ (j-1) j (by omega),push_apply,push_apply,
    (f.carries (hh j)).2,mv_mv,mv_mv,T.comm]

end Flow

lemma Passage.flow (g : Passage a b c d p u p') (e : Disjoint b.s c.s) :
    Flow a p u p' (p' ∪ c.s) (S.hop b c e) where
  station := g.next
  carries {i} _ _ hx := by
    have ha := (S.hop_supp b c e i).mono (Set.union_subset_union_left _
      (Set.subset_union_left (t:=d.s)))
    have hx' := enlarge Set.Subset.rfl g.uu hx
    exact ⟨enlarge g.pp Set.Subset.rfl (g.middle.mv_mem ha hx'),g.middle.V_mv ha hx'⟩

def Passage.step (pos : S.Positive) (g : Passage a b c d p u p')
    {y : Total S a c} {hx : Closed p u m x} {hy : Closed p' (p' ∪ c.s) m y}
    {hk : k < m} {dx : Deep k x} {dy : Deep k y}
    {e : Disjoint b.s c.s} (eq : push (S.hop b c e) x = y) :
    (hx.entry hk dx).Step (hy.entry hk dy) d e where
  page := page S a p (p' ∪ c.s) k
  safe := g.middle.safe
  f := page_mono Set.Subset.rfl g.uu
  g := page_mono g.pp Set.Subset.rfl
  pq hp hq _ hw := g.pq pos hp hq hw
  transfer := congrFun eq k

/-! ## Along a chain -/

variable {n : ℕ} (P : PathShape I n)
open PathShape

abbrev hop (S : Series σ) (P : PathShape I n) (i : Fin n) :=
  S.hop (P.v i.castSucc) (P.v i.succ) (P.vv_succ i)

lemma station (i) : Station (P.v 0) (P.v i) (P.past i) (P.env i) := by
  cases i using Fin.cases with
  | zero => exact Station.first
  | succ i => exact Station.later (P.off_v i.succ 0 (.inl rfl)) (P.right i)

lemma passage (i : Fin n) :
    Passage (P.v 0) (P.v i.castSucc) (P.v i.succ) (P.a i)
      (P.past i.castSucc) (P.env i.castSucc) (P.past i.succ) :=
  ⟨station P _, Set.subset_union_left, Set.subset_union_right, P.off_a _ _ le_rfl,
    (station P i.succ).off, P.right _⟩

lemma flow (i : Fin n) :
    Flow (P.v 0) (P.past i.castSucc) (P.env i.castSucc)
      (P.past i.succ) (P.env i.succ) (hop S P i) :=
  (passage P i).flow _

structure Walk (S : Series σ) (P : PathShape I n) (m : ℤ) where
  x (i : _) : Total S (P.v 0) (P.v i)
  cls (i : _) : Closed (P.past i) (P.env i) m (x i)
  step (i : Fin n) : push (hop S P i) (x i.castSucc) = x i.succ

variable {P} {r₀ l : ℕ}

namespace Walk

variable (w : Walk S P m)
abbrev filt (i : Fin _) (k : ℤ) := Filt (P.past i) (P.env i) k (w.x i)

/-- Each leg advances the filtration by one step. -/
lemma leg (pos : S.Positive) (fit : r₀+l ≤ n)
    (hk : k < m) (van : S.Vanishes k (P.segment fit))
    (start : w.filt (point fit 0) k) :
    w.filt (point fit (Fin.last l)) (k+1) := by
  obtain ⟨h₀,g₀,d⟩ := start
  let t := point fit
  let A (i) := push (a := P.v 0) (hop S P (slot fit i))
  let h (i) : Total S (P.v 0) (P.v (t i)) :=
    Fin.induction h₀ (fun j => A j) i
  have g (i) : Fits (P.past (t i)) (P.env (t i)) (h i) := by
    induction i using Fin.induction with
    | zero => exact g₀
    | succ i ih => exact ((flow P (slot fit i)).boundary ih).1
  let z (i) := w.x (t i) - drop (h i)
  have cls (i) := (w.cls _).subtract (g i)
  have step (i : Fin l) : A i (z i.castSucc) = z i.succ := by
    refine (map_sub (A i) (w.x _) (drop (h i.castSucc))).trans ?_
    exact congrArg₂ (· - ·) (w.step _) ((flow P (slot fit i)).boundary (g i.castSucc)).2
  have deep (i) : Deep k (z i) := by
    induction i using Fin.induction with
    | zero => exact d
    | succ i ih => rw [← step]; exact ih.push _
  have zero := PathCycle.finish van (fun i => (cls i).entry hk (deep i))
    (fun i => (passage P (slot fit i)).step pos (step i))
  exact undo ((deep (Fin.last l)).advance zero) (g _)

end Walk

lemma Walk.through {δ : ℤ → ℕ} {P : PathShape I (chainLength δ m)} (w : Walk S P m)
    (pos : S.Positive) (bounds : S.Bounds δ m) :
    w.filt (Fin.last _) m := by
  suffices ∀ k, 0 ≤ k → k ≤ m → ∀ i, i.val = chainLength δ k → w.filt i k from
    this m bounds.1.le le_rfl _ rfl
  intro k hk hi
  induction k, hk using Int.leInduction with
  | base => exact fun i _ => filt_zero pos (w.x i)
  | succ k hk ih =>
    intro i e
    have lt : k < m := by omega
    have step := chainLength_step δ k hk
    have fit : chainLength δ k + δ k ≤ chainLength δ m :=
      step ▸ chainLength_mono _ hi
    rw [show i = point fit (Fin.last _) from Fin.ext (e.trans step)]
    exact w.leg pos fit lt ((bounds.2 k hk lt).2 _ le_rfl _) (ih lt.le _ rfl)

/-- All zero-degree classes in the window map to zero. The final filtration step
`Filt` at m provides actual primitives in all columns below m. -/
theorem window {δ} (P : PathShape I (chainLength δ m)) (pos : S.Positive)
    (bounds : S.Bounds δ m) {z : Total S (P.v 0) (P.v 0)} (hz : Closed ∅ ∅ m z) :
    let i := Fin.last (chainLength δ m)
    let y := push (S.comparison P.toPathSpine) z
    Closed (P.past i) (P.env i) m y ∧ Filt (P.past i) (P.env i) m y := by
  let x (i) := push (S.composite P.toPathSpine i) z
  have step (i) : push (hop S P i) (x i.castSucc) = x i.succ :=
    (push_trans ..).symm
  have cls (i) : Closed (P.past i) (P.env i) m (x i) := by
    induction i using Fin.induction with
    | zero =>
      have h : x 0 = z := funext fun j => (deck S _).one (z j)
      rw [h]
      exact hz
    | succ i ih => rw [← step]; exact (flow P i).closed ih
  exact ⟨cls _, Walk.through ⟨x,cls,step⟩ pos bounds⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor
