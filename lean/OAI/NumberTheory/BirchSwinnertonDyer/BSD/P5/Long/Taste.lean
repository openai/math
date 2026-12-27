module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RopeReindex


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4

/-- Index type of tags, once the source and target center are fixed. -/
abbrev Horizon.Tags (h : Horizon) := Fin ⌈400 * h.T⌉₊

/-- Complexity bound on fixed-center expressions (length and
log-cardinality). -/
def budget (n : ℤ) := 10000000000 * (n.toNat + 2)^6

namespace Setting
variable (g : Setting)

/-- Forget center in an expression. -/
def castExpr {c : ℝ} {a b : (g.rack c).Test} (p : Expr (g.StepAt c) a b) :
    Expr g.Step (g.global a) (g.global b) :=
  p.reindex g.global (Pond.Step.restrict (g.on_le c))


/-- How clips are undone in the expression. Each spoke is
unchanged, or clipped with .002 padding. -/
def Collar {c} (a b : (g.rack c).Test) (s : Set (ℝ → ℝ)) : Prop :=
  ∀ k, a.Leaf k →
    b.wind k = a.wind k ∨
    ∃ l u, b.wind k = (padGate l u).wind (a.wind k) ∧
      ∀ t ∈ s, t k - t a.center ∈ Set.Icc l u

def Padding {c a b} (e : g.StepAt c a b) : Prop :=
  match e with
  | .inv s _ => g.Collar b a s
  | _ => True

/-- Stock bounds and simplicity on a fixed-center expression. -/
structure Size (n : ℤ) (l : ℕ) {c} {a b}
    (p : Expr (g.StepAt c) a b) : Prop where
  src : g.Stock n a
  dst : g.Stock n b
  card : p.card ≤ 2^l
  length : p.All fun w => w.length ≤ l
  strong : ∀ {x y} (e : g.StepAt c x y), p.Uses e →
    g.Padding e ∧ e.Simple ∧ g.Stock n x ∧ g.Stock n y


/-- One tag of the probe expression. Changes of center on single
star arrows. -/
structure Taste (n : ℤ) (i j : Rope.Center n) where
  arrival : (g.rack g.probe).Test
  depart : (g.rack g.probe).Test
  landing : (g.rack (g.ordinary j)).Test
  entrance : g.cell n i ≤ g.global arrival
  exit : g.global depart ≤ g.global landing
  pre : Expr (g.StepAt (g.ordinary i)) (g.pinned n i) (g.pinned n i)
  middle : Expr (g.StepAt g.probe) arrival depart
  post : Expr (g.StepAt (g.ordinary j)) landing (g.pinned n j)

/-- Switch geometry. -/
structure Turn (n : ℤ) {a b} (e : g.Step a b) : Prop where
  src : g.Stock n a
  dst : g.Stock n b
  change : a.center ≠ b.center
  face : b.face = insert b.center a.face
  positive (k) : b.Leaf k → ∃ x, 0 < b.wind k x
  rev : b.center ∈ a.face → ∀ x, 0 < b.wind a.center x →
    Real.exp x * b.wind a.center x ≤ a.wind b.center (-x)
  pair (k) : a.Leaf k → k ≠ b.center → ∀ x y,
    0 < b.wind a.center x → 0 < b.wind k y →
    Real.exp (x-y) * b.wind a.center x + b.wind k y ≤ a.wind k (y-x)
  narrow : e.hi < e.lo + 1


variable {g} {n : ℤ}

lemma Turn.tight {a b} {e : g.Step a b} (q : g.Turn n e) : e.hi ≤ e.lo + 1 :=
  q.narrow.le

namespace Taste
variable {i j : Rope.Center n} (p : g.Taste n i j)

abbrev enter : g.Step (g.cell n i) (g.global p.arrival) := .arr p.entrance
abbrev leave : g.Step (g.global p.depart) (g.global p.landing) := .arr p.exit

structure Quality : Prop where
  pre : g.Size n (budget n) p.pre
  middle : g.Size n (budget n) p.middle
  post : g.Size n (budget n) p.post
  enter : g.Turn n p.enter
  leave : g.Turn n p.leave
  enter_early : 2.08 * g.T + 2 ≤ p.enter.lo
  enter_late : p.enter.hi ≤ 4 * g.T - 10
  leave_lo : -2 * g.T ≤ p.leave.lo
  leave_late : p.leave.hi ≤ -2 * g.T + 0.25

/-- Combine as a single two-switch expression. -/
def expr : Expr g.Step (g.cell n i) (g.cell n j) :=
  (g.castExpr p.pre).comp <|
    (Expr.single p.enter).comp <|
      (g.castExpr p.middle).comp <|
        (Expr.single p.leave).comp <|
          g.castExpr p.post

end Taste


variable {c : ℝ} {a b : (g.rack c).Test}

lemma stock_global (h : g.Stock n a) : g.Stock n (g.global a) := ⟨h.axes,h.admit⟩

namespace Size

variable {l m : ℕ} {p : Expr (g.StepAt c) a b}

lemma edge (h : g.Size n l p) {x y} (e : g.StepAt c x y) (he : p.Uses e) :
    e.Simple ∧ g.Stock n x ∧ g.Stock n y :=
  (h.strong e he).2

lemma mono (h : g.Size n l p) (le : l ≤ m) : g.Size n m p where
  src := h.src
  dst := h.dst
  card := h.card.trans (Nat.pow_le_pow_right (by decide) le)
  length := h.length.imp (fun _ he => he.trans le)
  strong := h.strong

lemma one (sa : g.Stock n a) (sb : g.Stock n b) (w : Word (g.StepAt c) a b)
    (len : w.length ≤ l)
    (strong : w.All fun {x y} e => g.Padding e ∧ e.Simple ∧ g.Stock n x ∧ g.Stock n y) :
    g.Size n l (.one w) where
  src := sa
  dst := sb
  card := by rw [Expr.card_one]; exact Nat.one_le_pow _ _ (by decide)
  length := (Expr.all_one ..).mpr len
  strong := Expr.all_edges.mp ((Expr.all_one ..).mpr strong)

lemma nil (sa : g.Stock n a) : g.Size n 0 (Expr.one (.nil (E := g.StepAt c) (a := a))) :=
  one sa sa _ (by simp) trivial

lemma single (sa : g.Stock n a) (sb : g.Stock n b) (e : g.StepAt c a b)
    (simple : e.Simple) (pad : g.Padding e) :
    g.Size n 1 (.single e) :=
  one sa sb _ le_rfl ⟨trivial,pad,simple,sa,sb⟩


lemma comp (h : g.Size n l p) {d} {q : Expr (g.StepAt c) b d}
    (k : g.Size n m q) :
    g.Size n (l+m) (p.comp q) where
  src := h.src
  dst := k.dst
  card := by rw [Expr.card_comp,pow_add]; exact Nat.mul_le_mul h.card k.card
  length := h.length.comp k.length (fun _ _ hw hv => by
    rw [Word.length_comp]; exact Nat.add_le_add hw hv)
  strong e he := (Expr.uses_comp he).elim (h.strong e) (k.strong e)

lemma neg (h : g.Size n l p) : g.Size n l p.neg where
  src := h.src
  dst := h.dst
  card := by rw [Expr.card_neg]; exact h.card
  length := (Expr.all_neg ..).mpr h.length
  strong e he := h.strong e (Expr.uses_neg.mp he)

lemma zero (sa : g.Stock n a) (sb : g.Stock n b) :
    g.Size n l (0 : Expr (g.StepAt c) a b) where
  src := sa
  dst := sb
  card := by simp
  length := Expr.all_zero _
  strong _ he := by obtain ⟨_,h,_⟩ := he; simp at h

lemma add (h : g.Size n l p) {q} (k : g.Size n l q) :
    g.Size n (l+1) (p+q) where
  src := h.src
  dst := h.dst
  card := by rw [Multiset.card_add,pow_succ,mul_two]; exact Nat.add_le_add h.card k.card
  length := ((Expr.all_add ..).mpr ⟨h.length,k.length⟩).imp fun _ hw => hw.trans (Nat.le_succ _)
  strong e he := (Expr.uses_add.mp he).elim (h.strong e) (k.strong e)


lemma sum {ι : Type*} (s : Finset ι) (q : ι → Expr (g.StepAt c) a b)
    (sa : g.Stock n a) (sb : g.Stock n b)
    (hs : s.card ≤ 2^m)
    (h : ∀ i ∈ s, g.Size n l (q i)) :
    g.Size n (l+m) (∑ i ∈ s, q i) where
  src := sa
  dst := sb
  card := by
    rw [Multiset.card_sum,pow_add,mul_comm]
    refine (Finset.sum_le_sum (fun i hi => (h i hi).card)).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  length := (Expr.all_sum ..).mpr fun i hi =>
    (h i hi).length.imp fun _ hw => hw.trans (Nat.le_add_right ..)
  strong := by
    rw [← Expr.all_edges,Expr.all_sum]
    exact fun i hi => Expr.all_edges.mpr (h i hi).strong

lemma cast_edge (h : g.Size n l p) :
    ∀ {x y} (e : g.Step x y), (g.castExpr p).Uses e →
    e.Simple ∧ g.Stock n x ∧ g.Stock n y := by
  rw [castExpr,Expr.edges_reindex]
  intro x y e he
  have ⟨se,sx,sy⟩ := h.edge _ he
  exact ⟨(Pond.Step.restrict_simple ..).mpr se, stock_global sx, stock_global sy⟩

end Size


end Setting

lemma Horizon.lin_tags :
    Lin Horizon.T (fun h => (Fintype.card h.Tags : ℝ)) := by
  refine (((Lin.refl Horizon.T).const_mul 400).add (.const _ 1)).of_le' ?_
  intro h
  have := h.pos
  simp only [Horizon.Tags,Fintype.card_fin,Nat.abs_cast]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma poly_budget {I : Type*} {n : I → ℤ} {u : I → ℝ}
    (hn : Poly u (fun i => (n i : ℝ))) : Poly u (fun i => (budget (n i) : ℝ)) := by
  have k : Poly u (fun i => ((n i).toNat : ℝ)) := by
    refine hn.abs.of_le' ?_
    intro i
    rw [Nat.abs_cast]
    norm_cast
    rw [abs_eq_max_neg]
    omega
  apply ((Poly.const _ 10000000000).mul ((k.add (Poly.const _ 2)).pow 6)).congr
  intro i
  unfold budget
  push_cast
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
