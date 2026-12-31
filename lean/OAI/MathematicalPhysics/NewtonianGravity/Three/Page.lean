module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Poisson
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cmd

/-!
# Local dependence in the BCH algebra

## Sparse dependence preserved through truncated BCH

The only nonlinearity is nesting brackets, to degree at most the
truncation order.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Sparse

open Poisson

variable {K m w : ℕ} {R : Type*} [CommRing R] [Poisson R]

theorem pb {v} {f g : ℕ → R} (hf : Sparse K m w f) (hg : Sparse K m v g) :
    Sparse K m (w + v) (fun x => pb (f x) (g x)) :=
  hf.bi hg _ add_pb pb_add

theorem pbNest {n} {f : ℕ → Fin n → R} (h : ∀ i, Sparse K m w (fun x => f x i)) :
    Sparse K m (n * w) (fun x => pbNest n (f x)) := by
  induction n with
  | zero => exact .const ..
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [show (0 + 1) * w = w from Nat.one_mul _]
      exact h 0
    simp only [pbNest_succ (Nat.pos_of_ne_zero hn)]
    rw [Nat.succ_mul, Nat.add_comm]
    exact (h 0).pb (ih (f := fun x => Fin.tail (f x)) fun i => h i.succ)

variable [Module ℚ R] {N : ℕ}

private theorem pbTerm_ofFn (n) (a : Fin N → R) :
    Three.pbTerm n (List.ofFn a) =
      ∑ i : Fin n → Fin N, BCH.coeff i • Three.pbNest n (a ∘ i) :=
  BCH.term_ofFn (L := AsLie R) n a

theorem pbTerm (n : ℕ) {f : ℕ → Fin N → R} (h : ∀ i, Sparse K m w (fun x => f x i)) :
    Sparse K m (n * w) (fun x => pbTerm n (List.ofFn (f x))) := by
  simp only [pbTerm_ofFn]
  refine .sum fun i _ => ?_
  exact (pbNest (f := fun x => f x ∘ i) fun j => h (i j)).map _ (smul_add _)

theorem pbTrunc (k : ℕ) {f : ℕ → Fin N → R} (h : ∀ i, Sparse K m w (fun x => f x i)) :
    Sparse K m (k * w) (fun x => pbTrunc k (List.ofFn (f x))) := by
  simp only [pbTrunc_def]
  refine .sum fun n hn => ?_
  exact (pbTerm n h).mono (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Sparse

end

/-!
## Charging and boundary corrections (pointwise algebra)

The linear sum of transported logs along a traversal, with our
endpoint corrections, accounts precisely for the population charged
to this state, transported according to `paid`. By privacy of these
populations and exact locality of the input logs, it agrees for any
two traversals with the same emission. Moreover, locality propagates to
the new machine with a larger support allowance, even through the higher
BCH terms.

This file is pure finite algebra. We later apply it at a point in the
normalized base; "transport" here need only be additive.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Mask

variable {K d n : ℕ}

/-- Blank, hatch, reversal in the digital compiler. -/
def symbols : Symbols (Cmd d) := ⟨.blank, .hatch, Cmd.rev⟩

theorem symbols_ok : (symbols (d := d)).OK :=
  ⟨fun h => (nomatch h), rfl, rfl, Cmd.rev_rev⟩

/-- A prefix, either blank or the given command. -/
def gate (a : Cmd d) (b : Bool) := if b then a else Cmd.blank

theorem gate_blank (b : Bool) : gate (d := d) .blank b = .blank :=
  by cases b <;> rfl

theorem jump_blank (s t : Bool) :
    symbols.jump (Cmd.blank (d := d)) s t = Cmd.blank := by cases s <;> cases t <;> rfl

theorem jump_nonhatch {a : Cmd d} (h : a ≠ .hatch) (s t : Bool) :
    symbols.jump a s t ≠ Cmd.hatch := by
  cases s <;> cases t
  · exact symbols_ok.ne
  · exact h
  · intro e
    exact h (symbols_ok.rev_rev.injective e)
  · exact symbols_ok.ne

/-! ### BCH with two bookends -/

/-- A finite sequence with an additional pre- and post-log. Middle
entries indexed in BCH order (last action first). -/
structure Page (n : ℕ) (R : Type) where
  pre : R
  post : R
  mid : Fin n → R

variable {R : Type}

/-- Split a page index into post, middle or pre. -/
@[elab_as_elim] theorem pageCases {P : Fin (n + 2) → Prop}
    (post : P 0) (mid : ∀ t : Fin n, P t.succ.castSucc) (pre : P (Fin.last _))
    (i : Fin (n + 2)) : P i :=
  Fin.lastCases pre (Fin.cases post mid) i

namespace Page
variable (p : Page n R)

def entry : Fin (n + 2) → R := Fin.snoc (Fin.cons p.post p.mid) p.pre

theorem entry_zero : p.entry 0 = p.post :=
  (Fin.snoc_castSucc _ _ (0 : Fin (n + 1))).trans (Fin.cons_zero ..)

theorem entry_mid (i : Fin n) : p.entry i.succ.castSucc = p.mid i :=
  (Fin.snoc_castSucc ..).trans (Fin.cons_succ ..)

theorem entry_last : p.entry (Fin.last _) = p.pre := Fin.snoc_last ..

def bch [CommRing R] [Poisson R] [Module ℚ R] (k : ℕ) :=
  pbTrunc k (List.ofFn p.entry)

variable [AddCommGroup R]

def linear := p.post + ∑ i, p.mid i + p.pre

theorem sum_entry : ∑ i, p.entry i = p.linear := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, p.entry_last]
  change p.entry 0 + _ + _ = _
  rw [p.entry_zero]
  simp only [p.entry_mid, linear]

end Page

/-! ### A traversal -/

/-- All data to render a traversal pointwise. -/
structure Scene (d : ℕ) (R : Type) [AddCommGroup R] where
  n : ℕ
  b : Bridge
  emit : State → Cmd d
  log : State → R
  turn : Cmd d → R →+ R

namespace Scene

variable [AddCommGroup R] (s : Scene d R)

/-- Bookkeeping: sum over the crossings of the state boundary. -/
def border (path : ℕ → State) : R :=
  ∑ i : Fin s.n, if s.b.across i.rev then s.log (path i.rev) else 0

def enter (x : State) : R := s.border fun t => s.b.charge t x
def leave (x : State) : R := s.border fun t => s.b.snap t x

/-- Actual traversal with corrections. -/
def page (x : State) : Page s.n R where
  pre := s.enter x
  post := s.turn (s.emit x) (-(s.leave x))
  mid i := s.turn (gate (s.emit x) (s.b.flip i.rev)) (s.log (s.b.snap i.rev x))

/-- The charged tick. -/
def charge (x : State) (i : Fin s.n) :=
  s.turn (gate (s.emit x) (s.b.paid i.rev)) (s.log (s.b.charge i.rev x))

structure Good (P Q : Mealy K (Cmd d)) (T D : ℕ) : Prop where
  len : s.n = s.b.len
  emit : s.emit = Q.emit
  ok : s.b.OK symbols P Q T D
  blank : ∀ a, s.turn .blank a = a

namespace Good
variable {s} {P Q : Mealy K (Cmd d)} {T D : ℕ} (g : s.Good P Q T D)
  {x y : State}
include g

private theorem lt (i : Fin s.n) : i.rev.val < s.b.len := i.rev.isLt.trans_eq g.len

theorem leave (hx : Q.Valid x) :
    s.leave x = s.enter (Q.step x) := by
  simp only [Scene.leave, enter, border]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.ok.charge_eq _ (g.lt i) _ hx]
  split <;> rfl

/-- Linear charges are exact. -/
theorem linear (hx : Q.Valid x) :
    (s.page x).linear = ∑ i, s.charge x i := by
  change s.turn (s.emit x) (-(s.leave x)) + (∑ i, (s.page x).mid i) + s.enter x = _
  rw [Scene.leave, enter, border, border, ← Finset.sum_neg_distrib,
    map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [page, charge, Bridge.paid]
  split
  · rename_i ha
    rw [map_neg, g.ok.flip_across _ (g.lt i) ha]
    change -_ + s.turn (s.emit x) _ + _ = s.turn .blank _
    rw [neg_add_cancel, zero_add, g.blank]
  · rename_i ha
    rw [neg_zero, map_zero, zero_add, add_zero, g.ok.charge_eq _ (g.lt i) _ hx, ite_eq_right ha]

private theorem sum_rev (f : ℕ → R) :
    ∑ i : Fin s.n, f i.rev = ∑ i ∈ Finset.range s.b.len, f i := by
  rw [← g.len, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp Fin.revPerm (fun i => f i.val)

/-- Emission dependence of the linear part, by privacy. -/
theorem linear_eq (hl : P.Local T s.log) (hx : Q.Valid x) (hy : Q.Valid y)
    (he : Q.emit x = Q.emit y) :
    (s.page x).linear = (s.page y).linear := by
  let h b z := s.turn (gate (Q.emit y) b) (s.log z)
  let f z t := h (s.b.paid t) (s.b.charge t z)
  rw [g.linear hx, g.linear hy]
  simp only [charge, g.emit, he]
  refine (g.sum_rev (f x)).trans (Eq.trans ?_ (g.sum_rev (f y)).symm)
  refine g.ok.privacy h (fun b _ hp => ?_) x y hx hy he
  exact (hl _ hp).map (s.turn (gate (Q.emit y) b)) (map_add _)

/-! ### Propagation of locality -/

variable (ok : Q.OK D) {p : ℕ} (hp : p < Q.len) {w : ℕ} (hl : P.Local w s.log)

include ok hp in
private theorem sparse_turn {f : ℕ → R} (hf : Sparse K Q.width w f)
    (sel : Cmd d → Cmd d) :
    Sparse K Q.width (D + w) (fun x => s.turn (sel (s.emit (p, x))) (f x)) := by
  rw [g.emit]
  exact (hf.apply ((ok.emit_dep hp).post fun a => (s.turn (sel a) : R → R))
    (fun _ => map_add _)).mono (Nat.add_le_add_right (ok.card_dep hp) _)

omit g in
private theorem sparse_border (f : ℕ → ℕ → State)
    (hf : ∀ i : Fin s.n, Sparse K Q.width w (fun x => s.log (f x i.rev))) :
    Sparse K Q.width w (fun x => s.border (f x)) := by
  unfold border
  refine .sum fun i _ => ?_
  split
  · exact hf _
  · exact .const ..

include ok hp hl in
theorem entry_local (j : Fin (s.n + 2)) :
    Sparse K Q.width (D + bridgeSpread D w) (fun x => (s.page (p, x)).entry j) := by
  have h i := g.ok.pull _ w hl _ (g.lt i)
  induction j using pageCases with
  | post =>
    simp only [Page.entry_zero]
    refine g.sparse_turn ok hp (f := fun x => -(s.leave (p, x))) (.neg ?_) id
    exact sparse_border _ fun i => (h i).2 p hp
  | mid i =>
    simp only [Page.entry_mid]
    exact g.sparse_turn ok hp ((h i).2 p hp) (fun a => gate a _)
  | pre =>
    simp only [Page.entry_last]
    change Sparse _ _ _ (fun x => s.enter (p, x))
    refine Sparse.mono ?_ (Nat.le_add_left _ D)
    exact sparse_border _ fun i => (h i).1 p hp

end Good
end Scene

theorem Scene.Good.bch_local [CommRing R] [Poisson R] [Module ℚ R]
    {s : Scene d R} {P Q : Mealy K (Cmd d)} {T D} (g : s.Good P Q T D)
    (ok : Q.OK D) {w} (hl : P.Local w s.log) (k) :
    Q.Local (k * (D + bridgeSpread D w)) (fun x => (s.page x).bch k) :=
  fun _ hp => Sparse.pbTrunc k (g.entry_local ok hp hl)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
