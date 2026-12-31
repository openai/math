module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Quote

/-!
# Common coefficients: layouts

Capped layout that uses `Tape` coefficients as entries. Each layout fixes
* oscillator caps (input & output);
* request caps (small legs);
* steps for the strip center requests.

Supply also a step m for the other requests, and book positions for evaluation.
The powers determine both the matrix entries and the price weights paid at
each entry; see `Layout.total_eventually`.

Indices:
* `u` small, in `Key` (ticket label, record labels, request indices);
* `k` from the scaling sequence;
* `b` output; `a` input.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open OC Literal Oscillator Filter
open scoped NNRat

/-- Layout index. -/
structure Layout (I J W : Type) where
  inCap : Wire I J → ℕ
  outCap : Wire I J → ℕ
  cap : Request I J W → ℕ
  center : I → Bool → J → ℚ≥0

namespace Layout

variable {I J W L : Type} (c : Layout I J W)

/-- Request indices. -/
abbrev Indices := ∀ x, Fin (c.cap x + 1)

/-- Small index key. -/
abbrev Key (L : Type) := L × (W → L) × c.Indices

/-- Compatible with deterministic ticket and record labels. -/
def agrees (l : L) (u : c.Key L) : Prop := u.1 = l ∧ ∀ w, u.2.1 w = l

def step (m : ℚ≥0) : Request I J W → ℚ≥0
  | .inl _ => m
  | .inr (i,s,j,none) => c.center i s j
  | .inr (_,_,_,some _) => m

variable [Fintype I] [Fintype J] [Fintype W]
variable {s : Scale} (f : Frame s)

/-- Blank input and output bundles; times and scores will come from pricing. -/
abbrev A : Bundle s :=
  .split (fun w => f.space (c.inCap w)) 0 (fun _ => 0)
abbrev B : Bundle s :=
  .split (fun w => f.space (c.outCap w)) 0 (fun _ => 0)

omit [Fintype W] in
theorem grade_eq : (c.A f).grade = (c.B f).grade := rfl

/-- Exponent vector. Oscillator indices fed in output, input order.
Sign determines which indices give row powers. -/
def powers (m : ℚ≥0) (u : c.Indices)
    (k : s.ι) (b : (c.B f).Row k) (a : (c.A f).Row k) : Powers I J W where
  row w := if w.2.1 then (a w).val else (b w).val
  pow w := if w.2.1 then (b w).val else (a w).val
  ask x := f.len (c.step m x) k * (u x).val

variable {K R : Type} [CommRing K] [CommRing R]

open Classical in
/-- Entry. -/
def matrix (m : ℚ≥0) (t : Tape I L K) (l : L) (u : c.Key L)
    (k : s.ι) (b : (c.B f).Row k) (a : (c.A f).Row k) : K :=
  if c.agrees l u then t.coeff l (c.powers f m u.2.2 k b a) else 0


theorem map_matrix (σ : K →+* R)
    (m : ℚ≥0) (t : Tape I L K) (l u k b a) :
    σ (c.matrix f m t l u k b a) = c.matrix f m (t.map σ) l u k b a := by
  unfold matrix
  split
  · exact t.map_coeff ..
  · simp

variable (m : ℚ≥0) (p : Price I J W L)

def inp (w : Wire I J) : Scores ((c.A f).wire w) :=
  f.linear _ (p.inRate w)

def outp (w : Wire I J) : Scores ((c.B f).wire w) :=
  f.linear _ (p.outRate w)

def requestScore (x : Request I J W) (n : ℕ) : ℝ :=
  n * (c.step m x * p.ask x : ℝ) + p.correction x n

variable [Finite L]

private abbrev tags : Tags (Symbol I J W) :=
  .pair (.single none p.ticket)
    (.pair (.pi fun w : W => .single (some (.inl w)) (fun _ : L => 0))
      (.pi fun x => .single (some (.inr x)) (fun i : Fin (c.cap x + 1) =>
        c.requestScore m p x i.val)))


/-- Small index format, with sites not yet placed. -/
def fmt (L : Type) : Tensor.Format (Symbol I J W) (c.Key L) :=
  .prod (.single none)
    (.prod (.pi fun w => .single (some (.inl w)))
      (.pi fun x => .single (some (.inr x))))

def score (u : c.Key L) : ℝ :=
  p.ticket u.1 + ∑ x, c.requestScore m p x (u.2.2 x).val

theorem ok : (c.fmt L).LocalSum (c.score m p) := by
  have e : c.score m p = (c.tags m p).score := by
    funext u
    simp [score, Tags.pair, Tags.pi, Tags.single, finsum_eq_sum_of_fintype]
  rw [e]
  exact (c.tags m p).ok

/-- Total fee for literal placement. -/
def total (u : c.Key L) (k : s.ι) (b : (c.B f).Row k) (a : (c.A f).Row k) : ℝ :=
  ((c.A f).rescore (c.inp f p)).score k a +
    ((c.B f).rescore (c.outp f p)).score k b + c.score m p u

omit [Finite L] in
/-- Total fee in terms of the powers. Eventually exact, for all prices. -/
theorem total_eventually :
    ∀ᶠ k in s.U, ∀ (p : Price I J W L) (u : c.Key L) b a,
      c.total f m p u k b a =
        p.charge (c.powers f m u.2.2 k b a) / f.k k +
        p.ticket u.1 + ∑ i, p.extra i (u.2.2 (.inl i)).val := by
  filter_upwards [eventually_all.mpr fun x => f.cast_len (c.step m x)] with k hk
  intro p u b a
  let z := c.powers f m u.2.2 k b a
  have hs : c.score m p u = p.ticket u.1 +
      ((∑ x, p.ask x * z.ask x) / f.k k + ∑ i, p.extra i (u.2.2 (.inl i)).val) := by
    unfold score requestScore
    rw [Finset.sum_add_distrib, Finset.sum_div]
    refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) ?_)
    · rw [eq_div_iff (by exact_mod_cast (f.k_pos k).ne')]
      simp only [z,powers,Nat.cast_mul,hk]
      ring
    · simp [Request, Fintype.sum_sum_type, Price.correction]
  have ho : ((c.A f).rescore (c.inp f p)).score k a +
      ((c.B f).rescore (c.outp f p)).score k b =
      ((∑ w, p.row w * z.row w) + ∑ w, p.pow w * z.pow w) / f.k k := by
    change (∑ᶠ w, p.inRate w * ((a w).val / (f.k k : ℝ))) +
      (∑ᶠ w, p.outRate w * ((b w).val / (f.k k : ℝ))) = _
    simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Price.inRate,Price.outRate,z,powers]
    split <;> ring
  rw [total,hs,ho,Price.charge]
  ring

/-- Small layout tag after site placement. -/
abbrev tag {N : Type} (site : Symbol I J W → Book N) : Tag N where
  Val := c.Key L
  fmt := (c.fmt L).map site
  score := c.score m p
  ok := (c.ok m p).map site

abbrev input (t : ℝ) : Bundle s := (c.A f).place (fun _ => t) (c.inp f p)
abbrev output (t : ℝ) : Bundle s := (c.B f).place (fun _ => t) (c.outp f p)

end Layout

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
