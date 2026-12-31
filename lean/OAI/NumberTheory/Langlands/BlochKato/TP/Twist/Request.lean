module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context
public import OAI.NumberTheory.Langlands.BlochKato.TP.MPoly.Poly

/-!
# Twists and frame requests

Boxes are indexed by ordinary contexts (no anchor cut), and by
formal products of rational powers of nonzero integral polynomials
in marker variables. These products are called twists.

Frame requests describe how these boxes should relate; we formulate
each constraint as an inequality between lattice terms on box variables,
to also allow testing on finite regions where only some boxes are
available (and some requests imposed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open MPoly MvPolynomial

variable {μ : Type}

def Good (f : Poly μ) : Prop := Integral f ∧ f ≠ 0

/-- An admissible marking (polynomial factor with rational exponent). -/
structure Factor (μ : Type) where
  f : Poly μ
  r : ℚ
  good : Good f
  nonneg : 0 ≤ r

abbrev Tw (μ : Type) := Multiset (Factor μ)

open Classical in
/-- The singleton twist, defaulting to empty for inadmissible arguments. -/
def atom (f : Poly μ) (r : ℚ) : Tw μ :=
  if h : Good f ∧ 0 ≤ r then {⟨f, r, h.1, h.2⟩} else 0

lemma atom_eq {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r) :
    atom f r = {⟨f, r, hf, hr⟩} := dite_eq_left ⟨hf, hr⟩

/-- Shift incurred by forgetting a marking. -/
def charge (f : Poly μ) (r : ℚ) : Base μ :=
  fee (r * h f) ((r : ℝ) • width f)

def cost (t : Tw μ) : Base μ := (t.map fun a => charge a.f a.r).sum

/-- Lattice expression in unanchored box variables. -/
inductive Term (μ : Type)
  | box (p : Base μ) (t : Tw μ)
  | bot
  | inf (s t : Term μ)
  | sup (s t : Term μ)

namespace Term

def eval {L : Type} [Lattice L] [OrderBot L] (B : Base μ × Tw μ → L) : Term μ → L
  | box p t => B (p, t)
  | bot => ⊥
  | inf s t => s.eval B ⊓ t.eval B
  | sup s t => s.eval B ⊔ t.eval B

/-- Sum of the first n. -/
def fan (n : ℕ) (f : ℕ → Term μ) : Term μ :=
  match n with
  | 0 => bot
  | n + 1 => .sup (fan n f) (f n)

end Term

/-- Entropy penalty parameters: pay `r*l + x*k` at abscissa x on [0,r]. -/
structure Weights where
  l : ℝ
  k : ℝ
  l_nonneg : 0 ≤ l
  k_nonneg : 0 ≤ k
  enough : 1 + Real.exp (-k) ≤ Real.exp l

/-- Rational partition of [0,r]. -/
structure Partition (r : ℚ) where
  n : ℕ
  time : ℕ → ℚ
  pos : 0 < n
  mono : Monotone time
  zero : time 0 = 0
  last : time n = r

/-- Markings for a cell [a,b] in the expansion of (u+v)^r. -/
def marks (u v : Poly μ) (r a b : ℚ) := atom u a + atom v (r - b)

def chargeCell (w : Weights) (u v : Poly μ) (r a b : ℚ) : Base μ :=
  fee (r * w.l + b * w.k + ((b : ℝ) - a) * max (h u) (h v))
    (((b : ℝ) - a) • (width u ⊔ width v))

def cell (p : Base μ) (t : Tw μ) (w : Weights) (u v : Poly μ) (r a b : ℚ) : Term μ :=
  .box (p + chargeCell w u v r a b) (t + marks u v r a b)

def rib (p : Base μ) (t : Tw μ) (u v : Poly μ) (d : ℚ) (n i : ℕ) : Term μ :=
  .box p (t + (atom u (i * d) + atom v (((n : ℚ) - i) * d)))

/-- Set one marker to c. -/
def plug (i : μ) (c : K) : Poly μ →ₐ[K] Poly μ := by
  classical
  exact aeval (Function.update X i (C c))

/-- Frame requests. `Req S T` demands eval(S) ≤ eval(T).
Fixed-twist meets; changes of marking; edge injectivity by coprimality;
ribbon separation; and binomial expansion on meshes. -/
inductive Req : Term μ → Term μ → Prop
  | mono {p q : Base μ} (hpq : p ≤ q) (t : Tw μ) :
      Req (.box p t) (.box q t)
  | meet (p q : Base μ) (t : Tw μ) :
      Req (.inf (.box p t) (.box q t)) (.box (p ⊓ q) t)
  | drop (p : Base μ) (t : Tw μ) {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r) :
      Req (.box p (t + atom f r)) (.box (p + charge f r) t)
  | add (p : Base μ) (t : Tw μ) {f : Poly μ} {r s : ℚ}
      (hf : Good f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      Req (.box p (t + atom f (r + s))) (.box p (t + (atom f r + atom f s)))
  | mul (p : Base μ) (t : Tw μ) {f g : Poly μ} {r : ℚ}
      (hf : Good f) (hg : Good g) (hr : 0 ≤ r) :
      Req (.box p (t + atom (f * g) r)) (.box p (t + (atom f r + atom g r)))
  | scalar (p : Base μ) (t : Tw μ) {a : K} {r : ℚ}
      (ha : IsIntegral ℤ a) (hn : a ≠ 0) (hr : 0 ≤ r) :
      Req (.box p (t + atom (C a) r)) (.box (p + spot ((r : ℝ) • Pin.log a)) t)
  | marker (p : Base μ) (t : Tw μ) (i : μ) {r : ℚ} (hr : 0 ≤ r) :
      Req (.box p (t + atom (X i) r)) (.box (p + point i r) t)
  | edge (i : μ) {c : K} (hc : c = 0 ∨ c = 1)
      {f : Poly μ} (hf : Good f) (hn : plug i c f ≠ 0)
      {r d : ℚ} (hr : 0 ≤ r) (hd : 0 ≤ d)
      {p q : Base μ} (len : (p.2 i).1 + (p.2 i).2 = d) (same : (q.2 i).2 = (p.2 i).2) :
      Req (.inf (.box p (atom f r)) (.box q (atom (X i - C c) d))) .bot
  | ribbon (p : Base μ) (t : Tw μ)
      {u v : Poly μ} (hu : Good u) (hv : Good v)
      {d : ℚ} (hd : 0 ≤ d) {n k : ℕ} (hk : k ≤ n) :
      Req (.inf (.fan (k + 1) (rib p t u v d n))
          (.fan (n - k + 1) (fun j => rib p t u v d n (k + j)))) (rib p t u v d n k)
  | mesh (p : Base μ) (t : Tw μ) (w : Weights)
      {u v : Poly μ} (hu : Good u) (hv : Good v) (hn : u + v ≠ 0)
      {r : ℚ} (hr : 0 ≤ r) (s : Partition r) :
      Req (.box p (t + atom (u + v) r))
        (.fan s.n (fun j => cell p t w u v r (s.time j) (s.time (j + 1))))

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
