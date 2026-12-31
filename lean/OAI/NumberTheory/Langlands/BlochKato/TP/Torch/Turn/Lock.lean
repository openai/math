module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Toll

/-!
# Four locks on a twist box

For recovery by tolls, the four tasks are (i) support, (ii) finite
bounds for coefficients, (iii) archimedean bounds and (iv) divisibility.
Here are the statements, with a small-error allowance.
A task is to be secured by *finitely many* tests.
We allow arbitrary screens large enough, so we can negotiate
the tasks separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

/-- Error budget. -/
structure Leak where
  r : ℚ
  pos : 0 < r
  le : r ≤ 1

lemma Leak.rpos (l : Leak) : (0 : ℝ) < l.r := by exact_mod_cast l.pos

/-- Reduce the twists slightly. -/
def ease (t : Tw μ) (l : Leak) : Tw μ :=
  t.map fun g => ⟨g.f,(1-l.r)*g.r,g.good,mul_nonneg (sub_nonneg.mpr l.le) g.nonneg⟩

lemma bill_ease (v : Poly μ → ℝ) (t : Tw μ) (l : Leak) :
    bill v (ease t l) = (1 - (l.r:ℝ)) * bill v t := by
  induction t using Multiset.induction_on with
  | empty => simp [ease,bill_zero]
  | cons g t ih =>
    simp only [ease,Multiset.map_cons,bill_cons,Rat.cast_mul,Rat.cast_sub,Rat.cast_one] at *
    rw [ih,mul_add,mul_assoc]

def widen (p : Base μ) (t : Tw μ) (r : ℝ) : Base μ :=
  (p.1 + (r * bill h t + r) • Pin.H, fun i => (hi p i + r * rise t i + r, (p.2 i).2 + r))

/-- Literal test recovery context. -/
structure Case (μ : Type) where
  u : Ultrafilter ℕ
  m : Pin
  a : μ → ℝ
  p : Base μ
  t : Tw μ
  hu : (u : Filter ℕ) ≤ atTop
  fit : Fit m a p t
  l : Leak

namespace Case

variable (C : Case μ)

def q : Base μ := widen C.p C.t C.l.r
def twistSmall : Tw μ := ease C.t C.l

/-- Multiplier with eased exponents. -/
def M (n : ℕ) : Poly μ := rope n C.twistSmall

abbrev Gate := Booth C.u C.m C.a

/-- Finite screening tests suffice to secure a condition on germs,
independently of the field. -/
def Secures (P : (ℕ → Poly μ) → Prop) : Prop :=
  ∀ᶠ B : Finset C.Gate in atTop,
    ∀ (F : GField) (f : ℕ → Poly μ),
      (↑f : Raw μ C.u) ∈ screen B C.p C.t F → P f

/-- Secure a pointwise claim for a.e. n. -/
def Checks (P : ℕ → Poly μ → Prop) : Prop :=
  C.Secures fun f => ∀ᶠ n in C.u, P n (f n)

def BoxLock : Prop :=
  C.Checks fun n f => ∀ g, f = C.M n * g → rectAt n (lo C.q) (hi C.q) g

def DivLock : Prop :=
  C.Checks fun n f => C.M n ∣ f

def ArchLock : Prop :=
  C.Checks fun n f => ∀ g, f = C.M n * g → ∀ (x : PinPoint), x.rational = noon →
    ∀ e, x.abv (g.coeff e) ≤ cap n C.q.1 0 x

def FinLock : Prop :=
  C.Secures fun f => ∀ ε : ℝ, 0 < ε → ∀ᶠ n in C.u, ∀ g,
    f n = C.M n * g → ∀ (x : PinPoint), x.rational ≠ noon →
      ∀ e, x.abv (g.coeff e) ≤ cap n C.q.1 ε x

structure Unlocks : Prop where
  box : C.BoxLock
  div : C.DivLock
  arch : C.ArchLock
  fin : C.FinLock

def trial (B : C.Gate) (F : GField) :=
  B.1.dial.lit C.u F C.m C.a (B.1.level C.p C.t)

lemma secures_trial (B : C.Gate) {P : (ℕ → Poly μ) → Prop}
    (h : ∀ (F : GField) (f : ℕ → Poly μ), (↑f : Raw μ C.u) ∈ C.trial B F → P f) :
    C.Secures P := by
  filter_upwards [eventually_ge_atTop ({B} : Finset C.Gate)] with s hs F f hf
  have hB : B ∈ s := hs (Finset.mem_singleton_self _)
  exact h F f ((show screen s C.p C.t F ≤ C.trial B F from inf_le_right.trans (Finset.inf_le hB)) hf)

lemma checks_trial (B : C.Gate) {P : ℕ → Poly μ → Prop}
    (h : ∀ (F : GField) (f : ℕ → Poly μ), (↑f : Raw μ C.u) ∈ C.trial B F →
      ∀ᶠ n in C.u, P n (f n)) : C.Checks P :=
  C.secures_trial B h

lemma secures_deck : C.Secures (fun f =>
    (↑f : Raw μ C.u) ∈ bound C.u C.m ∧ ∀ᶠ n in C.u, rectAt n 0 C.a (f n)) :=
  Eventually.of_forall fun _ _ _ hf => ⟨deck_bound hf.1,mem_rect.mp (deck_rect hf.1)⟩

variable {C}

lemma Secures.and {P Q} (hp : C.Secures P) (hq : C.Secures Q) :
    C.Secures (fun f => P f ∧ Q f) :=
  (Eventually.and hp hq).mono fun _ h F f hf => ⟨h.1 F f hf,h.2 F f hf⟩

lemma Secures.mono {P Q} (hp : C.Secures P) (h : ∀ f, P f → Q f) : C.Secures Q :=
  Eventually.mono hp fun _ hp _ _ hf => h _ (hp _ _ hf)

lemma secures_all {ι : Type*} [Finite ι] {P : ι → (ℕ → Poly μ) → Prop}
    (h : ∀ i, C.Secures (P i)) : C.Secures (fun f => ∀ i, P i f) :=
  (eventually_all.mpr h).mono fun _ h F f hf i => h i F f hf

lemma Checks.and {P Q} (hp : C.Checks P) (hq : C.Checks Q) :
    C.Checks (fun n f => P n f ∧ Q n f) :=
  (Secures.and hp hq).mono fun _ h => h.1.and h.2

lemma Checks.mono {P Q} (hp : C.Checks P) (h : ∀ n f, P n f → Q n f) : C.Checks Q :=
  Secures.mono hp fun _ hf => hf.mono fun _ hn => h _ _ hn

lemma checks_all {ι : Type*} [Finite ι] {P : ι → ℕ → Poly μ → Prop}
    (h : ∀ i, C.Checks (P i)) : C.Checks (fun n f => ∀ i, P i n f) :=
  (secures_all h).mono fun _ hf => eventually_all.mpr hf

variable (C)

lemma checks_eventually {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    C.Checks (fun n _ => P n) :=
  Eventually.of_forall fun _ _ _ _ => h.filter_mono C.hu

def trialFilter : Filter (ℕ × Poly μ) where
  sets := {s | C.Checks (fun n f => (n,f) ∈ s)}
  univ_sets := C.checks_eventually (P := fun _ => True) (Eventually.of_forall (fun _ => trivial))
  sets_of_superset := by
    simp only [Set.mem_ofPred_eq]
    exact fun hp h => hp.mono (fun _ _ h' => h h')
  inter_sets := by
    simp only [Set.mem_ofPred_eq]
    exact fun hp hq => hp.and hq

/-- Limit ultrafilter through trialed polynomials, useful for
compactness arguments with the tests. -/
structure Stream (ι : Type) where
  v : Ultrafilter ι
  n : ι → ℕ
  f : ι → Poly μ
  pass {P} : C.Checks P → ∀ᶠ i in v, P (n i) (f i)

variable {C}

lemma checks_stream {P} (h : ∀ {ι : Type} (S : C.Stream ι),
    ∀ᶠ i in S.v, P (S.n i) (S.f i)) : C.Checks P := by
  change {z | P z.1 z.2} ∈ C.trialFilter
  refine mem_iff_ultrafilter.mpr (fun v hv => h ⟨v, Prod.fst, Prod.snd, fun hp => ?_⟩)
  exact hv hp

lemma Stream.eventually {ι} (S : C.Stream ι) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ i in S.v, P (S.n i) :=
  S.pass (C.checks_eventually h)

lemma checks_rect : C.Checks (fun n f => rectAt n 0 C.a f) :=
  (C.secures_deck).mono fun _ h => h.2

end Case

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
