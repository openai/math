module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.ProofModel

/-!
# Longitudinal elimination

Exact models, as in `Proof.Model`. Internal to axial reduction.
We do the elimination for an intermediate form `Rule`: one
equation for each slot, and a consistency ("endpoint") condition.
The equation for a slot prescribes its D derivative; this ultimately
allows us to solve for all slots. But we need this solve to respect
the Block grammar; and we need to go backwards as well as forwards.

Waypoints:

* Three-step longitudinal solve in a model, `Tri`, `Root`:
  elementary algebra.
* Controlling circuits through this solve: `Paid` (`Paid.exists_root`).
  Uses `Fund`, which controls screen derivatives too.
* The intermediate form: `Rule`, `Rule.Solves`; the bookkeeping
  index sets just before these. `Outputs` for operator equations with
  sources. `Slots` for all D equations; distinguished terminal slots.
  `Extended` for slots plus some L derivatives. `SlotCosts`:
  costs threaded through. In applications these are the actual
  excess costs on t, Z, moved variables etc.; here think of them as
  costs on an abstract set of variables.
* `Rule.find_root`: solve in extended slots with q, sources fixed.
  `Rule.solves_iff`: solution means slots as given by this solve,
  with the endpoint condition.
* Extracting uniform elimination formulas and verifying block
  structure: `Rule.exists_witness`, `Rule.eliminate`.

Application to the actual shear calculation follows in `Proof.Extract`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Model

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-!
# Triangular longitudinal systems

Internal algebra for axial reduction. We will solve a collection of
D equations using weights 0,1,2 on the unknowns. A RHS is triangular
if its dependence on the same or higher weights is multiplication
from the same weight with coefficients d. We can then solve in three
Picard iterations.

A second calculation controls expression classes for the solution.
We need to do this also for a couple levels of screen derivatives;
we exploit that [D,E] costs d times E.
-/

noncomputable section
section

@[expose] public section

structure Mat (ι : Type) where
  a : ι → ι → Coef
  good i j : Tag 3 .d (a i j)

variable {M ι : Type} [AddCommGroup M] [Module Coef M] [Model M] [Fintype ι]

namespace Mat

local notation "fwd" => Fintype.equivFin ι

variable (A : Mat ι)

def fin : DMat (Fintype.card ι) :=
  ⟨fun i j => A.a ((fwd).symm i) ((fwd).symm j), fun i j => (A.good _ _).ok⟩

def mv (x : ι → M) (i) := ∑ j, A.a i j • x j

def solve (x : ι → M) (i) := sol A.fin (fun j => x ((fwd).symm j)) (fwd i)

lemma solves (x : ι → M) (i) : D (A.solve x i) - A.mv (A.solve x) i = x i := by
  have h := right' A.fin (fun j => x ((fwd).symm j)) (fwd i)
  rw [← (fwd).sum_comp] at h
  simpa only [fin, Equiv.symm_apply_apply] using! h

lemma solved {x y : ι → M} (h : ∀ i, D (y i) - A.mv y i = x i) : y = A.solve x := by
  have g : long A.fin (fun j => y ((fwd).symm j)) = fun j => x ((fwd).symm j) := by
    funext i
    rw [long_eq, ← (fwd).sum_comp]
    simpa only [fin, Equiv.symm_apply_apply] using! h ((fwd).symm i)
  funext i
  rw [solve, ← g, left, Equiv.symm_apply_apply]

variable {w : ι → ℤ}

def Diagonal (w : ι → ℤ) : Prop :=
  ∀ i j, w i ≠ w j → A.a i j = 0

lemma agree (diag : A.Diagonal w) {x y : ι → M} (i)
    (h : ∀ j, w i = w j → x j = y j) : A.solve x i = A.solve y i := by
  let z k := if w i = w k then A.solve x k else A.solve y k
  suffices z = A.solve y from by simpa [z] using congrFun this i
  apply A.solved
  intro k
  have mv (f : ι → M) (e : ∀ j, w k = w j → z j = f j) : A.mv z k = A.mv f k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases p : w k = w j
    · rw [e j p]
    · simp [diag k j p]
  by_cases p : w i = w k
  · rw [mv (A.solve x) (fun j g => ite_eq_left (p.trans g))]
    simp only [z, ite_eq_left p, solves, h k p]
  · rw [mv (A.solve y) (fun j g => ite_eq_right (g ▸ p))]
    simp only [z, ite_eq_right p, solves]

end Mat

/-! ## Three Picard steps -/

def Width (w : ι → ℤ) : Prop := ∀ i, 0 ≤ w i ∧ w i ≤ 2

variable {w : ι → ℤ}

omit [AddCommGroup M] [Module Coef M] [Model M] [Fintype ι] in
lemma stabilize (hw : Width w) (g : (ι → M) → (ι → M))
    (gain : ∀ x y i, (∀ j, w j < w i → x j = y j) → g x i = g y i)
    (x y) : g (g (g x)) = g (g (g y)) :=
  funext fun i => gain _ _ i fun j h => gain _ _ j fun k h => gain _ _ k fun l h => by
    have := hw i; have := hw l; omega

variable {F : (ι → M) → ι → M}

def Root (F : (ι → M) → ι → M) (x : ι → M) : Prop := ∀ i, D (x i) = F x i

structure Split (w : ι → ℤ) (F : (ι → M) → ι → M) (A : Mat ι) : Prop where
  diag : A.Diagonal w
  gain x y i : (∀ j, w j < w i → x j = y j) → F x i - A.mv x i = F y i - A.mv y i

def step (A : Mat ι) (F : (ι → M) → ι → M) (x : ι → M) := A.solve (F x - A.mv x)

lemma root_iff (A : Mat ι) (x : ι → M) : Root F x ↔ x = step A F x := by
  unfold step
  constructor
  · exact fun h => A.solved fun i => by rw [h i]; rfl
  · intro h i
    have e := A.solves (F x - A.mv x) i
    rw [← h, Pi.sub_apply] at e
    exact sub_left_inj.mp e

lemma Split.iff {A : Mat ι} (sp : Split w F A) (hw : Width w) (x) :
    Root F x ↔ x = step A F (step A F (step A F 0)) := by
  have eq := stabilize hw (step A F) fun x y i h => A.agree sp.diag i fun j e =>
    sp.gain x y j (by rwa [← e])
  rw [root_iff A]
  constructor
  · intro h
    simpa only [← h] using eq x 0
  · rintro rfl
    exact eq 0 (step A F 0)

/-! ## Triangularity as an instance of an excess predicate

We want to solve longitudinal systems with control on expression
classes via excess; and at the same time, we want this excess
calculation to also certify triangularity (and hence solvability!).
This happens here: triangularity itself defines a Budget on a
function space.
-/

/-- Abstract excess bookkeeping. -/
structure Budget (M : Type) [AddCommGroup M] [Module Coef M] [Model M] where
  atMost : ℤ → M → Prop
  zero {e} : atMost e 0
  add {e x y} : atMost e x → atMost e y → atMost e (x+y)
  smul' {r e x c} : Bill 3 .high r c → atMost e x → atMost (r+e) (c • x)
  east {e x} : atMost e x → ∀ a, atMost (e+1) (E a x)

namespace Budget

variable (B : Budget M) {e r t : ℤ} {x y : M} {c : Coef}

instance : CoeFun (Budget M) (fun _ => ℤ → M → Prop) := ⟨atMost⟩

lemma mono (hx : B e x) (le : e ≤ r) : B r x := by
  simpa using B.smul' (r := r-e) (Bill.of_d Tag.one (by omega)) hx

lemma smul {m} (hc : Bill 3 m r c) (hx : B e x) (le : r + e ≤ t := by omega) :
    B t (c • x) :=
  B.mono (B.smul' hc.high hx) le

lemma scale (hc : Tag 3 .d c) (hx : B e x) : B e (c • x) :=
  B.smul (m := .high) (.of_d hc le_rfl) hx

lemma neg (hx : B e x) : B e (-x) := by simpa using B.scale Tag.one.neg hx

lemma sub (hx : B e x) (hy : B e y) : B e (x-y) := by
  rw [sub_eq_add_neg]; exact B.add hx (B.neg hy)

lemma sum {f : ι → M} (h : ∀ i, B e (f i)) : B e (∑ i, f i) :=
  Finset.sum_induction _ (B e) (fun _ _ => B.add) B.zero (fun i _ => h i)

end Budget

omit [Model M] in
/-- Dependence on variables at or above e is only by multiplication,
from level e and with class d coefficients. -/
def Tri (w : ι → ℤ) (e : ℤ) (f : (ι → M) → M) : Prop :=
  ∃ a : ι → Coef, (∀ i, Tag 3 .d (a i)) ∧ (∀ i, e ≠ w i → a i = 0) ∧
    ∀ x y, (∀ i, w i < e → x i = y i) → f x - f y = ∑ i, a i • (x i - y i)

variable {e r : ℤ} {f g : (ι → M) → M}

namespace Tri

section
omit [Model M]

lemma strict (h : ∀ x y, (∀ i, w i < e → x i = y i) → f x = f y) : Tri w e f :=
  ⟨0, fun _ => .zero, fun _ _ => rfl, fun x y he => by simp [h x y he]⟩

lemma const (v : M) : Tri w e (fun _ => v) := strict fun _ _ _ => rfl

lemma var (i : ι) : Tri w (w i) (fun x : ι → M => x i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, fun j => ?_, fun j n => ite_eq_right ?_, fun x y _ => ?_⟩
  · dsimp only; split; exact .one; exact .zero
  · rintro rfl; exact n rfl
  · simp [ite_smul]

lemma lifted (hf : Tri w e f) (g : M → M) (h : e < r) :
    Tri w r (fun x => g (f x)) := by
  obtain ⟨a, -, gone, eq⟩ := hf
  refine strict fun x y ex => congrArg g (sub_eq_zero.mp ?_)
  rw [eq x y (fun i hi => ex i (by omega))]
  exact Finset.sum_eq_zero fun i _ => by
    by_cases hi : e = w i
    · rw [ex i (by omega), sub_self, smul_zero]
    · rw [gone i hi, zero_smul]

lemma add (hf : Tri w e f) (hg : Tri w e g) : Tri w e (f+g) := by
  obtain ⟨a, t, d, u⟩ := hf
  obtain ⟨b, t', d', u'⟩ := hg
  refine ⟨fun i => a i + b i, fun i => (t i).add (t' i), fun i n => ?_, fun x y h => ?_⟩
  · simp only [d i n, d' i n, zero_add]
  · simp only [Pi.add_apply, add_sub_add_comm, add_smul, Finset.sum_add_distrib,
      u x y h, u' x y h]

lemma smul {c} (hc : Bill 3 .high r c) (hf : Tri w e f) : Tri w (r+e) (c • f) := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [hc.gone h, zero_smul]; exact const 0
  · rw [zero_add]
    obtain ⟨a, t, d, u⟩ := hf
    refine ⟨fun i => c * a i, fun i => (hc.d le_rfl).mul (t i), fun i n => ?_, fun x y h => ?_⟩
    · simp [d i n]
    · simp only [Pi.smul_apply, ← smul_sub, u x y h, Finset.smul_sum, mul_smul]
  · exact hf.lifted (c • ·) (by omega)

lemma split (h : ∀ i, Tri w (w i) (fun x => F x i)) : ∃ A, Split w F A := by
  choose a good diag eq using h
  refine ⟨⟨a, good⟩, diag, fun x y i g => ?_⟩
  have e := eq i x y g
  dsimp only at e
  simp_rw [smul_sub, Finset.sum_sub_distrib] at e
  rw [← sub_eq_zero, sub_sub_sub_comm, sub_eq_zero]
  exact e

end

lemma unique (hw : Width w) (h : ∀ i, Tri w (w i) (fun x => F x i))
    {x y} (hx : Root F x) (hy : Root F y) : x = y := by
  obtain ⟨A, sp⟩ := split h
  rw [sp.iff hw] at hx hy
  exact hx.trans hy.symm

end Tri

def triangular (w : ι → ℤ) : Budget ((ι → M) → M) :=
  ⟨Tri w, .const 0, Tri.add, Tri.smul, fun h a => h.lifted (E a) (by omega)⟩

end
end

section

@[expose] public section

/-! ## Banking screen derivatives

In a model, a collection of fields may be representable by circuits of
controlled layers (plus arbitrary circuits in the sources). The budget
here will control also how many screen derivatives are representable.
-/

structure Data (α β M : Type) where
  q : α → M
  f : β → M

variable {α β M ι : Type} [AddCommGroup M] [Module Coef M] [Model M] [Fintype ι]

/-- Mixed representation: layer circuit on main inputs, unrestricted
circuit on sources. -/
def Mix (S : Data α β M) (l : Layer) (x : M) : Prop :=
  ∃ u v, Fits l u ∧ x = ev S.q u + ev S.f v

variable {S : Data α β M} {l l' : Layer} {x y : M}

namespace Mix

lemma of_fits {u} (hu : Fits l u) : Mix S l (ev S.q u) :=
  ⟨u, 0, hu, by simp [ev]⟩

lemma src (v) : Mix S l (ev S.f v) := ⟨0, v, .zero _, by simp [ev]⟩

lemma zero : Mix S l 0 := by simpa [ev] using src (S := S) (l := l) 0

lemma add (hx : Mix S l x) (hy : Mix S l y) : Mix S l (x+y) := by
  obtain ⟨u, v, h, rfl⟩ := hx
  obtain ⟨u', v', h', rfl⟩ := hy
  exact ⟨_, v+v', h.add h', by simp only [ev, Ops.eval_add]; exact add_add_add_comm ..⟩

lemma mul {c k} (r : Layer.Mul k l l') (hc : Coef.In c k)
    (hx : Mix S l x) : Mix S l' (c • x) := by
  obtain ⟨u, v, h, rfl⟩ := hx
  exact ⟨_, (Circuit.ops β).mul c v, h.mul r hc, by simp [ev, smul_add]⟩

lemma up {k} (r : Layer.Mul k l l') (hx : Mix S l x) : Mix S l' x := by
  simpa using hx.mul r (Tag.one (n := 8))

lemma solve_fin {n} (r : Layer.Sol l l') (A : DMat n)
    {x : Fin n → M} (h : ∀ i, Mix S l (x i)) (i) : Mix S l' (sol A x i) := by
  choose u v fits e using h
  refine ⟨_, (Circuit.ops β).sol A v i, .sol r A fits i, ?_⟩
  simp only [ev, Ops.eval_sol, ops_sol]
  have : x = (fun j => ev S.q (u j)) + fun j => ev S.f (v j) := funext e
  rw [this, sol_add]; rfl

lemma solve (r : Layer.Sol l l') (A : Mat ι)
    {x : ι → M} (h : ∀ i, Mix S l (x i)) (i) : Mix S l' (A.solve x i) :=
  solve_fin r _ (fun _ => h _) _

lemma read (hx : Mix S l x) : ∃ c, x = ev (Sum.elim S.q S.f) c := by
  obtain ⟨u, v, -, rfl⟩ := hx
  refine ⟨(Circuit.ops _).eval (.var <| .inl ·) u + (Circuit.ops _).eval (.var <| .inr ·) v, ?_⟩
  simp [ev]

end Mix

/-- Mixed representation in the layer for the given excess. -/
structure Cash (S : Data α β M) (e : ℤ) (x : M) : Prop where
  gone : e < 0 → x = 0
  first : e ≤ 0 → Mix S .w0 x
  second : e ≤ 1 → Mix S .w1 x
  third : e ≤ 2 → Mix S .w2 x

variable {e r : ℤ} {n m : ℕ}

namespace Cash

lemma zero : Cash S e 0 :=
  ⟨fun _ => rfl, fun _ => .zero, fun _ => .zero, fun _ => .zero⟩

lemma add (hx : Cash S e x) (hy : Cash S e y) : Cash S e (x+y) :=
  ⟨fun h => by simp [hx.gone h, hy.gone h],
    fun h => (hx.first h).add (hy.first h),
    fun h => (hx.second h).add (hy.second h),
    fun h => (hx.third h).add (hy.third h)⟩

lemma w0 (h : Mix S .w0 x) : Cash S 0 x :=
  ⟨by omega, fun _ => h, fun _ => h.up .B0, fun _ => h.up .S0⟩

lemma w1 (h : Mix S .w1 x) : Cash S 1 x :=
  ⟨by omega, by omega, fun _ => h, fun _ => h.up .B1⟩

lemma w2 (h : Mix S .w2 x) : Cash S 2 x :=
  ⟨by omega, by omega, by omega, fun _ => h⟩

lemma vacuous (he : 2 < e) : Cash S e x := by constructor <;> omega

lemma smul {c} (hc : Bill 8 .high r c) (hx : Cash S e x) : Cash S (r+e) (c • x) := by
  rcases lt_or_ge e 0 with g | g
  · rw [hx.gone g, smul_zero]; exact zero
  rcases lt_or_ge r 0 with h | h
  · rw [hc.gone h, zero_smul]; exact zero
  constructor
  · omega
  · intro z
    exact (hx.first (by omega)).mul .d0 (hc.d (by omega))
  · intro z
    by_cases hz : r ≤ 0
    · exact (hx.second (by omega)).mul .d1 (hc.d hz)
    · exact (hx.first (by omega)).mul .B0 (hc.first (by omega))
  · intro z
    by_cases hz : r ≤ 0
    · exact (hx.third (by omega)).mul .d2 (hc.d hz)
    by_cases hz : r ≤ 1
    · exact (hx.second (by omega)).mul .B1 (hc.first hz)
    · exact (hx.first (by omega)).mul .S0 (hc.second (by omega))

lemma solve (A : Mat ι) {x : ι → M} (h : ∀ i, Cash S e (x i)) (i) :
    Cash S e (A.solve x i) := by
  refine ⟨fun g => ?_, fun g => .solve .w0 A (fun j => (h j).first g) i,
    fun g => .solve .w1 A (fun j => (h j).second g) i,
    fun g => .solve .w2 A (fun j => (h j).third g) i⟩
  unfold Mat.solve
  simp_rw [fun j => (h j).gone g]
  rw [show (fun _ => (0 : M)) = (0 : Fin (Fintype.card ι) → M) from rfl, sol_zero]
  rfl

end Cash

/-- Also banking derivative levels through the given depth.
Depth two suffices to make this a budget: terms of higher derivative
depth are out of the range. -/
def Fund (S : Data α β M) : ℕ → ℤ → M → Prop
  | 0 => Cash S
  | n+1 => fun e x => Fund S n e x ∧ ∀ a, Fund S n (e+1) (E a x)

namespace Fund

lemma cash (hx : Fund S n e x) : Cash S e x := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ih hx.1

lemma zero : Fund S n e 0 := by
  induction n generalizing e with
  | zero => exact Cash.zero
  | succ _ ih => exact ⟨ih, fun _ => by rw [map_zero]; exact ih⟩

lemma add (hx : Fund S n e x) (hy : Fund S n e y) : Fund S n e (x+y) := by
  induction n generalizing e x y with
  | zero => exact Cash.add hx hy
  | succ _ ih => exact ⟨ih hx.1 hy.1, fun a => by rw [map_add]; exact ih (hx.2 a) (hy.2 a)⟩

lemma sum {f : ι → M} (h : ∀ i, Fund S n e (f i)) : Fund S n e (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma smul {c} (hc : Bill m .high r c) (hx : Fund S n e x) (le : m+n ≤ 8) :
    Fund S n (r+e) (c • x) := by
  induction n generalizing e r x m c with
  | zero => exact Cash.smul (hc.raise (by omega)) hx
  | succ n ih =>
    refine ⟨ih hc hx.1 (by omega), fun a => ?_⟩
    rw [E, der_smul]
    apply add
    · rw [add_right_comm, ← fee_screen a]
      exact ih (hc.derive _) hx.1 (by omega)
    · rw [add_assoc]
      exact ih hc (hx.2 a) (by omega)

lemma east (hx : Fund S 2 e x) (a) : Fund S 2 (e+1) (E a x) := by
  rcases lt_or_ge e 0 with h | h
  · rw [hx.cash.gone h, map_zero]; exact zero
  exact ⟨hx.2 a, fun b => ⟨(hx.2 a).2 b, fun _ => Cash.vacuous (by omega)⟩⟩

lemma main (i) : Fund S 2 0 (S.q i) := by
  have h (a) : Fund S 1 1 (E a (S.q i)) := by
    refine ⟨Cash.w1 ?_, fun b => Cash.w2 ?_⟩
    · simpa [ev] using Mix.of_fits (S := S) (.screen a i)
    · simpa [ev] using Mix.of_fits (S := S) (.screen2 b a i)
  refine ⟨⟨Cash.w0 ?_, fun a => (h a).1⟩, h⟩
  simpa [ev] using Mix.of_fits (S := S) (.var i)

lemma src (v) (he : 0 ≤ e) : Fund S n e (ev S.f v) := by
  induction n generalizing v e with
  | zero => exact ⟨by omega, fun _ => .src _, fun _ => .src _, fun _ => .src _⟩
  | succ _ ih =>
    refine ⟨ih v he, fun a => ?_⟩
    simpa [ev] using ih ((Circuit.ops _).E a v) (show 0 ≤ e+1 by omega)

end Fund

def bank (S : Data α β M) : Budget M :=
  ⟨Fund S 2, .zero, Fund.add, fun h g => Fund.smul h g (by decide), Fund.east⟩

/-! Solving with screen derivatives -/

namespace Mat

open scoped Classical
variable (A : Mat ι)

/-- Matrix for the commuted system governing E derivatives. -/
def lift : Mat (Scr × ι) where
  a i j := (if i.1=j.1 then A.a i.2 j.2 else 0) +
    (if i.2=j.2 then Coef.br 0 (screen i.1) (screen j.1) else 0)
  good i j := by
    apply Tag.add
    · split; exact A.good _ _; exact .zero
    · split
      · exact (Bill.DE _ _).d (by simp)
      · exact .zero

def liftSrc (x : ι → M) (p : Scr × ι) :=
  E p.1 (x p.2) + ∑ j, Coef.der (screen p.1) (A.a p.2 j) • A.solve x j

omit [Model M] in
lemma lift_mv (y : Scr × ι → M) (a i) :
    A.lift.mv y (a, i) =
    (∑ j, A.a i j • y (a, j)) + ∑ b, Coef.br 0 (screen a) (screen b) • y (b, i) := by
  simp only [mv, lift, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type_right]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [Fintype.sum_prod_type]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma lifted (x : ι → M) :
    (fun p : Scr × ι => E p.1 (A.solve x p.2)) = A.lift.solve (A.liftSrc x) := by
  apply solved
  rintro ⟨a, i⟩
  rw [lift_mv]
  dsimp only [E, liftSrc]
  have b := bracket 0 (screen a) (A.solve x i)
  obtain ⟨h, g⟩ := Coef.br_screen (show (0:I) ≠ 1 by decide) (screen.ne_one a)
  rw [sum_frame] at b
  simp only [h, g, zero_smul, zero_add] at b
  rw [D, sub_eq_iff_eq_add.mp b, sub_eq_iff_eq_add.mp (A.solves x i)]
  simp only [mv, map_add, map_sum, der_smul, Finset.sum_add_distrib]
  abel

lemma east (x : ι → M) (a i) : E a (A.solve x i) = A.lift.solve (A.liftSrc x) (a, i) :=
  congrFun (A.lifted x) (a, i)

lemma lift_bank {x : ι → M} (hx : ∀ i, Fund S (n+1) e (x i)) (le : n ≤ 1)
    (hy : ∀ i, Fund S n e (A.solve x i)) (p) :
    Fund S n (e+1) (A.liftSrc x p) := by
  refine Fund.add ((hx _).2 _) (Fund.sum fun j => ?_)
  rw [add_comm]
  apply Fund.smul (m := 4) _ (hy j) (by omega)
  exact .of_first ((A.good _ _).der (.Ed _)) le_rfl

end Mat

lemma Fund.solve (A : Mat ι) {x : ι → M} (h : ∀ i, Fund S n e (x i)) (le : n ≤ 2) (i) :
    Fund S n e (A.solve x i) := by
  induction n generalizing ι e with
  | zero => exact Cash.solve A h i
  | succ n ih =>
    have g := ih A (fun i => (h i).1) (by omega)
    refine ⟨g i, fun a => ?_⟩
    rw [Mat.east]
    exact ih A.lift (A.lift_bank h (by omega) g) (by omega) _

/-- Bonuses for an integral. -/
structure Paid (S : Data α β M) (e : ℤ) (x : M) : Prop where
  fund : Fund S 2 e x
  i1 : e ≤ 1 → Mix S .i1 x
  east : e ≤ 1 → ∀ a, Mix S .i2 (E a x)
  i2 : e ≤ 2 → Mix S .i2 x

namespace Paid

lemma solve (A : Mat ι) {x : ι → M} (h : ∀ i, Fund S 2 e (x i)) (i) :
    Paid S e (A.solve x i) := by
  have g := Fund.solve A h le_rfl
  refine ⟨g i, fun he => .solve .i1 A (fun j => (h j).cash.second he) i, fun he a => ?_,
    fun he => .solve .i2 A (fun j => (h j).cash.third he) i⟩
  rw [Mat.east]
  have h' := A.lift_bank h le_rfl (fun j => (g j).1)
  exact .solve .i2 A.lift (fun j => (h' j).cash.third (by omega)) _

variable {w : ι → ℤ} {F : (ι → M) → ι → M}

lemma mixed (A : Mat ι) (diag : A.Diagonal w)
    {x : ι → M} (h : ∀ i, Fund S 2 (w i) (x i)) (i) :
    Paid S (w i) (A.solve x i) := by
  let y j := if w i = w j then x j else 0
  rw [A.agree (y := y) diag i (fun j e => (ite_eq_left e).symm)]
  apply solve
  intro j
  dsimp only [y]
  split
  · rename_i e; rw [e]; exact h j
  · exact .zero

lemma exists_root (hw : Width w) (h : ∀ i, Tri w (w i) (fun x => F x i))
    (bankable : ∀ x, (∀ i, bank S (w i) (x i)) → ∀ i, bank S (w i) (F x i)) :
    ∃ x, Root F x ∧ ∀ i, Paid S (w i) (x i) := by
  obtain ⟨A, sp⟩ := Tri.split h
  refine ⟨_, (sp.iff hw _).mpr rfl, ?_⟩
  have step_ok x (hx : ∀ i, bank S (w i) (x i)) i : Paid S (w i) (step A F x i) := by
    apply mixed A sp.diag
    intro k
    refine (bank S).sub (bankable x hx k) ((bank S).sum (fun j => ?_))
    by_cases eq : w k = w j
    · rw [eq]; exact (bank S).scale (A.good k j) (hx j)
    · rw [sp.diag k j eq, zero_smul]
      exact (bank S).zero
  have one := step_ok 0 (fun _ => (bank S).zero)
  have two := step_ok _ (fun i => (one i).fund)
  exact step_ok _ (fun i => (two i).fund)

end Paid
end
end

/-!
# Eliminating the longitudinal equations

Our intermediate normal form `Rule` has
a vector q, and a collection of slots Y for quantities to be solved
longitudinally. Equations have the form
```
D Y = lap(q) + clean(q,Y) + source
Y_end = 2 L q + slip * q
```
Only the end slots have a Laplacian. Clean terms are linear with at most
one E or L derivative and no D. Their multipliers obey excess bounds.
The slip matrix has class b.

We prolong by a few L derivatives as independent slots to form a
larger system. This is triangular, so allows us to eliminate Y;
we check consistency provided the endpoint condition holds. Finally
we extract the circuit equation at the endpoints, using the banked
bounds to prove it has Block form.
-/

@[expose] public section

/-- First order operator without longitudinal derivative.
`run` applies; `sub` allows substituting for L derivatives. -/
structure Form (ι : Type) where
  now : ι → Coef
  east : ι → Scr → Coef
  last : ι → Coef

variable {M ι : Type} [AddCommGroup M] [Module Coef M] [Model M] [Fintype ι]

namespace Form

variable (T : Form ι)

structure Good (n : ℕ) (w : ι → ℤ) (e : ℤ) : Prop where
  now i : Bill n .reg (e - w i) (T.now i)
  east i a : Bill n .low (e - w i - 1) (T.east i a)
  last i : Bill n .low (e - w i - 2) (T.last i)

def sub (x l : ι → M) :=
  ∑ i, (T.now i • x i + (∑ a, T.east i a • E a (x i)) + T.last i • l i)

def run (x : ι → M) := T.sub x fun i => L (x i)

lemma sub_apply {α : Type} (x l : ι → α → M) (u) :
    T.sub x l u = T.sub (fun i => x i u) (fun i => l i u) := by
  simp [sub, der_apply]

lemma run_apply {α : Type} (x : ι → α → M) (u) :
    T.run x u = T.run (fun i => x i u) := by
  rw [run, sub_apply]; rfl

variable {T} {w : ι → ℤ} {e : ℤ} {n : ℕ}

lemma Good.paidBy (h : T.Good 2 w e) (B : Budget M) {x l : ι → M}
    (hx : ∀ i, B (w i) (x i)) (hl : ∀ i, B (w i + 2) (l i)) : B e (T.sub x l) :=
  B.sum fun i => B.add (B.add
    (B.smul ((h.now i).raise (by decide)) (hx i))
    (B.sum fun a => B.smul ((h.east i a).raise (by decide)) (B.east (hx i) a)))
    (B.smul ((h.last i).raise (by decide)) (hl i))

lemma Good.run_eq (h : T.Good n w e) (he : e ≤ 2) (hw : Width w)
    {x l : ι → M} (hl : ∀ i, w i = 0 → L (x i) = l i) :
    T.run x = T.sub x l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases g : w i = 0
  · simp only [hl i g]
  · have := hw i
    rw [(h.last i).gone (by omega), zero_smul, zero_smul]

lemma Good.small (h : T.Good n w e) (he : e = 0) (hw : Width w) (x l : ι → M) :
    T.sub x l = ∑ i, T.now i • x i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hw i
  simp [(h.last i).gone (by omega), fun a => (h.east i a).gone (by omega)]

lemma Good.L_small (h : T.Good n w e) (he : e = 0) (hw : Width w)
    (x l : ι → M) (hl : ∀ i, w i = 0 → L (x i) = l i) :
    L (∑ i, T.now i • x i) = ∑ i, (Coef.der 1 (T.now i) • x i + T.now i • l i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L, der_smul]
  by_cases g : w i = 0
  · rw [← hl i g]
  · have := hw i
    rw [(h.now i).gone (by omega), zero_smul, zero_smul]

end Form

/-- Output rows of the reduction problem. -/
abbrev Outputs (n : ℕ) (τ : Type) := τ ⊕ Fin n

/-- Slots: t rows, and output rows (further split into z and terminal rows). -/
abbrev Slots (n : ℕ) (τ : Type) := τ ⊕ Outputs n τ

abbrev terminal {n : ℕ} {τ : Type} (i : Fin n) : Slots n τ := .inr (.inr i)

/-- Prolonged slots. First summand ordinary slots. -/
abbrev Extended (n : ℕ) (τ : Type) := Slots n τ ⊕ Slots n τ

/-- Costs (excess) of all slot groups. Just specify costs on τ.
All other costs are derived: for example, charge 2 for the terminal
slots (since essentially Lq) and hence also for the corresponding
output rows. The prolonged slots all get 2; even the unused ones. -/
structure SlotCosts (n : ℕ) (τ : Type) where
  w : τ → ℤ
  bounds : Width w

lemma Width.join {κ ζ : Type} {w : κ → ℤ} {v : ζ → ℤ} (a : Width w) (b : Width v) :
    Width (Sum.elim w v) :=
  Sum.rec a b

namespace SlotCosts

variable {n : ℕ} {τ : Type} (P : SlotCosts n τ)

def outFee : Outputs n τ → ℤ := Sum.elim P.w fun _ => 2
def slotFee : Slots n τ → ℤ := Sum.elim P.w P.outFee
def inFee : Fin n ⊕ Slots n τ → ℤ := Sum.elim (fun _ => 0) P.slotFee
def extFee : Extended n τ → ℤ := Sum.elim P.slotFee fun _ => 2

lemma width : Width P.slotFee :=
  P.bounds.join (P.bounds.join fun _ => by decide)

lemma widthIn : Width P.inFee := Width.join (fun _ => by decide) P.width

lemma widthExt : Width P.extFee := P.width.join fun _ => by decide

end SlotCosts

/-- Syntax of an elimination result. -/
structure Pack (n : ℕ) (τ : Type) where
  block : Block n
  feed : Fin n → Circuit (Outputs n τ)
  read : Slots n τ → Circuit (Fin n ⊕ Outputs n τ)

/-- System of longitudinal equations; see `Rule.Solves`. -/
structure Rule (n : ℕ) (τ : Type) extends SlotCosts n τ where
  lower : Slots n τ → Form (Fin n ⊕ Slots n τ)
  good (i) : (lower i).Good 2 toSlotCosts.inFee (toSlotCosts.slotFee i)
  slip : Fin n → Fin n → Coef
  tag (i j) : Tag 2 .b (slip i j)

namespace Rule

variable {n : ℕ} {τ : Type} [Fintype τ]

variable (R : Rule n τ) (q : Fin n → M) (f : Outputs n τ → M) (y : Slots n τ → M)

def drive : Slots n τ → M := Sum.elim 0 f

def lap : Slots n τ → M := drive (Sum.elim 0 fun i => (ops M).lap (q i))

def shift (i) := ∑ j, R.slip i j • q j

def endVal (i) := L (q i) + L (q i) + R.shift q i

def End : Prop := ∀ i, y (terminal i) = R.endVal q i

/-- System of equations. -/
def Solves : Prop :=
  (∀ i, D (y i) = lap q i + (R.lower i).run (Sum.elim q y) + drive f i) ∧ R.End q y

def Valid (M : Type) [AddCommGroup M] [Module Coef M] [Model M] (P : Pack n τ) : Prop :=
  ∀ (q : Fin n → M) f y, R.Solves q f y ↔
    (∀ i, P.block.op (ops M) q i = ev f (P.feed i)) ∧
    ∀ i, y i = ev (Sum.elim q f) (P.read i)

/-! ## Extension

The new slots u stand for L y on the weight-zero slots. We can
use them in place of L y on all slots (higher-slot L y has coefficient
zero), so allow arbitrary u in unused places.
-/

variable (u : Slots n τ → M)

/-- Ersatz L derivatives. Those of q are replaced using the
endpoint condition; those of y by prolongation variables u. -/
def lat : Fin n ⊕ Slots n τ → M := Sum.elim (fun i => Coef.half • (y (terminal i) - R.shift q i)) u

def low (i) := (R.lower i).sub (Sum.elim q y) (R.lat q y u)

def rhsY (i) := lap q i + R.low q y u i + drive f i

/-- Prolonged right hand side. D of L(y i) computed as follows
when i has weight zero:

* Use D(y i) = sum over now coefficients, plus source
  (all other coefficients and lap vanish).
* Differentiate this by L, substituting lat as in rhsY.
* Add the commutator [D,L], again substituting for D,L.

Higher slots ghost the L derivative (never accessed), assigned RHS zero. -/
def rhsU (i) :=
  if R.slotFee i = 0 then
    ((∑ j, (Coef.der 1 ((R.lower i).now j) • Sum.elim q y j +
      (R.lower i).now j • R.lat q y u j)) + L (drive f i)) +
    (Coef.br 0 1 0 • ((∑ j, (R.lower i).now j • Sum.elim q y j) + drive f i) +
     Coef.br 0 1 1 • u i +
     ∑ a, Coef.br 0 1 (screen a) • E a (y i))
  else 0

def rhs (z : Extended n τ → M) : Extended n τ → M :=
  Sum.elim (R.rhsY q f (z ∘ Sum.inl) (z ∘ Sum.inr)) (R.rhsU q f (z ∘ Sum.inl) (z ∘ Sum.inr))

section Budget

variable (B : Budget M) (hq : ∀ i, B 0 (q i)) (hf : ∀ i, B 0 (f i))
variable (hL : ∀ i, B 2 (L (f i))) (hy : ∀ i, B (R.slotFee i) (y i)) (hu : ∀ i, B 2 (u i))
include hq hf hL hy hu

lemma budget_pair (i) : B (R.slotFee i) (R.rhsY q f y u i) ∧ B 2 (R.rhsU q f y u i) := by
  have source : B 0 (drive f i) ∧ B 2 (L (drive f i)) := by
    cases i
    · exact ⟨B.zero, by change B _ (L 0); rw [map_zero]; exact B.zero⟩
    · exact ⟨hf _, hL _⟩
  have good : (R.lower i).Good 2 R.inFee (R.slotFee i) := R.good i
  have hx (j) : B (R.inFee j) (Sum.elim q y j) := by cases j; exact hq _; exact hy _
  have hl (j) : B (R.inFee j + 2) (R.lat q y u j) := by
    rcases j with j | j
    · change B 2 _
      exact B.scale .half <| B.sub (hy (terminal j)) <| B.sum fun k =>
        B.smul (m := .shift) (.of_second ((R.tag j k).raise (by decide)) le_rfl) (hq k)
    · exact B.mono (hu j) (le_add_of_nonneg_left (R.width j).1)
  constructor
  · refine B.add (B.add ?_ (good.paidBy B hx hl)) (B.mono source.1 (R.width i).1)
    rcases i with i | (i | i)
    · exact B.zero
    · exact B.zero
    · exact B.sum fun a => B.east (B.east (hq i) a) a
  unfold rhsU
  split
  next e =>
    rw [e] at good
    refine B.add (B.add (B.sum fun j => ?_) source.2) ?_
    · exact B.add (B.smul (good.now j).lateral (hx j))
        (B.smul ((good.now j).raise (by decide)) (hl j))
    · have hd := B.add (B.sum fun j => B.smul (t := 0) ((good.now j).raise (by decide)) (hx j))
        source.1
      exact B.add
        (B.add (B.smul (Bill.DL 0) hd (by decide)) (B.smul (Bill.DL 1) (hu i) (by decide)))
        (B.sum fun a => B.smul (Bill.DL _) (B.east (hy i) a) (by rw [e, wt_screen]; decide))
  · exact B.zero

omit hy hu
lemma budget (z) (hz : ∀ j, B (R.extFee j) (z j)) (i) : B (R.extFee i) (R.rhs q f z i) := by
  have h := R.budget_pair q f (z ∘ Sum.inl) (z ∘ Sum.inr) B hq hf hL
    (fun _ => hz (.inl _)) (fun _ => hz (.inr _))
  exact match i with
    | .inl j => (h j).1
    | .inr j => (h j).2

end Budget

section Pointwise

variable {α : Type} (q : Fin n → α → M) (f : Outputs n τ → α → M) (y u : Slots n τ → α → M)

-- commute Sum.elim under evaluation

omit [AddCommGroup M] [Module Coef M] [Model M] in
lemma elim_apply {σ ζ : Type} (x : σ → α → M) (y : ζ → α → M) (i) (p) :
    Sum.elim x y i p = Sum.elim (fun j => x j p) (fun j => y j p) i := by cases i <;> rfl

local notation "view" p:max x:max => (fun j => x j p)

omit [Model M] [Fintype τ] in
lemma lat_apply (i p) :
    R.lat q y u i p = R.lat (view p q) (view p y) (view p u) i := by
  simp [lat, elim_apply, shift]

omit [Fintype τ] in
lemma endVal_apply (i p) :
    R.endVal q i p = R.endVal (view p q) i := by
  simp [endVal, shift, der_apply]

omit [Fintype τ] in
lemma lap_apply (i : Slots n τ) (p) : lap q i p = lap (view p q) i := by
  rcases i with _ | (_ | i)
  · rfl
  · rfl
  · simp [lap, drive, Ops.lap, der_apply]

omit [Module Coef M] [Model M] [Fintype τ] in
lemma drive_apply (i p) : drive f i p = drive (view p f) i := by cases i <;> rfl

lemma rhsY_apply (i p) :
    R.rhsY q f y u i p = R.rhsY (view p q) (view p f) (view p y) (view p u) i := by
  simp [rhsY, low, Form.sub_apply, elim_apply, lat_apply, lap_apply, drive_apply]

lemma rhsU_apply (i p) :
    R.rhsU q f y u i p = R.rhsU (view p q) (view p f) (view p y) (view p u) i := by
  simp only [rhsU]
  split
  · simp only [drive_apply, elim_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, der_apply,
      lat_apply]
  · rfl

lemma rhs_apply (z) (i p) :
    R.rhs q f z i p = R.rhs (view p q) (view p f) (view p z) i := by
  simp [rhs, elim_apply, rhsY_apply, rhsU_apply, Function.comp_def]

end Pointwise

lemma triangular_rhs (i) : Tri R.extFee (R.extFee i) (fun z => R.rhs q f z i) := by
  let x j (_ : Extended n τ → M) := q j
  let g j (_ : Extended n τ → M) := f j
  let z j (v : Extended n τ → M) := v j
  have he : (fun v => R.rhs q f v i) = R.rhs x g z i := funext fun v =>
    (R.rhs_apply x g z i v).symm
  rw [he]
  exact R.budget x g (triangular R.extFee) (fun _ => Tri.const _) (fun _ => Tri.const _)
    (fun j => Tri.const (L (f j))) z (fun j => Tri.var j) i

lemma triangular_u (i) : Tri (fun _ => 2) 2 (fun v => R.rhsU q f y v i) := by
  let x j (_ : Slots n τ → M) := q j
  let g j (_ : Slots n τ → M) := f j
  let t j (_ : Slots n τ → M) := y j
  let u j (v : Slots n τ → M) := v j
  have he : (fun v => R.rhsU q f y v i) = R.rhsU x g t u i := funext fun v =>
    (R.rhsU_apply x g t u i v).symm
  rw [he]
  exact (R.budget_pair x g t u (triangular (fun _ => 2))
    (fun _ => Tri.const _) (fun _ => Tri.const _) (fun j => Tri.const (L (f j)))
    (fun _ => Tri.const _) (fun j => Tri.var (w := fun _ => 2) j) i).2

def data : Data (Fin n) (Outputs n τ) M := ⟨q, f⟩

lemma find_root :
    ∃ z, Root (R.rhs q f) z ∧ ∀ i, Paid (data q f) (R.extFee i) (z i) := by
  let S := data q f
  refine Paid.exists_root R.widthExt (R.triangular_rhs q f)
    (R.budget q f (bank S) (fun _ => Fund.main _) ?_ ?_)
  · intro i
    have h := Fund.src (S := S) (n := 2) (.var i) le_rfl
    simpa [ev] using! h
  · intro i
    have h := Fund.src (S := S) (n := 2) ((Circuit.ops _).L (.var i)) (by decide : (0:ℤ) ≤ 2)
    simpa [ev] using! h

/-! ## Consistency

* Given a solution y of the system, (y, prolong y) solves
  the extended longitudinal equations; thus is given by the
  unique root, and in particular this root satisfies End.
* Conversely, given that End holds on the root (y,u), the y
  indeed solves the original system. Here's the key: prolong y
  also solves the u-subsystem because those equations only relied on
  D(y i) equations at weight zero and the endpoint condition.
  Thus u = prolong y by uniqueness, and we can undo our substitutions.
-/

def prolong (i) := if R.slotFee i = 0 then L (y i) else 0

variable {R q f y u}

omit [Fintype τ] in
lemma lat_prolong (hend : R.End q y) (j) (hj : R.inFee j = 0) :
    L (Sum.elim q y j) = R.lat q y (R.prolong y) j := by
  rcases j with j | j
  · simp only [lat, Sum.elim_inl, hend j, endVal, add_sub_cancel_right]
    rw [smul_add, ← add_smul, Coef.half_add, one_smul]
  · exact (ite_eq_left (show R.slotFee j = 0 from hj)).symm

lemma rhsY_prolong (hend : R.End q y) (i) :
    R.rhsY q f y (R.prolong y) i = lap q i + (R.lower i).run (Sum.elim q y) + drive f i := by
  rw [(R.good i).run_eq (R.width i).2 R.widthIn (lat_prolong hend)]
  rfl

omit [Fintype τ] in
lemma lap_small {i} (h : R.slotFee i = 0) : lap q i = 0 := by
  rcases i with i | (i | i)
  · rfl
  · rfl
  · exact absurd h (by decide : (2 : ℤ) ≠ 0)

lemma valid_prolong (hend : R.End q y) (hy : ∀ i, D (y i) = R.rhsY q f y u i) :
    Root (R.rhsU q f y) (R.prolong y) := by
  intro i
  by_cases hi : R.slotFee i = 0
  swap
  · simp [rhsU, hi, prolong]
  have dy := hy i
  rw [rhsY, lap_small hi, zero_add, low, (R.good i).small hi R.widthIn] at dy
  have hp : R.prolong y i = L (y i) := ite_eq_left hi
  rw [rhsU, ite_eq_left hi, hp, D, L]
  rw [sub_eq_iff_eq_add'.mp (bracket 0 1 (y i))]
  refine congrArg₂ (· + ·) ?_ ?_
  · change L (D (y i)) = _
    rw [dy, map_add, (R.good i).L_small hi R.widthIn _ _ (lat_prolong hend)]
  · rw [sum_frame, ← dy]

lemma root_of_solves (h : R.Solves q f y) :
    Root (R.rhs q f) (Sum.elim y (R.prolong y)) := by
  have hy (i) : D (y i) = R.rhsY q f y (R.prolong y) i := by
    rw [rhsY_prolong h.2]
    exact h.1 i
  rintro (i | i)
  · exact hy i
  · exact valid_prolong h.2 hy i

lemma solves_iff {z} (hz : Root (R.rhs q f) z) :
    R.Solves q f y ↔ R.End q (z ∘ Sum.inl) ∧ y = z ∘ Sum.inl := by
  constructor
  · intro h
    rw [Tri.unique R.widthExt (R.triangular_rhs q f) hz (root_of_solves h)]
    exact ⟨h.2, rfl⟩
  · let u := z ∘ Sum.inr
    rintro ⟨hend, rfl⟩
    let y := z ∘ Sum.inl
    have hy (i) : D (y i) = R.rhsY q f y u i := hz (.inl i)
    have hu : Root (R.rhsU q f y) u := fun i => hz (.inr i)
    have hw : Width (fun _ : Slots n τ => 2) := fun _ => ⟨by simp, le_rfl⟩
    have e := Tri.unique hw (R.triangular_u q f y) hu (valid_prolong hend hy)
    refine ⟨fun i => ?_, hend⟩
    change D (y i) = _
    rw [hy, e, rhsY_prolong hend]

/-! ## At the endpoints -/

/-- Decomposition into mild term, tail term, and unrestricted source circuit.
Applied to low (lower order terms with L substitutions) on terminal rows,
using that the substituted slots are paid. -/
def Bonus (S : Data (Fin n) (Outputs n τ) M) (x : M) : Prop :=
  ∃ a b v, Fits .mild a ∧ Fits .tail b ∧ x = ev S.q a + ev S.q b + ev S.f v

namespace Bonus

variable {S : Data (Fin n) (Outputs n τ) M} {x x' : M}
omit [Fintype τ]

lemma mild (h : Mix S .mild x) : Bonus S x := by
  obtain ⟨a, v, ha, rfl⟩ := h
  exact ⟨a, 0, v, ha, .zero _, by simp [ev]⟩

lemma tail (h : Mix S .tail x) : Bonus S x := by
  obtain ⟨b, v, hb, rfl⟩ := h
  exact ⟨0, b, v, .zero _, hb, by simp [ev]⟩

lemma zero : Bonus S 0 := mild .zero

lemma add (h : Bonus S x) (g : Bonus S x') : Bonus S (x+x') := by
  obtain ⟨a, b, v, ha, hb, rfl⟩ := h
  obtain ⟨a', b', v', ha', hb', rfl⟩ := g
  refine ⟨_, _, v+v', ha.add ha', hb.add hb', ?_⟩
  simp only [ev, Ops.eval_add]
  abel

lemma sum {t : ι → M} (h : ∀ i, Bonus S (t i)) : Bonus S (∑ i, t i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma now0 {c} (hc : Bill 2 .reg 2 c) (hx : Fund S 2 0 x) : Bonus S (c • x) :=
  mild ((hx.cash.first le_rfl).mul .mild0 (hc.second le_rfl).ok)

lemma east0 {c} (hc : Bill 2 .low 1 c) (hx : Fund S 2 0 x) (a) : Bonus S (c • E a x) :=
  mild (((hx.east a).cash.second le_rfl).mul .mild1 (hc.first le_rfl).ok)

variable {e : ℤ}

lemma now (he : 0 ≤ e ∧ e ≤ 2) {c} (hc : Bill 2 .reg (2 - e) c)
    (hx : Paid S e x) : Bonus S (c • x) := by
  by_cases h : e = 0
  · subst e; exact now0 hc hx.fund
  by_cases h : e ≤ 1
  · exact tail ((hx.i1 h).mul .tail1 (hc.first (by omega)).ok)
  exact tail ((hx.i2 he.2).mul .tail2 (hc.d (by omega)).ok)

lemma east (he : 0 ≤ e ∧ e ≤ 2) {c} (hc : Bill 2 .low (2 - e - 1) c)
    (hx : Paid S e x) (a) : Bonus S (c • E a x) := by
  by_cases h : e = 0
  · subst e; exact east0 hc hx.fund _
  by_cases h : e ≤ 1
  · exact tail ((hx.east h a).mul .tail2 (hc.d (by omega)).ok)
  rw [hc.gone (by omega), zero_smul]
  exact zero

lemma last {c} (hc : Tag 2 .d c) (hx : Paid S 2 x) : Bonus S (c • x) :=
  tail ((hx.i2 le_rfl).mul .tail2 hc.ok)

end Bonus

section Low

variable (hy : ∀ i, Paid (data q f) (R.slotFee i) (y i))
  (hu : ∀ i, Paid (data q f) 2 (u i))
include hy

omit [Fintype τ] in
lemma bonus_lat (i) {c} (hc : Tag 2 .d c) : Bonus (data q f) (c • R.lat q y u (.inl i)) := by
  -- Collect d multipliers before entering the grammar.
  rw [lat, Sum.elim_inl, ← mul_smul, smul_sub, sub_eq_add_neg, ← neg_smul]
  have d := hc.mul (Tag.half (k := .d))
  refine .add (.last d (hy (terminal i))) ?_
  rw [shift, Finset.smul_sum]
  refine Bonus.sum fun j => ?_
  rw [← mul_smul]
  exact .now0 (.of_second ((d.neg.mul (R.tag i j)).up (by decide)) le_rfl) (Fund.main j)

include hu

lemma bonus_low (k) : Bonus (data q f) (R.low q y u (terminal k)) := by
  have h : (R.lower (terminal k)).Good 2 R.inFee 2 := R.good (terminal k)
  refine Bonus.sum fun j => ?_
  rcases j with j | j
  · have m : Fund (data q f) 2 0 (q j) := Fund.main j
    exact .add (.add (.now0 (h.now (.inl j)) m)
      (.sum fun a => .east0 (h.east (.inl j) a) m a))
      (bonus_lat hy j ((h.last (.inl j)).d le_rfl))
  · have w := R.widthIn (.inr j)
    exact .add (.add (.now w (h.now (.inr j)) (hy j))
      (.sum fun a => .east w (h.east (.inr j) a) (hy j) a))
      (.last ((h.last (.inr j)).d (by omega)) (hu j))

end Low

variable (R q f)

/-- Witnessing validity of a Pack for inputs q,f. Once we have this, we get
a Pack which works uniformly by the trick of passing to a function space. -/
structure Witness (P : Pack n τ) (z : Extended n τ → M) : Prop where
  root : Root (R.rhs q f) z
  read (i) : z (.inl i) = ev (Sum.elim q f) (P.read i)
  gap (k) : P.block.op (ops M) q k - ev f (P.feed k) = R.endVal q k - z (.inl (terminal k))

def direct : CMat .b (Fin n) (Fin n) := ⟨fun i j => -R.slip i j, fun i j => (R.tag i j).neg.ok⟩

omit [Fintype τ] in
lemma direct_eq (i) : R.direct.mv (ops M) q i = -R.shift q i := by
  simp [direct, shift, CMat.mv]

lemma exists_witness : ∃ P z, R.Witness q f P z := by
  obtain ⟨z, hz, pz⟩ := R.find_root q f
  let y := z ∘ Sum.inl
  let u := z ∘ Sum.inr
  have py (i) : Paid (data q f) (R.slotFee i) (y i) := pz (.inl i)
  have pu (i) : Paid (data q f) 2 (u i) := pz (.inr i)
  choose read eq using fun i => ((py i).i2 (R.width i).2).read
  choose a b v ha hb low using bonus_low py pu
  let B : Block n := ⟨R.direct, a, b, ha, hb⟩
  let feed k := (Circuit.ops (Outputs n τ)).int (v k + .var (.inr k))
  refine ⟨⟨B, feed, read⟩, z, hz, eq, fun k => ?_⟩
  have h : D (z (.inl (terminal k))) =
      (ops M).lap (q k) + R.low q y u (terminal k) + f (.inr k) := hz _
  rw [← int_D (z _), h, low]
  simp only [B, feed, Block.op, Block.rhs, Block.lower, direct_eq, endVal, data, ev,
    Ops.eval_int, Ops.eval_add, Ops.eval_var, Ops.L, ops_der, ops_int, map_add, L]
  abel

variable {R q f}

lemma Witness.iff {P z} (h : R.Witness q f P z) (y) :
    R.Solves q f y ↔
    (∀ i, P.block.op (ops M) q i = ev f (P.feed i)) ∧
    ∀ i, y i = ev (Sum.elim q f) (P.read i) := by
  rw [solves_iff h.root]
  apply and_congr
  · refine forall_congr' fun i => ?_
    rw [← sub_eq_zero (a := P.block.op _ _ _), h.gap, sub_eq_zero]
    exact eq_comm
  · simp_rw [← h.read]
    exact funext_iff

lemma op_apply {α : Type} (B : Block n) (q : Fin n → α → M) (i p) :
    B.op (ops _) q i p = B.op (ops _) (fun j => q j p) i := by
  simp only [Block.op, ops_der, Block.rhs, Ops.lap, ops_int, Block.lower, CMat.mv, ops_mul,
    show (ops _).eval q = ev q from rfl, Pi.sub_apply, Pi.add_apply, der_apply,
    int_apply, Finset.sum_apply, Pi.smul_apply, ev_apply]

lemma Witness.point {α : Type} {q : Fin n → α → M} {f P z}
    (h : R.Witness q f P z) (p) :
    R.Witness (fun i => q i p) (fun i => f i p) P (fun i => z i p) := by
  constructor
  · intro i
    simpa only [D, der_apply, rhs_apply] using congrFun (h.root i) p
  · intro i
    simpa only [ev_apply, elim_apply] using congrFun (h.read i) p
  · intro i
    simpa only [Pi.sub_apply, op_apply, ev_apply, endVal_apply] using congrFun (h.gap i) p

variable (M R)

/-- Eliminate all slots; obtain a block equation and a readout formula. -/
theorem eliminate : ∃ P : Pack n τ, R.Valid M P := by
  let α := (Fin n → M) × (Outputs n τ → M)
  obtain ⟨P, z, h⟩ := R.exists_witness (fun i (p : α) => p.1 i) (fun i p => p.2 i)
  exact ⟨P, fun q f y => (h.point (q, f)).iff y⟩

end Rule

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Model
