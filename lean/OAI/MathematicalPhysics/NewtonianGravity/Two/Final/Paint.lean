module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Basic
import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Calls
import OAI.MathematicalPhysics.NewtonianGravity.NC.Newton
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Parallel prediction for columns and extensions

This adapts the method in "Columns, inverses and limiting data", working
in root units with the cutoff extensions. A single solver computes the
entire path, with *either* endpoint known. See `Steps` for the Newton
algorithm, `Trip.FastChain` for reading trips in parallel.

Specifically:
* Instead of keeping one coordinate in local units we use root
  units throughout; the nominal step matrix becomes identity.
  The cutoff bounds are already good through all levels in our
  installation, guaranteeing uniform conditioning. We inherit
  step evaluation (including all the chart/anchor information)
  from `Stage.Fast`, and extend by the cutoffs.
* Thus we get `path_runs`, and `route_runs` by changing units
  between a route of link trips and a path for the extensions.
  This deals with **both** directions: in particular for the
  inverse problem we don't need another Newton solver with the
  column map as an inner subroutine.
* Concatenation gives the actual trips fast in each direction.
  Thus `col_plus`, and `reach` by including the extra leg.
* For the limiting extension, evaluate to depth polynomial
  in the requested bits, using convergence.

The result (`fast_plant`) is at the NC value computation level;
jet and precision results are separate.
-/

noncomputable section

/-!
## Computing a path of small-displacement steps

This is the Newton method for columns (§ "Columns, inverses and limiting
data"). We work in root units with cutoffs as in the column extensions.
Thus the steps are everywhere defined with uniform bounds, and in these
coordinates the nominal steps are the identity. For the Newton system
we also take the consecutive sums of the step equations; thus getting
a global small contraction to which we can directly apply `RunsV.fixed_contract`.

This section is the abstract algorithm. Unknown path `x`, with
`x i = x (i+1) + e i (x (i+1))`, where the `e i` have small total C¹ and
bounded total C². Supply *any one* path value, typically initial or final.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Steps
open Filter NC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SmallPath (n : ℕ) (x : ℕ → E) (e : ℕ → E → E) (K : ℝ) : Prop where
  step i : i < n → x i = x (i+1) + e i (x (i+1))
  small : ∃ m : ℕ → ℝ, (∀ i < n, ∀ z, CBound 1 (e i) z (m i)) ∧
    (∑ i ∈ Finset.range n, m i) ≤ 1/4
  bound : ∃ m : ℕ → ℝ, (∀ i < n, ∀ z, CBound 2 (e i) z (m i)) ∧
    (∑ i ∈ Finset.range n, m i) ≤ K

variable {n : ℕ}

def cap (n i : ℕ) : Fin (n+1) :=
  ⟨min i n, Nat.lt_succ_of_le (min_le_right ..)⟩

def rel (n : ℕ) (x : ℕ → E) (c : E) (i : Fin (n+1)) : E := x i - c

def part (e : ℕ → E → E) (c : E) (y : Fin (n+1) → E) (k : ℕ) : E :=
  ∑ i ∈ Finset.range k, e i (c + y (cap n (i+1)))

def update (e : ℕ → E → E) (k : ℕ) (c : E) (y : Fin (n+1) → E) (i : Fin (n+1)) : E :=
  part e c y k - part e c y i

theorem part_rel {e : ℕ → E → E} {x : ℕ → E} {K} (h : SmallPath n x e K)
    (c : E) {k : ℕ} (hk : k ≤ n) :
    part e c (rel n x c) k = x 0 - x k := by
  unfold part
  induction k with
  | zero => rw [sub_self, Finset.sum_range_zero]
  | succ k ih =>
    have capk : (cap n (k+1)).val = k+1 := min_eq_left hk
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk), rel, capk, add_sub_cancel,
      h.step k hk, ← sub_sub, sub_add_cancel]

theorem rel_fixed {e : ℕ → E → E} {x : ℕ → E} {K} (h : SmallPath n x e K)
    {k : ℕ} (hk : k ≤ n) :
    rel n x (x k) = update e k (x k) (rel n x (x k)) := by
  funext i
  rw [update, part_rel h _ hk, part_rel h _ (Nat.le_of_lt_succ i.isLt), sub_sub_sub_cancel_left]
  rfl

theorem update_bound {e : ℕ → E → E} {j : ℕ} {M : ℝ}
    (h : ∃ m : ℕ → ℝ, (∀ i < n, ∀ z, CBound j (e i) z (m i)) ∧
      (∑ i ∈ Finset.range n, m i) ≤ M) {k : ℕ} (hk : k ≤ n) (c : E) (y : Fin (n+1) → E) :
    CBound j (update e k c) y (M + M) := by
  obtain ⟨m, hb, hm⟩ := h
  have hp (t : ℕ) (ht : t ≤ n) : CBound j (fun y => part e c y t) y M := by
    have hm' : (∑ i ∈ Finset.range t, m i) ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
        (fun i hi _ => (hb i (Finset.mem_range.mp hi) c).nonneg)).trans hm
    refine .mono (.sum ?_) hm'
    intro i hi
    let A : (Fin (n+1) → E) →L[ℝ] E := .proj (cap n (i+1))
    have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z => by
      rw [one_mul]
      exact norm_le_pi_norm z _
    exact (hb i ((Finset.mem_range.mp hi).trans_le ht) (c + A y)).translate.comp_clm ha
  have h0 := (hp k hk).nonneg
  exact .pi (add_nonneg h0 h0) fun i => (hp k hk).sub (hp i (Nat.le_of_lt_succ i.isLt))

variable [Coord E]
variable {α β : Type} {C : Ctx α} {D : Ctx β}
variable {N : α → ℕ}

theorem array_get {i : α → ℕ} {y : (a : α) → Fin (N a+1) → E}
    (hy : RunsV .nc C y) (hn : Runs .nc C N) (hp : C.Poly N)
    (hi : Runs .nc C i) (hb : ∀ᶠ a in C.l, i a ≤ N a) :
    RunsR .nc C (fun a => y a (cap (N a) (i a))) :=
  (hy.applyFin hn.succ (hp.add (.const _)) _
    (hi.congr (hb.mono fun _ h => (min_eq_left h).symm)) (.const E)).r

/-- Compute any position from any given one. -/
theorem runs {i k : α → ℕ} {x : α → ℕ → E} {e : α → ℕ → E → E} {K : ℝ}
    (hn : Runs .nc C N) (hp : C.Poly N)
    (h : ∀ᶠ a in C.l, SmallPath (N a) (x a) (e a) K)
    (he : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext C D p →
      ∀ ⦃j⦄, Runs .nc D j → (∀ᶠ b in D.l, j b < N (p b)) →
      ∀ ⦃z⦄, RunsR .nc D z → RunsR .nc D (fun b => e (p b) (j b) (z b)))
    (hi : Runs .nc C i) (hib : ∀ᶠ a in C.l, i a ≤ N a)
    (hk : Runs .nc C k) (hkb : ∀ᶠ a in C.l, k a ≤ N a)
    (hc : RunsR .nc C (fun a => x a (k a))) :
    RunsR .nc C (fun a => x a (i a)) := by
  let c a := x a (k a)
  suffices hr : RunsV .nc C (fun a => rel (N a) (x a) (c a)) by
    refine ((array_get hr hn hp hi hib).add hc).congr (hib.mono fun a ha => ?_)
    change x a (min (i a) (N a)) - c a + c a = _
    rw [sub_add_cancel, min_eq_left ha]
  have hp' := hp.add (.const 1)
  have qlt : (1:ℝ)/4 + 1/4 < 1 := by norm_num
  refine RunsV.fixed_contract (f := fun a => update (e a) (k a) (c a))
    ((GoodDim.const E).piFin hn.succ hp')
    (.const zero_lt_one) (.const 1) (.zero) ?_ qlt (K+K) ?_
  · intro B D p ext y hy _
    refine RunsV.piFin (hn.succ.lift ext) (ext.poly hp') ?_ (.const E)
    intro B' D' p' ext' j hj
    have ee := ext.trans ext'
    have step {t} (ht : Runs .nc D' t) (hb : ∀ᶠ b in D'.l, t b ≤ N (p (p' b))) :
        RunsR .nc D' (fun b => part (e (p (p' b))) (c (p (p' b))) (y (p' b)) (t b)) := by
      refine RunsR.sum_range ht ((ee.poly hp).mono hb) ?_
      intro B'' D'' p'' ext'' u hu hub
      have ee' := ee.trans ext''
      have hun : ∀ᶠ b in D''.l, u b < N (p (p' (p'' b))) :=
        (hub.and (ext''.tendsto.eventually hb)).mono fun _ ha => lt_of_lt_of_le ha.1 ha.2
      exact he ee' hu hun ((hc.lift ee').add
        (array_get (hy.lift (ext'.trans ext'')) (hn.lift ee') (ee'.poly hp) hu.succ hun))
    exact ((step (hk.lift ee) (ee.tendsto.eventually hkb)).sub
      (step hj (.of_forall fun b => Nat.le_of_lt_succ (j b).isLt))).v
  · filter_upwards [h, hkb] with a ha hb
    have h1 := update_bound ha.small hb (c a)
    have h2 := update_bound ha.bound hb (c a)
    have heq := rel_fixed ha hb
    refine ⟨heq, ?_, fun y _ => ⟨?_, (h1 y).norm_fderiv_le le_rfl, ?_⟩⟩
    · rw [Metric.mem_ball, dist_zero_left, heq]
      exact (h1 _).norm_le.trans_lt qlt
    · exact (h2 y).contDiffAt
    · rw [mul_one]
      exact (h2 y).bound 2 le_rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Steps

/-!
## Concatenating polynomially many trips in NC

Suppose the positions at all concatenation points have already been computed
in parallel, and we have uniform random access (`RunsDir`) within each trip.
Then we also have random access to the whole concatenation. Rather than search
for which piece contains a given cut, we use a telescoping formula for increments
to a prefix. This works independent of orientation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip
open Filter NC

variable {d : ℕ}

/-- Chain of `n` trips. `T i` is cumulative from `x i` to `x 0` in the oriented
direction; `L i` goes from `x (i+1)` to `x i`. -/
structure Chain (rev : Bool) (n : ℕ) (T L : ℕ → Trip d) (x : ℕ → Loc d) : Prop where
  zero : ∃ a, T 0 = .nil a
  step i : i < n → T (i+1) = (L i).concat rev (T i)
  meet i : i < n → (L i).finish rev = (T i).start rev
  path i : i < n → ((L i).map rev).eval (x (i+1)) = x i

variable {r : Bool}

/-! ### Query algebra -/

def delta (T : Trip d) (x : Loc d) (j : ℕ) : Loc d × ℝ :=
  ((T.pref j).eval x, (T.pref j).K x) -
    (T.src.push.eval x, T.src.push.K x)

def letter (T : Trip d) (a : Atom d) (j o : ℕ) : Prop :=
  o ≤ j ∧ T.word[j-o]? = some a

theorem delta_append {T S : Trip d} {x y : Loc d}
    (h : T.dst = S.src) (he : T.go.eval x = y) (j : ℕ) :
    (T.append S).delta x j = T.delta x j + S.delta y (j-T.word.length) := by
  unfold delta
  rw [src_append]
  rcases le_total j T.word.length with hj | hj
  · rw [pref_append_left hj, Nat.sub_eq_zero_of_le hj, pref_zero, sub_self, add_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pref_append_right h k, pref_of_ge hj, pref_length, h, Nat.add_sub_cancel_left]
    simp only [Arr.eval_mul, Arr.K_mul, he]
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.fst_add]
      abel
    · simp only [Prod.snd_sub, Prod.snd_add]
      abel

theorem letter_append (T S : Trip d) (a : Atom d) (j o : ℕ) :
    (T.append S).letter a j o ↔
      T.letter a j o ∨ S.letter a j (o+T.word.length) := by
  unfold letter
  rw [word_append]
  rcases lt_or_ge (j-o) T.word.length with h | h
  · have : ¬ o + T.word.length ≤ j := by omega
    simp only [List.getElem?_append_left h, this, false_and, or_false]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h, Nat.sub_sub]
    simp only [reduceCtorEq, and_false, false_or]
    exact and_congr_left' (by omega)

/-- Physical source given oriented endpoints. -/
def firstPt (r : Bool) (x y : Loc d) : Loc d := if r then y else x

def lastPt (r : Bool) (x y : Loc d) : Loc d := if r then x else y

theorem eq_first {T : Trip d} {x y : Loc d} (h : (T.map r).eval x = y) :
    T.go.eval (firstPt r x y) = lastPt r x y := by
  cases r
  · exact h
  · change T.go.eval y = x
    rw [← h, map_true, Arr.eval_eval_inv]

/-! ### Chain formulas -/

namespace Chain

variable {n : ℕ} {T L : ℕ → Trip d} {x : ℕ → Loc d}

theorem eval (h : Chain r n T L x) {i} (hi : i ≤ n) :
    ((T i).map r).eval (x i) = x 0 := by
  induction i with
  | zero =>
    obtain ⟨a, ha⟩ := h.zero
    rw [ha, nil_map, Arr.eval_one]
  | succ i ih =>
    rw [h.step i hi, map_concat (h.meet i hi), Arr.eval_mul, h.path i hi, ih (Nat.le_of_succ_le hi)]

theorem length (h : Chain r n T L x) {i} (hi : i ≤ n) :
    (T i).word.length = ∑ k ∈ Finset.range i, (L k).word.length := by
  induction i with
  | zero =>
    obtain ⟨a, ha⟩ := h.zero
    simp [ha]
  | succ i ih =>
    rw [h.step i hi, length_concat, ih (Nat.le_of_succ_le hi), Finset.sum_range_succ, add_comm]

def startT (r : Bool) (n : ℕ) (T : ℕ → Trip d) (i : ℕ) : ℕ :=
  if r then 0 else (T n).word.length - (T i).word.length

/-- Offset of a piece in the whole concatenation. -/
def offset (r : Bool) (n : ℕ) (T : ℕ → Trip d) (i : ℕ) : ℕ :=
  if r then (T i).word.length else startT r n T (i+1)

theorem start_last : startT r n T n = 0 := by simp only [startT, Nat.sub_self, ite_self]

theorem start_prev (h : Chain false n T L x) {i} (hi : i < n) :
    startT false n T i = startT false n T (i+1) + (L i).word.length := by
  have he : (T (i+1)).word.length = (L i).word.length + (T i).word.length := by
    rw [h.step i hi, length_concat]
  have hle : (T (i+1)).word.length ≤ (T n).word.length := by
    rw [h.length hi, h.length le_rfl]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)
  simp only [startT, Bool.false_eq_true, ↓reduceIte]
  omega

theorem delta_total (h : Chain r n T L x) (j : ℕ) :
    (T n).delta (firstPt r (x n) (x 0)) j =
      ∑ i ∈ Finset.range n, (L i).delta (firstPt r (x (i+1)) (x i))
        (j-offset r n T i) := by
  suffices ∀ k ≤ n,
      (T k).delta (firstPt r (x k) (x 0)) (j-startT r n T k) =
        ∑ i ∈ Finset.range k, (L i).delta (firstPt r (x (i+1)) (x i))
          (j-offset r n T i) by
    simpa only [start_last, Nat.sub_zero] using this n le_rfl
  intro k hk
  induction k with
  | zero =>
    obtain ⟨a, ha⟩ := h.zero
    rw [ha, delta, nil_pref, nil_src, sub_self, Finset.sum_range_zero]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ← ih hk', h.step k hk]
    cases r
    · rw [add_comm ((T k).delta _ _), h.start_prev hk, ← Nat.sub_sub]
      exact delta_append (T := L k) (S := T k) (h.meet k hk) (h.path k hk) _
    · simp only [startT, offset, ↓reduceIte, Nat.sub_zero]
      exact delta_append (T := T k) (S := L k) (h.meet k hk).symm
        (eq_first (h.eval hk')) _

theorem letter_total (h : Chain r n T L x) (a : Atom d) (j : ℕ) :
    (T n).word[j]? = some a ↔ ∃ i < n, (L i).letter a j (offset r n T i) := by
  suffices ∀ k ≤ n, ((T k).letter a j (startT r n T k) ↔
      ∃ i < k, (L i).letter a j (offset r n T i)) by
    simpa only [start_last, letter, Nat.zero_le, true_and, Nat.sub_zero] using this n le_rfl
  intro k hk
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.zero
    simp [hb, letter]
  | succ k ih =>
    rw [Nat.exists_lt_succ_right, ← ih (Nat.le_of_succ_le hk), h.step k hk]
    cases r
    · rw [or_comm, h.start_prev hk]
      exact letter_append (L k) (T k) a j _
    · simp only [startT, offset, concat, ↓reduceIte]
      simpa only [Nat.zero_add] using letter_append (T k) (L k) a j 0

end Chain

/-! ### Parallel algorithm -/

variable {α β : Type} {C : Ctx α} {D : Ctx β} {p : β → α}

/-- Uniform algorithms on a polynomial-length chain. -/
structure FastChain (C : Ctx α) (r : Bool) (n : α → ℕ)
    (T L : α → ℕ → Trip d) (x : α → ℕ → Loc d) : Prop where
  count : Runs .nc C n
  poly : C.Poly n
  chain : ∀ᶠ a in C.l, Chain r (n a) (T a) (L a) (x a)
  left : Anchored C (fun a => (T a (n a)).start r) (fun a => x a (n a))
  right : Anchored C (fun a => (T a (n a)).finish r) (fun a => x a 0)
  each : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext C D p →
    ∀ ⦃i⦄, Runs .nc D i → (∀ᶠ b in D.l, i b < n (p b)) →
    RunsDir D (fun b => L (p b) (i b)) r (fun b => x (p b) (i b + 1))

theorem RunsDir.at_path {T : α → Trip d} {x y : α → Loc d} (h : RunsDir C T r x)
    (he : ∀ᶠ a in C.l, ((T a).map r).eval (x a) = y a) :
    RunsAt C T (fun a => firstPt r (x a) (y a)) (fun a => lastPt r (x a) (y a)) := by
  cases r
  · exact RunsAt.congr h .rfl .rfl he
  · exact RunsAt.congr h .rfl he .rfl

namespace FastChain
variable {n i : α → ℕ} {T L : α → ℕ → Trip d} {x : α → ℕ → Loc d}

theorem lift (h : FastChain C r n T L x) (e : Ext C D p) :
    FastChain D r (fun b => n (p b)) (fun b => T (p b)) (fun b => L (p b)) (fun b => x (p b)) :=
  ⟨h.count.lift e, e.poly h.poly, e.tendsto.eventually h.chain, h.left.lift e, h.right.lift e,
    fun _ _ _ e' => h.each (e.trans e')⟩

theorem src (h : FastChain C r n T L x) :
    Anchored C (fun a => (T a (n a)).src)
      (fun a => firstPt r (x a (n a)) (x a 0)) := by
  cases r
  · exact h.left
  · exact h.right

theorem dst (h : FastChain C r n T L x) :
    Anchored C (fun a => (T a (n a)).dst)
      (fun a => lastPt r (x a (n a)) (x a 0)) := by
  cases r
  · exact h.right
  · exact h.left

theorem length (h : FastChain C r n T L x) (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a ≤ n a) :
    Runs .nc C (fun a => (T a (i a)).word.length) := by
  have s : Runs .nc C (fun a => ∑ k ∈ Finset.range (i a), (L a k).word.length) := by
    apply hi.sum_nat (h.poly.mono hb)
    intro β D p e j hj hj'
    exact (h.each e hj ((hj'.and (e.tendsto.eventually hb)).mono fun _ ha =>
      lt_of_lt_of_le ha.1 ha.2)).length
  exact s.congr ((h.chain.and hb).mono fun _ ha => (ha.1.length ha.2).symm)

theorem offset (h : FastChain C r n T L x) (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a < n a) :
    Runs .nc C (fun a => Chain.offset r (n a) (T a) (i a)) := by
  cases r
  · exact (h.length h.count (.of_forall fun _ => le_rfl)).sub (h.length hi.succ hb)
  · exact h.length hi (hb.mono fun _ => Nat.le_of_lt)

theorem piece (h : FastChain C r n T L x) (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a < n a) :
    RunsAt C (fun a => L a (i a)) (fun a => firstPt r (x a (i a+1)) (x a (i a)))
      (fun a => lastPt r (x a (i a+1)) (x a (i a))) :=
  (h.each (.refl C) hi hb).at_path ((h.chain.and hb).mono fun _ ha => ha.1.path _ ha.2)

variable {j : α → ℕ}

theorem delta (h : FastChain C r n T L x) (hj : Runs .nc C j) :
    RunsR .nc C (fun a => (T a (n a)).delta (firstPt r (x a (n a)) (x a 0)) (j a)) := by
  have s : RunsR .nc C (fun a => ∑ i ∈ Finset.range (n a),
      (L a i).delta (firstPt r (x a (i+1)) (x a i))
        (j a - Chain.offset r (n a) (T a) i)) := by
    apply RunsR.sum_range h.count h.poly
    intro β D p e i hi hb
    have hh := h.lift e
    have hp := hh.piece hi hb
    have q := hp.query ((hj.lift e).sub (hh.offset hi hb))
    exact (q.eval.pair q.K).sub (hp.src.eval.pair hp.src.K)
  exact s.congr (h.chain.mono fun _ ha => (ha.delta_total _).symm)

theorem letter (h : FastChain C r n T L x) (hj : Runs .nc C j) (A : Atom d) :
    Runs .nc C (fun a => (T a (n a)).word[j a]? = some A) := by
  have s : Runs .nc C (fun a => ∃ i < n a, (L a i).letter A (j a)
      (Chain.offset r (n a) (T a) i)) := by
    apply h.count.exists_lt h.poly
    intro β D p e i hi hb
    have hh := h.lift e
    have hj' := hj.lift e
    have ho := hh.offset hi hb
    exact (ho.le hj').and (((hh.piece hi hb).query (hj'.sub ho)).letter A)
  exact s.congr (h.chain.mono fun _ ha => propext (ha.letter_total A _).symm)

theorem query (h : FastChain C r n T L x) (hj : Runs .nc C j) :
    Query C (fun a => T a (n a)) (fun a => firstPt r (x a (n a)) (x a 0)) j := by
  have s : RunsR .nc C (fun a =>
      let t := (T a (n a)).pref (j a)
      let y := firstPt r (x a (n a)) (x a 0)
      (t.eval y, t.K y)) :=
    ((h.delta hj).add (h.src.eval.pair h.src.K)).congr (.of_forall fun _ => sub_add_cancel ..)
  exact ⟨h.letter hj, s.fst, s.snd⟩

/-- Random access to the full concatenation. -/
theorem total (h : FastChain C r n T L x) :
    RunsDir C (fun a => T a (n a)) r (fun a => x a (n a)) := by
  have H : RunsAt C (fun a => T a (n a))
      (fun a => firstPt r (x a (n a)) (x a 0))
      (fun a => lastPt r (x a (n a)) (x a 0)) :=
    .of_dstK (h.chain.mono fun _ ha => eq_first (ha.eval le_rfl))
      h.src.runs h.dst.runs h.dst.K
      (h.length h.count (.of_forall fun _ => le_rfl))
      (fun _ _ _ _ e hi => (h.lift e).query hi)
  cases r
  · exact H.toDir
  · exact H.toDir_rev

end FastChain

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

/-! ## Installation algorithm -/
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Filter Metric Set NC
open scoped Topology

namespace ColumnNC
variable {α : Type} {C : Ctx α}

/-! ### Localizing by cutoffs -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable {x : α → E}

theorem test {K s : Set E} (hK : IsCompact K) (hs : K ⊆ interior s)
    (hx : RunsR .nc C x) :
    ∃ p : α → Prop, Runs .nc C p ∧ ∀ᶠ a in C.l, (x a ∈ K → p a) ∧ (p a → x a ∈ s) := by
  refine hK.induction_on (p := fun k => ∃ p : α → Prop, Runs .nc C p ∧
    ∀ᶠ a in C.l, (x a ∈ k → p a) ∧ (p a → x a ∈ s)) ?_ ?_ ?_ ?_
  · exact ⟨_, .const False, .of_forall fun _ => ⟨id, False.elim⟩⟩
  · rintro _ _ h ⟨p, hp, he⟩
    exact ⟨p, hp, he.mono fun _ ha => ⟨fun h' => ha.1 (h h'), ha.2⟩⟩
  · rintro _ _ ⟨p, hp, he⟩ ⟨q, hq, hf⟩
    exact ⟨_, hp.or hq, (he.and hf).mono fun _ ha =>
      ⟨Or.imp ha.1.1 ha.2.1, fun h => Or.elim h ha.1.2 ha.2.2⟩⟩
  · intro z hz
    obtain ⟨p, hp, t, ht, he⟩ := hx.test_nhds (mem_interior_iff_mem_nhds.mp (hs hz))
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, p, hp, he⟩

theorem cutoff {s : Set E} (hs : IsCompact s) {f : E → ℝ}
    (hf : NCOn f univ ∧ tsupport f ⊆ interior s) (hx : RunsR .nc C x) {y : α → F}
    (hy : RunsR .nc (C.on {a | x a ∈ s}) y) :
    RunsR .nc C (fun a => f (x a) • y a) := by
  obtain ⟨p, hp, he⟩ := test
    (hs.of_isClosed_subset (isClosed_tsupport f) (hf.2.trans interior_subset)) hf.2 hx
  refine .cases hp ?_ ?_
  · refine (hf.1 (hx.on _) (.of_forall fun _ => mem_univ _)).smul ?_
    exact hy.lift ((Ext.on C _).of_on (C.eventually_on.mpr (he.mono fun _ ha => ha.2)))
  · exact RunsR.zero.congr (C.eventually_on.mpr (he.mono fun a ha h => by
      have : f (x a) = 0 := by
        by_contra h'
        exact h (ha.1 (subset_tsupport f h'))
      beta_reduce
      rw [this, zero_smul]))

end

variable {d k N B : ℕ} {P : Plant d} {W : Paint d}

structure Data (P : Plant d) (W : Paint d) (k N B : ℕ) : Prop where
  val : P.Valid k N B
  pos : 1 ≤ N
  paint : P.Painting W
  fast : Stage.Fast P.toStage

/-! ### Errors in root units -/

variable {n : α → ℕ}

section
variable (P : Plant d)

theorem tau_runs (hn : Runs .nc C n) (hp : C.Poly n) :
    RunsR .nc C (fun a => P.τ (n a)) ∧ RunsR .nc C (fun a => (P.τ (n a))⁻¹) := by
  unfold Stage.τ Stage.M
  constructor
  · simp only [← inv_pow]
    apply RunsR.pow_nat _ hn hp
    nc
  · simp only [inv_inv]
    apply RunsR.pow_nat _ hn hp
    nc

theorem units_runs (hn : Runs .nc C n) (hp : C.Poly n) {x : α → PC d}
    (hx : RunsR .nc C x) : RunsR .nc C (fun a => P.units (n a) (x a)) := by
  obtain ⟨h, g⟩ := tau_runs P hn hp
  exact ((h.pow _).smul hx.fst).pair (g.smul hx.snd)

theorem depth_runs (hn : Runs .nc C n) (hp : C.Poly n) {x : α → PC d}
    (hx : RunsR .nc C x) : RunsR .nc C (fun a => P.depth (n a) (x a)) := by
  obtain ⟨h, g⟩ := tau_runs P hn hp
  simp only [Stage.depth, ← inv_pow]
  exact ((g.pow _).smul hx.fst).pair (h.smul hx.snd)

end

namespace Data
variable (H : Data P W k N B)
include H

theorem link_runs (b) (hn : Runs .nc C n) (hp : C.Poly n)
    {x : α → Loc d} (hx : RunsR .nc C x)
    (he : ∀ᶠ a in C.l, (x a).1 ∈ P.patch) :
    RunsR .nc C (fun a => P.linkError W b (n a) (x a)) := by
  have hz := depth_runs P hn.succ (hp.add (.const 1)) hx.snd
  apply cutoff P.strip_compact H.paint.painted.link hz
  have hl := H.fast.link b (hn.on _) ((Ext.on C _).poly hp)
    (.inl ((hx.fst.pair hz).on _))
    (C.eventually_on.mpr (he.mono fun _ ha h => ⟨ha, h⟩))
  exact (units_runs P (hn.on _) ((Ext.on C _).poly hp) hl.right.snd).sub (hx.snd.on _)

theorem legs (b) : SyncReq.Family (P.legs b) := by
  cases b
  · exact H.val.req.send
  · exact H.val.req.recv

theorem leg_fast (b) {t} (ht : t ∈ P.legs b) :
    Trip.FastOn (P.leg b t) b (fun _ => P.patch ×ˢ P.output t) := by
  simpa only [Bool.not_not] using (H.fast.leg b t ht).against

theorem leg_runs (b) (hn : Runs .nc C n) (hp : C.Poly n)
    {x : α → Loc d} (hx : RunsR .nc C x)
    (he : ∀ᶠ a in C.l, (x a).1 ∈ P.patch) :
    RunsR .nc C (fun a => P.legError W b (n a) (x a)) := by
  have hz := depth_runs P hn hp hx.snd
  simp only [Stage.legError, finsum_mem_eq_finite_toFinset_sum _ (H.legs b).finite]
  apply RunsR.sum
  intro t ht
  have hmem := (H.legs b).finite.mem_toFinset.mp ht
  have hv := (H.legs b).valid t hmem
  apply cutoff hv.compact.cthickening (H.paint.painted.leg b t hmem) hz
  have hl := H.leg_fast b hmem (hn.on _) ((Ext.on C _).poly hp)
    (.inl ((hx.fst.on _).pair ((hz.word_act hv.dyadic).on _)))
    (C.eventually_on.mpr (he.mono fun _ ha h => ⟨ha, _, h, rfl⟩))
  exact (units_runs P (hn.on _) ((Ext.on C _).poly hp) hl.right.snd).sub (hx.snd.on _)

/-! ### Uniform step bounds -/

theorem tau_geometric (i : ℕ) : P.τ i ≤ ((2:ℝ) ^ i)⁻¹ :=
  inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_left₀ (by norm_num) H.val.two_le_M _)

theorem tau_sum (j : ℕ) : (∑ i ∈ Finset.range j, P.τ i) ≤ 2 := by
  refine (Finset.sum_le_sum (fun i _ => H.tau_geometric i)).trans ?_
  simp only [← inv_pow]
  rw [geom_sum_eq (by norm_num)]
  est [show 0 ≤ ((2:ℝ)⁻¹)^j from pow_nonneg (by norm_num) _]

omit H in
theorem spatial {j l : ℕ} {f : ℕ → Loc d → PC d}
    (h : CEst j (wide ⊤ (fun _ : ℕ => P.patch ×ˢ univ)) Prod.snd (fun _ => 1)
      (fun y => f y.1) (fun y => P.τ y.1 ^ l)) :
    ∃ K > 0, ∀ i, ∀ p ∈ P.patch, ∀ z,
      CBound j (fun z => f i (p, z)) z (K * P.τ i ^ l) := by
  obtain ⟨K, hK, h⟩ := h.bound
  obtain ⟨δ, hδ, h⟩ := eventually_near.mp h
  refine ⟨K, hK, fun i p hp z => ?_⟩
  have h' : CBound j (f i) (p, z) (K * |P.τ i ^ l|) :=
    cScaled_one.mp
      (eventually_top.mp (eventually_wide.mp h) i (p, z) ⟨hp, mem_univ _⟩ _
        (mem_ball_self (mul_pos hδ one_pos)))
  rw [abs_of_pos (pow_pos (P.τ_pos i) _)] at h'
  let A := ContinuousLinearMap.inr ℝ Param (PC d)
  have ha (w) : (p, 0) + A w = (p, w) := Prod.ext (add_zero p) (zero_add w)
  have hb : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun w => by
    change ‖((0:Param), w)‖ ≤ _
    simp [Prod.norm_def]
  rw [← ha z] at h'
  simpa only [ha] using h'.translate.comp_clm hb

/-! ### Expanded path solver -/

omit H in
def Path (P : Plant d) (W : Paint d) (b : Bool) (j : ℕ) (p : Param)
    (z : ℕ → PC d) : Prop :=
  ∀ i < j, z i = z (i+1) + P.linkError W b i (p, z (i+1))

omit H in
theorem backward {X : Type} (f : ℕ → X → X) (j : ℕ) (v : X) :
    ∃ z : ℕ → X, (∀ i < j, f i (z (i+1)) = z i) ∧ z j = v := by
  let u : ℕ → X := Nat.rec v (fun h y => f (j - (h+1)) y)
  refine ⟨fun i => u (j-i), fun i hi => ?_, by beta_reduce; rw [Nat.sub_self]; rfl⟩
  beta_reduce
  rw [show j-i = (j - (i+1)) + 1 by omega]
  change _ = f (j - ((j - (i+1)) + 1)) _
  rw [show j - ((j - (i+1)) + 1) = i by omega]

omit H in
theorem path_exists (P : Plant d) (W : Paint d) (b : Bool) (j : ℕ) (p : Param) (v : PC d) :
    ∃ z, Path P W b j p z ∧ z j = v := by
  obtain ⟨z, hz, h⟩ := backward (fun i y => y + P.linkError W b i (p, y)) j v
  exact ⟨z, fun i hi => (hz i hi).symm, h⟩

theorem path_small (b) : ∃ K, ∀ j, ∀ p ∈ P.patch, ∀ z, Path P W b j p z →
    Steps.SmallPath j z (fun i y => P.linkError W b i (p, y)) K := by
  obtain ⟨K, hK, h⟩ := spatial (H.paint.link b).bound
  refine ⟨K*2, fun j p hp z hz => ⟨hz, ?_, ?_⟩⟩
  · refine ⟨_, fun i _ => (H.paint.link b).small i p hp, ?_⟩
    simp only [pow_one, ← Finset.mul_sum]
    est [H.tau_sum j]
  · refine ⟨_, fun i _ => h i p hp, ?_⟩
    simp only [pow_one, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H.tau_sum j) hK.le

theorem path_runs {b} (hn : Runs .nc C n) (hpn : C.Poly n)
    {p : α → Param} {z : α → ℕ → PC d} (hp : RunsR .nc C p)
    (he : ∀ᶠ a in C.l, p a ∈ P.patch ∧ Path P W b (n a) (p a) (z a))
    (hz : RunsR .nc C (fun a => z a (n a)) ∨ RunsR .nc C (fun a => z a 0))
    {i} (hi : Runs .nc C i) (hb : ∀ᶠ a in C.l, i a ≤ n a) :
    RunsR .nc C (fun a => z a (i a)) := by
  obtain ⟨K, h⟩ := H.path_small b
  have hstart : ∃ j, Runs .nc C j ∧ (∀ᶠ a in C.l, j a ≤ n a) ∧
      RunsR .nc C (fun a => z a (j a)) := by
    rcases hz with hz|hz
    · exact ⟨_, hn, .of_forall fun _ => le_rfl, hz⟩
    · exact ⟨_, .const 0, .of_forall fun _ => Nat.zero_le _, hz⟩
  obtain ⟨j, hj, hjb, hz⟩ := hstart
  refine Steps.runs hn hpn (he.mono fun _ ha => h _ _ ha.1 _ ha.2) ?_ hi hb hj hjb hz
  intro _ _ _ ext _ hm hmb _ hv
  exact H.link_runs b hm ((ext.poly hpn).mono (hmb.mono fun _ => Nat.le_of_lt))
    ((hp.lift ext).pair hv) (ext.tendsto.eventually (he.mono fun _ ha => ha.1))

theorem co_path {b j p z} (h : Path P W b j p z) :
    P.co b j (p, z j) = z 0 := by
  induction j with
  | zero => exact H.paint.zero b _
  | succ j ih =>
    rw [H.paint.succ]
    change P.co b j (p, z (j+1) + _) = _
    rw [← h j (Nat.lt_succ_self _)]
    exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem co (b) : DepthNC (P.co b) (P.patch ×ˢ univ) := by
  intro α C n x hn hp hx he
  choose z hz heq using fun a => path_exists P W b (n a) (x a).1 (x a).2
  refine (H.path_runs hn hp hx.fst (he.mono fun a ha => ⟨ha.1, hz a⟩)
    (.inl (hx.snd.congr (.of_forall fun a => (heq a).symm)))
    (.const 0) (.of_forall fun _ => Nat.zero_le _)).congr (.of_forall fun a => ?_)
  simpa only [heq a] using (H.co_path (hz a)).symm

theorem coLeg (b) : DepthNC (P.coLeg b) (P.patch ×ˢ univ) := by
  intro _ _ _ _ hn hp hx he
  simp only [H.paint.coLeg]
  exact H.co b hn hp (hx.fst.pair (hx.snd.add
    (H.leg_runs b hn hp hx (he.mono fun _ ha => ha.1))))
    (he.mono fun _ ha => ⟨ha.1, mem_univ _⟩)

theorem limit (b) : NCOn (P.limit b) (P.patch ×ˢ univ) := by
  obtain ⟨K, hK, h⟩ := spatial (f := fun i => P.co b i - P.limit b) (H.val.co b).rate
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ)<2)
  intro α C x hx he
  apply RunsR.of_approx
  intro m
  let i a := l + (C.n a + 2)^m
  have hi : Runs .nc C i :=
    (Runs.const l).add ((Runs.n.add (.const 2)).pow (.const m) (.const m))
  have hp : C.Poly i := .add (.const _) (.pow (.add .self (.const _)) _)
  refine ⟨_, H.co b hi hp hx he, he.mono fun a ha => ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (h (i a) _ ha.1 (x a).2).norm_le.trans ?_
  have ht := (pow_le_of_le_one (P.τ_pos (i a)).le (P.τ_le_one _) (Nat.ne_zero_of_lt H.pos)).trans
    (H.tau_geometric _)
  refine (mul_le_mul_of_nonneg_left ht hK.le).trans ?_
  have : (2:ℝ) ^ i a = 2 ^ l * C.mag m a := pow_add ..
  rw [this, Ctx.eps]
  est [hl, hK, C.mag_pos m a]

/-! ### Actual columns -/

omit H in
structure Route (P : Plant d) (b : Bool) (j : ℕ) (p : Param) (z : ℕ → PC d) : Prop where
  chain : Trip.Chain b j (P.col b) (P.link b) (fun i => (p, z i))
  par : p ∈ P.patch
  inside : ∀ i ≤ j, z i ∈ P.thinPlus i

theorem route_exists (b j) (p : Param) (v : PC d) :
    ∃ z, z j = v ∧ (p ∈ P.patch → v ∈ P.thinPlus j → Route P b j p z) := by
  obtain ⟨z, hz, h⟩ := backward (fun i y => ((P.link b i).map b).f (p, y)) j v
  refine ⟨z, h, fun hp hv => ⟨?_, hp, ?_⟩⟩
  · refine ⟨⟨_, by rw [Stage.col]⟩, fun i _ => by rw [Stage.col], ?_,
      fun i hi => Prod.ext rfl (hz i hi)⟩
    intro i _
    exact P.join_link b i
  · intro i hi
    induction hi using Nat.decreasingInduction with
    | self => rwa [h]
    | of_succ i hi ih =>
      rw [← hz i hi]
      exact (H.paint.painted.stepLink b i p hp _ ih).1

theorem route_path {b j p z} (h : Route P b j p z) :
    Path P W b j p (fun i => P.units i (z i)) := by
  intro i hi
  have e : ((P.link b i).map b).f (p, z (i+1)) = z i :=
    congrArg Prod.snd (h.chain.path i hi)
  beta_reduce
  rw [← e]
  exact (H.paint.painted.stepLink b i p h.par _ (h.inside _ hi)).2

theorem route_runs {b} (hn : Runs .nc C n) (hp : C.Poly n)
    {p : α → Param} {z : α → ℕ → PC d}
    (hr : ∀ᶠ a in C.l, Route P b (n a) (p a) (z a))
    (hz : RunsR .nc C (fun a => (p a, z a (n a))) ∨ RunsR .nc C (fun a => (p a, z a 0)))
    {i} (hi : Runs .nc C i) (hib : ∀ᶠ a in C.l, i a ≤ n a) :
    RunsR .nc C (fun a => (p a, z a (i a))) := by
  have hparam : RunsR .nc C p := hz.elim (fun h => h.fst) (fun h => h.fst)
  have hu := H.path_runs hn hp hparam (hr.mono fun _ h => ⟨h.par, H.route_path h⟩)
    (Or.imp (fun h => units_runs P hn hp h.snd)
      (fun h => units_runs P (.const 0) (.const 0) h.snd) hz) hi hib
  exact hparam.pair ((depth_runs P hi (hp.mono hib) hu).congr
    (.of_forall fun _ => P.depth_units ..))

theorem seat_runs (b) (hn : Runs .nc C n) (hp : C.Poly n) {x : α → Loc d}
    (hx : RunsR .nc C x)
    (he : ∀ᶠ a in C.l, x a ∈ P.patch ×ˢ P.thinPlus (n a)) :
    Trip.Anchored C (fun a => P.seat b (n a)) x := by
  have hd : ∀ᶠ a in C.l, x a ∈ P.patch ×ˢ P.disk :=
    he.mono fun a h => ⟨h.1, H.val.thin_disk (n a) h.2⟩
  exact ⟨hx, hx.fst.pair (H.fast.chart (some b) hn hp hx hd),
    H.fast.chart_K (some b) hn hp hx hd⟩

theorem col_plus (b) : Trip.FastOn (P.col b) b (fun i => P.patch ×ˢ P.thinPlus i) := by
  intro α C n x hn hp hx he
  choose z hz hr using fun a => H.route_exists b (n a) (x a).1 (x a).2
  have h : ∀ᶠ a in C.l, Route P b (n a) (x a).1 (z a) :=
    he.mono fun a ha => hr a ha.1 ha.2
  let y : α → ℕ → Loc d := fun a i => ((x a).1, z a i)
  have hxy (a) : x a = y a (n a) := Prod.ext rfl (hz a).symm
  have hend : RunsR .nc C (fun a => y a (n a)) ∨ RunsR .nc C (fun a => y a 0) := by
    rcases hx with hx|hx
    · exact .inl (hx.congr (.of_forall hxy))
    · right
      refine hx.congr (h.mono fun a ha => ?_)
      exact (congrArg _ (hxy a)).trans (ha.chain.eval le_rfl)
  suffices hc : Trip.FastChain C b n (fun _ => P.col b) (fun _ => P.link b) y by
    exact hc.total.congr .rfl (.of_forall fun a => (hxy a).symm)
  refine ⟨hn, hp, h.mono (fun _ ha => ha.chain), ?_, ?_, ?_⟩
  · simp only [Stage.col_start]
    exact H.seat_runs b hn hp
      (H.route_runs hn hp h hend hn (.of_forall fun _ => le_rfl))
      (h.mono fun _ ha => ⟨ha.par, ha.inside _ le_rfl⟩)
  · simp only [Stage.col_finish]
    exact H.seat_runs b (.const 0) (.const 0)
      (H.route_runs hn hp h hend (.const 0) (.of_forall fun _ => Nat.zero_le _))
      (h.mono fun _ ha => ⟨ha.par, ha.inside _ (Nat.zero_le _)⟩)
  · intro β D p e i hi hib
    have h' := e.tendsto.eventually h
    exact H.fast.link b hi ((e.poly hp).mono (hib.mono fun _ => Nat.le_of_lt))
      (.inl (H.route_runs (hn.lift e) (e.poly hp) h'
        (Or.imp (fun a => a.lift e) (fun a => a.lift e) hend) hi.succ hib))
      ((h'.and hib).mono fun _ ha =>
        ⟨ha.1.par, H.paint.painted.strip _ (ha.1.inside _ ha.2)⟩)

theorem reach (b) (t) (ht : t ∈ P.legs b) :
    Trip.FastOn (P.reach b t) b (fun i => P.patch ×ˢ (t.word.act '' P.band t i)) := by
  apply Trip.FastOn.concat (A := P.leg b t) _ (H.col_plus b)
  · exact P.join_leg b t
  · rintro i ⟨p, v⟩ ⟨hp, z, hz, hv⟩
    change t.word.act z = v at hv
    subst v
    exact ⟨hp, (H.paint.painted.stepLeg b i t ht p hp z hz).2.1⟩
  · refine (H.leg_fast b ht).mono ?_
    rintro i ⟨p, v⟩ ⟨hp, z, hz, hv⟩
    exact ⟨hp, z, (H.paint.painted.stepLeg b i t ht p hp z hz).1, hv⟩

end Data
end ColumnNC

public theorem fast_plant {d} {P : Plant d} {W k N C}
    (h : P.Valid k N C) (hN : 1 ≤ N) (hw : P.Painting W)
    (hf : Stage.Fast P.toStage) : P.Fast := by
  have H : ColumnNC.Data P W k N C := ⟨h, hN, hw, hf⟩
  exact ⟨hf, H.co, H.coLeg, H.limit,
    fun b => (H.col_plus b).mono fun i _ hx => ⟨hx.1, hw.painted.thin i hx.2⟩,
    H.reach⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
