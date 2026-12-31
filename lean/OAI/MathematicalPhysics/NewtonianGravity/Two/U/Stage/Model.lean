module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Chart
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Properties of coupled Hénon cycles

We develop elementary properties used throughout Ustage:

* transport between phases, cycle iteration
* endpoint equations in both directions (`Dyn.hop_eq_iff`)
* interchange and reversal symmetries, decoupling
* analytic parameter dependence (see `Coeff`)
* canonicity
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

variable {n : ℕ}

/-! ### Transport -/

section
variable {R : Type*} [AddCommGroupWithOne R]

@[simp] theorem sign_false (k : ℕ) : (sign false k : R) = k := rfl
@[simp] theorem sign_true (k : ℕ) : (sign true k : R) = - (k : R) := rfl

@[simp] theorem sign_zero (rev : Bool) : (sign rev 0 : R) = 0 := by
  cases rev
  · exact Nat.cast_zero
  · rw [sign_true, Nat.cast_zero, neg_zero]

theorem sign_add (rev : Bool) (k l : ℕ) : (sign rev (k+l) : R) = sign rev k + sign rev l := by
  cases rev
  · exact Nat.cast_add ..
  · simp only [sign_true, Nat.cast_add, neg_add]

@[simp] theorem sign_not (rev : Bool) (k : ℕ) : (sign (!rev) k : R) = -sign rev k := by
  cases rev
  · rfl
  · exact (neg_neg (k : R)).symm

end

@[simp] theorem sign_n (rev : Bool) : (sign rev n : ZMod n) = 0 := by
  cases rev
  · exact ZMod.natCast_self n
  · rw [sign_true, ZMod.natCast_self, neg_zero]

namespace Dyn

variable (D : Dyn n) (rev : Bool) (i : ZMod n)

@[simp] theorem hop_false : D.hop false i = D.step i := rfl
@[simp] theorem hop_true : D.hop true i = (D.step (i-1)).symm := rfl

theorem symm_hop : (D.hop rev i).symm = D.hop (!rev) (i + sign rev 1) := by
  cases rev
  · rw [Bool.not_false, hop_false, hop_true, sign_false, Nat.cast_one, add_sub_cancel_right]
  · rw [Bool.not_true, hop_true, Equiv.symm_symm, hop_false, sign_true, Nat.cast_one,
      sub_eq_add_neg]

@[simp] theorem walk_zero : D.walk rev i 0 = Equiv.refl _ := rfl

theorem walk_succ (k : ℕ) : D.walk rev i (k+1) =
    (D.walk rev i k).trans (D.hop rev (i + sign rev k)) := rfl

@[simp] theorem walk_one : D.walk rev i 1 = D.hop rev i := by
  rw [walk_succ, sign_zero, add_zero, walk_zero, Equiv.refl_trans]

theorem walk_add (k l : ℕ) :
    D.walk rev i (k+l) = (D.walk rev i k).trans (D.walk rev (i + sign rev k) l) := by
  induction l with
  | zero => rw [Nat.add_zero, walk_zero, Equiv.trans_refl]
  | succ l ih =>
    rw [← Nat.add_assoc, walk_succ, ih, sign_add, ← add_assoc, walk_succ, Equiv.trans_assoc]

theorem walk_succ' (k : ℕ) :
    D.walk rev i (k+1) = (D.hop rev i).trans (D.walk rev (i + sign rev 1) k) := by
  rw [Nat.add_comm, walk_add, walk_one]

theorem symm_walk (k : ℕ) :
    (D.walk rev i k).symm = D.walk (!rev) (i + sign rev k) k := by
  induction k with
  | zero =>
    rw [walk_zero, walk_zero]
    rfl
  | succ k ih =>
    rw [walk_succ, walk_succ', Equiv.symm_trans, ih, symm_hop, sign_add, ← add_assoc,
      sign_not, add_neg_cancel_right]

theorem walk_mul (k : ℕ) : ⇑(D.walk rev i (n*k)) = (D.walk rev i n)^[k] := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Function.iterate_zero, walk_zero]
    rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, walk_add, sign_n, add_zero, Equiv.coe_trans,
      Function.iterate_succ, ih]

theorem full_rev : D.full.symm = D.walk true 0 n := by
  rw [full, symm_walk, sign_n, add_zero, Bool.not_false]

@[simp] theorem enter_zero : D.enter 0 = Equiv.refl _ := by
  rw [enter, ZMod.val_zero, walk_zero]
  rfl

/-- Conjugacy for any cut phase and either time direction. -/
theorem enter_walk [NeZero n] :
    Function.Semiconj (D.enter i) (D.walk rev i n) (D.walk rev 0 n) := by
  have h : Function.Semiconj (D.enter i) (D.walk false i n) (D.walk false 0 n) := by
    intro z
    let w := D.walk false 0 i.val
    obtain ⟨y, rfl⟩ := w.surjective z
    change w.symm _ = D.walk false 0 n (w.symm (w y))
    rw [w.symm_apply_apply, w.symm_apply_eq]
    have e := congrArg (fun k => D.walk false 0 k y) (Nat.add_comm i.val n)
    rw [walk_add, walk_add, sign_n, sign_false, ZMod.natCast_zmod_val,
      zero_add, add_zero, Equiv.trans_apply, Equiv.trans_apply] at e
    exact e
  cases rev
  · exact h
  · have s (j) : D.walk true j n = (D.walk false j n).symm := by
      rw [symm_walk, sign_n, add_zero, Bool.not_false]
    rw [s, s]
    exact h.inverses_right (Equiv.apply_symm_apply _) (Equiv.symm_apply_apply _)

end Dyn

/-! ### Endpoint equations -/

/-- Multiply by the sign of the time direction. -/
def side {E : Type*} [Neg E] (rev : Bool) (x : E) : E :=
  if rev then -x else x

section
variable {E : Type*}

@[simp] theorem side_false [Neg E] (x : E) : side false x = x := rfl
@[simp] theorem side_true [Neg E] (x : E) : side true x = -x := rfl

variable [AddCommGroup E]

@[simp] theorem side_not (rev : Bool) (x : E) : side (!rev) x = -side rev x := by
  cases rev
  · rfl
  · exact (neg_neg x).symm

@[simp] theorem side_side (rev : Bool) (x : E) : side rev (side rev x) = x := by
  cases rev
  · rfl
  · exact neg_neg x

theorem side_add (rev : Bool) (x y : E) : side rev (x+y) = side rev x + side rev y := by
  cases rev
  · rfl
  · exact neg_add x y

theorem side_sub (rev : Bool) (x y : E) : side rev (x-y) = side rev x - side rev y := by
  cases rev
  · rfl
  · rw [side_true, side_true, side_true, neg_sub, neg_sub_neg]

theorem side_smul [Module ℝ E] (rev : Bool) (a : ℝ) (x : E) :
    side rev (a • x) = a • side rev x := by
  cases rev
  · rfl
  · exact (smul_neg a x).symm

end

theorem orient_apply (rev : Bool) (z : P4) : orient rev z = (z.1, side rev z.2) := by
  cases rev <;> rfl

namespace Dyn

variable (D : Dyn n) (rev : Bool) (i : ZMod n)

theorem arrive_apply (z : P4) :
    D.arrive rev i z = (z.1, side rev z.2 + D.half i z.1) := by
  rw [arrive, Equiv.trans_apply, orient_apply]
  rfl

theorem turn_apply (z : P4) :
    D.turn i z = ((D.mix i).symm z.2, -D.mixT i z.1) := rfl

/-- The step is the canonical relation of the site-half + link + site-half action. -/
theorem step_eq_iff (z w : P4) :
    D.step i z = w ↔
      z.2 = D.half i z.1 + D.mix i w.1 ∧
      -w.2 = D.half (i+1) w.1 + D.mixT i z.1 := by
  rw [step_def, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq,
    kick_symm_apply, turn_apply, kick_apply, Prod.mk.injEq, Equiv.symm_apply_eq]
  refine and_congr sub_eq_iff_eq_add' ?_
  rw [neg_eq_iff_add_eq_zero, neg_eq_iff_add_eq_zero, add_comm, add_assoc]

/-- Mixed derivative used with either endpoint first. -/
def edgeMix : Q ≃ Q :=
  if rev then D.mixT (i-1) else D.mix i

@[simp] theorem edgeMix_false : D.edgeMix false i = D.mix i := rfl
@[simp] theorem edgeMix_true : D.edgeMix true i = D.mixT (i-1) := rfl

theorem hop_eq_iff (z w : P4) :
    D.hop rev i z = w ↔
      side rev z.2 = D.half i z.1 + D.edgeMix rev i w.1 ∧
      side (!rev) w.2 = D.half (i + sign rev 1) w.1 + D.edgeMix (!rev) (i + sign rev 1) z.1 := by
  cases rev
  · rw [hop_false, Bool.not_false, side_false, side_true, edgeMix_false, edgeMix_true,
      sign_false, Nat.cast_one, add_sub_cancel_right, step_eq_iff]
  · rw [hop_true, Equiv.symm_apply_eq, eq_comm, step_eq_iff, sub_add_cancel, and_comm,
      Bool.not_true, side_true, side_false, edgeMix_true, edgeMix_false, sign_true, Nat.cast_one,
      ← sub_eq_add_neg]

theorem mix_of_zero (h : D.b = 0) (x : Q) :
    D.mix i x = D.wt i • x := by
  refine ext₂ rfl ?_
  change D.wt i * x 1 + D.b * x 0 = D.wt i * x 1
  rw [h, zero_mul, add_zero]

end Dyn

/-! ### Interchange -/

theorem swapPhase_apply (z : P4) : swapPhase z = (swap z.1, swap z.2) := rfl

theorem swap_add (x y : Q) : swap (x+y) = swap x + swap y := ext₂ rfl rfl
theorem swap_sub (x y : Q) : swap (x-y) = swap x - swap y := ext₂ rfl rfl
theorem swap_neg (x : Q) : swap (-x) = -swap x := ext₂ rfl rfl
theorem swap_smul (a : ℝ) (x : Q) : swap (a • x) = a • swap x := ext₂ rfl rfl

theorem swap_side (rev : Bool) (x : Q) :
    swap (side rev x) = side rev (swap x) := by
  cases rev
  · rfl
  · exact swap_neg x

theorem swap_diag (a : ℝ) : swap (diag a) = diag a := ext₂ rfl rfl
theorem swap_sqs (x : Q) : swap (sqs x) = sqs (swap x) := ext₂ rfl rfl

@[simp] theorem edge_false (i : ZMod n) : edge false i = i := rfl
@[simp] theorem edge_true (i : ZMod n) : edge true i = i-1 := rfl

theorem edge_next (rev : Bool) (i : ZMod n) :
    edge (!rev) (i + sign rev 1) = edge rev i := by
  cases rev
  · rw [Bool.not_false, edge_true, edge_false, sign_false, Nat.cast_one, add_sub_cancel_right]
  · rw [Bool.not_true, edge_false, edge_true, sign_true, Nat.cast_one, ← sub_eq_add_neg]

namespace Dyn

variable (D : Dyn n) (rev : Bool) (i : ZMod n)

theorem mixT_apply (x : Q) : D.mixT i x = swap (D.mix i (swap x)) := rfl

theorem mixT_of_zero (h : D.b = 0) (x : Q) :
    D.mixT i x = D.wt i • x := by
  rw [mixT_apply, mix_of_zero D i h, swap_smul, swap_swap]

theorem edgeMix_of_zero (h : D.b = 0) (x : Q) :
    D.edgeMix rev i x = D.wt (edge rev i) • x := by
  cases rev
  · exact D.mix_of_zero i h x
  · exact D.mixT_of_zero _ h x

theorem grad_swap (x : Q) :
    D.grad i (swap x) = swap (D.grad i x) := by
  simp only [grad, swap_add, swap_smul, swap_sub, swap_diag, swap_sqs]

theorem half_swap (x : Q) :
    D.half i (swap x) = swap (D.half i x) := by
  rw [half, grad_swap, half, swap_smul]

theorem hop_eq_iff' (h : D.b = 0) (z w : P4) :
    D.hop rev i z = w ↔
      side rev z.2 = D.half i z.1 + D.wt (edge rev i) • w.1 ∧
      side (!rev) w.2 = D.half (i + sign rev 1) w.1 + D.wt (edge rev i) • z.1 := by
  rw [hop_eq_iff, D.edgeMix_of_zero _ _ h, D.edgeMix_of_zero _ _ h, edge_next]

private theorem swap_aux (t : ℝ) (z w : P4)
    (h : side rev z.2 = D.half i z.1 + t • w.1) :
    side rev (swapPhase z).2 = D.half i (swapPhase z).1 + t • (swapPhase w).1 := by
  simp only [swapPhase_apply, half_swap, ← swap_side, h, swap_add, swap_smul]

theorem hop_swap (h : D.b = 0) (z : P4) :
    D.hop rev i (swapPhase z) = swapPhase (D.hop rev i z) := by
  have hs := D.hop_eq_iff' rev i h
  have h₀ := (hs z _).mp rfl
  exact (hs _ _).mpr ⟨D.swap_aux _ _ _ _ _ h₀.1, D.swap_aux _ _ _ _ _ h₀.2⟩

theorem walk_swap (h : D.b = 0) (k : ℕ) (z : P4) :
    D.walk rev i k (swapPhase z) = swapPhase (D.walk rev i k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ, Equiv.trans_apply, Equiv.trans_apply, ih, D.hop_swap _ _ h]

theorem full_swap (h : D.b = 0) (z : P4) : D.full (swapPhase z) = swapPhase (D.full z) :=
  D.walk_swap false 0 h n z

theorem enter_swap (h : D.b = 0) (z : P4) :
    D.enter i (swapPhase z) = swapPhase (D.enter i z) := by
  rw [enter, symm_walk]
  exact D.walk_swap _ _ h _ z

end Dyn

/-! ### Reversal for single-station cycles -/

/-- Time reversal with interchange. -/
def revPhase : P4 ≃ P4 := swapPhase.trans (orient true)

theorem revPhase_apply (z : P4) : revPhase z = (swap z.1, -swap z.2) := rfl

namespace Dyn

variable (D : Dyn 1)

private theorem full_eq_iff (z w : P4) :
    D.full z = w ↔
      z.2 = D.half 0 z.1 + D.mix 0 w.1 ∧
      -w.2 = D.half 0 w.1 + D.mixT 0 z.1 := by
  rw [full, walk_one, hop_false, step_eq_iff, show (0 : ZMod 1) + 1 = 0 from Subsingleton.elim _ _]

theorem full_reversible : Function.Semiconj revPhase D.full D.full.symm := by
  intro z
  generalize h : D.full z = w
  rw [full_eq_iff] at h
  rw [eq_comm, Equiv.symm_apply_eq, eq_comm, full_eq_iff, revPhase_apply, revPhase_apply]
  change -swap w.2 = D.half 0 (swap w.1) + D.mix 0 (swap z.1) ∧
    - -swap z.2 = D.half 0 (swap z.1) + D.mixT 0 (swap w.1)
  constructor
  · rw [half_swap, ← swap_neg, h.2, swap_add, mixT_apply, swap_swap]
  · rw [half_swap, neg_neg, h.1, swap_add, mixT_apply, swap_swap]

end Dyn

/-! ### Decoupling -/

/-- Combine the first factor of the first argument with the second factor of the second. -/
def zipQ (x y : Q) : Q := !₂[x 0, y 1]

def zip (z w : P4) : P4 := (zipQ z.1 w.1, zipQ z.2 w.2)

namespace Dyn

variable (D : Dyn n) (rev : Bool) (i : ZMod n)
variable (hb : D.b = 0) (hc : D.c = 0)

include hb hc

theorem half_zip (x y : Q) :
    D.half i (zipQ x y) = zipQ (D.half i x) (D.half i y) := by
  simp only [half, grad, hb, hc, zero_smul, add_zero]
  exact ext₂ rfl rfl

private theorem zip_aux {t : ℝ} {z w z' w' : P4}
    (h : side rev z.2 = D.half i z.1 + t • w.1)
    (h' : side rev z'.2 = D.half i z'.1 + t • w'.1) :
    side rev (zip z z').2 = D.half i (zip z z').1 + t • (zip w w').1 := by
  have s : side rev (zip z z').2 = zipQ (side rev z.2) (side rev z'.2) := by
    cases rev <;> exact ext₂ rfl rfl
  rw [s, h, h']
  simp only [zip, D.half_zip i hb hc]
  exact ext₂ rfl rfl

theorem hop_zip (z z' : P4) :
    D.hop rev i (zip z z') = zip (D.hop rev i z) (D.hop rev i z') := by
  have s := D.hop_eq_iff' rev i hb
  have h := (s z _).mp rfl
  have h' := (s z' _).mp rfl
  exact (s _ _).mpr ⟨D.zip_aux _ _ hb hc h.1 h'.1, D.zip_aux _ _ hb hc h.2 h'.2⟩

theorem walk_zip (k : ℕ) (z z' : P4) :
    D.walk rev i k (zip z z') = zip (D.walk rev i k z) (D.walk rev i k z') := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [walk_succ, Equiv.trans_apply, ih, D.hop_zip _ _ hb hc]

end Dyn

/-! ### Analytic families -/

open Filter
open scoped Topology ContDiff

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- An analytic family of systems with nonzero link weights. -/
structure Coeff (D : S → Dyn n) (s : S) : Prop where
  good : (D s).Good
  A (i) : ContDiffAt ℝ ω (fun s => (D s).A i) s
  t (i) : ContDiffAt ℝ ω (fun s => (D s).t i) s
  c : ContDiffAt ℝ ω (fun s => (D s).c) s
  b : ContDiffAt ℝ ω (fun s => (D s).b) s

namespace Coeff
variable {D : S → Dyn n} {s : S}

theorem comp {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : T → S} {t : T} (h : Coeff D (f t)) (hf : ContDiffAt ℝ ω f t) :
    Coeff (fun x => D (f x)) t where
  good := h.good
  A i := (h.A i).comp _ hf
  t i := (h.t i).comp _ hf
  c := h.c.comp _ hf
  b := h.b.comp _ hf

variable (h : Coeff D s)
include h

private theorem ne (i) : ∀ᶠ x in 𝓝 s, (D x).t i ≠ 0 :=
  (h.t i).continuousAt.eventually_ne (h.good i)

theorem eventually [NeZero n] : ∀ᶠ x in 𝓝 s, Coeff D x := by
  have u : (ω : ℕ∞ω) ≠ ∞ := WithTop.top_ne_coe
  filter_upwards [eventually_all.mpr h.ne, eventually_all.mpr fun i => (h.A i).eventually u,
    eventually_all.mpr fun i => (h.t i).eventually u, h.c.eventually u, h.b.eventually u]
  exact fun _ h₁ h₂ h₃ h₄ h₅ => ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem wt (i) : ContDiffAt ℝ ω (fun s => (D s).wt i) s :=
  (h.t i).congr_of_eventuallyEq <| (h.ne i).mono fun _ ht => ite_eq_right ht

end Coeff

section
variable {k : ℕ∞ω} {s : S} {f : S → Q}

theorem cdQ_iff : ContDiffAt ℝ k f s ↔
    ∀ i : Fin 2, ContDiffAt ℝ k (fun s => f s i) s :=
  contDiffAt_piLp 2

theorem cdQ (h₀ : ContDiffAt ℝ k (fun s => f s 0) s) (h₁ : ContDiffAt ℝ k (fun s => f s 1) s) :
    ContDiffAt ℝ k f s :=
  cdQ_iff.mpr (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

theorem cdQ_swap (hf : ContDiffAt ℝ k f s) :
    ContDiffAt ℝ k (fun s => swap (f s)) s :=
  cdQ (cdQ_iff.mp hf 1) (cdQ_iff.mp hf 0)

theorem cdQ_sqs (hf : ContDiffAt ℝ k f s) :
    ContDiffAt ℝ k (fun s => sqs (f s)) s :=
  cdQ_iff.mpr fun i => (cdQ_iff.mp hf i).pow 2

theorem cdQ_diag {a : S → ℝ} (ha : ContDiffAt ℝ k a s) :
    ContDiffAt ℝ k (fun s => diag (a s)) s :=
  cdQ_iff.mpr fun _ => ha

private theorem cdQ_half {D : S → Dyn n} {i : ZMod n}
    (ha : ContDiffAt ℝ k (fun s => (D s).A i) s)
    (hc : ContDiffAt ℝ k (fun s => (D s).c) s)
    (hb : ContDiffAt ℝ k (fun s => (D s).b) s)
    (hf : ContDiffAt ℝ k f s) :
    ContDiffAt ℝ k (fun s => (D s).half i (f s)) s := by
  have hs := cdQ_swap hf
  exact (contDiffAt_const (c := (1/2 : ℝ))).smul ((((cdQ_sqs hf).sub (cdQ_diag ha)).add
    (hc.smul (hf.sub hs))).add (hb.smul hs))

end

namespace Coeff

variable {D : S → Dyn n} {s : S} (h : Coeff D s) (rev : Bool) (i : ZMod n) (k : ℕ)
include h

section
variable {x : S → Q} (hx : ContDiffAt ℝ ω x s)
include hx

theorem half : ContDiffAt ℝ ω (fun s => (D s).half i (x s)) s :=
  cdQ_half (h.A i) h.c h.b hx

theorem mix : ContDiffAt ℝ ω (fun s => (D s).mix i (x s)) s := by
  have f := cdQ_iff.mp hx
  have w := h.wt i
  exact cdQ (w.mul (f 0)) ((w.mul (f 1)).add (h.b.mul (f 0)))

theorem mix_inv : ContDiffAt ℝ ω (fun s => ((D s).mix i).symm (x s)) s := by
  have f := cdQ_iff.mp hx
  have w := (h.wt i).inv ((D s).wt_ne i)
  have y := w.mul (f 0)
  exact cdQ y (w.mul ((f 1).sub (h.b.mul y)))

end

variable {z : S → P4} (hz : ContDiffAt ℝ ω z s)
include hz

theorem turn : ContDiffAt ℝ ω (fun s => (D s).turn i (z s)) s :=
  (h.mix_inv i hz.snd).prodMk (cdQ_swap (h.mix i (cdQ_swap hz.fst))).neg

theorem turn_inv : ContDiffAt ℝ ω (fun s => ((D s).turn i).symm (z s)) s :=
  (cdQ_swap (h.mix_inv i (cdQ_swap hz.snd.neg))).prodMk (h.mix i hz.fst)

private theorem push : ContDiffAt ℝ ω (fun s => kick ((D s).half i) (z s)) s :=
  hz.fst.prodMk (hz.snd.add (h.half i hz.fst))

private theorem pull : ContDiffAt ℝ ω (fun s => (kick ((D s).half i)).symm (z s)) s :=
  hz.fst.prodMk (hz.snd.sub (h.half i hz.fst))

theorem arrive : ContDiffAt ℝ ω (fun s => (D s).arrive rev i (z s)) s := by
  simp only [Dyn.arrive, Equiv.trans_apply]
  apply h.push
  cases rev
  · exact hz
  · exact hz.fst.prodMk hz.snd.neg

theorem hop : ContDiffAt ℝ ω (fun s => (D s).hop rev i (z s)) s := by
  cases rev
  · simp only [Dyn.hop_false, Dyn.step_def, Equiv.trans_apply]
    exact h.pull _ (h.turn _ (h.pull _ hz))
  · simp only [Dyn.hop_true, Dyn.step_def, Equiv.symm_trans_apply, Equiv.symm_symm]
    exact h.push _ (h.turn_inv _ (h.push _ hz))

theorem walk : ContDiffAt ℝ ω (fun s => (D s).walk rev i k (z s)) s := by
  induction k with
  | zero => exact hz
  | succ _ ih =>
    simp only [Dyn.walk_succ, Equiv.trans_apply]
    exact h.hop _ _ ih

theorem full : ContDiffAt ℝ ω (fun s => (D s).full (z s)) s :=
  h.walk false 0 n hz

theorem full_inv : ContDiffAt ℝ ω (fun s => (D s).full.symm (z s)) s := by
  simp only [Dyn.full_rev]
  exact h.walk true 0 n hz

theorem enter : ContDiffAt ℝ ω (fun s => (D s).enter i (z s)) s := by
  simp only [Dyn.enter, Dyn.symm_walk]
  exact h.walk _ _ _ hz

theorem enter_inv : ContDiffAt ℝ ω (fun s => ((D s).enter i).symm (z s)) s :=
  h.walk false 0 i.val hz

end Coeff

namespace Mode

variable (m : Mode) (a : ℝ)

@[simp] theorem A_base (i : ZMod n) : (m.dyn (base n a)).A i = a := rfl

@[simp] theorem t_base (i : ZMod n) : (m.dyn (base n a)).t i = 1 := by
  simp only [dyn, base, ite_self]

@[simp] theorem c_base : (m.dyn (base n a)).c = 0 := by simp only [dyn, base, ite_self]

@[simp] theorem b_base : (m.dyn (base n a)).b = 0 := by simp only [dyn, base, ite_self]

theorem good_base : (m.dyn (base n a)).Good := by
  intro i
  rw [t_base]
  exact one_ne_zero

theorem coeff [NeZero n] {p : Par n} (hp : (m.dyn p).Good) :
    Coeff m.dyn p := by
  have hid := contDiffAt_id (𝕜 := ℝ) (n := ω) (x := p)
  refine ⟨hp, fun _ => contDiffAt_pi.mp hid.fst.fst _, ?_, ?_, ?_⟩
  · intro i
    simp only [dyn]
    split
    · exact contDiffAt_const
    · exact contDiffAt_pi.mp hid.fst.snd i
  · simp only [dyn]
    split
    · exact contDiffAt_const
    · exact hid.snd
  · simp only [dyn]
    split
    · exact hid.snd
    · exact contDiffAt_const

theorem coeff_base [NeZero n] : Coeff m.dyn (base n a) :=
  m.coeff (m.good_base a)

end Mode

/-! ### Canonicity -/

open Symp
open scoped RealInnerProductSpace

theorem innerQ (x y : Q) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]

theorem inner_swap (x y : Q) : ⟪swap x, y⟫ = ⟪x, swap y⟫ := by
  rw [innerQ, innerQ]
  exact add_comm ..

def swapL : Q →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := swap, map_add' := swap_add, map_smul' := swap_smul }

theorem swapL_apply (x : Q) : swapL x = swap x := rfl

private theorem one : (ω : ℕ∞ω) ≠ 0 := WithTop.top_ne_coe

theorem diff_sqs (x : Q) : DifferentiableAt ℝ sqs x :=
  (cdQ_sqs contDiffAt_id).differentiableAt one

theorem fderiv_sqs (x u : Q) (i : Fin 2) :
    fderiv ℝ sqs x u i = 2 * x i * u i := by
  let p : Q →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := p.hasFDerivAt.comp x (diff_sqs x).hasFDerivAt
  have h' := p.hasFDerivAt (x := x) |>.pow 2
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at h'
  exact DFunLike.congr_fun (h.unique h') u

theorem inner_d_sqs (x u v : Q) :
    ⟪fderiv ℝ sqs x u, v⟫ = ⟪u, fderiv ℝ sqs x v⟫ := by
  have e (a b c : ℝ) : a * b * c = b * (a * c) := by rw [mul_comm a b, mul_assoc]
  simp only [innerQ, fderiv_sqs]
  exact congrArg₂ (· + ·) (e ..) (e ..)

namespace Dyn

variable (D : Dyn n) (i : ZMod n)

theorem fderiv_half (x u : Q) :
    fderiv ℝ (D.half i) x u = (1/2 : ℝ) •
      (fderiv ℝ sqs x u + D.c • (u - swap u) + D.b • swap u) := by
  have h₁ := (diff_sqs x).hasFDerivAt.sub_const (diag (D.A i))
  have hs := swapL.hasFDerivAt (x := x)
  have h₂ := ((hasFDerivAt_id x).sub hs).const_smul D.c
  have h := ((h₁.add h₂).add (hs.const_smul D.b)).const_smul (1/2 : ℝ)
  exact DFunLike.congr_fun h.fderiv u

theorem half_symm (x u v : Q) : ⟪fderiv ℝ (D.half i) x u, v⟫ = ⟪u, fderiv ℝ (D.half i) x v⟫ := by
  simp only [fderiv_half, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_d_sqs, inner_swap]

theorem inner_mixT (x y : Q) : ⟪x, D.mixT i y⟫ = ⟪D.mix i x, y⟫ := by
  have e (t b x₀ x₁ y₀ y₁ : ℝ) :
      x₀ * (t * y₀ + b * y₁) + x₁ * (t * y₁) =
        t * x₀ * y₀ + (t * x₁ + b * x₀) * y₁ := by ring
  rw [innerQ, innerQ]
  exact e ..

theorem turn_preserves (x y : P4) :
    canon Q (D.turn i x) (D.turn i y) = canon Q x y := by
  simp only [canon_apply, turn_apply, inner_neg_right, inner_mixT,
    Equiv.apply_symm_apply, neg_sub_neg]
  rw [real_inner_comm x.1, real_inner_comm y.1]

end Dyn

theorem fderiv_kick {f : Q → Q} {x : P4} (h : DifferentiableAt ℝ f x.1) (u : P4) :
    fderiv ℝ (kick f) x u = (u.1, u.2 + fderiv ℝ f x.1 u.1) := by
  have h₁ := h.hasFDerivAt.comp x hasFDerivAt_fst
  have h₂ := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h₁)
  exact DFunLike.congr_fun h₂.fderiv u

theorem kick_isChart {f : Q → Q}
    (hf : ContDiff ℝ ω f)
    (hs : ∀ x u v, ⟪fderiv ℝ f x u, v⟫ = ⟪u, fderiv ℝ f x v⟫) :
    IsChart (canon Q) (canon Q) (kick f) 1 where
  ne := one_ne_zero
  analytic := contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))
  preserves x := by
    rw [one_smul]
    intro u v
    rw [fderiv_kick (hf.differentiable one _), fderiv_kick (hf.differentiable one _)]
    simp only [canon_apply, inner_add_right]
    rw [← hs, real_inner_comm v.1, add_sub_add_right_eq_sub]

/-- Chart criterion for putative linear maps: linearity is automatic from
preservation of the form on pairs and bijectivity. -/
theorem isChart_of_pairs {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {Ω : Bil E} {σ : Bil F} (hs : IsSymp σ) {c : E ≃ F} {a : ℝ}
    (ha : a ≠ 0) (h : ∀ x y, σ (c x) (c y) = a * Ω x y) :
    IsChart Ω σ c a := by
  have ext (x y : F) (hxy : ∀ z, σ x (c z) = σ y (c z)) : x = y :=
    hs.injective (ContinuousLinearMap.ext fun w => by
      obtain ⟨z, rfl⟩ := c.surjective w
      exact hxy z)
  let L : E →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun := c
      map_add' := by
        intro x y
        refine ext _ _ fun z => ?_
        rw [map_add σ, add_apply, h, h, h, map_add Ω, add_apply, mul_add]
      map_smul' := by
        intro t x
        refine ext _ _ fun z => ?_
        rw [RingHom.id_apply, map_smul σ, smul_apply, h, map_smul Ω, smul_apply, h,
          smul_eq_mul, smul_eq_mul]
        exact mul_left_comm .. }
  refine ⟨ha, L.contDiff, fun x => ?_⟩
  change Preserves _ _ (fderiv ℝ L x)
  rw [L.hasFDerivAt.fderiv]
  exact h

abbrev Canonical (c : P4 ≃ P4) : Prop :=
  IsChart (canon Q) (canon Q) c 1

theorem orient_isChart (rev : Bool) :
    IsChart (canon Q) (canon Q) (orient rev) (side rev 1) := by
  cases rev
  · exact IsChart.refl _
  · refine isChart_of_pairs (isSymp_canon _) (neg_ne_zero.mpr one_ne_zero) fun x y => ?_
    simp only [canon_apply, orient_apply, side_true, inner_neg_right, neg_one_mul, neg_sub,
      neg_sub_neg]

theorem swapPhase_isChart : Canonical swapPhase :=
  isChart_of_pairs (isSymp_canon _) one_ne_zero fun x y => by
    simp only [canon_apply, swapPhase_apply, inner_swap, swap_swap, one_mul]

theorem revPhase_isChart :
    IsChart (canon Q) (canon Q) revPhase (-1) :=
  swapPhase_isChart.one_trans (orient_isChart true)

namespace Dyn

variable (D : Dyn n) (rev : Bool) (i : ZMod n)

theorem half_isChart : Canonical (kick (D.half i)) :=
  kick_isChart (contDiff_iff_contDiffAt.mpr fun _ =>
    cdQ_half (D := fun _ => D) contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id)
    (D.half_symm i)

theorem arrive_isChart : IsChart (canon Q) (canon Q) (D.arrive rev i) (side rev 1) :=
  (orient_isChart rev).trans_one (D.half_isChart i)

theorem turn_isChart : Canonical (D.turn i) :=
  isChart_of_pairs (isSymp_canon _) one_ne_zero fun x y => by
    rw [one_mul]
    exact D.turn_preserves i x y

theorem step_isChart : Canonical (D.step i) := by
  rw [step_def]
  have hk j := (D.half_isChart j).symm_one (isSymp_canon _)
  exact ((hk i).one_trans (D.turn_isChart i)).one_trans (hk _)

theorem hop_isChart : Canonical (D.hop rev i) := by
  cases rev
  · exact D.step_isChart _
  · exact (D.step_isChart _).symm_one (isSymp_canon _)

theorem walk_isChart (k : ℕ) : Canonical (D.walk rev i k) := by
  induction k with
  | zero => exact IsChart.refl _
  | succ _ ih =>
    rw [walk_succ]
    exact ih.one_trans (D.hop_isChart _ _)

theorem full_isChart : Canonical D.full := D.walk_isChart _ _ _

theorem enter_isChart : Canonical (D.enter i) :=
  (D.walk_isChart _ _ _).symm_one (isSymp_canon _)

end Dyn

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
