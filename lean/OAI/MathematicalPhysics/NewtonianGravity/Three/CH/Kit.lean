module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Group
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SK.SKSpec
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Scheduling in a nilpotent algebra (§CH)

We solve the pulse scheduling problem one layer at a time. To adjust a layer
we can append pulses in that layer and count them additively — even though
their exact action is conjugated by the drift at their epoch.
Both pulse signs are available and by dilation a pulse of degree d can be
scaled by u^d. The solution can be taken **polynomial** over ℚ, using finite
differences of d-th powers.

No effective bounds on sizes of polynomials or numbers of pulses are needed.
The polynomials are chosen *before* the runtime scale, so even high powers of
epoch parameters will not be too large.

The second half specializes to a `Kit` of fixed templates,
using the table of positive words from CHwords.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open BCH

variable {α ι : Type*}

/-- Instruction selecting a signed pulse and parameter-dependent dilation. -/
structure Shot (α ι : Type*) where
  index : ι
  neg : Bool
  u : α → ℚ

namespace Shot

def Valid (A : Subalgebra ℚ (α → ℚ)) (s : Shot α ι) : Prop :=
  s.u ∈ A ∧ 1 ≤ s.u

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  (D : L) (d : ι → ℕ) (v : ι → L)

def scale (s : Shot α ι) : α → ℚ :=
  if s.neg then -(s.u ^ d s.index) else s.u ^ d s.index

def effect (s : Shot α ι) (x : α) (e : ℚ) : G L :=
  exp (-e • D) * exp (s.scale d x • v s.index) * exp (e • D)

/-- Fire in the given order, advancing the epoch by `b` per step. -/
def run (x : α) (b : ℚ) : List (Shot α ι) → ℚ → G L
  | [], _ => 1
  | s :: w, e => run x b w (e + b) * effect D d v s x e

end Shot

/-- Relations hold through pointwise BCH truncation. -/
theorem trunc_pointwise {L R : Type*}
    [AddCommMonoid L] [Bracket L L] [SMul ℚ L]
    [AddCommMonoid R] [Bracket R R] [SMul ℚ R]
    (P : (α → L) → R → Prop)
    (z : P 0 0)
    (add : ∀ {f g x y}, P f x → P g y → P (f + g) (x + y))
    (lie : ∀ {f g x y}, P f x → P g y → P (fun i => ⁅f i, g i⁆) ⁅x, y⁆)
    (smul : ∀ (q : ℚ) {f x}, P f x → P (q • f) (q • x))
    (k : ℕ) {f g x y} (a : P f x) (b : P g y) :
    P (fun i => trunc k [f i, g i]) (trunc k [x, y]) := by
  let : Bracket (α → L) (α → L) := ⟨fun u v i => ⁅u i, v i⁆⟩
  have e : trunc k [f, g] = fun i => trunc k [f i, g i] := by
    funext i
    exact trunc_rel (fun (p : α → L) x => p i = x) rfl
      (by rintro _ _ _ _ rfl rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl)
      (by rintro _ _ _ rfl; rfl) k (x := ![f, g]) (x' := ![f i, g i])
      (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [← e]
  exact trunc_rel P z add lie smul k (x := ![f, g]) (x' := ![x, y])
    (Fin.forall_fin_two.mpr ⟨a, b⟩)

variable {L : Type*}

section Form
variable [AddCommGroup L] [Module ℚ L]

/-- Vector-valued polynomial (or other chosen algebra of functions). -/
inductive Form (A : Subalgebra ℚ (α → ℚ)) : (α → L) → Prop
  | term {r} (hr : r ∈ A) (z : L) : Form A (fun x => r x • z)
  | add {f g} (hf : Form A f) (hg : Form A g) : Form A (fun x => f x + g x)

variable {A : Subalgebra ℚ (α → ℚ)} {f g : α → L}

theorem Form.const (z : L) : Form A (fun _ => z) := by
  simpa only [Pi.one_apply, one_smul] using term (one_mem A) z

theorem Form.neg (hf : Form A f) : Form A (fun x => -f x) := by
  induction hf with
  | term hr z => simpa only [smul_neg] using term hr (-z)
  | add _ _ a b => simp only [neg_add]; exact a.add b

theorem Form.sub (hf : Form A f) (hg : Form A g) : Form A (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem Form.smul (hf : Form A f) {r} (hr : r ∈ A) : Form A (fun x => r x • f x) := by
  induction hf with
  | term hs z =>
    simp only [smul_smul]
    exact term (mul_mem hr hs) z
  | add _ _ a b => simp only [smul_add]; exact a.add b

theorem Form.sum {w : ι → α → L} (s : Finset ι) (h : ∀ i, Form A (w i)) :
    Form A (fun x => ∑ i ∈ s, w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

/-- If valued in a span, expand using just the generators. -/
theorem Form.by_span (hf : Form A f)
    (S : Set L) (hs : ∀ x, f x ∈ Submodule.span ℚ S)
    (P : (α → L) → Prop) (zero : P (fun _ => 0))
    (add : ∀ f g, P f → P g → P (fun x => f x + g x))
    (term : ∀ z ∈ S, ∀ r ∈ A, P (fun x => r x • z)) :
    P f := by
  have step (z) (hz : z ∈ Submodule.span ℚ S) :
      ∀ r ∈ A, P (fun x => r x • z) := by
    induction hz using Submodule.span_induction with
    | mem z hz => exact term z hz
    | zero => intro r _; simpa only [smul_zero]
    | add _ _ _ _ a b => intro r hr; simp only [smul_add]; exact add _ _ (a r hr) (b r hr)
    | smul q _ _ a =>
      intro r hr
      simp only [smul_smul]
      exact a _ (mul_mem hr (A.algebraMap_mem q))
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (p := Submodule.span ℚ S) LinearMap.id
  let q := (Submodule.span ℚ S).subtype.comp p
  have eq : (fun x => q (f x)) = f := funext fun x =>
    congrArg Subtype.val (DFunLike.congr_fun hp (⟨f x, hs x⟩ : Submodule.span ℚ S))
  rw [← eq]; clear eq hs
  induction hf with
  | term hr z => simp only [map_smul]; exact step _ (p z).2 _ hr
  | add _ _ a b => simp only [map_add]; exact add _ _ a b

end Form

/-! ## Signed sums of powers -/

open Finset in
-- The order-n finite difference of x^(n+1) is affine with linear part (n+1)!.
private theorem mixed (n : ℕ) (t u : ℚ) :
    let f := (fwdDiff 1)^[n] (fun x : ℚ => x ^ (n + 1))
    f (t + u) = f t + (n + 1).factorial * u := by
  dsimp only
  rw [← fwdDiff_iter_comp_add]
  let c (i : ℕ) : ℚ := u ^ (n + 1 - i) * (n + 1).choose i
  have e : (fun x => (x + u) ^ (n + 1)) =
      (fun x => x ^ (n + 1)) + ∑ i ∈ range (n + 1), c i • (fun x => x ^ i) := by
    ext x
    rw [add_pow, sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero,
      mul_one, mul_one, add_comm, Pi.add_apply, Finset.sum_apply]
    congr 1
    exact sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
  rw [e, fwdDiff_iter_add, fwdDiff_iter_finsetSum, Pi.add_apply]
  congr 1
  simp only [fwdDiff_iter_const_smul]
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · dsimp only [c]
    rw [fwdDiff_iter_eq_factorial, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
      Pi.smul_apply, Pi.natCast_apply, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact mul_comm ..
  · intro b hb ne
    rw [fwdDiff_iter_pow_eq_zero_of_lt ((Nat.le_of_lt_succ (mem_range.mp hb)).lt_of_ne ne),
      smul_zero]

/-- Every element of the algebra is a signed sum of n-th powers of elements ≥ 1. -/
theorem by_powers {A : Subalgebra ℚ (α → ℚ)} (P : (α → ℚ) → Prop) (n : ℕ) (hn : 0 < n)
    (add : ∀ f g, P f → P g → P (f + g))
    (pow : ∀ t ∈ A, 1 ≤ t → P (t ^ n) ∧ P (-(t ^ n)))
    (f) (hf : f ∈ A) : P f := by
  obtain _ | n := n
  · exact (lt_irrefl _ hn).elim
  let g (j : ℕ) := (fwdDiff 1)^[j] (fun x : ℚ => x ^ (n + 1))
  have h (j : ℕ) : ∀ t ∈ A, 1 ≤ t → P (g j ∘ t) ∧ P (-(g j ∘ t)) := by
    induction j with
    | zero => exact pow
    | succ j ih =>
      intro t ht h1
      have a := ih t ht h1
      have b := ih (t + 1) (add_mem ht (one_mem A))
        (fun x => (h1 x).trans (le_add_of_nonneg_right zero_le_one))
      rw [show g (j + 1) ∘ t = (g j ∘ (t + 1)) - g j ∘ t from by
        dsimp only [g]; rw [Function.iterate_succ_apply']; rfl, neg_sub]
      simp only [sub_eq_add_neg]
      exact ⟨add _ _ b.1 a.2, add _ _ a.1 b.2⟩
  let u x := (↑(n + 1).factorial : ℚ)⁻¹ * f x
  have hu : u ∈ A := mul_mem (A.algebraMap_mem _) hf
  let t := u * u + 2
  have ht : t ∈ A := add_mem (mul_mem hu hu) (ofNat_mem _ _)
  have a : 1 ≤ t := by
    intro x
    change 1 ≤ u x * u x + 2
    linarith only [sq_nonneg (u x)]
  have b : 1 ≤ t + u := by
    intro x
    change 1 ≤ u x * u x + 2 + u x
    linarith only [sq_nonneg (u x + 1 / 2)]
  have eq : g n ∘ (t + u) = g n ∘ t + f := by
    funext x
    show g n (t x + u x) = _
    refine (mixed ..).trans ?_
    have hn' : (↑(n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [u]
    rw [mul_inv_cancel_left₀ hn']
    rfl
  have h' := add _ _ (h n t ht a).2 (h n _ (add_mem ht hu) b).1
  rwa [eq, neg_add_cancel_left] at h'

variable [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
variable {A : Subalgebra ℚ (α → ℚ)}

/-! ## BCH closure and first-order calculation -/

omit [LieRing.IsNilpotent L] in
theorem Form.bracket {f g : α → L} (hf : Form A f) (hg : Form A g) :
    Form A (fun x => ⁅f x, g x⁆) := by
  induction hf with
  | add _ _ a b => simp only [add_lie]; exact a.add b
  | term hr z =>
    simp only [smul_lie]
    refine Form.smul ?_ hr
    induction hg with
    | term hs y => simp only [lie_smul]; exact term hs _
    | add _ _ a b => simp only [lie_add]; exact a.add b

theorem Form.log_mul {g h : α → G L} (a : Form A (fun x => (g x).log))
    (b : Form A (fun x => (h x).log)) :
    Form A (fun x => (g x * h x).log) := by
  simp only [BCH.log_mul (classLE_bound L)]
  exact trunc_pointwise (fun f (_ : L) => Form A f) (const 0)
    (fun a b => add a b) (fun a b => bracket a b) (fun q {_ _} hf => hf.smul (A.algebraMap_mem q))
    (bound L) (x := 0) (y := 0) a b

private theorem log_conj_mem (V : Submodule ℚ L)
    {g h : G L} (hg : ∀ {x}, x ∈ V → ⁅g.log, x⁆ ∈ V)
    (hh : h.log ∈ V) : (g * h * g⁻¹).log ∈ V := by
  rw [log_conj]
  exact (finExp_ad g).app_mem (fun _ hx => hg hx) hh

open LieSubmodule.Quotient in
private theorem central (I : LieIdeal ℚ L) (g h k : G L)
    (hc : ∀ x : L, ⁅x, h.log⁆ ∈ I) :
    (g * h * g⁻¹ * k).log - (h.log + k.log) ∈ I := by
  let q : L →ₗ⁅ℚ⁆ L ⧸ I := { (mk' I).toLinearMap with map_lie' := fun {_ _} => rfl }
  have add (a b : G L) (h : ⁅q a.log, q b.log⁆ = 0) :
      q (a * b).log = q a.log + q b.log := by
    rw [log_mul (classLE_bound L), lieHom_trunc]
    exact trunc_pair_of_comm (bound_pos L) h
  have comm x : ⁅q x, q h.log⁆ = 0 :=
    (mk_bracket I x _).symm.trans ((mk_eq_zero I).mpr (hc x))
  have comm' x : ⁅q h.log, q x⁆ = 0 := by rw [← lie_skew, comm, neg_zero]
  have c : q (g * h * g⁻¹).log = q h.log := by
    rw [add]
    · rw [add _ _ (comm _), log_inv, map_neg, add_comm (q g.log), add_neg_cancel_right]
    rw [add _ _ (comm _), log_inv, map_neg, lie_neg, add_lie, comm', lie_self, add_zero, neg_zero]
  apply (mk_eq_zero I).mp
  change q _ = 0
  rw [map_sub, map_add, add, c, sub_self]
  rw [c, comm']

/-! ## Construction -/

namespace Shot

variable (D : L) (d : ι → ℕ) (v : ι → L)

private theorem effect_eq (s : Shot α ι) (x e) :
    effect D d v s x e =
      exp (-e • D) * exp (s.scale d x • v s.index) * (exp (-e • D))⁻¹ := by
  rw [effect, neg_smul, exp_neg, inv_inv]

private theorem scale_mem {s : Shot α ι} (hs : s.Valid A) : s.scale d ∈ A := by
  unfold scale
  split
  · exact neg_mem (pow_mem hs.1 _)
  · exact pow_mem hs.1 _

private theorem run_form {w : List (Shot α ι)} (hw : ∀ s ∈ w, s.Valid A)
    {b e} (hb : b ∈ A) (he : e ∈ A) :
    Form A (fun x => (run D d v x (b x) w (e x)).log) := by
  induction w generalizing e with
  | nil => simp only [run]; exact Form.const _
  | cons s w ih =>
    obtain ⟨hs, hw⟩ := List.forall_mem_cons.mp hw
    simp only [run, effect]
    refine Form.log_mul (ih hw (add_mem he hb)) (Form.log_mul (Form.log_mul ?_ ?_) ?_)
    · exact Form.term (neg_mem he) D
    · exact Form.term (scale_mem d hs) _
    · exact Form.term he _

private theorem run_mem (V : Submodule ℚ L)
    (bracket : ∀ {x y}, x ∈ V → y ∈ V → ⁅x, y⁆ ∈ V)
    (drift : ∀ {x}, x ∈ V → ⁅D, x⁆ ∈ V)
    (hv : ∀ i, v i ∈ V)
    (w : List (Shot α ι)) (x b e) : (run D d v x b w e).log ∈ V := by
  induction w generalizing e with
  | nil => rw [run, log_one]; exact V.zero_mem
  | cons s w ih =>
    rw [run, effect_eq]
    refine log_mul_mem { V with lie_mem' := bracket } (ih _)
      (log_conj_mem V ?_ (V.smul_mem _ (hv _)))
    intro y hy
    rw [log_exp, smul_lie]
    exact V.smul_mem _ (drift hy)

theorem run_append (w w' : List (Shot α ι)) (x b e) :
    run D d v x b (w ++ w') e =
      run D d v x b w' (e + w.length • b) * run D d v x b w e := by
  induction w generalizing e with
  | nil => rw [List.nil_append, List.length_nil, zero_smul, add_zero, run, mul_one]
  | cons s w ih =>
    rw [List.cons_append, run, ih, List.length_cons, succ_nsmul', ← add_assoc, run, mul_assoc]

/-- A correction works from any epoch and previous effect. -/
private def Can (A : Subalgebra ℚ (α → ℚ)) (I : Submodule ℚ L) (f : α → L) : Prop :=
  ∃ w : List (Shot α ι), (∀ s ∈ w, s.Valid A) ∧ ∀ x b e (k : G L),
    (run D d v x b w e * k).log - (f x + k.log) ∈ I

variable {D d v}

private theorem Can.add {I : Submodule ℚ L} {f g : α → L}
    (hf : Can D d v A I f) (hg : Can D d v A I g) : Can D d v A I (fun x => f x + g x) := by
  obtain ⟨w, hw, hf⟩ := hf
  obtain ⟨w', hw', hg⟩ := hg
  refine ⟨w' ++ w, List.forall_mem_append.mpr ⟨hw', hw⟩, fun x b e k => ?_⟩
  rw [run_append, mul_assoc, add_assoc]
  have step {a b c d : L} (h : a - (b + c) ∈ I) (h' : c - d ∈ I) : a - (b + d) ∈ I := by
    rw [← sub_sub, ← sub_add_sub_cancel (a - b) c, sub_sub]
    exact I.add_mem h h'
  exact step (hf ..) (hg ..)

private theorem can_layer (S I : Submodule ℚ L) (le : I ≤ S)
    (hc : ∀ (x : L) {y}, y ∈ S → ⁅x, y⁆ ∈ I)
    (hd : ∀ i, 0 < d i) (f : α → L) (hf : Form A f)
    (hs : ∀ x, f x ∈ Submodule.span ℚ (Set.range v ∩ S)) :
    Can D d v A I f := by
  let J : LieIdeal ℚ L := ⟨I, fun hy => hc _ (le hy)⟩
  have one (s : Shot α ι) (good : s.Valid A) (hi : v s.index ∈ S) :
      Can D d v A I (fun x => s.scale d x • v s.index) := by
    refine ⟨[s], List.forall_mem_singleton.mpr good, fun x b e k => ?_⟩
    rw [run, run, one_mul, effect_eq]
    exact central J _ _ _ (fun _ => hc _ (S.smul_mem _ hi))
  refine hf.by_span _ hs _ ?_ (fun _ _ => Can.add) ?_
  · refine ⟨[], by simp, fun x b e k => ?_⟩
    rw [run, one_mul, zero_add, sub_self]
    exact I.zero_mem
  rintro _ ⟨⟨i, rfl⟩, hi⟩ r hr
  refine by_powers (fun r => Can D d v A I (fun x => r x • v i)) _ (hd i) ?_ ?_ r hr
  · intro a b ha hb
    simp only [Pi.add_apply, add_smul]
    exact ha.add hb
  · intro t ht h1
    exact ⟨one ⟨i, false, t⟩ ⟨ht, h1⟩ hi, one ⟨i, true, t⟩ ⟨ht, h1⟩ hi⟩

variable (D d v)

/-- Pulse scheduling. `D` is the drift, `d` and `v` are degrees and logs of the
pulses available on an axis. The instruction list works for every parameter
value `x`, giving exactly `exp (f x)`. Even initial epoch `e` and stride `b`
can depend on parameters. -/
theorem schedule (h : ℕ) (F : ℕ → Submodule ℚ L)
    (anti : Antitone F) (top : F 1 = ⊤) (bot : F (h + 1) = ⊥)
    (hc : ∀ j (x : L) {y}, y ∈ F j → ⁅x, y⁆ ∈ F (j + 1))
    (V : Submodule ℚ L)
    (bracket : ∀ {x y}, x ∈ V → y ∈ V → ⁅x, y⁆ ∈ V)
    (drift : ∀ {x}, x ∈ V → ⁅D, x⁆ ∈ V)
    (span : Submodule.span ℚ (Set.range v) = V)
    (adapted : ∀ j, V ⊓ F j ≤ Submodule.span ℚ (Set.range v ∩ F j))
    (hd : ∀ i, 0 < d i)
    (f : α → L) (hf : Form A f) (hv : ∀ x, f x ∈ V)
    {e b} (he : e ∈ A) (hb : b ∈ A) :
    ∃ w, (∀ s ∈ w, Valid A s) ∧ ∀ x, run D d v x (b x) w (e x) = exp (f x) := by
  let r w x := f x - (run D d v x (b x) w (e x)).log
  have vi i : v i ∈ V := by rw [← span]; exact Submodule.subset_span ⟨_, rfl⟩
  have step (j : ℕ) : ∃ w, (∀ s ∈ w, Valid A s) ∧ ∀ x, r w x ∈ F (j + 1) := by
    induction j with
    | zero => exact ⟨[], by simp, fun _ => top.ge trivial⟩
    | succ j ih =>
      obtain ⟨w, hw, hr⟩ := ih
      have mem x : r w x ∈ V :=
        V.sub_mem (hv x) (run_mem D d v V bracket drift vi w x _ _)
      obtain ⟨w', hw', corr⟩ := can_layer (D := D) _ _ (anti (Nat.le_succ _)) (hc _) hd (r w)
        (hf.sub (run_form D d v hw hb he)) (fun x => adapted _ ⟨mem x, hr x⟩)
      refine ⟨w ++ w', List.forall_mem_append.mpr ⟨hw, hw'⟩, fun x => ?_⟩
      have hx := corr x (b x) (e x + w.length • b x) (run D d v x (b x) w (e x))
      unfold r at hx ⊢
      rw [← run_append, sub_add_cancel] at hx
      rw [← neg_sub]
      exact (F _).neg_mem hx
  obtain ⟨w, hw, hr⟩ := step h
  refine ⟨w, hw, fun x => log_injective (sub_eq_zero.mp (bot.le (hr x))).symm⟩

end Shot
end OAI.MathematicalPhysics.NewtonianGravity.Three.CH

/-! ## Pulse templates (§CH)

Here we have the algebraic word theorem's output on an arbitrary coefficient
algebra. We specify targets (linear combinations of single-axis atoms) and
schedule them polynomially. The analytic application is in an algebra of
universal coefficients, so the templates and their sizes are fixed before
the final growth rates are chosen.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CH

open CHwords PolyHam MvPolynomial

/-- Pulse kit. `K` geometric-series order; `h` BCH order; fixed.
Includes nilpotent model and data from CHwords. -/
structure Kit (D : Dim) where
  K : ℕ
  Kpos : 0 < K
  h : ℕ
  hpos : 0 < h
  R : Type 1
  [ring : CommRing R]
  [alg : Algebra ℚ R]
  [poiss : Poisson R]
  c : Seed R
  I : Input c D.d
  J : Cut c D.d ⟨h, some h⟩
  T : Table D.d R
  valid : T.Valid I J

attribute [instance] Kit.ring Kit.alg Kit.poiss

/-- Kinds of nonlinear gate targets. -/
inductive Aim (D : Dim)
  | translate (a : Axis D.d)
  | cube (a : Axis D.d)
  | sensor (s : D.Sensor)
  deriving Fintype

variable {D : Dim}

namespace Aim

def axis : Aim D → Axis D.d
  | translate a | cube a => a
  | sensor _ => .inr 0

def degree : Aim D → ℕ
  | translate _ => 1
  | cube _ => 3
  | sensor _ => 2

end Aim

namespace Kit

variable (B : Kit D)

abbrev cut := CHwords.Trunc.mk B.h (some B.h)
abbrev Ham := PolyHam D.d B.R
abbrev pos := B.c.W D.d 1 1

/-- Drift per block. -/
def drift : B.Ham := C B.T.D

/-- Blank signal f_all in the singly corrected offset unit (s/d₃ in the application),
inferred from W by swapping the axes, correcting sign and multiplying by d₃. -/
def blank (a : Axis D.d) : B.R :=
  (Axis.sign a.swap : ℚ) • (B.T.d3 * B.T.W a.swap)

/-- Channels (CH4). -/
def obs : D.Sensor → B.R := D.measure B.blank (fun x => pb x B.T.D)

def coeff : Aim D → ℕ → B.R
  | .translate _, j => B.T.F * (B.T.d3 * B.T.F) ^ j
  | .cube _, j => B.T.d3 ^ 2 * B.T.F * (B.T.d3 * B.T.F) ^ j
  | .sensor s, _ => B.obs s

def mono (a : Axis D.d) (n : ℕ) :=
  nmono B.c.s (Finsupp.single a n)

def atom (m : Aim D) (j : ℕ) : B.Ham :=
  B.mono m.axis m.degree (B.coeff m j)

abbrev Idx (a : Axis D.d) := Fin (B.T.size a)

def deg (a : Axis D.d) (i : B.Idx a) := (B.T.pulse a i).degree

def pulse (a : Axis D.d) (i : B.Idx a) : B.Ham :=
  (B.T.pulse a i).ham B.c.s a

theorem drift_pos : B.drift ∈ B.pos := B.valid.bounds.D

theorem pulse_pos (a) (i) : B.pulse a i ∈ B.pos :=
  Seed.nmono_mem_W _ (B.valid.bounds.coeff a i)

theorem W_mem (a : Axis D.d) : B.T.W a ∈ B.c.A 0 1 := by
  refine (Submodule.sub_mem_iff_left _ ?_).mp
    (Seed.A_anti (Nat.le_succ 1) (B.valid.bounds.W a))
  exact Seed.ncoeff_mem (B.I.err_mem .blank) (by simp)

theorem d3_mem : B.T.d3 ∈ B.c.A 0 0 :=
  (Submodule.sub_mem_iff_left _ Seed.one_mem_A).mp
    (Seed.A_anti (Nat.zero_le _) B.valid.bounds.d3)

theorem blank_mem (a : Axis D.d) : B.blank a ∈ B.c.A 0 1 :=
  Submodule.smul_mem _ _ (Seed.mul_mem_A B.d3_mem (B.W_mem _))

theorem F_mem : B.T.F ∈ B.c.A 1 1 :=
  (Submodule.sub_mem_iff_left _ Seed.eta_mem_A).mp
    (Seed.A_mono (Nat.zero_le _) B.valid.bounds.F)

private theorem mono_two (a : Axis D.d) (x) :
    B.mono a 2 x = monomial (Finsupp.single a 2) x := by
  rw [mono, nmono_def, Finsupp.degree_single, factor_two, Units.val_one, one_mul]

-- The actual quadratic variable is unaffected by drift: x is the canonical coordinate.
private theorem pb_mono (a : Axis D.d) (x) :
    B.mono a 2 (pb x B.T.D) = -pb B.drift (B.mono a 2 x) := by
  rw [mono_two, drift, mono_two, pb_C_monomial, ← map_neg, Poisson.pb_skew]

theorem mem_of_mono (a : Axis D.d) {n : ℕ} (hn : 0 < n) {x}
    (hx : B.mono a n x ∈ B.pos) : x ∈ B.c.A 1 1 := by
  simpa only [mono, ncoeff_nmono, ite_true] using
    Seed.ncoeff_mem hx (show Finsupp.single a n ≠ 0 by simp [hn.ne'])

private theorem obs_induction (p : B.R → Prop)
    (hb : ∀ a, p (B.blank a))
    (ha : ∀ {x y}, p x → p y → p (x + y))
    (hd : ∀ {x}, p x → p (pb x B.T.D))
    (s) : p (B.obs s) := by
  have it n : p ((fun x => pb x B.T.D)^[n] (B.blank D.firstAxis)) := by
    induction n with
    | zero => exact hb _
    | succ n ih => rw [Function.iterate_succ_apply']; exact hd ih
  cases s with
  | inl =>
    rw [obs, Dim.measure]
    split
    · exact hb _
    · exact ha (hb _) (hb _)
  | inr => exact ha (hb _) (it _)

theorem obs_mem (s) : B.obs s ∈ B.c.A 1 1 := by
  refine B.obs_induction _ (fun a => Seed.A_mono (Nat.zero_le _) (B.blank_mem a))
    (Submodule.add_mem _) ?_ s
  intro x hx
  refine B.mem_of_mono D.firstAxis (n := 2) (by decide) ?_
  rw [pb_mono]
  exact B.pos.neg_mem (Seed.pb_positive B.drift_pos (Seed.nmono_mem_W _ hx))

theorem coeff_mem (m j) : B.coeff m j ∈ B.c.A 1 1 := by
  have h := Seed.A_mono (Nat.zero_le 1) B.d3_mem
  have hp (n : ℕ) : (B.T.d3 * B.T.F) ^ n ∈ B.c.A 1 0 := by
    induction n with
    | zero => rw [pow_zero]; exact Seed.one_mem_A
    | succ n ih =>
      rw [pow_succ]
      exact Seed.mul_mem_A ih (Seed.mul_mem_A h (Seed.A_anti (Nat.zero_le _) B.F_mem))
  cases m with
  | translate => exact Seed.mul_mem_A B.F_mem (hp j)
  | cube =>
    rw [coeff, sq]
    exact Seed.mul_mem_A (Seed.mul_mem_A (Seed.mul_mem_A h h) B.F_mem) (hp j)
  | sensor s => exact B.obs_mem s

theorem atom_pos (m j) : B.atom m j ∈ B.pos := Seed.nmono_mem_W _ (B.coeff_mem m j)

theorem atom_gen (m j) {V} (hv : B.T.Generates B.J m.axis V) :
    B.J.proj (B.atom m j) ∈ V := by
  cases m with
  | translate => exact hv.linear j
  | cube => exact hv.cubic j
  | sensor s =>
    refine (B.obs_induction
      (fun x => let h := B.mono (.inr 0) 2 x; h ∈ B.pos ∧ B.J.proj h ∈ V)
      ?_ ?_ ?_ s).2
    · intro a
      refine ⟨Seed.nmono_mem_W _ (Seed.A_mono (Nat.zero_le _) (B.blank_mem _)), ?_⟩
      rw [blank, mono, nmono_smul, map_smul]
      exact V.smul_mem _ (hv.quad _)
    · rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
      dsimp only
      rw [map_add, map_add]
      exact ⟨B.pos.add_mem hx hy, V.add_mem ex ey⟩
    · rintro x ⟨hx, ex⟩
      dsimp only
      rw [pb_mono, map_neg, B.J.bracket B.drift_pos hx]
      exact ⟨B.pos.neg_mem (Seed.pb_positive B.drift_pos hx), V.neg_mem (hv.drift ex)⟩

end Kit

/-! ## Shot templates -/

open NC

inductive Var (K : ℕ)
  | epoch
  | stride
  | amp (j : Fin K)
  deriving Fintype

abbrev Param (K : ℕ) := Var K → RawQ

namespace Param

variable {K : ℕ}

def val (v : Var K) (p : Param K) := (p v).toRat

def polys (K : ℕ) : Subalgebra ℚ (Param K → ℚ) :=
  Algebra.adjoin ℚ (Set.range val)

theorem val_mem (v : Var K) : val v ∈ polys K := Algebra.subset_adjoin ⟨_, rfl⟩

end Param

namespace Kit

open Param BCH

variable (B : Kit D) (m : Aim D)

abbrev Instruction := Shot (Param B.K) (B.Idx m.axis)

/-- Formal target. In the application the amplitudes will implement the
geometric-series trick; but schedule this once and for all in the amplitudes. -/
def target (p : Param B.K) : B.Ham :=
  ∑ j : Fin B.K, val (.amp j) p • B.atom m j

theorem target_pos (p) : B.target m p ∈ B.pos :=
  B.pos.sum_mem fun _ _ => B.pos.smul_mem _ (B.atom_pos ..)

abbrev vector (i : B.Idx m.axis) := B.J.proj (B.pulse m.axis i)

def run (p : Param B.K) :=
  Shot.run (B.J.proj B.drift) (B.deg m.axis) (B.vector m) p (val .stride p)

private theorem ex_shots :
    ∃ w : List (B.Instruction m),
      (∀ s ∈ w, Shot.Valid (polys _) s) ∧
      ∀ p, B.run m p w (val .epoch p) = exp (B.J.proj (B.target m p)) := by
  obtain ⟨V, hv⟩ := B.valid.generates m.axis
  refine Shot.schedule _ _ _ _ _ B.J.F_anti B.J.F_one B.J.F_high ?_ V hv.bracket
    hv.drift hv.span hv.adapted (B.valid.bounds.degree _) _ ?_ ?_ (val_mem _) (val_mem _)
  · intro j x y hy
    rw [add_comm]
    exact B.J.F_bracket (B.J.F_one.ge trivial) hy
  · simp only [target, map_sum, map_smul]
    exact Form.sum _ fun _ => Form.term (val_mem _) _
  · intro p
    simp only [target, map_sum, map_smul]
    exact V.sum_mem fun _ _ => V.smul_mem _ (B.atom_gen _ _ hv)

/-- Fixed list of pulses for an aim, to be dilated polynomially in the parameters. -/
@[no_expose] def shots := (B.ex_shots m).choose

theorem shots_valid : ∀ s ∈ B.shots m, Shot.Valid (polys _) s :=
  (B.ex_shots m).choose_spec.1

theorem shots_run (p) :
    B.run m p (B.shots m) (val .epoch p) = exp (B.J.proj (B.target m p)) :=
  (B.ex_shots m).choose_spec.2 p

/-! ## Block words -/

abbrev length := B.T.length

theorem length_pos : 0 < B.length := B.valid.words.length

/-- Block implementing pulse P, then drift, then linear S
(in straightened coordinates, modulo truncation). -/
structure Block (w : List (Letter D.d)) (S : Sp D.d ℝ) (P : B.Ham) : Prop where
  length : w.length = B.length
  positive : P ∈ B.pos
  cert : Realizes B.I B.T.frame B.cut w S (pbTrunc B.h [B.drift, P])

private theorem linear_of_available {S : Sp D.d ℝ}
    (h : B.T.Available B.I B.cut S B.drift) : ∃ w, B.Block w S 0 := by
  obtain ⟨w, len, h⟩ := h
  have e : pbTrunc B.h [B.drift, 0] = B.drift :=
    (trunc_pair_of_comm (L := Poisson.AsLie B.Ham) B.hpos (lie_zero
        (show Poisson.AsLie B.Ham from B.drift))).trans
      (add_zero _)
  exact ⟨w, len, B.pos.zero_mem, e.symm ▸ h⟩

open SK

private theorem ex_linear (s : Symbol D.d) : ∃ w, B.Block w (gen B.T.k s) 0 := by
  apply B.linear_of_available
  rcases s with _ | ⟨a | i, neg⟩
  · obtain ⟨w, len, h, _⟩ := B.valid.words.idle
    exact ⟨w, len, h⟩
  · exact B.valid.words.shear a neg
  · exact B.valid.words.squeeze i neg

@[no_expose] def linear (s) := (B.ex_linear s).choose

theorem linear_block (s) : B.Block (B.linear s) (gen B.T.k s) 0 :=
  (B.ex_linear s).choose_spec

def signed (s : B.Instruction m) : B.Ham :=
  if s.neg then -B.pulse m.axis s.index else B.pulse m.axis s.index

private theorem ex_hit (s) : ∃ w, B.Block w 1 (B.signed m s) := by
  obtain ⟨w, len, h⟩ := B.valid.words.axis m.axis s.index s.neg
  refine ⟨w, len, ?_, h⟩
  rw [signed]
  split
  · exact B.pos.neg_mem (B.pulse_pos ..)
  · exact B.pulse_pos ..

@[no_expose] def hit (s) := (B.ex_hit m s).choose

theorem hit_block (s) : B.Block (B.hit m s) 1 (B.signed m s) :=
  (B.ex_hit m s).choose_spec

end Kit

end OAI.MathematicalPhysics.NewtonianGravity.Three.CH
