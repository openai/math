module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.GPredCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special

/-!
# Closure of predictable germs

* Arithmetic convenience rules for free computations, short lengths,
  and cheap values (at the outer level).
* `GCheap` closure under algebraic operations, differentiation,
  sums over short lengths, and limits (to each fixed power precision).
* Widening: context extensions to allow access to a family member.

Most closure rules for `GCheap` take as their last argument `big : o.Big C`;
the large parameter exponent n tends to infinity in the fibers. We normally
have such a hypothesis in context, so automation (`nc`) can pick it up.
Automation also knows about `Outer.Free`, `Outer.Short`, `Outer.Cheap`,
`Outer.Big`, `Outer.Ext`, including forward lifting along extension chains.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## The widened context -/

variable {α β : Type} {C : Ctx α} {D : Ctx β}

@[nc]
theorem Ext.widen (C : Ctx α) (J : α → Type) (addr : ∀ i, J i → ℕ) :
    Ext C (C.widen J addr) Sigma.fst :=
  (Ext.pull C Sigma.fst).trans (Ext.more _)

variable {J : α → Type} {addr : ∀ i, J i → ℕ}

theorem Runs.widen (h : ∀ᶠ i in C.l, ∀ j, addr i j ≤ 2 ^ (C.n i ^ 2)) :
    Runs .nc (C.widen J addr) (fun z => addr z.1 z.2) := by
  unfold Ctx.widen
  apply Runs.extra.congr
  exact Three.eventually_widen.mpr (h.mono (fun _ hi j => min_eq_left (hi j)))

theorem Ext.of_widen {p : β → (Σ i, J i)} (e : Ext C D (fun b => (p b).1))
    (ha : Runs .nc D (fun b => addr (p b).1 (p b).2)) :
    Ext (C.widen J addr) D p := by
  refine e.of_pull.of_more (ha.minNat ?_)
  exact Runs.two_pow ((Runs.n.lift e).pow (.const 2) (.const 2)) ((e.poly .self).pow 2)

theorem Ctx.widen_inp (C : Ctx α) (J : α → Type) (addr : ∀ i, J i → ℕ) :
    (C.widen J addr).inp =
      fun z => weave (C.inp z.1) (min (addr z.1 z.2) (2 ^ (C.n z.1 ^ 2))) := rfl

end OAI.MathematicalPhysics.NewtonianGravity.NC

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open NC Filter Topology Asymptotics
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

variable {κ : Type} {o : Outer κ} {ι δ : κ → Type}
  {C : ∀ k, Ctx (ι k)} {D : ∀ k, Ctx (δ k)} {p : ∀ k, δ k → ι k}
  {A : Type} [Encode A]

/-! ## Free computations -/

namespace Outer
namespace Free

variable {B : Type} [Encode B] {x : ∀ k, ι k → A}

theorem of_nc (h : ∀ᶠ k in o.l, Runs .nc (C k) (x k)) : o.Free C x :=
  fun _ _ => h.mono fun _ hx => hx.up

theorem congr (hx : o.Free C x) {y}
    (he : ∀ᶠ k in o.l, x k =ᶠ[(C k).l] y k) :
    o.Free C y :=
  fun r hr => ((hx r hr).and he).mono (fun _ h => h.1.congr h.2)

@[nc high]
theorem const (a : κ → A) : o.Free C (fun k _ => a k) :=
  of_nc (Eventually.of_forall fun _ => Runs.const _)

@[nc] theorem n : o.Free C (fun k => (C k).n) :=
  of_nc (Eventually.of_forall fun _ => Runs.n)

@[nc] theorem inp : o.Free C (fun k => (C k).inp) :=
  of_nc (Eventually.of_forall fun _ => Runs.inp)

@[nc low] theorem ext_n (e : o.Ext C D p) :
    o.Free D (fun k i => (C k).n (p k i)) :=
  n.lift e

@[nc low] theorem ext_inp (e : o.Ext C D p) :
    o.Free D (fun k i => (C k).inp (p k i)) :=
  e.inp

theorem unary (hx : o.Free C x) {y : ∀ k, ι k → B}
    (h : ∀ k m, Runs m (C k) (x k) → Runs m (C k) (y k)) :
    o.Free C y :=
  fun r hr => (hx r hr).mono (fun k => h k _)

theorem binary {R : Type} [Encode R] (hx : o.Free C x)
    {y : ∀ k, ι k → B} (hy : o.Free C y) {z : ∀ k, ι k → R}
    (h : ∀ k m, Runs m (C k) (x k) → Runs m (C k) (y k) → Runs m (C k) (z k)) :
    o.Free C z :=
  fun r hr => ((hx r hr).and (hy r hr)).mono (fun k hxy => h k _ hxy.1 hxy.2)

@[nc] theorem fst {a : ∀ k, ι k → A × B} (ha : o.Free C a) :
    o.Free C (fun k i => (a k i).1) :=
  ha.unary (fun _ _ => Runs.fst)

@[nc] theorem snd {a : ∀ k, ι k → A × B} (ha : o.Free C a) :
    o.Free C (fun k i => (a k i).2) :=
  ha.unary (fun _ _ => Runs.snd)

@[nc] theorem pair {a : ∀ k, ι k → A} {b : ∀ k, ι k → B}
    (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => (a k i, b k i)) :=
  ha.binary hb (fun _ _ => Runs.pair)

@[nc] theorem eq {a b : ∀ k, ι k → A} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i = b k i) :=
  ha.binary hb (fun _ _ => Runs.eq)

@[nc] theorem ne {a b : ∀ k, ι k → A} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i ≠ b k i) :=
  ha.binary hb (fun _ _ => Runs.ne)

@[nc] theorem not {a : ∀ k, ι k → Prop} (ha : o.Free C a) :
    o.Free C (fun k i => ¬a k i) :=
  ha.unary (fun _ _ => Runs.not)

@[nc] theorem and {a b : ∀ k, ι k → Prop} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i ∧ b k i) :=
  ha.binary hb (fun _ _ => Runs.and)

@[nc] theorem or {a b : ∀ k, ι k → Prop} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i ∨ b k i) :=
  ha.binary hb (fun _ _ => Runs.or)

@[nc] theorem encode {a : ∀ k, ι k → A} (ha : o.Free C a) :
    o.Free C (fun k i => code (a k i)) :=
  ha.unary (fun _ _ => Runs.encode)

@[nc] theorem add {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i + b k i) :=
  ha.binary hb (fun _ _ => Runs.add)

@[nc] theorem sub {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i - b k i) :=
  ha.binary hb (fun _ _ => Runs.sub)

@[nc] theorem mul {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i * b k i) :=
  ha.binary hb (fun _ _ => Runs.mul)

@[nc] theorem div {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i / b k i) :=
  ha.binary hb (fun _ _ => Runs.div)

@[nc] theorem mod {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i % b k i) :=
  ha.binary hb (fun _ _ => Runs.mod)

@[nc] theorem le {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i ≤ b k i) :=
  ha.binary hb (fun _ _ => Runs.le)

@[nc] theorem lt {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => a k i < b k i) :=
  ha.binary hb (fun _ _ => Runs.lt)

@[nc] theorem minNat {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => min (a k i) (b k i)) :=
  ha.binary hb (fun _ _ => Runs.minNat)

@[nc] theorem maxNat {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => max (a k i) (b k i)) :=
  ha.binary hb (fun _ _ => Runs.maxNat)

@[nc] theorem weave {a b : ∀ k, ι k → ℕ} (ha : o.Free C a) (hb : o.Free C b) :
    o.Free C (fun k i => NC.weave (a k i) (b k i)) :=
  ha.binary hb (fun _ _ => Runs.weave)

@[nc] theorem succ {a : ∀ k, ι k → ℕ} (ha : o.Free C a) :
    o.Free C (fun k i => (a k i).succ) :=
  ha.unary (fun _ _ => Runs.succ)

@[nc]
theorem ite {c : ∀ k, ι k → Prop} [∀ k, DecidablePred (c k)]
    (hc : o.Free C c) (hx : o.Free C x) {y} (hy : o.Free C y) :
    o.Free C (fun k i => if c k i then x k i else y k i) := by
  intro r hr
  filter_upwards [hc r hr, hx r hr, hy r hr] with _ hp ha hb
  exact hp.ite ha hb

@[nc]
theorem decide {c : ∀ k, ι k → Prop} [∀ k, DecidablePred (c k)] (hc : o.Free C c) :
    o.Free C (fun k i => Decidable.decide (c k i)) :=
  hc.unary (fun _ _ => Runs.decide)

@[nc]
theorem pow {w : ∀ k, ι k → ℕ} (hw : o.Free C w) (n : κ → ℕ) :
    o.Free C (fun k i => w k i ^ n k) :=
  hw.unary (fun k _ h => h.pow (.const _) (.const (n k)))

theorem finite [Finite A] (hx : o.Free C x) (f : κ → A → B) :
    o.Free C (fun k i => f k (x k i)) :=
  hx.unary (fun k _ h => h.finite (f k))

end Free

/-! ## Short lengths -/

namespace Short

variable {a b : ∀ k, ι k → ℕ}

theorem mono (hb : o.Short C b) (h : ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, a k i ≤ b k i) :
    o.Short C a := by
  intro r hr
  filter_upwards [hb r hr, h] with k hb h
  exact (h.and hb).mono (fun i hi => (Nat.cast_le.mpr hi.1).trans hi.2)

@[nc high]
theorem const (big : o.Big C) (n : κ → ℕ) : o.Short C (fun k _ => n k) := by
  intro r hr
  filter_upwards [big] with k hk
  exact ((tendsto_rpow_atTop hr).comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hk))
    |>.eventually (eventually_ge_atTop _)

@[nc]
theorem mul (ha : o.Short C a) (hb : o.Short C b) :
    o.Short C (fun k i => a k i * b k i) := by
  intro r hr
  filter_upwards [ha _ (half_pos hr), hb _ (half_pos hr)] with _ ha hb
  filter_upwards [ha, hb] with _ ha hb
  rw [Nat.cast_mul, ← add_halves r, Real.rpow_add (by positivity)]
  exact mul_le_mul ha hb (by positivity) (by positivity)

@[nc]
theorem max (ha : o.Short C a) (hb : o.Short C b) :
    o.Short C (fun k i => max (a k i) (b k i)) := by
  intro r hr
  filter_upwards [ha r hr, hb r hr] with _ ha hb
  filter_upwards [ha, hb] with _ ha hb
  exact (Nat.cast_max ..).trans_le (max_le ha hb)

@[nc]
theorem add (ha : o.Short C a) (hb : o.Short C b) (big : o.Big C) :
    o.Short C (fun k i => a k i + b k i) :=
  ((const big (fun _ => 2)).mul (ha.max hb)).mono (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => by
      rw [two_mul]
      exact Nat.add_le_add (le_max_left ..) (le_max_right ..))

@[nc]
theorem pow (ha : o.Short C a) (big : o.Big C) (n : ℕ) :
    o.Short C (fun k i => a k i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact const big (fun _ => 1)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul ha

theorem unclipped (ha : o.Short C a) :
    ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, a k i ≤ 2 ^ ((C k).n i ^ 2) := by
  filter_upwards [ha 1 one_pos] with k h
  filter_upwards [h] with i hi
  rw [Real.rpow_one] at hi
  have hx : a k i ≤ 2 ^ (C k).n i := by exact_mod_cast hi
  exact hx.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

end Short

namespace Cheap

/-! ## Cheap values

For more complex expressions, use `Outer.Cheap.of_compute` and the Late API
directly. The rules here also assume `Big` as in that bridge. -/

variable {x y : ∀ k, ι k → E} {r : ∀ k, ι k → ℝ}

theorem congr (hx : o.Cheap C x)
    (he : ∀ᶠ k in o.l, x k =ᶠ[(C k).l] y k) : o.Cheap C y where
  moderate := by
    obtain ⟨d, hd⟩ := hx.moderate
    refine ⟨d, ?_⟩
    filter_upwards [hd, he] with k hd he
    exact (hd.and he).mono fun _ z => z.2 ▸ z.1
  approx r hr q := ((hx.approx r hr q).and he).mono fun _ z => z.1.congr z.2

@[nc low]
theorem const {c : κ → E} (hc : ∀ k, NCConst (c k)) (big : o.Big C) :
    o.Cheap C (fun k _ => c k) :=
  of_runsR (.of_bounded big (Eventually.of_forall fun k =>
      ⟨‖c k‖, Eventually.of_forall fun _ => le_rfl⟩))
    (Eventually.of_forall fun k => (hc k).runsR_nc _)

@[nc]
theorem add (hx : o.Cheap C x) (hy : o.Cheap C y) (big : o.Big C) :
    o.Cheap C (fun k i => x k i + y k i) :=
  of_compute big fun h => .add (hx.compute h) (hy.compute h)

@[nc]
theorem neg (hx : o.Cheap C x) (big : o.Big C) :
    o.Cheap C (fun k i => -x k i) :=
  of_compute big fun h => .neg (hx.compute h)

@[nc]
theorem sub (hx : o.Cheap C x) (hy : o.Cheap C y) (big : o.Big C) :
    o.Cheap C (fun k i => x k i - y k i) := by
  simp only [sub_eq_add_neg]
  exact hx.add (hy.neg big) big

@[nc]
theorem smul (hr : o.Cheap C r) (hx : o.Cheap C x) (big : o.Big C) :
    o.Cheap C (fun k i => r k i • x k i) :=
  of_compute big fun h => .smul (hr.compute h) (hx.compute h)

@[nc]
theorem mul (hr : o.Cheap C r) {s} (hs : o.Cheap C s) (big : o.Big C) :
    o.Cheap C (fun k i => r k i * s k i) :=
  hr.smul hs big

@[nc]
theorem inv (hr : o.Cheap C r) (big : o.Big C)
    (guard : ∃ d : ℝ, ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, (2 ^ (C k).n i : ℝ) ^ d ≤ |r k i|) :
    o.Cheap C (fun k i => (r k i)⁻¹) := by
  obtain ⟨d, hd⟩ := guard
  refine of_compute big fun h => .inv (hr.compute h) ⟨d, ?_⟩
  filter_upwards [h.eventually hd, h.size] with b hb hn
  rw [Late.L, ← hn]
  exact hb

@[nc]
theorem sqrt (hr : o.Cheap C r) (big : o.Big C) :
    o.Cheap C (fun k i => Real.sqrt (r k i)) :=
  of_compute big fun h => .sqrt (hr.compute h)

@[nc]
theorem ite {c : ∀ k, ι k → Prop} [∀ k, DecidablePred (c k)] (hc : o.Free C c)
    (hx : o.Cheap C x) (hy : o.Cheap C y) (big : o.Big C) :
    o.Cheap C (fun k i => if c k i then x k i else y k i) :=
  of_compute big fun h => .ite (hc.compute h) (hx.compute h) (hy.compute h)

@[nc]
theorem pair (hx : o.Cheap C x) {z : ∀ k, ι k → F} (hz : o.Cheap C z) (big : o.Big C) :
    o.Cheap C (fun k i => (x k i, z k i)) :=
  of_compute big fun h => .pair (hx.compute h) (hz.compute h)

@[nc]
theorem clm_apply {f : ∀ k, ι k → E →L[ℝ] F} (hf : o.Cheap C f)
    (hx : o.Cheap C x) (big : o.Big C) :
    o.Cheap C (fun k i => f k i (x k i)) :=
  of_compute big fun h => .clm_apply (hf.compute h) (hx.compute h)

theorem natCast {a : ∀ k, ι k → ℕ} (ha : o.Free C a)
    (hm : o.Moderate C (fun k i => (a k i : ℝ))) (big : o.Big C) :
    o.Cheap C (fun k i => (a k i : ℝ)) :=
  of_compute big fun h => .natCast (ha.compute h) (hm.compute h)

end Cheap

theorem Short.natCast {a} (ha : o.Short C a) (hf : o.Free C a) (big : o.Big C) :
    o.Cheap C (fun k i => (a k i : ℝ)) := by
  refine Cheap.natCast hf ⟨1, ?_⟩ big
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using ha 1 one_pos

end Outer

/-! ## Analytic prediction -/

variable {β : Type} {T : Late κ β}
  {S : κ → Set E} {f : ∀ k, LGerm (C k).l (S k) F}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]

namespace GCheap

variable {g : ∀ k, LGerm (C k).l (S k) F}

/-- Limits with error falling below every fixed power. In fact the approximating
family of germs may be chosen separately for each power. -/
theorem limit (hm : GCModerate o C f)
    (h : ∀ p : ℝ, ∃ g, GCheap o C g ∧
      ∀ᶠ k in o.l, GEst (fun i => (2 ^ (C k).n i : ℝ) ^ (-p)) (f k - g k))
    (big : o.Big C) :
    GCheap o C f := by
  refine of_compute big hm (fun {β T j x} hj => Cheap.of_approx fun p => ?_)
  obtain ⟨g, hg, he⟩ := h (p + 1 + 1)
  refine ⟨_, hg.compute hj, ?_⟩
  obtain ⟨M, hM⟩ := (hj.aEst he zero_lt_one).isBigO.bound
  have hr := hj.rep_eq (Eventually.of_forall fun k => (f k).rep_ok.sub (g k).rep_ok)
  filter_upwards [hM, hr, T.tendsto_L.eventually (eventually_ge_atTop M)] with b hM hr hb
  rw [dist_eq_norm, ← hr]
  have hp := (T.pow_pos b (-(p + 1 + 1) + 1)).le
  rw [Real.norm_of_nonneg hp] at hM
  refine hM.trans ((mul_le_mul_of_nonneg_right hb hp).trans ?_)
  rw [show -p = 1 + (-(p + 1 + 1) + 1) by abel, Real.rpow_add (T.L_pos b) 1, Real.rpow_one]

@[nc]
theorem const {x : ∀ k, ι k → F} (hx : o.Cheap C x) (big : o.Big C) :
    GCheap o C (fun k => (AGerm.const (x k) : LGerm _ (S k) F)) := by
  obtain ⟨d, hd⟩ := hx.moderate
  exact of_compute_rep big
    ⟨d, hd.mono fun _ hk => GEst.const (.of_bound' (hk.mono fun _ hb =>
      hb.trans (le_abs_self _)))⟩
    (Eventually.of_forall fun k => AGerm.const_rep (x k))
    (fun h => hx.compute h.toValid)

@[nc]
theorem ident (big : o.Big C) :
    GCheap o C (fun k => AGerm.ident (ADom.local (C k).l (S k))) := by
  refine of_compute_rep big ⟨0, ?_⟩ (Eventually.of_forall fun _ => AGerm.ident_rep)
    (fun h => h.cheap)
  simp only [Real.rpow_zero]
  exact Eventually.of_forall fun _ => GEst.ident

@[nc]
theorem zero (big : o.Big C) :
    GCheap o C (fun k => (0 : LGerm _ (S k) F)) :=
  const (x := fun _ _ => 0) (.of_compute big fun _ => .zero) big

private theorem pow_mono (k : κ) {d e : ℝ} (h : d ≤ e) :
    (fun i => (2 ^ (C k).n i : ℝ) ^ d) =O[(C k).l] (fun i => (2 ^ (C k).n i : ℝ) ^ e) :=
  isBigO_of_le _ fun i =>
    have hx : (1 : ℝ) ≤ 2 ^ (C k).n i := one_le_pow₀ one_le_two
    (Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) d)).trans_le
      ((Real.rpow_le_rpow_of_exponent_le hx h).trans (le_abs_self _))

private theorem common (hf : GCheap o C f) {g : ∀ k, LGerm (C k).l (S k) G}
    (hg : GCheap o C g) :
    ∃ d : ℝ, ∀ᶠ k in o.l,
      GEst (fun i => (2 ^ (C k).n i : ℝ) ^ d) (f k) ∧
      GEst (fun i => (2 ^ (C k).n i : ℝ) ^ d) (g k) := by
  obtain ⟨d, hd⟩ := hf.moderate
  obtain ⟨e, he⟩ := hg.moderate
  exact ⟨max d e, (hd.and he).mono fun k h =>
    ⟨h.1.mono (pow_mono k (le_max_left ..)), h.2.mono (pow_mono k (le_max_right ..))⟩⟩

@[nc]
theorem add (hf : GCheap o C f) (hg : GCheap o C g) (big : o.Big C) :
    GCheap o C (fun k => f k + g k) := by
  obtain ⟨d, hd⟩ := hf.common hg
  exact of_compute_rep big ⟨d, hd.mono fun _ z => z.1.add z.2⟩
    (Eventually.of_forall fun k => (f k).rep_ok.add (g k).rep_ok)
    (fun h => (hf.compute h).add (hg.compute h))

@[nc]
theorem neg (hf : GCheap o C f) (big : o.Big C) :
    GCheap o C (fun k => -f k) := by
  obtain ⟨d, hd⟩ := hf.moderate
  exact of_compute_rep big ⟨d, hd.mono fun _ hk => hk.neg⟩
    (Eventually.of_forall fun k => (f k).rep_ok.neg)
    (fun h => (hf.compute h).neg)

@[nc]
theorem sub (hf : GCheap o C f) (hg : GCheap o C g) (big : o.Big C) :
    GCheap o C (fun k => f k - g k) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.neg big) big

@[nc]
theorem pair (hf : GCheap o C f)
    {g : ∀ k, LGerm (C k).l (S k) G} (hg : GCheap o C g) (big : o.Big C) :
    GCheap o C (fun k => (f k).pair (g k)) := by
  obtain ⟨d, hd⟩ := hf.common hg
  exact of_compute_rep big ⟨d, hd.mono fun _ z => z.1.pair z.2⟩
    (Eventually.of_forall fun k => (f k).rep_ok.pair (g k).rep_ok)
    (fun h => (hf.compute h).pair (hg.compute h))

@[nc]
theorem map (hf : GCheap o C f) {L : κ → F →L[ℝ] G}
    (hL : ∀ k, NCConst (L k)) (big : o.Big C) :
    GCheap o C (fun k => (f k).map (L k)) := by
  obtain ⟨d, hd⟩ := hf.moderate
  exact of_compute_rep big ⟨d, hd.mono fun k hk => hk.map (L k)⟩
    (Eventually.of_forall fun k => (f k).rep_ok.map (L k))
    (fun h => ((Outer.Cheap.const hL big).compute h.toValid).clm_apply (hf.compute h))

private theorem weight_mul (k : κ) (d e : ℝ) :
    (fun i => (2 ^ (C k).n i : ℝ) ^ (d + e)) =
      (fun i => (2 ^ (C k).n i : ℝ) ^ d) * (fun i => (2 ^ (C k).n i : ℝ) ^ e) :=
  funext fun _ => Real.rpow_add (pow_pos zero_lt_two _) d e

@[nc]
theorem app {f : ∀ k, LGerm (C k).l (S k) (F →L[ℝ] G)}
    (hf : GCheap o C f) (hg : GCheap o C g) (big : o.Big C) :
    GCheap o C (fun k => (f k).app (g k)) := by
  obtain ⟨d, hd⟩ := hf.common hg
  refine of_compute_rep big ⟨d + d, ?_⟩
    (Eventually.of_forall fun k => (f k).rep_ok.app (g k).rep_ok)
    (fun h => (hf.compute h).clm_apply (hg.compute h))
  filter_upwards [hd] with k hk
  rw [weight_mul]
  exact hk.1.app hk.2

@[nc]
theorem const_smul (hf : GCheap o C f) {r : κ → ℝ}
    (hr : ∀ k, NCConst (r k)) (big : o.Big C) :
    GCheap o C (fun k => r k • f k) := by
  obtain ⟨d, hd⟩ := hf.moderate
  exact of_compute_rep big ⟨d, hd.mono fun k hk => hk.const_smul (r k)⟩
    (Eventually.of_forall fun k => (f k).rep_ok.const_smul (r k))
    (fun h => ((Outer.Cheap.const hr big).compute h.toValid).smul (hf.compute h))

/-- Cheap derivatives via the finite difference rule. -/
@[nc]
theorem der [CompleteSpace F] (hf : GCheap o C f) (big : o.Big C) :
    GCheap o C (fun k => (f k).der) := by
  obtain ⟨d, hd⟩ := hf.moderate
  refine of_compute_rep big ⟨d, hd.mono fun _ hk => hk.der⟩
    (Eventually.of_forall fun k => (f k).rep_ok.der) ?_
  intro β T j x h
  refine h.cheap.fderiv (h.aEst hd zero_lt_one) (.rpow _) (.rpow _) (-1) ?_
  intro y hy he
  exact hf.compute (h.changeArg hy zero_lt_one
    (he.mono fun _ hb => (dist_comm ..).trans_le hb))

@[nc]
theorem dir [CompleteSpace F] (hf : GCheap o C f)
    {v : ∀ k, LGerm (C k).l (S k) E} (hv : GCheap o C v) (big : o.Big C) :
    GCheap o C (fun k => (f k).dir (v k)) :=
  (hf.der big).app hv big

variable {a b : ∀ k, LGerm (C k).l (S k) ℝ}

@[nc]
theorem smul (ha : GCheap o C a) (hf : GCheap o C f) (big : o.Big C) :
    GCheap o C (fun k => a k • f k) := by
  obtain ⟨d, hd⟩ := ha.common hf
  refine of_compute_rep big ⟨d + d, ?_⟩
    (Eventually.of_forall fun k => (a k).rep_ok.smul (f k).rep_ok)
    (fun h => (ha.compute h).smul (hf.compute h))
  filter_upwards [hd] with k hk
  rw [weight_mul]
  exact hk.1.smul hk.2

@[nc]
theorem one (big : o.Big C) :
    GCheap o C (fun k => (1 : LGerm _ (S k) ℝ)) :=
  const (x := fun _ _ => 1) (.of_compute big fun _ => .one) big

@[nc]
theorem mul (ha : GCheap o C a) (hb : GCheap o C b) (big : o.Big C) :
    GCheap o C (fun k => a k * b k) :=
  ha.smul hb big

@[nc]
theorem pow (ha : GCheap o C a) (n : ℕ) (big : o.Big C) :
    GCheap o C (fun k => a k ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (S := S) big)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul ha big

/-- Reciprocal is cheap if it's moderate. -/
theorem unit_inv {f g : ∀ k, LGerm (C k).l (S k) ℝ}
    (hf : GCheap o C f) (hm : GCModerate o C g) (big : o.Big C)
    (h : ∀ᶠ k in o.l, f k * g k = 1) :
    GCheap o C g := by
  apply GCheap.of_compute big hm
  intro β T j x hj
  have e := hj.eventually (P := fun k i y => (f k).rep i y * (g k).rep i y = 1)
    (h.mono fun k hk => by
      have a := (f k).rep_ok.mul (g k).rep_ok
      rw [hk] at a
      exact a.eventually AGerm.one_rep)
  refine ((hf.compute hj).inv ?_).congr (e.mono fun _ he => inv_eq_of_mul_eq_one_right he)
  exact ((hm.compute hj).norm.safe_inv (e.mono fun _ he =>
    norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one he))).mono
      (e.mono fun _ he => ((norm_inv _).symm.trans
        (congrArg norm (inv_eq_of_mul_eq_one_left he))).le)

@[nc]
theorem sum {B : Type} {s : Finset B} {h : ∀ k, B → LGerm (C k).l (S k) F}
    (hf : ∀ y ∈ s, GCheap o C (fun k => h k y)) (big : o.Big C) :
    GCheap o C (fun k => ∑ y ∈ s, h k y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero big
  | @insert y s hy ih =>
    simp only [Finset.sum_insert hy]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih (fun _ hy => hf _ (Finset.mem_insert_of_mem hy))) big

end GCheap

/-! ## Widening -/

variable {J : ∀ k, ι k → Type} {addr : ∀ k i, J k i → ℕ}

private theorem Outer.Free.cap :
    o.Free C (fun k i => 2 ^ ((C k).n i ^ 2)) :=
  of_nc (Eventually.of_forall fun _ =>
    Runs.two_pow (Runs.n.pow (.const 2) (.const 2)) (IsPoly.self.pow 2))

namespace Outer

@[nc]
theorem Ext.widen (C : ∀ k, Ctx (ι k)) (J : ∀ k, ι k → Type)
    (addr : ∀ k i, J k i → ℕ) :
    o.Ext C (fun k => (C k).widen (J k) (addr k)) (fun _ => Sigma.fst) :=
  Ext.of_ext (Eventually.of_forall fun _ => NC.Ext.widen ..)

@[nc]
theorem Big.widen (big : o.Big C) (J : ∀ k, ι k → Type) (addr : ∀ k i, J k i → ℕ) :
    o.Big (fun k => (C k).widen (J k) (addr k)) :=
  big.lift (.widen ..)

theorem Ext.of_widen {q : ∀ k, δ k → (Σ i, J k i)}
    (e : o.Ext C D (fun k i => (q k i).1))
    (ha : o.Free D (fun k i => addr k (q k i).1 (q k i).2)) :
    o.Ext (fun k => (C k).widen (J k) (addr k)) D q where
  size := e.size
  tendsto := e.tendsto.mono fun _ => tendsto_widen_iff.mpr
  inp := e.inp.weave (ha.minNat (Free.cap.lift e))

/-- Reading an unclipped address. -/
theorem Free.widen
    (h : ∀ᶠ k in o.l, ∀ᶠ i in (C k).l, ∀ j, addr k i j ≤ 2 ^ ((C k).n i ^ 2)) :
    o.Free (fun k => (C k).widen (J k) (addr k)) (fun k z => addr k z.1 z.2) :=
  of_nc (h.mono fun _ => Runs.widen)

theorem Short.free_addr {len} (hl : o.Short C len)
    (h : ∀ k i j, addr k i j < len k i) :
    o.Free (fun k => (C k).widen (J k) (addr k)) (fun k z => addr k z.1 z.2) :=
  Free.widen <| hl.unclipped.mono fun k hk => hk.mono fun i hi j => (h k i j).le.trans hi

end Outer

/-- Access the summand: validity of a widened test for any chosen family member,
provided the address can be computed. -/
theorem Outer.Valid.of_widen {q : β → (Σ k, Σ i, J k i)}
    (h : o.Valid C T (fun b => ⟨(q b).1, (q b).2.1⟩))
    (ha : NC.Free T (fun b => addr (q b).1 (q b).2.1 (q b).2.2)) :
    o.Valid (fun k => (C k).widen (J k) (addr k)) T q where
  outer := h.outer
  rate := h.rate
  size := h.size
  inp :=
    have hc := Outer.Free.cap.compute h
    h.inp.weave (ha.minNat hc)
  index := by
    filter_upwards [h.index] with k hk
    intro s hs
    have hs' : ∀ᶠ i in (C k).l, ∀ y, (⟨k, i, y⟩ : Σ k, Σ i, J k i) ∈ s :=
      eventually_widen.mp (eventually_map.mp hs)
    have he := hk.eventually (p := fun z => ∀ y, (⟨z.1, z.2, y⟩ : Σ k, Σ i, J k i) ∈ s)
      (eventually_map.mpr hs')
    exact he.mono fun b hb => hb (q b).2.2

theorem GCValid.of_widen {q : β → (Σ k, Σ i, J k i)} {x}
    (h : GCValid o C S T (fun b => ⟨(q b).1, (q b).2.1⟩) x)
    (ha : Free T (fun b => addr (q b).1 (q b).2.1 (q b).2.2)) :
    GCValid o (fun k => (C k).widen (J k) (addr k)) S T q x :=
  ⟨h.toValid.of_widen ha, h.lands, h.cheap⟩

namespace GCheap

/-- Aggregate over a varying short family, addressed by enumeration index.
For other address conventions, reindex the summand first. -/
theorem aggregate {J : ∀ k, ι k → Type} [∀ k i, Fintype (J k i)]
    {len : ∀ k, ι k → ℕ} (e : ∀ k i, J k i ≃ Fin (len k i))
    {h : ∀ k, LGerm (widen (C k).l (J k)) (S k) F}
    (hf : GCheap o (fun k => (C k).widen (J k) (fun i y => (e k i y).val)) h)
    (hlen : o.Free C len) (hshort : o.Short C len)
    {w} (hw : o.Cheap C w) (big : o.Big C) :
    GCheap o C (fun k => (h k).aggregate (J k) (w k)) := by
  refine of_compute_rep big ?_
    (Eventually.of_forall fun k => (h k).rep_ok.aggregate (J k) (w k)) ?_
  · -- Moderation via that of (weight times length).
    obtain ⟨d, hd⟩ := hf.moderate
    obtain ⟨a, ha⟩ := (hw.mul (hshort.natCast hlen big) big).moderate
    refine ⟨d + a, ?_⟩
    filter_upwards [hd, ha] with k hd ha
    rw [weight_mul]
    refine GEst.aggregate hd (.of_bound' ?_)
    filter_upwards [ha] with i hi
    rw [Fintype.card_congr (e k i), Fintype.card_fin]
    exact hi.trans (le_abs_self _)
  · -- Computation via cheap access to any enumerated summand.
    intro β T j x hx
    refine (hw.compute hx.toValid).smul (Cheap.sum_enum
      (fun b => e (j b).1 (j b).2)
      (hlen.compute hx.toValid) (hshort.compute hx.toValid) ?_)
    intro U ext ha
    let q (z : Σ b, J (j b).1 (j b).2) : Σ k, Σ i, J k i :=
      ⟨(j z.1).1, (j z.1).2, z.2⟩
    exact hf.compute (j := q) ((hx.lift ext).of_widen ha)

end GCheap

end OAI.MathematicalPhysics.NewtonianGravity.Three
