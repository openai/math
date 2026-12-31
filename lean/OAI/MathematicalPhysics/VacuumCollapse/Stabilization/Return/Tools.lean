module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreenFinitary
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return

open scoped Names

open_stabilization_methods

open Stabilization

/-! Slab and whole-line tools for working with returns. -/

public section

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {x : Return I} {r s : ℝ}

namespace Build

abbrev StateV (I : Type) := Phase (I → ℝ)
abbrev FieldV (I : Type) := Ground (I → ℝ)

end Build

open Build

variable {v : StateV I} {u f : FieldV I}

namespace Base

theorem level (h : x.Base r) : 50000 ≤ r := h.est.level

theorem room (h : x.Base r) : 32 ≤ r :=
  (show (32:ℝ) ≤ 50000 by norm_num).trans h.level

theorem high (h : x.Base r) : 32 ≤ r+1 := h.room.trans (le_add_of_nonneg_right zero_le_one)

theorem left (h : x.Base r) : 0 ∈ x.slab := left_mem_Icc.mpr h.pos.le

theorem right (h : x.Base r) : x.P ∈ x.slab := right_mem_Icc.mpr h.pos.le

theorem state (h : x.Base r) (s : ℝ) : x.c.state s x.P = x.X s := by
  simpa only [zero_add] using h.periodic.state (E := I → ℝ) s 0

theorem state_i (h : x.Base r) (s : ℝ) (i : ℤ) : x.c.state s (i*x.P) = x.X s := by
  simpa only [zero_add] using (h.periodic.int_mul i).state (E := I → ℝ) s 0

variable [LabelAPI]

theorem ready (h : x.Base r) {T} : x.m.Ready x.c r T := h.post.ready.mono (subset_univ _)

theorem can (h : x.Base r) {T} (hi : s ≤ r+1) : x.m.Can x.c s T := h.ready.can (.inl hi)

variable [RunAPI]

theorem runs (h : x.Base r) : x.m.Runs x.c 0 x.P := h.ready.runs h.pos Machine.aligned_zero

theorem solve (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1)
    (hv : (x.X s).mem v) (hf : (x.Y s).mem f) :
    x.m.Sol x.c s x.slab f (x.solve (v,f)) ∧ (x.solve (v,f)).pair 0 = v :=
  (h.can hi).solve h.pos Machine.aligned_zero lo hv hf

theorem step (h : x.Base r) (lo : 20 ≤ s) (hu : x.m.Sol x.c s x.slab f u) :
    u.pair x.P = x.A (u.pair 0) + x.kick f :=
  h.ready.endpoint h.pos Machine.aligned_zero (hu.of_le lo) rfl

end Base

/-! ## Uniform costs -/

structure Cost (x y : Return I) (s K : ℝ) : Prop where
  solve : ((x.X s).prod (x.Y s)).op (Wave s x.slab) y.solve K
  A : (x.X s).op (x.X s) y.A K
  kick : (x.Y s).op (x.X s) y.kick K

section

variable [LabelAPI] [RunAPI]

private theorem cost_of_estimate (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1)
    {C} (e : x.m.Estimate x.c s 0 x.P C) : x.Cost x s (C * (1 + x.P)) := by
  have aux {v f D} (hv : x.X s v D) (hf : x.Y s f D) :
      Wave s x.slab (x.solve (v,f)) (C * (1 + x.P) * D) ∧
      x.X s (x.A v + x.kick f) (C * (1 + x.P) * D) := by
    obtain ⟨hu, hv'⟩ := h.solve lo hi ⟨_, hv⟩ ⟨_, hf⟩
    have hw : Wave s x.slab (x.solve (v,f)) (C * (1 + x.P) * D) := by
      simpa only [mul_assoc C, add_mul, one_mul, sub_zero] using
        e.force (hu.of_le lo) lo (A := D) (by rw [hv']; exact hv.2) hf
    have hp := h.step lo hu
    rw [hv'] at hp
    refine ⟨hw, ?_⟩
    rw [← hp, ← h.state]
    exact ⟨hu.fits _ h.right, hw.pair _ h.right⟩
  have hK := mul_nonneg e.nonneg (add_nonneg zero_le_one h.pos.le)
  refine ⟨⟨hK, fun _ _ p => (aux p.1 p.2).1⟩, ?_, ?_⟩
  · refine ⟨hK, fun _ _ hv => ?_⟩
    simpa only [map_zero, add_zero] using
      (aux hv (Shop.force_valid.mono Shop.force_valid.zero (Shop.state_valid.nonneg hv))).2
  · refine ⟨hK, fun _ _ hf => ?_⟩
    simpa only [map_zero, zero_add] using
      (aux (Shop.state_valid.mono Shop.state_valid.zero (Shop.force_valid.nonneg hf)) hf).2

theorem Base.cost (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1) : ∃ K, x.Cost x s K := by
  obtain ⟨C, e⟩ := (h.can hi).estimate h.pos Machine.aligned_zero (le_trans (by norm_num) lo)
  exact ⟨_, cost_of_estimate h lo hi e⟩

theorem Base.A_bound (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1) :
    ((x.X s).op (x.X s)).mem x.A :=
  (h.cost lo hi).imp fun _ => Cost.A

theorem Base.A_mem (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1) (hv : (x.X s).mem v) :
    (x.X s).mem (x.A v) :=
  ⟨_, (h.A_bound lo hi).choose_spec.2 hv.choose_spec⟩

theorem Base.kick_mem (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1) (hf : (x.Y s).mem f) :
    (x.X s).mem (x.kick f) :=
  ⟨_, (h.cost lo hi).choose_spec.kick.2 hf.choose_spec⟩

variable {y : Hy (Return I)}

theorem Limit.cost (l : x.Limit r y) (hb : Ev (y.Base r))
    (plan : Machine.Plan .base y.m x.c r 0 x.P)
    (lo : 20 ≤ s) (hi : s ≤ r+1) :
    ∃ K : ℝ, Ev (x.Cost y s K) := by
  obtain ⟨c, hc, e⟩ := plan.bid s (le_trans (by norm_num) lo) (.of_forall (.inl hi))
  obtain ⟨C, -, b⟩ := Budget.bound_base.mp hc
  refine ⟨C * (1 + x.P), ?_⟩
  filter_upwards [hb, l.period, l.shop, e, b] with _ h hp hs e b
  rw [← hp, ← hs] at e
  rw [abs_one, mul_one] at b
  rw [← hp]
  have hz := cost_of_estimate h lo hi (e.of_erase.mono h.pos.le ((le_abs_self _).trans b))
  constructor
  · unfold X Y slab; rw [← hp, ← hs]; exact hz.solve
  · unfold X; rw [← hs]; exact hz.A
  · unfold X Y slab; rw [← hp, ← hs]; exact hz.kick

end
theorem Nearby.cost [LabelAPI] [RunAPI] {y : Hy (Return I)}
    (h : x.Nearby r y) (l : x.Limit r y) (lo : 20 ≤ s) (hi : s ≤ r+1) :
    ∃ K : ℝ, Ev (x.Cost y s K) :=
  l.cost h.base h.plan lo hi

/-! ## Global operations -/

namespace Force

theorem zero : x.Force s 0 := fun _ _ _ => Shop.force_valid.zero_mem

theorem add {g} (h : x.Force s f) (j : x.Force s g) : x.Force s (f+g) :=
  fun _ _ l => Shop.force_valid.add_mem (h _ _ l) (j _ _ l)

theorem sub {g} (h : x.Force s f) (j : x.Force s g) : x.Force s (f-g) :=
  fun _ _ l => Shop.force_valid.sub_mem (h _ _ l) (j _ _ l)

theorem smul (h : x.Force s f) (a : ℝ) : x.Force s (a • f) :=
  fun _ _ l => Shop.force_valid.smul_mem a (h _ _ l)

theorem of_le (h : x.Force s f) {t} (ht : t ≤ s) : x.Force t f :=
  fun _ _ l => Shop.force_mem_of_le (h _ _ l) ht

theorem slab (h : x.Force s f) (hp : 0 < x.P) : (x.Y s).mem f := h _ _ hp

theorem advance (h : x.Force s f) {p : ℝ} (hp : x.c.Periodic p) :
    x.Force s (Ground.advance p f) := by
  intro a b l
  obtain ⟨K, hK⟩ := h _ _ (add_lt_add_left l p)
  rw [← hp.advance]
  exact ⟨_, Shop.force_advance hK fun _ ht => ⟨add_le_add_left ht.1 _, add_le_add_left ht.2 _⟩⟩

end Force

namespace Global

theorem zero : x.Global s 0 0 := fun _ _ _ => .zero

theorem add {g w} (h : x.Global s f u) (j : x.Global s g w) : x.Global s (f+g) (u+w) :=
  fun _ _ l => (h _ _ l).add (j _ _ l)

theorem sub {g w} (h : x.Global s f u) (j : x.Global s g w) : x.Global s (f-g) (u-w) :=
  fun _ _ l => (h _ _ l).sub (j _ _ l)

theorem smul (h : x.Global s f u) (a : ℝ) : x.Global s (a • f) (a • u) :=
  fun _ _ l => (h _ _ l).smul a

theorem of_le (h : x.Global s f u) {t} (ht : t ≤ s) : x.Global t f u :=
  fun _ _ l => (h _ _ l).of_le ht

theorem slab (h : x.Global s f u) (hp : 0 < x.P) : x.m.Sol x.c s x.slab f u := h _ _ hp

theorem smooth (h : x.Global s f u) : u.Class 2 univ :=
  fun t _ => (h _ _ (lt_add_one t)).smooth t (left_mem_Icc.mpr (lt_add_one t).le)

theorem trace (h : x.Global s f u) (t) : Ground.trace t u = u.pair t :=
  (h.smooth.of_le (by decide)).trace_eq (mem_univ _)

theorem pair_mem (h : x.Global s f u) (t) : (x.c.state s t).mem (u.pair t) :=
  (h _ _ (lt_add_one t)).pair_mem (left_mem_Icc.mpr (lt_add_one t).le)

theorem path_mem (h : x.Global s f u) (hx : x.Base r) (i) : (x.X s).mem (x.path u i) :=
  hx.state_i s i ▸ h.pair_mem _

variable [LabelAPI] [RunAPI]

theorem shift (h : x.Global s f u) (hx : x.Base r) (i : ℤ) :
    x.Global s (advance (i*x.P) f) (advance (i*x.P) u) := by
  let p := (i:ℝ) * x.P
  have hm : x.m.Periodic p := hx.est.period.int_mul i
  have hc : x.c.Periodic p := hx.periodic.int_mul i
  have hw : x.m.Window univ := (hx.ready (T := univ)).window_univ
  have he := hx.ready.advance_op hm.aligned (mapsTo_univ ..) hw h.smooth
  intro a b l
  have hs := h _ _ (add_lt_add_left l p)
  have hg : MapsTo (· + p) (Icc a b) (Icc (a+p) (b+p)) :=
    fun _ ht => ⟨add_le_add_left ht.1 _, add_le_add_left ht.2 _⟩
  rw [← hm.advance, ← hc.advance]
  exact ⟨hs.wave.imp fun _ w => Wave_advance w hg, hs.fits.advance hg, hs.smooth.advance hg,
    fun t ht => by rw [he (mem_univ t)]; exact hs.eqn _ (hg ht)⟩

theorem path_succ (h : x.Global s f u) (hx : x.Base r) (lo : 20 ≤ s) (i : ℤ) :
    x.path u (i+1) = x.A (x.path u i) + x.kick (advance (i*x.P) f) := by
  have hm := hx.step lo ((h.shift hx i).slab hx.pos)
  rw [pair_advance, pair_advance, zero_add, add_comm] at hm
  unfold path
  rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
  exact hm

theorem defect (h : x.Global s 0 u) (hx : x.Base r) (lo : 20 ≤ s) :
    Green.defect x.A (x.path u) = 0 := by
  funext i
  have hp := h.path_succ hx lo (i-1)
  rw [sub_add_cancel, show advance _ (0 : FieldV I) = 0 from rfl, map_zero, add_zero] at hp
  rw [Green.defect_apply, hp, sub_self]; rfl

theorem ext_path (h : x.Global s f u) (hx : x.Base r) (lo : 20 ≤ s)
    {w} (hw : x.Global s f w) (e : x.path u = x.path w) : u = w := by
  funext t
  obtain ⟨i, ht⟩ := (existsUnique_sub_zsmul_mem_Ico hx.pos t 0).exists
  rw [zero_add, zsmul_eq_mul] at ht
  have eq := hx.runs.unique
    (((h.shift hx i).slab hx.pos).of_le lo)
    (((hw.shift hx i).slab hx.pos).of_le lo)
    (by rw [pair_advance, pair_advance, zero_add]; exact congrFun e i)
    (Ico_subset_Icc_self ht)
  rwa [advance_apply, advance_apply, sub_add_cancel] at eq

end Global

omit [Fintype I] in
theorem path_zero (x : Return I) (u : FieldV I) : x.path u 0 = u.pair 0 := by
  rw [path, Int.cast_zero, zero_mul]
/-! ## Iterating twists -/

namespace twists

variable {Z : Type} {T : Z → Z} {g : Z → FieldV I}

omit [Fintype I] in
theorem shift (h : x.twists T g) (z) : advance x.P (g z) = g (T z) :=
  funext (h z)

theorem pair (h : x.twists T g) (z t) :
    (g z).pair (t+x.P) = (g (T z)).pair t := by
  rw [← pair_advance, h.shift]

omit [Fintype I] in
theorem iterate (h : x.twists T g) (n : ℕ) : (x.rep n).twists (T^[n]) g := by
  show ∀ z t, g z (t + n*x.P) = g (T^[n] z) t
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, Function.iterate_zero_apply,
             implies_true]
  | succ n ih =>
    intro z t
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih, Function.iterate_succ_apply]

variable [AddCommGroup Z] [Module ℝ Z] {S : Z ≃ₗ[ℝ] Z}

omit [Fintype I] in
theorem int (h : x.twists S g) (i : ℤ) (z t) :
    g z (t + i*x.P) = g ((S ^ i) z) t := by
  induction i using Int.induction_on generalizing z with
  | zero => rw [Int.cast_zero, zero_mul, add_zero, zpow_zero]; rfl
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, h, ih, zpow_add, zpow_one]
    rfl
  | pred i ih =>
    rw [zpow_sub, zpow_one, LinearEquiv.mul_apply, ← ih]
    have e := h (S⁻¹ z) (t + ((-i-1 : ℤ):ℝ)*x.P)
    rw [show S (S⁻¹ z) = z from S.apply_symm_apply z] at e

    rw [← e, add_assoc, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_add_cancel]

omit [Fintype I] in
theorem shift_i (h : x.twists S g) (i : ℤ) (z) : advance (i*x.P) (g z) = g ((S ^ i) z) :=
  funext (h.int i z)

theorem path (h : x.twists S g) (i : ℤ) (z) : x.path (g z) i = (g ((S ^ i) z)).pair 0 := by
  rw [← h.shift_i, pair_advance, zero_add]; rfl

end twists
theorem twists.unique [LabelAPI] [RunAPI]
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] {S : Z ≃ₗ[ℝ] Z} {u w f : Z → FieldV I}
    (hu : x.twists S u) (hw : x.twists S w)
    (hx : x.Base r) (lo : 20 ≤ s)
    (h : ∀ z, x.Global s (f z) (u z)) (j : ∀ z, x.Global s (f z) (w z))
    (e : ∀ z, (u z).pair 0 = (w z).pair 0) :
    u = w :=
  funext fun z => (h z).ext_path hx lo (j z)
    (funext fun i => by rw [hu.path, hw.path, e])

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Z ≃ₗ[ℝ] Z} {α : ℝ}

theorem Grows.orbit [FiniteDimensional ℝ Z] (h : Grows S α)
    {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) (A : Z →ₗ[ℝ] E) (ha : ∀ z, p.mem (A z)) (z : Z) :
    (Green.past p α).mem (fun i => A ((S ^ i) z)) := by
  obtain ⟨M, hM⟩ := hp.finite_upper A ha
  obtain ⟨C, h⟩ := h
  have w i (hi : i ≤ 0) : p (A ((S ^ i) z)) (M * C * ‖z‖ * Green.weight α i) := by
    rw [mul_right_comm, mul_assoc M, mul_assoc M]
    exact hM.2 (h i hi z)
  exact ⟨_, by simpa using hp.nonneg (w 0 le_rfl), w⟩

theorem twists.history [FiniteDimensional ℝ Z]
    {u : Z →ₗ[ℝ] FieldV I} (hu : x.twists S u) (h : Grows S α)
    {f : Z → FieldV I} (hg : ∀ z, x.Global s (f z) (u z)) (z : Z) :
    (Green.past (x.X s) α).mem (x.path (u z)) := by
  let A := (Ground.trace 0).comp u
  have e z : A z = (u z).pair 0 := (hg z).trace _
  have ha z : (x.X s).mem (A z) := by rw [e]; exact (hg z).pair_mem _
  rw [show x.path (u z) = (fun i => A ((S ^ i) z)) from funext fun i => by rw [hu.path, e]]
  exact h.orbit Shop.state_valid A ha z

/-! ## Bounds out of a coordinate space -/

namespace Build

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

theorem clm_bound {rln : Hy ℝ → Hy ℝ → Prop} [GRel rln .base]
    {T : Hy (V n →L[ℝ] Y)} (h : ∀ a : V n, GBound rln Gauge.ofNorm (T a) 1) :
    GBound rln Gauge.ofNorm T 1 := by
  have v := (Gauge.ofNorm_valid (E:=Y)).evValid
  have op : GBound rln (Gauge.ofNorm.op Gauge.ofNorm) (⇑T) 1 := by
    apply Gauge.ofNorm_valid.evValid.op_of_unit v (.of_forall fun _ _ _ => T.map_smul _ _)
    intro x hx
    have c (i : Fin n) : x i ≲[.base] 1 :=
      Budget.bound_base.mpr (.of_abs_le (hx.mono fun b =>
        by rw [abs_one]; exact (norm_le_pi_norm x i).trans b))
    let e := Pi.basisFun ℝ (Fin n)
    have sm : GBound rln Gauge.ofNorm (∑ i, (x i) • T (e i)) 1 := by
      exact v.sum fun i _ => by simpa only [one_mul] using v.smul (c i) (h (e i))
    refine sm.congr (.of_forall ?_)
    intro _
    simp only [← map_smul, ← map_sum]
    exact congrArg T (e.sum_repr x)
  exact op.map (.of_forall fun _ b => T.opNorm_le_bound b.1 (fun _ => b.2 le_rfl))

theorem clm_box {B : Hy Ultra.Box} {T : HC (V n →L[ℝ] Y)}
    (h : ∀ a : V n, T a ≲g[Gauge.ofNorm.box B] 1) :
    T ≲g[Gauge.ofNorm.box B] 1 := by
  refine Gauge.ofNorm_valid.evValid.box_iff.mpr fun f hf => clm_bound fun a =>
    ((h a).face_coeff hf).congr (.of_forall ?_)
  intro _
  let A := ContinuousLinearMap.apply ℝ Y a
  change _ = A (B.coeff f.axes (f.pull T))
  rw [Ultra.Box.coeff, Ultra.Box.coeff, map_smul, map_cdif]
  rfl

end Build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return
