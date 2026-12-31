module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

variable {κ α β A B E F : Type} {S : Late κ α} {T : Late κ β}
variable [Encode A] [Encode B]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

section
variable {m : Mode} {r p d : ℝ}

namespace Late

/-- Family of computation contexts indexed by the late parameters. -/
structure Family (κ : Type) where
  α : κ → Type
  C : (k : κ) → Ctx (α k)
  big : ∀ k, Tendsto (C k).n (C k).l atTop
  outer : Filter κ
  diag : ∃ g : κ → ℕ, Tendsto g outer atTop
  rate : κ → ℝ := fun _ => 1
  rate_pos : ∀ k, 0 < rate k := by intros; exact zero_lt_one
  rate_le_one : ∀ k, rate k ≤ 1 := by intros; exact le_rfl

namespace Family

variable (J : Family κ)

def late : Late κ (Sigma J.α) where
  outer := J.outer
  n a := (J.C a.1).n a.2
  inp a := (J.C a.1).inp a.2
  fiber k := map (Sigma.mk k) (J.C k).l
  proj := Sigma.fst
  small k := (J.C k).small
  big k := tendsto_map'_iff.mpr (J.big k)
  proj_ok _ := eventually_map.mpr (Eventually.of_forall fun _ => rfl)
  diag := J.diag
  rate := J.rate
  rate_pos := J.rate_pos
  rate_le_one := J.rate_le_one

theorem eventually_l {P : Sigma J.α → Prop} :
    (∀ᶠ a in J.late.l, P a) ↔ ∀ᶠ k in J.outer, ∀ᶠ b in (J.C k).l, P ⟨k, b⟩ := Iff.rfl

theorem ext_mk (k : κ) : NC.Ext (J.late.ctx k) (J.C k) (Sigma.mk k) :=
  ⟨fun _ => rfl, tendsto_map, Runs.inp (C := J.C k)⟩

theorem runs_iff {k : κ} {w : Sigma J.α → A} :
    Runs m (J.late.ctx k) w ↔ Runs m (J.C k) (fun b => w ⟨k, b⟩) := by
  refine ⟨fun h => h.lift (J.ext_mk k), fun h => ?_⟩
  cases isEmpty_or_nonempty (J.α k)
  · exact Runs.of_encode ((Runs.const 0).congr (eventually_map.mpr
      (Eventually.of_forall fun b => isEmptyElim b)))
  · let π : Sigma J.α → J.α k := Function.invFun (Sigma.mk k)
    have hp : Function.LeftInverse π (Sigma.mk k) :=
      Function.leftInverse_invFun sigma_mk_injective
    have hq : ∀ᶠ a in (J.late.ctx k).l, (⟨k, π a⟩ : Sigma J.α) = a :=
      eventually_map.mpr (Eventually.of_forall fun b => congrArg _ (hp b))
    exact h.reindex (p := π)
      (tendsto_map'_iff.mpr (hp.id ▸ tendsto_id))
      (hq.mono fun _ ha => congrArg J.late.n ha)
      (hq.mono fun _ ha => congrArg J.late.inp ha)
      (hq.mono fun _ ha => congrArg w ha)

private theorem witness_iff {k : κ} (P : Sigma J.α → RWord → Prop) :
    (∃ w, Runs m (J.late.ctx k) w ∧ ∀ᶠ a in J.late.fiber k, P a (w a)) ↔
    (∃ w, Runs m (J.C k) w ∧ ∀ᶠ b in (J.C k).l, P ⟨k, b⟩ (w b)) := by
  constructor
  · rintro ⟨w, h, hw⟩
    exact ⟨_, J.runs_iff.mp h, hw⟩
  · rintro ⟨w, h, hw⟩
    let w' : Sigma J.α → RWord := Function.extend (Sigma.mk k) w (fun _ => [])
    have he (b) : w' ⟨k, b⟩ = w b := sigma_mk_injective.extend_apply ..
    exact ⟨w', J.runs_iff.mpr (h.congr (Eventually.of_forall fun b => (he b).symm)),
      eventually_map.mpr (hw.mono fun b hb => (he b).symm ▸ hb)⟩

theorem runsR_iff {k : κ} {x : Sigma J.α → E} :
    RunsR m (J.late.ctx k) x ↔ RunsR m (J.C k) (fun b => x ⟨k, b⟩) :=
  forall_congr' fun i =>
    J.witness_iff (fun a w => dist (x a) (unword E w) ≤ (J.late.ctx k).eps i a)

theorem approx_iff {k : κ} {x : Sigma J.α → E} :
    Approx m (J.late.ctx k) p x ↔ Approx m (J.C k) p (fun b => x ⟨k, b⟩) :=
  J.witness_iff (fun a w => dist (x a) (unword E w) ≤ J.late.L a ^ (-p))

open Asymptotics in
theorem cheap_bounded {J : Family κ} {x : Sigma J.α → E}
    (h : ∀ k, RunsR .nc (J.C k) (fun b => x ⟨k, b⟩) ∧
      (fun b => x ⟨k, b⟩) =O[(J.C k).l] (1 : J.α k → ℝ)) :
    Cheap J.late x :=
  Cheap.of_nc (.of_bounded_fiber (.of_forall fun k => by exact (isBigO_one_iff ℝ).mp (h k).2))
    (.of_forall fun k => J.runsR_iff.mpr (h k).1)

end Family

end Late

/-! ## Introduction -/

private def emptyCtx : Ctx Empty where
  n _ := 0
  l := ⊥
  inp _ := 0
  small := IsPoly.const _

private theorem runs_empty : Runs m emptyCtx (fun a => (Empty.elim a : A)) :=
  Runs.of_encode ((Runs.const 0).congr (Eventually.of_forall fun a => a.elim))

-- Bundle tests for the specifications. Nonempty even with impossible guards.
private structure Trial {Y : Type} (R : ℕ → A → Y → Prop) where
  β : Type
  C : Ctx β
  w : β → A
  y : β → Y
  big : Tendsto C.n C.l atTop
  runs : Runs .nc C w
  valid : ∀ᶠ b in C.l, R (C.n b) (w b) (y b)

private instance {Y : Type} (R : ℕ → A → Y → Prop) : Nonempty (Trial R) :=
  ⟨⟨Empty, emptyCtx, Empty.elim, Empty.elim, tendsto_bot, runs_empty,
    Eventually.of_forall fun a => a.elim⟩⟩

private structure TrialR {Y : Type} (R : ℕ → A → E → Y → Prop) where
  β : Type
  C : Ctx β
  w : β → A
  x : β → E
  y : β → Y
  big : Tendsto C.n C.l atTop
  runs : Runs .nc C w
  runsR : RunsR .nc C x
  valid : ∀ᶠ b in C.l, R (C.n b) (w b) (x b) (y b)

private instance {Y : Type} (R : ℕ → A → E → Y → Prop) : Nonempty (TrialR R) :=
  ⟨⟨Empty, emptyCtx, Empty.elim, Empty.elim, Empty.elim, tendsto_bot,
    runs_empty, (fun _ => ⟨_, Runs.const [], Eventually.of_forall fun a => a.elim⟩),
    Eventually.of_forall fun a => a.elim⟩⟩

variable {l : Filter κ}

theorem eventually_predictD {R : κ → ℕ → A → B → Prop}
    (hr : 0 < r) (hl : ∃ g : κ → ℕ, Tendsto g l atTop)
    (h : ∀ ⦃α : Type⦄ (S : Late κ α), S.outer = l → S.rate = 1 →
      ∀ w y, Free S w →
      (∀ᶠ a in S.l, R (S.proj a) (S.n a) (w a) (y a)) → Free S y) :
    ∀ᶠ k in l, PredictD r (R k) := by
  suffices hs : ∀ᶠ k in l, ∀ t : Trial (R k), Runs (.rate r) t.C t.y from
    hs.mono fun _ hk β C w y hb hw hv => hk ⟨β, C, w, y, hb, hw, hv⟩
  refine Late.eventually_all_of_choice (fun t => ?_)
  let J : Late.Family κ := {
    α := fun k => (t k).β
    C := fun k => (t k).C
    big := fun k => (t k).big
    outer := l
    diag := hl
  }
  let w := fun a : Sigma J.α => (t a.1).w a.2
  let y := fun a : Sigma J.α => (t a.1).y a.2
  have hw : Free J.late w :=
    .of_nc (Eventually.of_forall fun k => J.runs_iff.mpr (t k).runs)
  have hy := h J.late rfl rfl w y hw (J.eventually_l.mpr
    (Eventually.of_forall fun k => (t k).valid))
  exact (hy r hr).mono fun _ hk => (J.runs_iff.mp hk).rate_mono (mul_one _).le

theorem eventually_predictA {R : κ → ℕ → A → F → Prop}
    (hr : 0 < r) (hl : ∃ g : κ → ℕ, Tendsto g l atTop)
    (h : ∀ ⦃α : Type⦄ (S : Late κ α), S.outer = l → S.rate = 1 →
      ∀ w y, Free S w →
      (∀ᶠ a in S.l, R (S.proj a) (S.n a) (w a) (y a)) → Cheap S y) :
    ∀ᶠ k in l, PredictA r p (R k) := by
  suffices hs : ∀ᶠ k in l, ∀ t : Trial (R k), Approx (.rate r) t.C p t.y from
    hs.mono fun _ hk β C w y hb hw hv => hk ⟨β, C, w, y, hb, hw, hv⟩
  refine Late.eventually_all_of_choice (fun t => ?_)
  let J : Late.Family κ := {
    α := fun k => (t k).β
    C := fun k => (t k).C
    big := fun k => (t k).big
    outer := l
    diag := hl
  }
  let w := fun a : Sigma J.α => (t a.1).w a.2
  let y := fun a : Sigma J.α => (t a.1).y a.2
  have hw : Free J.late w :=
    .of_nc (Eventually.of_forall fun k => J.runs_iff.mpr (t k).runs)
  have hy := h J.late rfl rfl w y hw (J.eventually_l.mpr
    (Eventually.of_forall fun k => (t k).valid))
  exact (hy.approx r hr p).mono fun _ hk => (J.approx_iff.mp hk).rate_mono (mul_one _).le

theorem eventually_predictExact {R : κ → ℕ → A → E → F → Prop}
    (hr : 0 < r) (hl : ∃ g : κ → ℕ, Tendsto g l atTop)
    (b : ℝ)
    (hbound : ∀ᶠ k in l, ∀ᶠ n in atTop, ∀ w x y, R k n w x y → ‖x‖ ≤ (2 ^ n : ℝ) ^ b)
    (h : ∀ ⦃α : Type⦄ (S : Late κ α), S.outer = l → S.rate = 1 →
      ∀ w x y, Free S w → Cheap S x →
      (∀ᶠ a in S.l, R (S.proj a) (S.n a) (w a) (x a) (y a)) → Cheap S y) :
    ∀ᶠ k in l, PredictExact r p (R k) := by
  suffices hs : ∀ᶠ k in l, ∀ t : TrialR (R k), Approx (.rate r) t.C p t.y from
    hs.mono fun _ hk β C w x y hb hw hx hv => hk ⟨β, C, w, x, y, hb, hw, hx, hv⟩
  refine Late.eventually_all_of_choice (fun t => ?_)
  let J : Late.Family κ := {
    α := fun k => (t k).β
    C := fun k => (t k).C
    big := fun k => (t k).big
    outer := l
    diag := hl
  }
  let w := fun a : Sigma J.α => (t a.1).w a.2
  let y := fun a : Sigma J.α => (t a.1).y a.2
  have hw : Free J.late w :=
    .of_nc (Eventually.of_forall fun k => J.runs_iff.mpr (t k).runs)
  let x := fun a : Sigma J.α => (t a.1).x a.2
  have hm : J.late.Moderate x :=
    ⟨b, J.eventually_l.mpr (hbound.mono fun k hk =>
      (((t k).big.eventually hk).and (t k).valid).mono fun _ z => z.1 _ _ _ z.2)⟩
  have hx : Cheap J.late x :=
    .of_nc hm (Eventually.of_forall fun k => J.runsR_iff.mpr (t k).runsR)
  have hy := h J.late rfl rfl w x y hw hx (J.eventually_l.mpr
    (Eventually.of_forall fun k => (t k).valid))
  exact (hy.approx r hr p).mono fun _ hk => (J.approx_iff.mp hk).rate_mono (mul_one _).le

theorem predict_of_lipschitz {R R' : ℕ → A → E → F → Prop}
    (h : PredictExact r (p + 1) R')
    (hbound : ∀ᶠ n in atTop, ∀ w x y, R n w x y → ‖y‖ ≤ (2 ^ n : ℝ) ^ d)
    (hlip : ∀ᶠ n in atTop, ∀ w x y x', R n w x y → dist x x' ≤ (2 ^ n : ℝ) ^ (-d) →
      ∃ y', R' n w x' y' ∧ dist y y' ≤ (2 ^ n : ℝ) ^ (d - 1) * dist x x') :
    Predict r p d R where
  bound := hbound
  approx q hq hqp β C w x y hb hw hx hv := by
    obtain ⟨z, hz, he⟩ := hx
    let x' a := unword E (z a)
    have hp : ∀ᶠ a in C.l, ∃ y', R' (C.n a) (w a) (x' a) y' ∧
        dist y' (y a) ≤ (2 ^ C.n a : ℝ) ^ (-(q + 1)) := by
      refine (((hb.eventually hlip).and hv).and he).mono ?_
      rintro a ⟨⟨hl, hv⟩, he⟩
      have h1 : (1 : ℝ) ≤ 2 ^ C.n a := one_le_pow₀ one_le_two
      obtain ⟨y', hv', he'⟩ := hl _ _ _ (x' a) hv (he.trans
        (Real.rpow_le_rpow_of_exponent_le h1
          (neg_le_neg (le_add_of_nonneg_left hq))))
      have hp := zero_lt_one.trans_le h1
      refine ⟨y', hv', (dist_comm ..).trans_le (he'.trans
        ((mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos hp _).le).trans ?_))⟩
      rw [← Real.rpow_add hp, show d - 1 + -(q + d) = -(q + 1) by abel]
    obtain ⟨y', hy⟩ := Filter.skolem.mp hp
    have ht := h hb hw (RunsR.unword hz) (hy.mono fun _ s => s.1)
    exact (ht.mono (add_le_add hqp le_rfl)).of_dist hb (hy.mono fun _ s => s.2)

/-! ## Elimination -/

section

variable {R : ℕ → A → E → F → Prop} {C : Ctx α}
variable {w : α → A} {x : α → E} {y : α → F}

/-- Single use with operands available at rate s. -/
theorem Predict.apply (h : Predict r p d R) {q s : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : Tendsto C.n C.l atTop)
    (hw : Runs (.rate s) C w) (hx : Approx (.rate s) C (q + d) x)
    (hv : ∀ᶠ a in C.l, R (C.n a) (w a) (x a) (y a)) :
    Approx (.rate (s + r)) C q y := by
  obtain ⟨z, hz, he⟩ := hx
  have hi := Runs.extra (m := .nc) (hx := (hw.pair hz).small)
  exact Approx.rate_supply (hw.pair hz)
    (h.approx q hq hqp hb hi.fst ⟨z, hi.snd, he⟩ hv) hs hr

theorem Predict.weaken {r' p' d' : ℝ} (h : Predict r p d R)
    (hr : r ≤ r') (hp : p' ≤ p) (hd : d ≤ d') : Predict r' p' d' R where
  bound := h.bound.mono fun _ hb w x y hv => (hb w x y hv).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hd)
  approx q hq hqp _ _ _ _ _ hb hw hx hv :=
    (h.approx q hq (hqp.trans hp) hb hw (hx.mono (add_le_add le_rfl hd)) hv).rate_mono hr

theorem Predict.restrict {R' : ℕ → A → E → F → Prop} (h : Predict r p d R)
    (hle : ∀ᶠ n in atTop, ∀ w x y, R' n w x y → R n w x y) : Predict r p d R' where
  bound := (h.bound.and hle).mono fun _ z w x y hv => z.1 w x y (z.2 w x y hv)
  approx q hq hqp _ _ _ _ _ hb hw hx hv :=
    h.approx q hq hqp hb hw hx (((hb.eventually hle).and hv).mono fun _ z => z.1 _ _ _ z.2)

end

-- Specialize from the varying relation on total filter.
theorem Late.eventually_fiber {P : κ → α → Prop}
    (h : ∀ᶠ a in S.l, P (S.proj a) a) :
    ∀ᶠ k in S.outer, ∀ᶠ a in S.fiber k, P k a :=
  (S.eventually_l.mp h).mono fun k hk => (hk.and (S.proj_ok k)).mono fun _ z => z.2 ▸ z.1

private theorem half_rate_add (s a : ℝ) : s / 2 * a + s / 2 * a ≤ s * a := by
  rw [← add_mul, add_halves]

end

variable {r p : κ → ℝ} {w : α → A}

theorem free_of_predictD {R : κ → ℕ → A → B → Prop} {v : α → B}
    (h : ∀ᶠ k in S.outer, PredictD (r k) (R k))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in S.outer, r k ≤ ε * S.rate k)
    (hw : Free S w)
    (hv : ∀ᶠ a in S.l, R (S.proj a) (S.n a) (w a) (v a)) : Free S v := by
  intro s hs
  have hr' := hr _ (half_pos hs)
  have hw' := hw _ (half_pos hs)
  have hv' := Late.eventually_fiber (P := fun k a => R k (S.n a) (w a) (v a)) hv
  refine (((h.and hr').and hw').and hv').mono ?_
  rintro k ⟨⟨⟨hp, hr⟩, hw⟩, hv⟩
  have ht := (mul_pos (half_pos hs) (S.rate_pos k)).le
  exact (hw.rate_supply ((hp (S.big k) (Runs.extra (hx := hw.small)) hv).rate_mono hr)
    ht ht).rate_mono (half_rate_add ..)

variable {x : α → E} {y : α → F}

theorem cheap_of_predictA {R : κ → ℕ → A → F → Prop}
    (h : ∀ᶠ k in S.outer, PredictA (r k) (p k) (R k))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in S.outer, r k ≤ ε * S.rate k)
    (hp : Tendsto p S.outer atTop)
    (hw : Free S w) (hm : S.Moderate y)
    (hv : ∀ᶠ a in S.l, R (S.proj a) (S.n a) (w a) (y a)) : Cheap S y := by
  refine ⟨hm, fun s hs q => ?_⟩
  have hr' := hr _ (half_pos hs)
  have hw' := hw _ (half_pos hs)
  have hp' := hp.eventually (eventually_ge_atTop q)
  have hv' := Late.eventually_fiber (P := fun k a => R k (S.n a) (w a) (y a)) hv
  refine ((h.and (hr'.and hp')).and (hw'.and hv')).mono ?_
  rintro k ⟨⟨h, hr, hp⟩, hw, hv⟩
  have ht := (mul_pos (half_pos hs) (S.rate_pos k)).le
  have ha := h (S.big k) (Runs.extra (hx := hw.small)) hv
  exact (Approx.rate_supply hw ((ha.rate_mono hr).mono hp) ht ht).rate_mono (half_rate_add ..)

theorem cheap_of_predict {R : κ → ℕ → A → E → F → Prop} {d : ℝ}
    (h : ∀ᶠ k in S.outer, Predict (r k) (p k) d (R k))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in S.outer, r k ≤ ε * S.rate k)
    (hp : Tendsto p S.outer atTop)
    (hw : Free S w) (hx : Cheap S x)
    (hv : ∀ᶠ a in S.l, R (S.proj a) (S.n a) (w a) (x a) (y a)) : Cheap S y := by
  have hv' := Late.eventually_fiber (P := fun k a => R k (S.n a) (w a) (x a) (y a)) hv
  have hm : S.Moderate y :=
    ⟨d, S.eventually_l.mpr ((h.and hv').mono fun k z =>
      (((S.big k).eventually z.1.bound).and z.2).mono fun _ s => s.1 _ _ _ s.2)⟩
  refine ⟨hm, fun s hs q => ?_⟩
  have hr' := hr _ (half_pos hs)
  have hw' := hw _ (half_pos hs)
  have hx' := hx.approx _ (half_pos hs) (max 0 q + d)
  have hp' := hp.eventually (eventually_ge_atTop (max 0 q))
  refine ((h.and (hr'.and hp')).and (hw'.and (hx'.and hv'))).mono ?_
  rintro k ⟨⟨h, hr, hp⟩, hw, hx, hv⟩
  have ht := (mul_pos (half_pos hs) (S.rate_pos k)).le
  have ha := (h.weaken hr le_rfl le_rfl).apply (le_max_left ..) hp ht ht (S.big k) hw hx hv
  exact (ha.rate_mono (half_rate_add ..)).mono (le_max_right ..)

end OAI.MathematicalPhysics.NewtonianGravity.NC

end
end

/-!
## Freezing an outer finite choice; resizing

Two additional tricks for the late calculus.

Some estimates/algorithms depend on an auxiliary index (e.g. choice of
an isolated access), from a finite range for each fixed design. To
prove a computation cheap, it suffices to do it when this choice is
fixed for each design, provided the index is itself free.

Uniformity across designs still matters: the premise is for **every
assignment** of a choice to each design. This lets us obtain the needed
uniform bounds by considering the worst choices.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Set Filter

variable {κ α ι A E : Type}

variable {S : Late κ α} {idx : α → ι}

/-- Finitely many choices at each outer parameter. -/
@[expose] public def Late.FiniteChoices (S : Late κ α) (idx : α → ι) : Prop :=
  ∀ᶠ k in S.outer, ∃ t : Set ι, t.Finite ∧ ∀ᶠ a in S.fiber k, idx a ∈ t

private lemma all_choices [Nonempty ι] {l : Filter κ} {P : κ → ι → Prop}
    (h : ∀ j : κ → ι, ∀ᶠ k in l, P k (j k)) :
    ∀ᶠ k in l, ∀ i, P k i :=
  (h (fun k => Classical.epsilon fun i => ¬ P k i)).mono fun k hk i =>
    by_contra fun hn => (Classical.epsilon_spec (p := fun i => ¬ P k i) ⟨i, hn⟩) hk

private lemma ctx_ext {C D : Ctx α} (hn : C.n = D.n) (hi : C.inp = D.inp)
    (hl : C.l = D.l) : C = D := by
  cases C; cases D
  dsimp only at *
  subst_vars
  rfl

private lemma on_choice (S : Late κ α) (idx : α → ι) (j : κ → ι) (k : κ) :
    (S.on {a | idx a = j (S.proj a)}).ctx k = (S.ctx k).on {a | idx a = j k} := by
  refine ctx_ext rfl rfl (Filter.ext fun p => ?_)
  change (∀ᶠ a in S.fiber k ⊓ 𝓟 {a | idx a = j (S.proj a)}, a ∈ p) ↔
    ∀ᶠ a in S.fiber k ⊓ 𝓟 {a | idx a = j k}, a ∈ p
  rw [eventually_inf_principal, eventually_inf_principal]
  refine eventually_congr ((S.proj_ok k).mono fun a ha => ?_)
  simp only [mem_ofPred_eq, ha]

private lemma glue_eventually {l : Filter α}
    (ht : ∃ t : Set ι, t.Finite ∧ ∀ᶠ a in l, idx a ∈ t) {P : α → Prop}
    (h : ∀ i : ι, ∀ᶠ a in l, idx a = i → P a) :
    ∀ᶠ a in l, P a := by
  obtain ⟨t, hf, hm⟩ := ht
  have := hf.to_subtype
  have ha : ∀ᶠ a in l, ∀ i : t, idx a = i → P a := eventually_all.mpr fun i => h i
  exact (ha.and hm).mono fun a h => h.1 ⟨_, h.2⟩ rfl

private lemma glue_runs [Encode ι] [Encode A] {m : Mode} {C : Ctx α} {x : α → A}
    (hi : Runs m C idx) (ht : ∃ t : Set ι, t.Finite ∧ ∀ᶠ a in C.l, idx a ∈ t)
    (h : ∀ i : ι, Runs m (C.on {a | idx a = i}) x) :
    Runs m C x := by
  obtain ⟨t, hf, hm⟩ := ht
  have := hf.to_subtype
  exact Runs.cover (fun i : t => hi.eq (.const i.val))
    (hm.mono fun a ha => ⟨⟨_, ha⟩, rfl⟩) (fun i => h i)

/-- To show `Free`, one can freeze a finite choice. -/
public lemma Free.freeze [Nonempty ι] [Encode ι] [Encode A] {x : α → A}
    (hi : Free S idx) (hf : S.FiniteChoices idx)
    (h : ∀ j : κ → ι, Free (S.on {a | idx a = j (S.proj a)}) x) :
    Free S x := by
  intro r hr
  have ha : ∀ᶠ k in S.outer, ∀ i,
      Runs (.rate (r * S.rate k)) ((S.ctx k).on {a | idx a = i}) x :=
    all_choices fun j => (h j r hr).mono fun k hk => by
      rw [on_choice] at hk
      exact hk
  filter_upwards [hi r hr, hf, ha] with k a b c
  exact glue_runs a b c

private lemma hard_choice [Nonempty ι] (P : ℕ → ι → Prop)
    (h : ∀ i, Monotone (fun n => P n i)) (b : ℕ) :
    ∃ i, ∀ n ≤ b, P n i → ∀ j, P n j := by
  classical
  let F := (Finset.range (b + 1)).filter (fun n => ∃ i, ¬ P n i)
  have bad {n : ℕ} {i} (hn : n ≤ b) (hi : ¬ P n i) : n ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), i, hi⟩
  by_cases hn : F.Nonempty
  · obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp (F.max'_mem hn)
    refine ⟨i, fun n hb hp j => by_contra fun hj => ?_⟩
    exact hi (h i (F.le_max' n (bad hb hj)) hp)
  · exact ⟨Classical.ofNonempty, fun _ hb _ _ => by_contra fun hj => hn ⟨_, bad hb hj⟩⟩

/-- Outer power bounds can be shown after freezing a finite choice. -/
public lemma Late.Moderate.freeze [Nonempty ι] [Norm E] {x : α → E}
    (hf : S.FiniteChoices idx)
    (h : ∀ j : κ → ι, (S.on {a | idx a = j (S.proj a)}).Moderate x) :
    S.Moderate x := by
  obtain ⟨g, hg⟩ := S.diag
  let Q (d : ℝ) (a : α) := ‖x a‖ ≤ S.L a ^ d
  let P (k : κ) (d : ℝ) (i : ι) := ∀ᶠ a in S.fiber k, idx a = i → Q d a
  have pm k i {d d' : ℝ} (hd : d ≤ d') (hp : P k d i) : P k d' i :=
    hp.mono fun a ha eq => (ha eq).trans
      (Real.rpow_le_rpow_of_exponent_le (S.one_le_L a) hd)
  choose j hj using fun k => hard_choice (fun n => P k n)
    (fun i _ _ h => pm k i (Nat.cast_le.mpr h)) (g k)
  obtain ⟨d, hd⟩ := h j
  obtain ⟨n, hn⟩ := exists_nat_ge d
  refine ⟨n, S.eventually_l.mpr ?_⟩
  have ha : ∀ᶠ k in S.outer, P k d (j k) := by
    rw [Late.eventually_l] at hd
    refine hd.mono fun k hk => ?_
    change ∀ᶠ a in ((S.on _).ctx k).l, Q d a at hk
    rw [on_choice, Ctx.eventually_on] at hk
    exact hk
  filter_upwards [ha, hf, hg.eventually (eventually_ge_atTop n)] with k a b c
  exact glue_eventually b (hj k n c (pm k _ hn a))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] [Encode ι]

private lemma glue_approx {m : Mode} {C : Ctx α} {x : α → E} {p : ℝ}
    (hi : Runs m C idx) (ht : ∃ t : Set ι, t.Finite ∧ ∀ᶠ a in C.l, idx a ∈ t)
    (h : ∀ i : ι, Approx m (C.on {a | idx a = i}) p x) :
    Approx m C p x := by
  choose w hr he using h
  refine ⟨fun a => w (idx a) a, glue_runs hi ht (fun i => ?_), glue_eventually ht (fun i => ?_)⟩
  · exact (hr i).congr (C.mem_on.mono fun a ha => congrArg (fun j => w j a) ha.symm)
  · exact (C.eventually_on.mp (he i)).mono fun a ha eq => by
      beta_reduce
      rw [eq]
      exact ha eq

/-- To show `Cheap`, one can freeze a finite choice. -/
public lemma Cheap.freeze [Nonempty ι] {x : α → E}
    (hi : Free S idx) (hf : S.FiniteChoices idx)
    (h : ∀ j : κ → ι, Cheap (S.on {a | idx a = j (S.proj a)}) x) :
    Cheap S x := by
  refine ⟨Late.Moderate.freeze hf (fun j => (h j).moderate), fun r hr p => ?_⟩
  have ha : ∀ᶠ k in S.outer, ∀ i,
      Approx (.rate (r * S.rate k)) ((S.ctx k).on {a | idx a = i}) p x :=
    all_choices fun j => ((h j).approx r hr p).mono fun k hk => by
      rw [on_choice] at hk
      exact hk
  filter_upwards [hi r hr, hf, ha] with k a b c
  exact glue_approx a b c

end OAI.MathematicalPhysics.NewtonianGravity.NC
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

/-!
### Resizing

We can change the size parameter, as long as

* its new value is already free;
* the two sizes are comparable (here, factor two).

To avoid losing information, we supply the old size as extra operand.
-/

open Filter
variable {κ α A E F : Type} [Encode A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  {S T : Late κ α} {m : α → ℕ} {x : α → E} {w : α → A}

private lemma rate {l : Filter α} {n m : α → ℕ} (h : ∀ᶠ a in l, m a ≤ 2 * n a) :
    RateBound l n 2 m := by
  simpa only [mul_one, Nat.cast_ofNat] using (RateBound.self.nsmul 2).mono h

private lemma free_rebase (hw : Free S w)
    (ho : T.outer = S.outer) (hf : T.fiber = S.fiber) (hr : S.rate = T.rate)
    (hm : ∀ᶠ a in T.l, S.n a ≤ 2 * T.n a)
    (hn : Free T S.n) (hi : Free T S.inp) :
    Free T w := by
  intro r hr'
  have hp : 0 < r / 3 := by positivity
  filter_upwards [T.eventually_l.mp hm, (hw _ hp).filter_mono ho.le, hn _ hp, hi _ hp]
    with k hm hw hn hi
  rw [hr] at hw
  have hpos := (mul_pos hp (T.rate_pos k)).le
  have ht : Tendsto id (T.fiber k) (S.fiber k) := hf.symm ▸ tendsto_id
  exact (hw.rate_feed (D := T.ctx k) ht (rate hm) hn hi hpos hpos).rate_mono
    (le_of_eq (by ring))

private lemma L_pow {a : α} (h : S.n a ≤ 2 * T.n a) (d : ℝ) :
    S.L a ^ d ≤ T.L a ^ (2 * max 0 d) := by
  rw [Real.rpow_mul (T.L_pos a).le, Real.rpow_two]
  refine (S.pow_mono a (le_max_right 0 d)).trans
    (Real.rpow_le_rpow (S.L_pos a).le ?_ (le_max_left ..))
  rw [Late.L, Late.L, ← pow_mul, Nat.mul_comm]
  exact pow_le_pow_right₀ one_le_two h

private lemma cheap_rebase (hx : Cheap S x)
    (ho : T.outer = S.outer) (hf : T.fiber = S.fiber) (hr : S.rate = T.rate)
    (hm : ∀ᶠ a in T.l, S.n a ≤ 2 * T.n a)
    (hm' : ∀ᶠ a in T.l, T.n a ≤ 2 * S.n a)
    (hn : Free T S.n) (hi : Free T S.inp) :
    Cheap T x := by
  have hl : T.l = S.l := by unfold Late.l; rw [ho, hf]
  obtain ⟨z, hz, he⟩ := hx.word
  refine .of_word ?_ (free_rebase hz ho hf hr hm hn hi) (fun d => ?_)
  · obtain ⟨p, hp⟩ := hx.moderate
    exact ⟨_, (hm.and (hp.filter_mono hl.le)).mono fun _ h => h.2.trans (L_pow h.1 p)⟩

  · filter_upwards [hm', (he (2 * max 0 d)).filter_mono hl.le] with a ha he
    refine he.trans ?_
    rw [Real.rpow_neg (S.L_pos a).le, Real.rpow_neg (T.L_pos a).le]
    exact inv_anti₀ (T.pow_pos a d) (L_pow ha d)

namespace Late

private lemma big_of_le_double {l : Filter α} {n m : α → ℕ}
    (hn : Tendsto n l atTop) (h : ∀ a, n a ≤ 2 * m a) : Tendsto m l atTop :=
  tendsto_atTop.2 fun b => (hn.eventually (eventually_ge_atTop (2 * b))).mono fun a ha =>
    Nat.le_of_mul_le_mul_left (ha.trans (h a)) (by decide : 0 < 2)

@[expose] public def adjusted (S : Late κ α) (m : α → ℕ) (a : α) : ℕ :=
  if m a ≤ 2 * S.n a ∧ S.n a ≤ 2 * m a then m a else S.n a

private lemma lower (S : Late κ α) (m : α → ℕ) (a : α) :
    S.n a ≤ 2 * S.adjusted m a := by
  unfold adjusted
  split
  · exact (by assumption : _ ∧ _).2
  · omega

/-- Change size (adjusted to keep it within factor two of the old one). -/
@[expose] public def resize (S : Late κ α) (m : α → ℕ) : Late κ α :=
  { S with
    n := S.adjusted m
    inp a := code (S.inp a, S.n a)
    big k := by exact big_of_le_double (S.big k) (S.lower m)
    small k := by
      exact (OAI.MathematicalPhysics.NewtonianGravity.NC.rate
        (Eventually.of_forall (S.lower m))).poly.trans
        ((Runs.inp (C := S.ctx k) (m := .nc)).pair Runs.n).small }

public lemma resize_n (h : ∀ᶠ a in S.l, m a ≤ 2 * S.n a ∧ S.n a ≤ 2 * m a) :
    (S.resize m).n =ᶠ[S.l] m :=
  h.mono fun _ ha => ite_eq_left ha

private lemma upper (S : Late κ α) (m : α → ℕ) :
    ∀ᶠ a in S.l, (S.resize m).n a ≤ 2 * S.n a := by
  refine Eventually.of_forall fun a => ?_
  change S.adjusted m a ≤ _
  unfold adjusted
  split
  · exact (by assumption : _ ∧ _).1
  · omega

private lemma info (S : Late κ α) (m : α → ℕ) :
    Free (S.resize m) (fun a => (S.inp a, S.n a)) :=
  fun _ _ => Eventually.of_forall fun _ => Runs.of_encode Runs.inp

end Late

public lemma Free.resize (hw : Free S w) (m : α → ℕ) : Free (S.resize m) w :=
  free_rebase hw rfl rfl rfl (Eventually.of_forall (S.lower m))
    (S.info m).snd (S.info m).fst

public lemma Cheap.resize (hx : Cheap S x) (m : α → ℕ) : Cheap (S.resize m) x :=
  cheap_rebase hx rfl rfl rfl (Eventually.of_forall (S.lower m)) (S.upper m)
    (S.info m).snd (S.info m).fst

public lemma Cheap.of_resize (hx : Cheap (S.resize m) x) (hm : Free S m)
    (hs : ∀ᶠ a in S.l, m a ≤ 2 * S.n a ∧ S.n a ≤ 2 * m a) :
    Cheap S x :=
  cheap_rebase hx rfl rfl rfl (S.upper m) (Eventually.of_forall (S.lower m))
    (hm.congr (Late.resize_n hs).symm) (Free.inp.pair Free.n).encode

/-- Eliminate a predictor tuned to a slightly different length
parameter. E.g., a call can use a different encounter's L-scale. -/
public theorem cheap_of_predict_resize {R : κ → ℕ → A → E → F → Prop}
    {y : α → F} {r p : κ → ℝ} {d : ℝ}
    (h : ∀ᶠ k in S.outer, Predict (r k) (p k) d (R k))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in S.outer, r k ≤ ε * S.rate k)
    (hp : Tendsto p S.outer atTop)
    (hm : Free S m)
    (hs : ∀ᶠ a in S.l, m a ≤ 2 * S.n a ∧ S.n a ≤ 2 * m a)
    (hw : Free S w) (hx : Cheap S x)
    (hv : ∀ᶠ a in S.l, R (S.proj a) (m a) (w a) (x a) (y a)) : Cheap S y := by
  refine .of_resize ?_ hm hs
  refine cheap_of_predict h hr hp (hw.resize m) (hx.resize m) ?_
  exact (hv.and (Late.resize_n hs)).mono fun _ hi => hi.2.symm ▸ hi.1

end OAI.MathematicalPhysics.NewtonianGravity.NC
