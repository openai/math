module

public import OAI.NumberTheory.EllipticRank.LEX.Gain

/-! Transactions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

variable {τ : E.Trace} {A B : Exact E.Ω} {v : E.Mode}

/-- Ready to freeze A, keeping B. -/
def Ready (τ : E.Trace) (A B : Exact E.Ω) : Prop := τ.Good (A+B)

def order (A B : Exact E.Ω) := A + B.stamp 0

def charge (τ : E.Trace) (A B : Exact E.Ω) := τ.p (order A B)

def bonus (τ : E.Trace) (A B : Exact E.Ω) : E.Mode → ℝ
  | none => 0
  | some v => τ.gain (order A B) v

lemma Ready.order (r : τ.Ready A B) : τ.Good (Trace.order A B) :=
  Good.transfer r (.blind (by simp [Trace.order])) (.blind (by simp [Trace.order]))

section
variable (τ : E.Trace) (A B : Exact E.Ω)

@[simp] lemma roots_step : (τ.step A B).roots = τ.roots := rfl
@[simp] lemma rows_step :
    (τ.step A B).rows = ⟨A,τ.charge A B⟩ :: τ.rows := rfl

lemma far_step : (τ.step A B).far = fast (τ.n+1) := rfl

@[simp] lemma bonus_none : τ.bonus A B none = 0 := rfl

lemma earned_step (v) :
    (τ.step A B).earned v = τ.earned v + τ.gain (order A B) v := rfl

lemma credit_step (v) :
    (τ.step A B).credit v = τ.credit v + τ.bonus A B v := by
  cases v <;> simp [bonus,earned_step]

lemma prolog_step (c κ) :
    (τ.step A B).prolog c κ = τ.prolog c κ.rest + A.dil κ.now := by
  rw [prolog,prolog,add_assoc]
  rfl

lemma offset_step (c κ) :
    (τ.step A B).offset c κ = τ.offset c κ.rest + κ.now * τ.charge A B := by
  unfold offset fee
  rw [add_assoc,add_assoc]
  rfl

lemma bill_step (c v T s κ) :
    (τ.step A B).bill c v T (Clock.cons s κ) =
      τ.bill c v (widen (A.dil s) + T) κ - s * τ.charge A B + τ.bonus A B v := by
  rw [bill_eq,bill_eq,prolog_step,offset_step,credit_step,Clock.rest_cons,Clock.now_cons,
    map_add,add_assoc,
    show (τ.step A B).origin (Clock.cons s κ) = τ.origin κ from rfl]
  ring

lemma extends_step : τ.Extends (τ.step A B) :=
  .of_prolog Clock.rest (fun _ h => fast.succ.mpr (.of_forall fun _ => h))
    (fun _ => rfl) (fun _ _ => by rw [prolog_step]; exact Test.fst_le)
    (Finset.Subset.refl _)

end

lemma Ready.zero_limit (r : τ.Ready A B) (v) : Tendsto
    (fun s => τ.q v (widen ((Trace.order A B).dil s)) - s * τ.charge A B + τ.bonus A B v)
    atTop (𝓝 0) := by
  cases v with
  | none =>
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
    dsimp only
    rw [bonus_none,add_zero,Test.widen_plain,charge,← r.order.scale hs]
    exact (sub_self _).symm

  | some v =>
    have t := (r.order.gain_limit v).const_sub (τ.gain (Trace.order A B) v)
    rw [sub_self] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [gap,r.order.scale hs,charge,bonus]
    ring

lemma Ready.after (r : τ.Ready A B) : (τ.step A B).Good B where
  supported := by
    intro a m
    rcases List.mem_cons.mp m with e|m
    · subst a
      exact (Based.add_iff.mp r.based).1
    · exact r.supported _ m
  based := (Based.add_iff.mp r.based).2
  base v := by
    filter_upwards [r.supported.charts,r.order.based.charts] with c h b
    apply fast.limit_succ _ (r.zero_limit v)
    refine .of_forall fun s => ?_
    have k := ((r.order.dil s).valid v).tendsto h
      (Scoped.widen_iff.mpr (Scoped.dil_iff.mpr b))
    refine ((k.sub_const _).add_const _).congr fun κ => ?_
    rw [bill_step, ← map_add]
    simp only [Trace.order,Test.add_dil,Test.stamp_dil,mul_zero]

lemma Ready.earned_le (r : τ.Ready A B) (v) :
    τ.earned v ≤ (τ.step A B).earned v :=
  le_add_of_nonneg_right (r.order.gain_nonneg _)

/-- Peel back to one chosen scale. Only need post-step validity and pre-step bid. -/
lemma Bid.peel {T : Test (E.port v) E.Ω} {s x}
    (h : τ.Bid v (widen (A.dil s) + T) x) (V : (τ.step A B).Valid v T) :
    (τ.step A B).q v T ≤ x - s * τ.charge A B + τ.bonus A B v := by
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨c,p,g,u⟩ :=
    ((h (x+ε) (lt_add_of_pos_right _ pos)).and (V.supported.charts.and V.based.charts)).exists
  obtain ⟨κ,m⟩ := p.exists
  refine (V.le_bill g u (Clock.cons s κ)).trans ?_
  rw [bill_step]
  linarith only [m]

lemma Bid.peel_cold {T : Exact E.Ω} {s x}
    (h : τ.Bid none (A.dil s + T) x) (V : (τ.step A B).Good T) :
    (τ.step A B).p T ≤ x - s * τ.charge A B := by
  have k : τ.Bid none (widen (A.dil s) + T) x := by simpa
  simpa using k.peel V.cold

lemma may_after {C} (h : ∀ᶠ s in atTop, C ≤ A.dil s) :
    (τ.step A B).May C 0 :=
  .prefetch _ (.of_forall fun _ => fast.succ.mpr (h.mono fun _ k => .of_forall fun _ => by
    rw [add_zero,prolog_step]; exact k.trans Test.snd_le))

lemma public_zero {F : Type} {f : E.Ω → F} (h : tap f ≤ A) :
    (τ.step A B).May (tap f) 0 :=
  may_after ((eventually_ge_atTop 0).mono fun _ l => by simpa [tap] using Test.dil_mono _ l h)

/-- Positively frozen reads become public. -/
lemma Ready.publish (r : τ.Ready A B) {F : Type} {f : E.Ω → F} {d : ℝ}
    (h : tap f d ≤ A) (pos : 0 < d) :
    (τ.step A B).Live 0 f := by
  have a := ((Based.add_iff.mp r.based).1.down h)
  refine Knows.mk' (fun l _ => Based.exact_iff.mpr ((Based.exact_iff.mp a).mono l)) ?_
  intro e
  apply may_after
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (e/d)] with s hs l
  exact (Test.exact_mono ((div_le_iff₀ pos).mp l)).trans (Test.dil_mono _ hs h)

variable {C : Exact E.Ω} {s : Finset E.Root}

lemma Ready.enlarge (r : τ.Ready A B) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).Ready A (B+C) := by
  rw [Ready,← add_assoc]
  exact Good.enlarge r h g

lemma Good.spectate_gain (r : τ.Good A) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).gain (A + C.stamp 0) = τ.gain A := by
  funext v
  refine congrArg (limUnder atTop) (funext fun t => ?_)
  simp only [Test.add_dil,Test.stamp_dil,mul_zero,gap,map_add,
    (r.dil _).spectate h g, ((r.dil _).valid _).spectate h g]

lemma Ready.charge_enlarge (r : τ.Ready A B) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).charge A (B+C) = τ.charge A B := by
  rw [charge,Trace.order,Test.add_stamp,← add_assoc]
  exact r.order.spectate h g

lemma Ready.step_enlarge (r : τ.Ready A B) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).step A (B+C) = (τ.step A B).enlarge s := by
  apply ext
  · rfl
  · simp [r.charge_enlarge h g]
  · funext v
    rw [earned_step,earned_enlarge,earned_enlarge,earned_step,
      show Trace.order A (B+C) = Trace.order A B + C.stamp 0 by simp [Trace.order,add_assoc],
      r.order.spectate_gain h g]

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
