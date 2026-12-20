module

public import OAI.NumberTheory.EllipticRank.LEX.Knowledge
public import OAI.NumberTheory.EllipticRank.LEX.Split

/-! Construct price discounts from raw estimates; split pad and residual. -/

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

variable {v : E.Mode} {X Y : Test (E.port v) E.Ω} {x : ℝ} {A B : Exact E.Ω}

lemma Discount.of_bill (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T,
      τ.bill c v (X+T) κ ≤ τ.bill c v (Y+T) κ + x) :
    τ.Discount v X Y x :=
  fun _ l => h.mono fun _ g => g.mono fun _ k T =>
    (k T).trans (add_le_add le_rfl l.le)

lemma Discount.of_raw (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T, widen (τ.prolog c κ) ≤ T →
      c.q v (τ.origin κ) (T + X) ≤ c.q v (τ.origin κ) (T + Y) + x) :
    τ.Discount v X Y x := by
  apply of_bill
  filter_upwards [h] with c g
  filter_upwards [g] with κ k
  intro T
  rw [add_comm X,add_comm Y,bill_eq,bill_eq,← add_assoc,← add_assoc _ T Y]
  linarith only [k (widen (τ.prolog c κ)+T) Test.fst_le]

lemma Discount.prefetch (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, X ≤ widen (τ.prolog c κ) + Y) :
    τ.Discount v X Y 0 :=
  .of_raw τ (h.mono fun c g => g.mono fun κ k T t => by
    rw [add_zero]
    exact c.mono _ _ (Test.add_le.mpr ⟨Test.fst_le,k.trans (add_le_add t le_rfl)⟩))

lemma May.of_raw (τ : E.Trace)
    (h : ∀ᶠ c : E.Chart in E.charts, ∀ v u (T : Test (E.port v) E.Ω),
      c.q v u (T + widen A) ≤ c.q v u (T + widen B) + x) :
    τ.May A B x :=
  of_discount fun v => .of_raw τ (h.mono fun _ g => .of_forall fun _ T _ => g v _ T)

lemma May.prefetch (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, A ≤ τ.prolog c κ + B) :
    τ.May A B :=
  of_discount fun _ => .prefetch τ (h.mono fun _ g =>
    g.mono fun _ l => by rw [← map_add]; exact Test.widen_mono l)

lemma Discount.of_ctx (τ : E.Trace)
    (h : ∀ᶠ c : E.Chart in E.charts, ∀ u T,
      c.ctx.Q v (fun _ => u) (T + (X.dil E.D).pull c.emb) ≤
        c.ctx.Q v (fun _ => u) (T + (Y.dil E.D).pull c.emb) + x * E.Z) :
    τ.Discount v X Y x := by
  apply of_raw
  filter_upwards [h] with c g
  refine .of_forall fun _ T _ => ?_
  unfold Chart.q
  rw [div_le_iff₀ E.Z_pos, add_mul, div_mul_cancel₀ _ E.Z_pos.ne']
  simp only [Test.add_dil, Test.add_pull]
  exact g _ _

attribute [local instance] Kit.flow_laws

lemma May.cap (τ : E.Trace) {F : Type} {f : E.Ω → F}
    (h : ∀ᶠ c : E.Chart in E.charts, c.e f ≤ x)
    {a b : ℝ} (l : a ≤ b) :
    τ.May (tap f b) (tap f a) ((b-a)*x) := by
  refine of_discount fun v => .of_ctx τ ?_
  filter_upwards [h] with c g
  intro u T
  simp only [tap,widen_exact,Test.exact_dil,Test.exact_pull]
  have p := sub_nonneg.mpr l
  have k := c.ctx.Q_growth v (fun _ => u) T (f := f ∘ c.emb) (d := E.D*a)
    le_rfl (mul_nonneg E.D_pos.le p)
  rw [Test.exact_shift,show E.D*a + E.D*(b-a) = E.D*b by ring] at k
  refine k.trans (add_le_add le_rfl ?_)
  unfold Chart.e at g
  rw [← mul_div_assoc, div_le_iff₀ E.Z_pos] at g
  linarith only [mul_le_mul_of_nonneg_left g p]

lemma may_pad (τ : E.Trace) {a} (h : ∀ᶠ c in E.charts, Spot.key a ∈ c) (d) :
    τ.May (tap a.pad d) (tap a.arg d) := by
  refine Trace.May.of_discount fun v => .of_raw τ ?_
  filter_upwards [h, eventually_sound] with c m g
  filter_upwards [τ.far_z.eventually (eventually_ge_atTop d)] with κ l
  intro T t
  simp only [tap,widen_exact,add_zero]
  have r : tap a.res d ≤ τ.prolog c κ :=
    (Test.exact_mono l).trans ((Chart.part m _ _).trans Test.fst_le)
  have gift : c.Gift v (τ.origin κ) (T + .exact d a.arg) (.exact d a.pad) :=
    .pad g m (.le Test.snd_le) (.le ((Test.widen_mono r).trans (t.trans Test.fst_le)))
  exact (c.mono _ _ (add_le_add Test.fst_le le_rfl)).trans (gift _ le_rfl)

end Trace

namespace Enabled
variable {k : E.Kind} {f : E.Ω → E.Arg k}

lemma pad (h : Enabled k f) (τ : E.Trace) (d) :
    τ.May (tap (E.split k f) d) (tap f d) := by
  by_cases const : ∀ x y, f x = f y
  · rw [split_of_const const]
    exact .le (Test.exact_le.mpr fun _ _ _ => rfl)
  push Not at const
  obtain ⟨n,u,j⟩ := h.support.exists_first const
  rw [j.split_eq, ← j.2.1]
  exact τ.may_pad (h.key_charts j) d

lemma live (h : Enabled k f) (τ : E.Trace) : τ.Live (tap f) (E.split k f) :=
  Trace.Knows.mk'
    (fun _ b => Based.exact_iff.mpr ((Based.exact_iff.mp b).split h))
    (h.pad τ)

lemma residual (h : Enabled k f) (τ : E.Trace) (d) :
    τ.May (tap (fun x => E.residual k (f x) (E.split k f x)) d) 0 := by
  by_cases const : ∀ x y, f x = f y
  · rw [split_of_const const]
    exact .le (Test.exact_le.mpr fun _ _ _ => congrArg₂ _ (const _ _) rfl)
  push Not at const
  obtain ⟨n,u,j⟩ := h.support.exists_first const
  rw [j.split_eq, ← j.2.1]

  refine .prefetch τ ?_
  filter_upwards [h.key_charts j] with c m
  filter_upwards [τ.far_z.eventually (eventually_ge_atTop d)] with κ l
  rw [add_zero]
  exact (Test.exact_mono l).trans ((Chart.part m _ _).trans Test.fst_le)

end Enabled

lemma Trace.Live.split {k : E.Kind} {f : E.Ω → E.Arg k}
    {τ : E.Trace} {A} (l : τ.Live A f) (h : Enabled k f) :
    τ.Live A (E.split k f) := (h.live τ).trans l

end Env
end OAI.NumberTheory.EllipticRank.LEX
