module

public import OAI.NumberTheory.EllipticRank.LEX.Prefix

/-! Bill convergence on valid tests. -/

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
variable {τ : E.Trace} {c d : E.Chart} {v : E.Mode} {T : Test (E.port v) E.Ω}
  {a : ℝ}

/-- A sound chart carrying the frozen rows. -/
structure Holds (τ : E.Trace) (c : E.Chart) : Prop where
  sound : c.Sound
  rows : ∀ r ∈ τ.rows, Scoped c r.taps

lemma Holds.frozen (h : τ.Holds c) (κ) : Scoped c (τ.frozen κ) := by
  have g := h.rows
  unfold Trace.frozen
  revert g
  induction τ.rows generalizing κ with
  | nil => intro; exact .zero
  | cons r l ih =>
    intro g
    exact (ih _ (fun _ m => g _ (List.mem_cons_of_mem _ m))).add
      (Scoped.dil_iff.mpr (g _ List.mem_cons_self))

lemma Supported.canvas (h : τ.Supported) {s : Set E.Root} (l : ↑τ.roots ⊆ s) :
    ∀ᶠ c in Env.canvas s, τ.Holds c := by
  filter_upwards [eventually_canvas,
    (τ.rows.finite_toSet.eventually_all).mpr (fun _ m => ((h _ m).mono l).canvas)]
    with c hc rows using ⟨hc.1, rows⟩

lemma Supported.charts (h : τ.Supported) :
    ∀ᶠ c in E.charts, τ.Holds c := by
  simpa using h.canvas (Set.subset_univ _)

lemma Holds.bill_stable (h : τ.Holds c) (t : Scoped c T) :
    ∀ᶠ d in E.charts, τ.bill d v T =ᶠ[τ.far] τ.bill c v T := by
  filter_upwards [h.sound.charts,eventually_sound] with d sub g
  filter_upwards [τ.far_pos] with κ pos
  unfold bill
  rw [Chart.inc_sub sub h.sound g pos.1 pos.2 v
    ((Scoped.widen_iff.mpr (h.frozen κ)).add t)]

lemma Holds.limit_iff (h : τ.Holds c) (t : Scoped c T) :
    τ.Limit v T a ↔ Tendsto (τ.bill c v T) τ.far (𝓝 a) := by
  constructor
  · intro g
    obtain ⟨_,s,l⟩ := ((h.bill_stable t).and g).exists
    exact l.congr' s
  · exact fun g => (h.bill_stable t).mono fun _ s => g.congr' s.symm

lemma Limit.unique (h : τ.Limit v T a) {b} (g : τ.Limit v T b) : a = b := by
  obtain ⟨_,l,r⟩ := (Eventually.and h g).exists
  exact tendsto_nhds_unique l r

lemma Limit.q_eq (h : τ.Limit v T a) : τ.q v T = a :=
  h.unique (Classical.epsilon_spec ⟨a,h⟩) |>.symm

private lemma converge {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ} {b}
    (low : ∀ᶠ i in l, b ≤ f i)
    (up : ∀ i a, f i < a → ∀ᶠ j in l, f j < a) :
    Tendsto f l (𝓝 (⨅ i, f i)) ∧ ∀ i, (⨅ j, f j) ≤ f i := by
  have : Nonempty ι := l.nonempty_of_neBot
  have bd : BddBelow (Set.range f) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨i,rfl⟩
    by_contra! h
    obtain ⟨_,t,g⟩ := (low.and (up i b h)).exists
    exact not_lt_of_ge t g
  refine ⟨tendsto_order.2 ⟨?_,?_⟩,ciInf_le bd⟩
  · exact fun _ h => .of_forall fun i => h.trans_le (ciInf_le bd i)
  · intro a h
    obtain ⟨i,t⟩ := exists_lt_of_ciInf_lt h
    exact up i a t

namespace Valid

lemma converge_bill (V : τ.Valid v T) (h : τ.Holds c) (t : Scoped c T) :
    Tendsto (τ.bill c v T) τ.far (𝓝 (τ.q v T)) ∧
      ∀ κ, τ.q v T ≤ τ.bill c v T κ := by
  let b := τ.bill c none (T.solid.dil (-1)) 0
  have low : ∀ᶠ κ in τ.far, -1 - b ≤ τ.bill c v T κ := by
    have g := (h.limit_iff (Scoped.stamp_iff.mpr t)).mp V.base
    filter_upwards [g.eventually (le_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
      with κ l
    have s := τ.bill_stitch c v (T.stitch_dil 1 (-1)) κ 0
    rw [add_zero, add_neg_cancel, Test.dil_zero, Test.dil_one] at s
    exact sub_le_iff_le_add.mpr (le_trans l s)
  have up y a (lt : τ.bill c v T y < a) :
      ∀ᶠ κ in τ.far, τ.bill c v T κ < a := by
    have g := (h.limit_iff (Scoped.stamp_iff.mpr (Scoped.solid_iff.mpr t))).mp V.solid
    filter_upwards [(g.comp (τ.far_sub y)).eventually (gt_mem_nhds (sub_pos.mpr lt))]
      with κ j
    have s := τ.bill_stitch c v (T.stitch_dil 1 0) y (κ-y)
    rw [add_sub_cancel, add_zero, Test.dil_zero, Test.dil_one] at s
    exact s.trans_lt (by rw [add_comm]; exact (lt_sub_iff_add_lt.mp j))
  obtain ⟨l,d⟩ := converge low up
  rw [((h.limit_iff t).mpr l).q_eq]
  exact ⟨l,d⟩

lemma limit (V : τ.Valid v T) : τ.Limit v T (τ.q v T) :=
  (V.supported.charts.and V.based.charts).mono fun _ g => (V.converge_bill g.1 g.2).1

lemma tendsto (V : τ.Valid v T) (h : τ.Holds c) (t : Scoped c T) :
    Tendsto (τ.bill c v T) τ.far (𝓝 (τ.q v T)) :=
  (V.converge_bill h t).1

lemma le_bill (V : τ.Valid v T) (h : τ.Holds c) (t : Scoped c T) (κ) :
    τ.q v T ≤ τ.bill c v T κ :=
  (V.converge_bill h t).2 κ

lemma retime (V : τ.Valid v T) (f) : τ.Valid v (T.retime f) where
  supported := V.supported
  based := Based.retime_iff.mpr V.based
  base := by simpa using V.base
  solid := by simpa using V.solid

lemma dil (V : τ.Valid v T) (r) : τ.Valid v (T.dil r) := V.retime _
lemma shift (V : τ.Valid v T) (r) : τ.Valid v (T.shift r) := V.retime _
lemma stamp (V : τ.Valid v T) (r) : τ.Valid v (T.stamp r) := V.retime _

lemma at_zero (V : τ.Valid v T) : τ.q v (T.stamp 0) = 0 := V.base.q_eq

lemma scale {X : Exact E.Ω} (V : τ.Valid none X) {r : ℝ} (h : 0 ≤ r) :
    τ.p (X.dil r) = r * τ.p X := by
  rcases h.eq_or_lt with e | h
  · rw [← e, Test.dil_zero, zero_mul]
    exact V.at_zero
  obtain ⟨c,l,m⟩ := (Eventually.and V.limit (V.dil r).limit).exists
  refine tendsto_nhds_unique (m.comp (τ.far_smul h)) ?_
  exact (l.const_mul r).congr fun _ => (τ.bill_dil _ _ h.le _).symm

end Valid

namespace Good
variable {X : Exact E.Ω}

lemma valid (g : τ.Good X) (v) : τ.Valid v (widen X) where
  supported := g.supported
  based := Based.widen_iff.mpr g.based
  base := by simpa using g.base v
  solid := by simpa using g.base none

lemma cold (g : τ.Good X) : τ.Valid none X := by simpa using g.valid none

lemma retime (g : τ.Good X) (f) : τ.Good (X.retime f) where
  supported := g.supported
  based := Based.retime_iff.mpr g.based
  base v := by simpa using g.base v

lemma dil (g : τ.Good X) (r) : τ.Good (X.dil r) := g.retime _
lemma shift (g : τ.Good X) (r) : τ.Good (X.shift r) := g.retime _
lemma stamp (g : τ.Good X) (r) : τ.Good (X.stamp r) := g.retime _

lemma at_zero (g : τ.Good X) (v) : τ.q v (widen (X.stamp 0)) = 0 :=
  (g.base v).q_eq

lemma scale (g : τ.Good X) {r} (h : 0 ≤ r) : τ.p (X.dil r) = r * τ.p X :=
  g.cold.scale h

end Good
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
