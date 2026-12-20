module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Ceiling
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Hull
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PathAPI
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Ultra
public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Limit graph of degrees

The graph of possible limiting degrees on the hull has good supermodularity,
one-sided boundedness and closedness properties. This file is static: only
`Basic` hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull
open Energy OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path}
variable (H : P.Hull) (h : O.Basic)

/-- Regularity on the hull means existence of some limiting degree. -/
def Regular (x : H.L) : Prop := ∃ d, H.Limits x d

lemma regular_cut {U} (hu : P.Named U) : H.Regular (H.cut U) :=
  ⟨_, H.limits_cut hu⟩

lemma regular_bot : H.Regular ⊥ := H.bot ▸ H.regular_cut P.named_bot

lemma regular_top : H.Regular ⊤ := H.top ▸ H.regular_cut P.named_top

lemma cut_mono {U V} (hu : P.Named U) (hv : P.Named V) (huv : U ≤ V) :
    H.cut U ≤ H.cut V := by
  rw [← inf_eq_left, ← H.inf hu hv, inf_eq_left.mpr huv]

section
include h

lemma len_top : len (⊤ : H.L) = 1 := by
  rw [← H.top, H.len_cut P.named_top, h.path_r_top]

lemma len_le (x : H.L) : len x ≤ 1 := (len_mono le_top).trans_eq (H.len_top h)

lemma limits_bot : H.Limits ⊥ 0 := by
  rw [← H.bot, ← h.path_d_bot P]
  exact H.limits_cut P.named_bot

lemma limits_top : H.Limits ⊤ O.whole := by
  rw [← H.top, whole, ← h.path_d_top P]
  exact H.limits_cut P.named_top

lemma bot_ne_top : (⊥ : H.L) ≠ ⊤ := by
  intro e
  have := H.len_top h
  rw [← e, len_bot] at this
  exact zero_ne_one this

end

lemma limits_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → H.L} {d : ι → Form v} {a b}
    (hx : Tendsto x l (𝓝 a)) (hd : Tendsto d l (𝓝 b))
    (hxd : ∀ᶠ i in l, H.Limits (x i) (d i)) : H.Limits a b :=
  isClosed_closure.mem_of_tendsto (hx.prodMk_nhds hd) hxd

/-- A recovering sequence for a cut-degree pair. -/
structure Approaches (U : ℕ → O.Term) (x : H.L) (d : Form v) : Prop where
  named (n) : P.Named (U n)
  cut : Tendsto (fun n => H.cut (U n)) atTop (𝓝 x)
  deg : Tendsto (fun n => P.d (U n)) atTop (𝓝 d)

variable {H} {x y : H.L} {d e : Form v}

lemma Limits.approaches (hx : H.Limits x d) : ∃ U, H.Approaches U x d := by
  obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp hx
  change ∀ n, ∃ U, P.Named U ∧ (H.cut U, P.d U) = f n at hf
  choose U hu he using hf
  rw [← show (fun n => (H.cut (U n), P.d (U n))) = f from funext he] at ht
  exact ⟨U, hu, (ht.fst_nhds : _), (ht.snd_nhds : _)⟩

lemma Limits.regular (hx : H.Limits x d) : H.Regular x := ⟨d, hx⟩

include h

lemma Limits.ceil (hx : H.Limits x d) : O.Ceil (len x) d := by
  obtain ⟨U, hu⟩ := hx.approaches
  have hc (n) : O.Ceil (len (H.cut (U n))) (P.d (U n)) := by
    obtain ⟨m, hm⟩ := (P.fresh (hu.named n)).exists
    rw [H.len_cut (hu.named n), ← h.path_r (hu.named n) hm, ← h.path_d (hu.named n) hm]
    exact h.ceil hm
  constructor
  · exact le_of_tendsto_of_tendsto' hu.deg (hu.cut.len.smul tendsto_const_nhds)
      (fun n => (hc n).upper)
  · exact le_of_tendsto_of_tendsto' (hu.deg.sub_const _)
      ((tendsto_const_nhds.sub hu.cut.len).smul tendsto_const_nhds)
      (fun n => (hc n).relative)
  · intro X hx hp
    exact le_of_tendsto' (Form.tendsto_dot tendsto_const_nhds hu.deg)
      (fun n => (hc n).perp X hx hp)

lemma Limits.bound (hx : H.Limits x d) : d ≤ O.ceiling := (hx.ceil h).bound (H.len_le h x)

lemma Limits.le_of_bot (hx : H.Limits ⊥ d) : d ≤ 0 := by
  simpa only [len_bot, zero_smul] using (hx.ceil h).upper

lemma Limits.le_of_top (hx : H.Limits ⊤ d) : d ≤ O.whole := by
  simpa only [H.len_top h, sub_self, zero_smul, sub_nonpos] using (hx.ceil h).relative

variable (H)

/-- Along a converging family of cuts, to get a converging subsequence
(ultrafilter version) of limiting degrees it suffices to give a trace lower bound. -/
lemma extract_trace {ι : Type*} {u : Ultrafilter ι} {f : ι → H.L} {m : ι → Form v} {a : ℝ}
    (hf : Tendsto f (u : Filter ι) (𝓝 x))
    (hm : ∀ᶠ i in (u : Filter ι), H.Limits (f i) (m i))
    (ha : ∀ᶠ i in (u : Filter ι), a ≤ Form.dot 1 (m i)) :
    ∃ e, H.Limits x e ∧ Tendsto m (u : Filter ι) (𝓝 e) := by
  obtain ⟨e, _, he⟩ := extract (u := u) (x := m)
    (Form.pd_one.compact_cap O.ceiling a) ((hm.and ha).mono fun i hi => ⟨hi.1.bound h, hi.2⟩)
  exact ⟨e, H.limits_of_tendsto hf he hm, he⟩

lemma extract_lower {ι : Type*} {u : Ultrafilter ι} {f : ι → H.L} {m k : ι → Form v}
    (hf : Tendsto f (u : Filter ι) (𝓝 x))
    (hm : ∀ᶠ i in (u : Filter ι), H.Limits (f i) (m i))
    (hk : Tendsto k (u : Filter ι) (𝓝 d))
    (hl : ∀ᶠ i in (u : Filter ι), k i ≤ m i) :
    ∃ e, H.Limits x e ∧ Tendsto m (u : Filter ι) (𝓝 e) := by
  obtain ⟨a, ha⟩ := exists_lt (Form.dot 1 d)
  apply H.extract_trace h (a := a) hf hm
  filter_upwards [hl, (Form.tendsto_dot tendsto_const_nhds hk).eventually (lt_mem_nhds ha)]
    with i hle hi
  exact hi.le.trans (Form.monotone_dot zero_le_one hle)

variable {H}

variable {U V : ℕ → O.Term}

omit h in
lemma Approaches.inf (hu : H.Approaches U x d) (hv : H.Approaches V y e) :
    Tendsto (fun n => H.cut (U n ⊓ V n)) atTop (𝓝 (x ⊓ y)) := by
  simp_rw [H.inf (hu.named _) (hv.named _)]
  exact hu.cut.inf_nhds hv.cut

omit h in
lemma Approaches.sup (hu : H.Approaches U x d) (hv : H.Approaches V y e) :
    Tendsto (fun n => H.cut (U n ⊔ V n)) atTop (𝓝 (x ⊔ y)) := by
  simp_rw [H.sup (hu.named _) (hv.named _)]
  exact hu.cut.sup_nhds hv.cut

lemma Approaches.extract_sort (hu : H.Approaches U x d) (hv : H.Approaches V y e)
    {u : Ultrafilter ℕ} (hl : (u : Filter ℕ) ≤ atTop) :
    ∃ a b, H.Limits (x ⊓ y) a ∧ H.Limits (x ⊔ y) b ∧ a + b = d + e ∧
      Tendsto (fun n => P.d (U n ⊔ V n)) (u : Filter ℕ) (𝓝 b) := by
  have hi (n) := H.limits_cut (P.named_inf (hu.named n) (hv.named n))
  have hs (n) := H.limits_cut (P.named_sup (hu.named n) (hv.named n))
  have val (n) := h.path_d_val (hu.named n) (hv.named n)
  have lb (n) : P.d (U n) + P.d (V n) - O.ceiling ≤ P.d (U n ⊓ V n) := by
    rw [← val, sub_le_iff_le_add]
    exact add_le_add le_rfl ((hs n).bound h)
  have ht := (hu.deg.add hv.deg).mono_left hl
  obtain ⟨a, ha, hat⟩ := H.extract_lower h ((hu.inf hv).mono_left hl)
    (Eventually.of_forall hi) (ht.sub_const _) (Eventually.of_forall lb)
  have hb : Tendsto (fun n => P.d (U n ⊔ V n)) (u : Filter ℕ) (𝓝 (d + e - a)) := by
    apply (ht.sub hat).congr
    intro n
    rw [← val, add_sub_cancel_left]
  exact ⟨a, _, ha, H.limits_of_tendsto ((hu.sup hv).mono_left hl) hb (Eventually.of_forall hs),
    add_sub_cancel .., hb⟩

lemma Limits.sort (hx : H.Limits x d) (hy : H.Limits y e) :
    ∃ a b, H.Limits (x ⊓ y) a ∧ H.Limits (x ⊔ y) b ∧ a + b = d + e := by
  obtain ⟨U, hu⟩ := hx.approaches
  obtain ⟨V, hv⟩ := hy.approaches
  obtain ⟨a, b, ha, hb, hab, _⟩ := hu.extract_sort h hv (Ultrafilter.of_le atTop)
  exact ⟨a, b, ha, hb, hab⟩

lemma Regular.sup (hx : H.Regular x) (hy : H.Regular y) : H.Regular (x ⊔ y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  obtain ⟨_, _, _, hb, _⟩ := hx.sort h hy
  exact hb.regular

lemma Regular.inf (hx : H.Regular x) (hy : H.Regular y) : H.Regular (x ⊓ y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  obtain ⟨_, _, ha, _⟩ := hx.sort h hy
  exact ha.regular

omit h

/-- Trace optimum. -/
structure Optimal (H : P.Hull) (x : H.L) (d : Form v) : Prop where
  limits : H.Limits x d
  trace {m} : H.Limits x m → Form.dot 1 m ≤ Form.dot 1 d

open Classical in
/-- The degree: choose a trace optimum. Only used on regular cuts. -/
def degree (H : P.Hull) (x : H.L) : Form v :=
  if h : ∃ d, H.Optimal x d then h.choose else 0

include h

lemma Regular.exists_optimal (hx : H.Regular x) : ∃ d, H.Optimal x d := by
  obtain ⟨e, he⟩ := hx
  let t : Form v → ℝ := Form.dot 1
  have hc := (Form.pd_one.compact_cap O.ceiling (t e)).inter_right
    (show IsClosed {m | H.Limits x m} from isClosed_closure.preimage
      (continuous_const.prodMk continuous_id'))
  obtain ⟨d, hd, hmax⟩ := hc.exists_isMaxOn (f := t)
    ⟨e, ⟨he.bound h, le_rfl⟩, he⟩ (Form.continuous_dot continuous_const continuous_id').continuousOn
  refine ⟨d, hd.2, ?_⟩
  intro m hm
  rcases le_total (t e) (t m) with le | le
  · exact hmax ⟨⟨hm.bound h, le⟩, hm⟩
  · exact le.trans hd.1.2

lemma Regular.optimal (hx : H.Regular x) : H.Optimal x (H.degree x) := by
  rw [degree, dite_eq_left (hx.exists_optimal h)]
  exact Exists.choose_spec _

lemma Regular.limits (hx : H.Regular x) : H.Limits x (H.degree x) :=
  (hx.optimal h).limits

lemma Optimal.near (hx : H.Optimal x d) {r : ℝ} (hr : Form.dot 1 d < r) :
    ∀ᶠ y in 𝓝 x, ∀ m, H.Limits y m → Form.dot 1 m ≤ r := by
  by_contra! w
  obtain ⟨u, hu, he⟩ := ultra w
  obtain ⟨m, hm⟩ := pick he
  have high : ∀ᶠ y in (u : Filter H.L), r ≤ Form.dot 1 (m y) := hm.mono fun _ hy => hy.2.le
  obtain ⟨a, ha, ht⟩ := H.extract_trace h (tendsto_id'.mpr hu)
    (hm.mono fun _ hy => hy.1) high
  exact (lt_of_le_of_lt (hx.trace ha) hr).not_ge
    (ge_of_tendsto (Form.tendsto_dot tendsto_const_nhds ht) high)

omit h

/-- Best-degree property: uniform upper semicontinuity on all limiting degrees,
relative to the value of our chosen degree at any regular cut. -/
structure Best (H : P.Hull) : Prop extends O.Basic where
  near {x : H.L} : H.Regular x → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ y in 𝓝 x, ∀ m, H.Limits y m → m ≤ H.degree x + ε • (1 : Form v)

namespace Best

variable (g : H.Best)
include g

lemma greatest (hx : H.Limits x d) : d ≤ H.degree x := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hm : d ≤ H.degree x + (0:ℝ) • (1 : Form v) :=
    ge_of_tendsto (tendsto_const_nhds.add (ht.smul tendsto_const_nhds))
      (Eventually.mono (p := (0 < ·)) self_mem_nhdsWithin fun _ he => (g.near hx.regular he).self_of_nhds d hx)
  simpa using hm

lemma limits (hx : H.Regular x) : H.Limits x (H.degree x) := hx.limits g.toBasic

lemma super (hx : H.Regular x) (hy : H.Regular y) :
    H.degree x + H.degree y ≤ H.degree (x ⊓ y) + H.degree (x ⊔ y) := by
  obtain ⟨_, _, ha, hb, hab⟩ := (g.limits hx).sort g.toBasic (g.limits hy)
  exact hab.symm.trans_le (add_le_add (g.greatest ha) (g.greatest hb))

lemma named_le {W} (hw : P.Named W) : P.d W ≤ H.degree (H.cut W) :=
  g.greatest (H.limits_cut hw)

lemma bot : H.degree ⊥ = 0 :=
  le_antisymm ((g.limits H.regular_bot).le_of_bot g.toBasic)
    (g.greatest (H.limits_bot g.toBasic))

lemma top : H.degree ⊤ = O.whole :=
  le_antisymm ((g.limits H.regular_top).le_of_top g.toBasic)
    (g.greatest (H.limits_top g.toBasic))

lemma piece (s : Set O.Lane) : H.degree (H.cut (O.piece s)) = P.d (O.piece s) := by
  let t := sᶜ
  have hi : O.piece s ⊓ O.piece t = ⊥ := by
    rw [← g.piece_inter, Set.inter_compl_self, g.piece_empty]
  have hs : O.piece s ⊔ O.piece t = ⊤ := by
    rw [← g.piece_union, Set.union_compl_self, g.piece_univ]
  have hns := P.named_piece s
  have hnt := P.named_piece t
  apply le_antisymm _ (g.named_le hns)
  rw [← add_le_add_iff_right (P.d (O.piece t))]
  refine (add_le_add le_rfl (g.named_le hnt)).trans
    ((g.super (H.regular_cut hns) (H.regular_cut hnt)).trans_eq ?_)
  rw [← H.inf hns hnt, ← H.sup hns hnt, ← g.path_d_val hns hnt, hi, hs,
    H.bot, H.top, g.bot, g.top, g.path_d_bot, g.path_d_top]
  rfl

lemma closed : IsClosed {p : H.L × Form v | H.Regular p.1 ∧ p.2 ≤ H.degree p.1} := by
  apply IsSeqClosed.isClosed
  intro q p hq ht
  have hl (n) := g.limits (hq n).1
  have hd (n) := (hq n).2
  have tu := ht.mono_left (Ultrafilter.of_le atTop)
  obtain ⟨a, ha, hm⟩ := H.extract_lower g.toBasic tu.fst_nhds (Eventually.of_forall hl)
    tu.snd_nhds (Eventually.of_forall hd)
  exact ⟨ha.regular, (le_of_tendsto_of_tendsto' tu.snd_nhds hm hd).trans (g.greatest ha)⟩

end Best
end OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull
