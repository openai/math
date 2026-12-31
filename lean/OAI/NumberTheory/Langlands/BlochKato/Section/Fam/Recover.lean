module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Deficit
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityStatement
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Latch

/-!
# Unary saturation and recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal RankMetric
open ENNReal (ofReal)

variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}
variable {x y : F.Generic}

/-- Finite-degree locus in the unary kernel. -/
structure ClearCut (F : Fam D) (i : Bool) (x : F.Generic) : Prop where
  thin : F.Thin i x
  finite : F.free.axis i x ≠ ⊥

variable [F.Sound] [BasicAPI] [AxisAPI]

lemma Model.OneDim.clean (h : M.OneDim i) : M.Clean i :=
  ⟨h.chi.ge, h.axis_off⟩

omit [AxisAPI] in
private lemma witness {u : F} (um : u ≤ M.val) {j : Bool} {c : ℝ}
    (a : ∀ t, c + t * rk (F.gen u) ≤ (F.band j t u ⊥).toReal) :
    (c : EReal) ≤ M.charge j (F.gen u) := by
  unfold Model.charge
  refine le_iInf fun t => ?_
  rw [EReal.le_sub_iff_add_le (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul]),
    ← EReal.coe_add]
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr <|
    (F.band j t).mono_left (le_inf um (F.le_rep_gen _)))
  have f := (F.basic.band_finite j t (M.small.mono um) ⊥).ne
  rw [← EReal.coe_ennreal_toReal f, EReal.coe_le_coe_iff, mul_comm]
  exact a _

lemma Single.charge_off (h : F.Single i x) (m : M.OneDim i) : M.charge (!i) x = 0 := by
  apply le_antisymm ((F.ax.charge_le_axis _ _ h.actual).trans (m.axis_nonpos _))
  rw [← h.gen_singleRep m.straight (F.basic.gen_model _), ← EReal.coe_zero]
  refine witness (F.singleRep_le ..) (fun t => ?_)
  rw [(m.narrow.singleRep _).band_off_bot, zero_add]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (rk_nonneg _)

lemma Single.thin (h : F.Single i x) : F.Thin i x :=
  le_antisymm ((F.free_oneDim i).axis_nonpos _)
    ((h.charge_off (F.free_oneDim i)).symm.trans_le (F.ax.charge_le_axis _ _ h.actual))

lemma Model.OneDim.singleRep_eq (m : M.OneDim i) (hx : M.Balanced i x) :
    F.singleRep i M.val x = M.val ⊓ F.rep x :=
  le_antisymm (le_inf (F.singleRep_le ..) (F.singleRep_le_rep ..))
    (le_singleRep (m.straight_prefix hx) inf_le_left ((F.gen_gc ..).mpr inf_le_right))

omit [F.Sound] [BasicAPI] [AxisAPI] in
private lemma length_lowers {u : F} (hu : F.Small u) {v : ℕ → F}
    (d : Antitone v) (vu : ∀ n, v n ≤ u) (w) (r : ℝ)
    (lower : ∀ n, r ≤ (F.ell w (v n) ⊥).toReal) :
    r ≤ (F.ell w (⨅ n, v n) ⊥).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal ((hu.mono ((iInf_le v 0).trans (vu 0))).finite ..).ne]
  apply (ENNReal.add_le_add_iff_left (hu.finite w (⨅ n, v n)).ne).mp
  rw [(F.ell w).add ((iInf_le v 0).trans (vu 0)) bot_le, F.upper _ d.directed_ge,
    ENNReal.iSup_add]
  exact iSup_le fun n => (add_le_add le_rfl (ENNReal.ofReal_le_of_le_toReal (lower n))).trans_eq
    ((F.ell w).add (vu n) bot_le)

omit [AxisAPI] in
lemma narrow_length_limit {u : F} (h : F.Narrow i u) {z : ℕ → F.Generic} (w)
    {f : ℕ → ℝ} {r : ℝ} (hz : Tendsto z atTop (𝓝 x)) (hf : Tendsto f atTop (𝓝 r))
    (v : ∀ n, f n ≤ (F.ell w (F.singleRep i u (z n)) ⊥).toReal) :
    r ≤ (F.ell w (F.singleRep i u x) ⊥).toReal := by
  obtain ⟨g,hg,l⟩ := Model.tails hz
  let s n := ⨆ k, z (g (k+n))
  let a := F.singleRep i u
  have m : Monotone a := fun _ _ e => le_singleRep (h.singleRep _) (F.singleRep_le ..)
    ((F.gen_singleRep_le ..).trans e)
  have d : Antitone (a ∘ s) := by
    intro n m' k
    exact m (iSup_le fun k' => le_iSup_of_le (k'+(m'-n)) (by rw [Nat.add_assoc,
      Nat.sub_add_cancel k]))
  have e : (⨅ n, a (s n)) ≤ a x :=
    le_singleRep (Straight.iInf fun _ => h.singleRep _)
      ((iInf_le _ 0).trans (F.singleRep_le ..))
      (ge_of_tendsto' l fun n => (F.gen_mono (iInf_le _ n)).trans (F.gen_singleRep_le ..))
  have bound {t} {y} (l : t ≤ a y) :
      (F.ell w t ⊥).toReal ≤ (F.ell w (a y) ⊥).toReal :=
    ENNReal.toReal_mono ((h.singleRep _).narrow.small.finite ..).ne ((F.ell w).mono_left l)
  refine le_trans ?_ (bound e)
  refine length_lowers h.small d (fun _ => F.singleRep_le ..) w _ (fun n => ?_)
  exact le_of_tendsto' (hf.comp (hg.comp (tendsto_add_atTop_nat n)))
    (fun k => (v _).trans (bound (m (le_iSup (fun k => z (g (k+n))) k))))

lemma ClearCut.finite_at (hx : F.ClearCut i x) (M : F.Model) :
    M.axis i x ≠ ⊥ := (M.axis_finite_iff_free ..).mpr hx.finite

namespace ClearCut

variable [RRAPI]

omit [BasicAPI] [AxisAPI] in
lemma of_regular (r : F.Regular x) (t : F.Thin i x) : F.ClearCut i x :=
  ⟨t, by rw [F.rr.axis_charge _ _ r]; exact (F.rr.regular_good r).2 i⟩

variable (hx : F.ClearCut i x) (n : F.NullityFacts)
include n hx

private lemma aff (a) :
    (F.free.axis i x).toReal + a * rk x ≤
      (F.len i a (F.singleRep i F.free.val x) ⊥).toReal := by
  have m := F.free_oneDim i
  obtain ⟨z, g, l, e⟩ := n.approximates m.clean hx.thin
  have f := (EReal.tendsto_toReal ((F.free.axis i).ne_top x) hx.finite).comp e
  refine narrow_length_limit m.narrow _ l
    (f.add (tendsto_const_nhds.mul ((continuous_rk.tendsto x).comp l))) (fun j => ?_)
  obtain ⟨t, r⟩ := g j
  have b : F.free.Balanced i (z j) :=
    ⟨F.rr.regular_good r, by rw [← F.rr.axis_charge _ _ r]; exact t⟩
  have v := m.affine b a 1
  rw [← F.rr.axis_charge _ _ r, max_eq_left zero_le_one,
    one_mul, ← m.singleRep_eq b] at v
  exact v

lemma single : F.Single i x := by
  let y := F.singleRep i F.free.val x
  have sy : F.Straight i y := (F.free_oneDim i).narrow.singleRep _
  refine ⟨_, sy, eq_of_le_of_rk_ge (F.gen_singleRep_le ..) ?_⟩
  by_contra! lt
  have p := sub_pos.mpr lt
  obtain ⟨a, k⟩ := exists_gt (max 0 (-(F.free.axis i x).toReal / (rk x - rk (F.gen y))))
  obtain ⟨p', k⟩ := max_lt_iff.mp k
  have g := F.basic.band_le_rk i a (show y ≤ F.scalar 0 by
    rw [← F.val_free]; exact F.singleRep_le ..)
  rw [sy.band, max_eq_left p'.le] at g
  linarith only [(div_lt_iff₀ p).mp k, g, hx.aff n a]

lemma charge (M : F.Model) (j) : M.charge j x = M.axis j x := by
  rw [M.charge_eq_axis_iff_free _ (hx.single n).actual]
  by_cases k : j = i
  swap
  · have o : j = !i := by cases i <;> cases j <;> first | rfl | exact (k rfl).elim
    rw [o, (hx.single n).charge_off (F.free_oneDim i)]
    exact hx.thin.symm
  rw [k]
  apply le_antisymm (F.ax.charge_le_axis _ _ (hx.single n).actual)
  have s := F.straight_free i
  have e := (hx.single n).gen_singleRep s (F.basic.gen_model _)
  have w := witness (M := F.free) (F.singleRep_le i F.free.val x)
    (j := i) (c := (F.free.axis i x).toReal)
  rw [e, EReal.coe_toReal ((F.free.axis i).ne_top _) hx.finite] at w
  exact w (fun t => by rw [(s.narrow.singleRep _).band]; exact hx.aff n t)

lemma good : F.Good x := by
  refine ⟨(hx.single n).actual, fun j => ?_⟩
  rw [hx.charge n]
  rcases show j = i ∨ j = !i by cases i <;> cases j <;> decide with e | e
  · exact e ▸ hx.finite
  · rw [e, show F.free.axis (!i) x = 0 from hx.thin]
    exact EReal.zero_ne_bot

lemma balanced (m : M.OneDim i) : M.Balanced i x :=
  ⟨hx.good n, (hx.single n).charge_off m⟩

end ClearCut

lemma Model.OneDim.clear (m : M.OneDim i) (hx : M.Balanced i x) :
    F.ClearCut i x := by
  have t : F.Single i x :=
    ⟨_, m.straight_prefix hx, by rw [gen_inf, F.basic.gen_model, top_inf_eq, hx.good.1.eq]⟩
  exact ⟨t.thin, ne_bot_of_le_ne_bot (hx.good.2 _) (F.ax.charge_le_axis _ _ t.actual)⟩

lemma single_closure [RRAPI] (n : F.NullityFacts) :
    closure {x | F.Single i x} = {x | F.Thin i x} := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ h => Single.thin h) (n.closed_thin i)
  · intro x t
    obtain ⟨z, g, l, -⟩ := n.approximates (n.free_clean i) t
    exact isClosed_closure.mem_of_tendsto l (Eventually.of_forall fun j =>
      subset_closure ((ClearCut.of_regular (g j).2 (g j).1).single n))

variable [RRAPI] (n : F.NullityFacts)
include n

lemma Single.charge (hx : F.Single i x) (M : F.Model) :
    M.charge i x = M.axis i x := by
  by_cases e : M.axis i x = ⊥
  · exact le_antisymm (F.ax.charge_le_axis _ _ hx.actual) (e.trans_le bot_le)
  · have c : F.ClearCut i x := ⟨hx.thin, (M.axis_finite_iff_free ..).mp e⟩
    exact c.charge n M i

lemma Single.intercept (hx : F.Single i x) (m : M.OneDim i) :
    Tendsto (fun a => (F.len i a (F.singleRep i M.val x) ⊥ : EReal) - ↑(rk x * a))
      atTop (𝓝 (M.axis i x)) := by
  have t := F.ax.charge_limit M i hx.actual
  rw [hx.charge n] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun a => ?_)
    (fun a => ?_)
  · by_cases e : M.axis i x = ⊥
    · exact e.trans_le bot_le
    have c : F.ClearCut i x := ⟨hx.thin, (M.axis_finite_iff_free ..).mp e⟩
    rw [← hx.charge n, ← (m.narrow.singleRep _).band, m.singleRep_eq (c.balanced n m)]
    unfold Model.charge
    exact iInf_le _ a
  · rw [← (m.narrow.singleRep _).band]
    exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      ((F.band i a).mono_left (le_inf (F.singleRep_le ..) (F.singleRep_le_rep ..)))) le_rfl

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
