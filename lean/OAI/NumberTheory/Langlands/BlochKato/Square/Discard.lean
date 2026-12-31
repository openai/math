module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Bouquet
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Small discards in a crown and a variation lemma

For narrowing with arbitrarily small loss of rank at any given width. The
variation lemma (via Zorn) lets one impose many constraints at once.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open Set

variable {B : Bouquet}

/-- At each width, after losing arbitrarily little, property `P` holds. -/
def Discard (x : B.Crown) (P : B.Crown → Prop) : Prop :=
  ∀ w, ∀ ε : ℝ, 0 < ε → ∃ z ≤ x, P z ∧ gap (x w) (z w) < ε

namespace Discard

variable {P Q : B.Crown → Prop} {x : B.Crown}

theorem exact_of (h : P x) : Discard x P :=
  fun _ _ he => ⟨_, le_rfl, h, by simpa using he⟩

theorem mono (h : Discard x P) (k : ∀ z ≤ x, P z → Q z) : Discard x Q := by
  intro w ε hε
  obtain ⟨z,hz,hp,hg⟩ := h w ε hε
  exact ⟨z,hz,k z hz hp,hg⟩

theorem test_le (h : Discard x P) {y} (k : ∀ z ≤ x, P z → z ≤ y) : x ≤ y := by
  intro w
  rw [← gap_nonpos]
  by_contra! hn
  obtain ⟨z,hz,hp,hg⟩ := h w _ hn
  exact hg.not_ge (gap_anti_right (k z hz hp w) _)

/-- First narrow for P, then Q. -/
theorem trans (h : Discard x P) (k : ∀ z ≤ x, P z → Discard z Q) :
    Discard x Q := by
  intro w ε hε
  obtain ⟨z,hz,hp,hg⟩ := h w _ (half_pos hε)
  obtain ⟨t,ht,hq,hg'⟩ := k z hz hp w _ (half_pos hε)
  exact ⟨t,ht.trans hz,hq, (gap_triangle _ (z w) _).trans_lt (by linarith)⟩

open Filter RankMetric

theorem of_directed {ι : Type*} [Nonempty ι] {z : ι → B.Crown}
    (hd : Directed (· ≤ ·) z) (h : x ≤ ⨆ i, z i)
    (k : ∀ i, P (x ⊓ z i)) : Discard x P := by
  intro w ε hε
  let := Ranked.metricSpace (B.Leaf w)
  let := Preorder.lift z
  let : IsDirectedOrder ι := ⟨hd⟩
  have mon : Monotone fun i => z i w := fun _ _ (h : z _ ≤ z _) => h w
  have t := continuous_gap.tendsto (x w,⨆ i, z i w)
    |>.comp (tendsto_const_nhds.prodMk_nhds (tendsto_atTop_iSup mon))
  have hx : gap (x w) (⨆ i, z i w) < ε := by
    rw [← iSup_apply, gap_eq_zero.mpr (h w)]
    exact hε
  obtain ⟨i,hi⟩ := (t.eventually (gt_mem_nhds hx)).exists
  refine ⟨_,inf_le_left,k i,?_⟩
  rw [Pi.inf_apply, gap, ← inf_assoc, inf_idem]
  exact hi

private theorem min_closed {A : Type} [CompleteLattice A] (p : A → Prop)
    (hp : ∀ {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → A),
      Antitone f → (∀ i, p (f i)) → p (⨅ i, f i)) {a} (ha : p a) :
    ∃ b ≤ a, Minimal p b := by
  refine zorn_le_nonempty₀ (α := Aᵒᵈ) {x | p x} ?_ a ha
  intro c hc hd y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  let : IsDirectedOrder c := by
    constructor
    intro i j
    obtain ⟨z,hz,h₁,h₂⟩ := hd.directedOn _ i.property _ j.property
    exact ⟨⟨z,hz⟩,h₁,h₂⟩
  let f : c → A := fun i => i.val
  refine ⟨_, hp f (fun _ _ h => h) (fun i => hc i.property), ?_⟩
  intro z hz
  exact iInf_le f ⟨z,hz⟩

/-- After an arbitrarily small loss at `w`, further narrowings with arbitrarily
small loss there cannot decrease `cost` appreciably. -/
theorem variation (cost : B.Crown → ℝ) (hc : ∀ t, 0 ≤ cost t) (hm : Monotone cost)
    (x : B.Crown) (w : Width) (ε : ℝ) (hε : 0 < ε) :
    ∃ z ≤ x, gap (x w) (z w) < ε ∧
      ∀ d : ℝ, Discard z (fun t => cost t ≤ d) → cost z ≤ d := by
  obtain ⟨M,hM⟩ := exists_gt (cost x / ε)
  have hpos : 0 < M := lt_of_le_of_lt (div_nonneg (hc x) hε.le) hM
  rw [div_lt_iff₀ hε] at hM
  let p t := cost t + M * gap (x w) (t w) ≤ cost x
  refine (min_closed p ?_ (a := x) (by simp [p])).elim ?_
  swap
  · rintro z ⟨hz,hp,hmin⟩
    refine ⟨z,hz,?_,fun d hd => ?_⟩
    · exact lt_of_mul_lt_mul_left ((le_add_of_nonneg_left (hc z)).trans_lt
        (lt_of_le_of_lt hp hM)) hpos.le
    · by_contra! hn
      obtain ⟨t,ht,hcost,hg⟩ := hd w _ (div_pos (sub_pos.mpr hn) hpos)
      rw [lt_div_iff₀' hpos] at hg
      have : p t := by
        apply le_trans _ hp
        linarith [mul_le_mul_of_nonneg_left (gap_triangle (x w) (z w) (t w)) hpos.le]
      exact hn.not_ge ((hm (hmin this ht)).trans hcost)
  · intro ι _ _ _ f hf h
    let := Ranked.metricSpace (B.Leaf w)
    have hf' : Antitone fun i => f i w := fun _ _ h => hf h w
    have tg := continuous_gap.tendsto (x w,⨅ i, f i w)
      |>.comp (tendsto_const_nhds.prodMk_nhds (tendsto_atTop_iInf hf'))
    unfold p; rw [iInf_apply]
    apply le_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul tg))
    exact .of_forall fun i =>
      le_trans (add_le_add (hm (iInf_le f i)) le_rfl) (h i)

end Discard

end OAI.NumberTheory.Langlands.BlochKato.Square
