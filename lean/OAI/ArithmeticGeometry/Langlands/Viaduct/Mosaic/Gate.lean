module

public import OAI.NumberTheory.Langlands.Score.Concavity
public import OAI.NumberTheory.Langlands.Grid.Expr
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Positive finite flags supported by a generated sublattice:
adding a multiple of a cut; expansion of pairing.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid OAI.NumberTheory.Langlands.Score

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

open NumberTheory.Langlands

variable {L : Type} [CompleteLattice L] {A : Type}

structure Gate (a : A → L) (F : Score L) : Prop where
  step : F.FiniteStep
  positive : ∀ t, t ≤ 0 → F.ge t = ⊤
  eval : ∀ t, ∃ p : Expr A, p.eval a = F.ge t

variable [Ranked L] [CutOK L]

def push (F : Score L) (δ : ℝ) (x : L) : Score L :=
  F + (ind x).scale δ

namespace Gate
variable {a : A → L} {F : Score L} {δ : ℝ}

private lemma push_ge (hp : 0 ≤ δ) (x : L) (t : ℝ) :
    (push F δ x).ge t = F.ge t ⊔ (F.ge (t - δ) ⊓ x) := by
  let D := F.pairGrid (ind x)
  let u := F.realizes_fst (ind x)
  let v := F.realizes_snd (ind x)
  let s := {q : ℝ × ℝ | 1 ≤ q.2}
  have hs : UpperEvent s := v.event_ge 1
  have hdx : D.cut s = x := (v.cut_ge 1).trans (by simp)
  let b := s.indicator (fun _ => (1 : ℝ))
  have w : D.Realizes (ind x) b := hdx ▸ D.realizes_ind hs
  rw [push, ← (u.add (w.scale hp)).cut_ge]

  have eq : {q | t ≤ q.1 + δ * b q} = {q | t ≤ q.1} ∪ ({q | t - δ ≤ q.1} ∩ s) := by
    ext q
    by_cases h : q ∈ s
    · simp [b, h]
      exact fun h' => h'.trans (le_add_of_nonneg_right hp)
    simp [b, h]
  rw [eq, D.cut_union (u.event_ge _) ((u.event_ge _).inter hs),
      D.cut_inter (u.event_ge _) hs, hdx, u.cut_ge, u.cut_ge]

omit [Ranked L] [CutOK L] in
lemma zero : Gate a 0 := by
  rw [Score.zero_def]
  refine ⟨finiteStep_constant _, fun t ht => by simp [ht], fun t => ?_⟩
  rw [ge_constant]
  split
  · exact ⟨.top, rfl⟩
  · exact ⟨.bot, rfl⟩

lemma apply (h : Gate a F) (hp : 0 ≤ δ) (p : Expr A) : Gate a (push F δ (p.eval a)) := by
  refine ⟨?_, fun t ht => by rw [push_ge hp, h.positive _ ht, top_sup_eq], fun t => ?_⟩
  · let op (y z) := y ⊔ (z ⊓ p.eval a)
    have fin : (Set.range F.ge).Finite := h.step
    refine (fin.image2 op fin).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (push_ge hp _ _).symm⟩
  obtain ⟨q, hq⟩ := h.eval t
  obtain ⟨s, hs⟩ := h.eval (t - δ)
  exact ⟨.sup q (.inf s p), by simp [hq, hs, push_ge hp]⟩

lemma l2 (h : Gate a F) : F.L2 := h.step.bounded.l2

lemma expansion (h : Gate a F) : ∃ (s : Finset L) (w : L → ℝ),
    (∀ y ∈ s, ∃ p : Expr A, p.eval a = y) ∧ (∀ y, 0 ≤ w y) ∧
    ∀ x, F.pair (ind x) = ∑ y ∈ s, w y * rk (y ⊓ x) := by
  classical
  let fin : (Set.range F.ge).Finite := h.step
  let s := fin.toFinset
  let T (y : L) := {t | 0 < t ∧ F.ge t = y}
  refine ⟨s, fun y => volume.real (T y), ?_, fun _ => measureReal_nonneg, fun x => ?_⟩
  · intro y hy
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.mp hy
    exact h.eval t
  have m (y) : MeasurableSet (T y) := by
    refine Set.OrdConnected.measurableSet ⟨fun l hl u hu t ht => ⟨hl.1.trans_le ht.1, ?_⟩⟩
    exact le_antisymm ((F.ge_antitone ht.1).trans hl.2.le)
      (hu.2.ge.trans (F.ge_antitone ht.2))
  let f t := rk (x ⊓ F.ge t) - if t ≤ 0 then rk x else 0
  obtain ⟨hi, hf⟩ : Integrable f ∧ F.pair (ind x) = ∫ t, f t :=
    pair_ind_by_layer h.l2.l1 x

  have partition : f = fun t => ∑ y ∈ s, (T y).indicator f t := by
    funext t
    rw [Finset.sum_eq_single_of_mem (F.ge t) (fin.mem_toFinset.mpr ⟨_, rfl⟩)]
    · rcases le_or_gt t 0 with h0|h0
      · simp [f, h0, T, h0.not_gt, h.positive t h0]
      simp [T, h0]
    intro y _ hy
    exact Set.indicator_of_notMem (fun ht => hy ht.2.symm) f
  rw [hf, partition, integral_finsetSum s (fun y _ => hi.indicator (m y))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have eq : Set.EqOn f (fun _ => rk (y ⊓ x)) (T y) := by
    intro t ht
    simp [f, ht.1.not_ge, ht.2, inf_comm]
  rw [integral_indicator (m y), setIntegral_congr_fun (m y) eq, setIntegral_const, smul_eq_mul]

end Gate

/-- Price. -/
def price (F : Score L) (x : L) := F.pair (ind x)

def cost (F G : Score L) := F.d2 G ^ 2 / 2

omit [CutOK L] in
lemma cost_nonneg (F G : Score L) : 0 ≤ cost F G := by unfold cost; positivity

lemma cost_comm (F G : Score L) : cost F G = cost G F := by
  unfold cost
  rw [d2_comm]

variable {F G : Score L} {δ : ℝ}

lemma cost_push (hf : F.L2) (hg : G.L2) (hp : 0 ≤ δ) (x : L) :
    cost (push F δ x) G ≤ cost F G + δ ^ 2 / 2 * rk x + δ * (price F x - price G x) := by
  have hx := (bounded_ind x).l2.scale' δ
  have cross := pair_add_le hf hx hg
  rw [scale_pair _ _ hp, pair_comm (ind x)] at cross
  unfold cost push price
  rw [d2_sq (hf.add' hx) hg, add_pair_self hf hx, d2_sq hf hg, scale_pair _ _ hp,
    pair_scale _ _ hp, pair_scale _ _ hp, ind_pair_ind, inf_idem]
  linarith only [cross]

lemma price_push (hf : F.L2) (hp : 0 ≤ δ) (x y : L) :
    price F y + δ * rk (x ⊓ y) ≤ price (push F δ x) y := by
  have h := pair_ind_add_le hf.l1 ((bounded_ind x).l2.scale' δ).l1 y
  rw [scale_pair _ _ hp, ind_pair_ind] at h
  exact h

lemma price_push_top (hf : F.L2) (hp : 0 ≤ δ) (x : L) :
    price (push F δ x) ⊤ = price F ⊤ + δ * rk x := by
  unfold price push
  rw [pair_ind_top, pair_ind_top, mean_add hf.l1 ((bounded_ind x).l2.scale' δ).l1,
    mean_scale _ hp, mean_ind]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
