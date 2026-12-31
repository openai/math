module

public import OAI.NumberTheory.Langlands.BlochKato.Shape
public import OAI.NumberTheory.Langlands.BlochKato.CurveBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Relay calculus

Range support implies curvature support, and orthogonality to through-linear data.
In particular the relay pulse is orthogonal to the diagonal tilt in its target lane.
Swapping relay-pair coordinates does not change tones when pair temperatures agree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Classical RealInnerProductSpace
open Lab Tilt

variable {M : Mesh} {A : Lab finiteKit}

lemma CanTilt.scale
    {rate rate' : Lab finiteKit → ℝ} {base : Beam → Tone A} {m : Factors M}
    {final : M.Index → Tone A} {twice : ℝ}
    (h : CanTilt rate base m final twice)
    {a : ℝ} (ha : 0 ≤ a) (hr : ∀ B, rate' B = a * rate B) :
    CanTilt rate' base m final (a * twice) := by
  obtain ⟨p, hp, h⟩ := h
  have hd : p.normSq rate' = a * p.normSq rate := by
    simp [Plan.normSq, hr, mul_assoc, Finset.mul_sum]
  refine ⟨p, hp, ?_⟩
  rcases h with ⟨e, h⟩ | ⟨t, ht, e, h⟩
  · rw [hd]
    left; exact ⟨e, mul_le_mul_of_nonneg_left h ha⟩
  refine .inr ⟨t, ht, e, ?_⟩
  rw [hd, Relay.normSq, hr, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left h ha

@[simp] lemma Tilt.Range.thru_stop (r : Range M) : r.thru r.stop := by
  simp [Range.thru]

private lemma min_thru (r : Range M) (i j : M.Index) (hi : ¬ r.thru i) (hj : r.thru j) :
    min i.val j.val = min r.stop.val j.val * min i.val r.stop.val / r.stop.val := by
  cases h : r.backward <;> simp [Range.thru, h] at hi hj
  · have a : j.val ≤ r.stop.val := hj
    have b : r.stop.val ≤ i.val := hi.le
    rw [min_eq_right (a.trans b), min_eq_right a, min_eq_right b,
        mul_div_cancel_right₀ _ r.stop.pos.ne']
  · have a : r.stop.val ≤ j.val := hj
    have b : i.val ≤ r.stop.val := hi.le
    rw [min_eq_left (b.trans a), min_eq_left a, min_eq_left b,
        mul_div_cancel_left₀ _ r.stop.pos.ne']

lemma Tilt.Range.curv_eq_zero (r : Range M) (h : Curve M)
    (off : ∀ j, ¬r.thru j → h.eval j.val = 0) (hs : h.eval r.stop.val = 0)
    {i : M.Index} (hi : ¬ r.thru i) : h.curv i = 0 := by
  let x : Curve M := ⟨fun j => if r.thru j then 0 else h.curv j⟩
  let y : Curve M := x - (x.eval r.stop.val / r.stop.val) • Curve.tent r.stop
  have zero (j) (hj : r.thru j) : y.eval j.val = 0 := by
    simp only [y, Curve.eval_sub, Curve.eval_smul, Curve.eval_tent, sub_eq_zero]
    simp only [x, Curve.eval, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split
    · simp
    · rename_i hi
      rw [min_thru r i j hi hj]
      ring
  have match' (j) (hj : ¬ r.thru j) : y.curv j = h.curv j := by
    have : j ≠ r.stop := by rintro rfl; exact hj r.thru_stop
    simp [y, x, hj, Curve.tent, this]
  have orth : ⟪y, h⟫ = 0 := by
    simp only [y, inner_sub_left, real_inner_smul_left, Curve.inner_tent_left, hs,
      mul_zero, sub_zero]
    rw [← Curve.pair_eq_inner]
    unfold Curve.pair
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : r.thru j
    · simp [x, hj]
    exact mul_eq_zero_of_right _ (off j hj)
  have yz : y = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [← orth, real_inner_comm h y, ← Curve.pair_eq_inner, ← Curve.pair_eq_inner]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : r.thru j
    · simp [zero j hj]
    rw [match' j hj]
  rw [← match' i hi, yz]
  rfl

lemma Tilt.Range.Linear.scale {r : Range M} {f g} (hf : r.Linear f) (a : ℝ)
    (h : ∀ j, g j = a * f j) : r.Linear g := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨a*c, fun j hj => ?_⟩
  rw [h, hc j hj]
  split
  · rfl
  rw [mul_assoc]

lemma Tilt.Range.Linear.sub {r : Range M} {f g h} (hf : r.Linear f) (hg : r.Linear g)
    (eq : ∀ j, h j = f j - g j) : r.Linear h := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨c-d, fun j hj => ?_⟩
  rw [eq, hc j hj, hd j hj]
  split
  · rfl
  rw [sub_mul]

lemma Tilt.Range.orth (r : Range M) (h : Curve M)
    (off : ∀ j, ¬r.thru j → h.eval j.val = 0) (hs : h.eval r.stop.val = 0)
    (x : Curve M) (hx : r.Linear (fun j => x.eval j.val)) :
    ⟪x, h⟫ = 0 := by
  obtain ⟨c, hc⟩ := hx
  dsimp only at hc
  let a := if r.backward then c / r.stop.val else c
  have aux (j) (hj : r.thru j) : x.eval j.val = min j.val r.stop.val * a := by
    rw [hc j hj]
    cases h : r.backward <;> simp [Range.thru, a, h] at hj ⊢
    · have : j.val ≤ r.stop.val := hj
      rw [min_eq_left this, mul_comm]
    have : r.stop.val ≤ j.val := hj
    rw [min_eq_right this, mul_div_cancel₀ _ r.stop.pos.ne']
  rw [real_inner_comm, ← Curve.pair_eq_inner]
  trans h.eval r.stop.val * a
  · rw [Curve.pair, Curve.eval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : r.thru j
    · rw [aux j hj, mul_assoc]
    simp [r.curv_eq_zero h off hs hj]
  rw [hs, zero_mul]

variable {p : Plan A M} {m : Factors M} {t : Relay p}

namespace Tilt.Relay.Valid

lemma match_pair (v : t.Valid m) :
    ∀ j, t.r.thru j → p.post m j t.i₁ = p.post m j t.i₂ :=
  v.2.2.2.1

lemma linear_post (v : t.Valid m) :
    t.r.Linear (fun j => p.post m j t.i₁) :=
  v.2.2.2.2.1

lemma linear (v : t.Valid m) :
    ∀ b, (p.origin t.i₁).beam = some b ∨
      (p.origin t.i₂).beam = some b → t.r.Linear (m b) :=
  v.2.2.2.2.2.1

lemma off (v : t.Valid m) :
    ∀ j, ¬ t.r.thru j → t.h.eval j.val = 0 :=
  v.2.2.2.2.2.2.1

lemma stop (v : t.Valid m) :
    t.h.eval t.r.stop.val = 0 :=
  v.2.2.2.2.2.2.2.1

lemma sign (v : t.Valid m) :
    (∀ j : M.Index, 0 ≤ t.h.eval j.val) ∨ (∀ j : M.Index, t.h.eval j.val ≤ 0) :=
  v.2.2.2.2.2.2.2.2

lemma orth (v : t.Valid m) (x : Curve M) (hx : t.r.Linear (fun j => x.eval j.val)) :
    ⟪x, t.h⟫ = 0 := t.r.orth _ v.off v.stop x hx

lemma diag_orth (v : t.Valid m) :
    ⟪p.diag t.i₁, t.h⟫ = 0 := by
  have hl : t.r.Linear ((p.origin t.i₁).depth m) := by
    cases he : (p.origin t.i₁).beam with
    | none => exact ⟨0, fun j _ => by simp [Origin.depth, he]⟩
    | some b =>
      apply (v.linear b (.inl he)).scale (p.origin t.i₁).temp
      intro j
      simp [Origin.depth, he, mul_comm]
  apply v.orth
  exact v.linear_post.sub hl (fun j => by simp [Plan.post])

private lemma bound (q : Parts A p.L) (θ : p.I → ℝ) (same : θ t.i₁ = θ t.i₂)
    {a b : A} (ab : a ≠ b) (c : ℝ) :
    Tone.ofParts q θ a b ≤ c ↔
    ((q.get t.i₁ a, q.get t.i₂ a) ≠ (q.get t.i₁ b, q.get t.i₂ b) → θ t.i₁ ≤ c) ∧
    (∀ i, i ≠ t.i₁ → i ≠ t.i₂ → q.get i a ≠ q.get i b → θ i ≤ c) := by
  rw [Tone.ofParts_le _ _ ab]
  simp only [Ne, Prod.mk.injEq, not_and_or]
  constructor
  · intro h
    refine ⟨?_, fun i _ _ => h i⟩
    rintro (ha | ha)
    · exact h _ ha
    rw [same]
    exact h _ ha
  rintro ⟨hp, h⟩ i hi
  by_cases i1 : i = t.i₁
  · subst i; exact hp (.inl hi)
  by_cases i2 : i = t.i₂
  · subst i
    rw [← same]
    exact hp (.inr hi)
  exact h i i1 i2 hi

lemma swap (v : t.Valid m) (θ : p.I → ℝ) (same : θ t.i₁ = θ t.i₂) :
    Tone.ofParts p.p θ = Tone.ofParts t.after θ := by
  funext a b
  by_cases h : a = b
  · simp [h]
  apply eq_of_forall_ge_iff
  intro c
  rw [bound p.p θ same h, bound t.after θ same h]
  have e := v.2.1 a b
  dsimp only at e
  simp only [Ne, e]
  apply and_congr Iff.rfl
  refine forall_congr' fun i => forall_congr' fun i1 => forall_congr' fun i2 => ?_
  rw [v.2.2.1 i i1 i2]

end Tilt.Relay.Valid

end OAI.NumberTheory.Langlands.BlochKato
