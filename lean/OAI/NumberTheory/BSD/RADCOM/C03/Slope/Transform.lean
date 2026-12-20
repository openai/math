module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-! The call transform under weak hypotheses, not requiring attainment. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OAI.NumberTheory.HeckeWeil.AR
open scoped Topology NNReal

/-- Length normalized at bottom. -/
class LenZero (L : Type*) [Len L] [Bot L] : Prop where
  len_bot : len (⊥ : L) = 0

instance {L : Type*} [RankLat L] : LenZero L := ⟨len_bot⟩
instance {C : Sheet} [C.Length] : LenZero C.Cut := ⟨Sheet.Cut.len_bot⟩

lemma LenZero.nonneg {L : Type*} [ValLat L] [OrderBot L] [LenZero L] (x : L) :
    0 ≤ len x := by rw [← LenZero.len_bot (L := L)]; exact len_mono bot_le

namespace Deg

variable {L : Type*} {D : Deg L ℝ}

/-- Weak hypotheses ensuring a real finite transform. -/
structure Feasible [LE L] (D : Deg L ℝ) : Prop where
  nonempty : ∃ x, D.Reg x
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ x, ∀ ⦃y⦄, D.Reg y → y ≤ x := by exact ⟨⊤, fun _ _ ↦ le_top⟩

lemma Good.feasible [Lattice L] [OrderBot L] [TopologicalSpace L] (h : D.Good) :
    D.Feasible :=
  ⟨⟨⊥, h.bot⟩, h.bdd, h.host⟩

section
variable [ValLat L] [OrderBot L] [LenZero L]
variable {x u : L} {s t c : ℝ}

namespace Feasible

variable (h : D.Feasible)
include h

lemma score_bdd (t : ℝ) : ∃ c : ℝ, ∀ ⦃x⦄, D.Reg x → D.score t x ≤ c := by
  obtain ⟨u, hu⟩ := h.host
  obtain ⟨c, hc⟩ := h.bdd
  refine ⟨c + |t| * len u, fun x hx => ?_⟩
  rw [score, sub_eq_add_neg, ← neg_mul]
  exact add_le_add (hc hx)
    (mul_le_mul (neg_le_abs t) (len_mono (hu hx)) (LenZero.nonneg _) (abs_nonneg _))

lemma score_le_H (t : ℝ) (hx : D.Reg x) : D.score t x ≤ D.H t := by
  obtain ⟨c, hc⟩ := h.score_bdd t
  refine le_csSup ⟨c, ?_⟩ (mem_image_of_mem _ hx)
  rintro _ ⟨y, hy, rfl⟩
  exact hc hy

lemma H_le_iff : D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c := by
  refine ⟨fun k x hx => (h.score_le_H t hx).trans k, fun k => ?_⟩
  refine csSup_le (Nonempty.image _ h.nonempty) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact k x hx

lemma lt_H_iff : c < D.H t ↔ ∃ x, D.Reg x ∧ c < D.score t x := by
  simp [← not_le, h.H_le_iff]

lemma antitone_H : Antitone D.H := by
  intro s t hst
  rw [h.H_le_iff]
  intro x hx
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hst (LenZero.nonneg x)) _).trans
    (h.score_le_H s hx)

lemma lipschitz_H' {k : ℝ≥0} (hk : ∀ x, D.Reg x → len x ≤ k) :
    LipschitzWith k D.H := by
  have aux (s t : ℝ) : D.H s ≤ D.H t + k * |t - s| := by
    rw [h.H_le_iff]
    intro x hx
    calc
      _ = D.score t x + len x * (t - s) := by unfold score; ring
      _ ≤ _ := add_le_add (h.score_le_H t hx)
        (mul_le_mul_of_nonneg_left (le_abs_self _) (LenZero.nonneg x) |>.trans
          (mul_le_mul_of_nonneg_right (hk x hx) (abs_nonneg _)))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by rw [abs_sub_comm]; linarith [aux s t], by linarith [aux t s]⟩

lemma lipschitz_H (hu : ∀ x, D.Reg x → x ≤ u) :
    LipschitzWith (len u).toNNReal D.H :=
  h.lipschitz_H' fun x hx => (len_mono (hu x hx)).trans (Real.le_coe_toNNReal _)

lemma continuous_H : Continuous D.H :=
  let ⟨_, hu⟩ := h.host
  (h.lipschitz_H fun _ hx => hu hx).continuous

lemma convexOn_H : ConvexOn ℝ univ D.H := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [h.H_le_iff]
  intro x hx
  calc
    _ = a * D.score s x + b * D.score t x := by
      unfold score
      linear_combination -D.deg x * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h.score_le_H _ hx) ha)
      (mul_le_mul_of_nonneg_left (h.score_le_H _ hx) hb)

lemma opt_iff :
    D.Opt t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.score t y ≤ D.score t x := by
  rw [Opt, ← h.H_le_iff]
  exact and_congr_right fun hx => (h.score_le_H t hx).ge_iff_eq.symm

end Feasible

namespace Good
variable [TopologicalSpace L] (h : D.Good)
include h

lemma score_le_H (t : ℝ) (hx : D.Reg x) : D.score t x ≤ D.H t := h.feasible.score_le_H t hx
lemma H_le_iff : D.H t ≤ c ↔ ∀ x, D.Reg x → D.score t x ≤ c := h.feasible.H_le_iff
lemma lt_H_iff : c < D.H t ↔ ∃ x, D.Reg x ∧ c < D.score t x := h.feasible.lt_H_iff
lemma antitone_H : Antitone D.H := h.feasible.antitone_H
lemma continuous_H : Continuous D.H := h.feasible.continuous_H
lemma convexOn_H : ConvexOn ℝ univ D.H := h.feasible.convexOn_H
lemma opt_iff : D.Opt t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.score t y ≤ D.score t x :=
  h.feasible.opt_iff

lemma H_nonneg (t : ℝ) : 0 ≤ D.H t := by
  simpa [score, h.deg_bot, LenZero.len_bot] using h.score_le_H t h.bot

end Good

lemma FullOn.lipschitz_H [TopologicalSpace L] (h : D.FullOn u) :
    LipschitzWith (len u).toNNReal D.H :=
  h.feasible.lipschitz_H fun _ => h.le

variable {y : L}

omit [LenZero L] in
lemma Law.sort (h : D.Law) (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    D.score s x + D.score t y + (t-s) * gap y x ≤
      D.score s (x ⊔ y) + D.score t (x ⊓ y) := by
  rw [gap, inf_comm y x]
  unfold score
  linear_combination h.supermod hx hy + s * len_val x y

omit [LenZero L] in
lemma Law.score_supermod (h : D.Law) (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) := by
  simpa only [sub_self, zero_mul, add_zero] using h.sort hx hy t t

namespace Good
variable [TopologicalSpace L] (h : D.Good)
include h

lemma gap_le (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    (t-s) * gap y x ≤ (D.H s - D.score s x) + (D.H t - D.score t y) := by
  linarith [h.sort hx hy s t, h.score_le_H s (h.sup hx hy), h.score_le_H t (h.inf hx hy)]

lemma opt_sup (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊔ y) := by
  refine ⟨h.sup hx.1 hy.1, (h.score_le_H t (h.sup hx.1 hy.1)).antisymm ?_⟩
  linarith [hx.2, hy.2, h.score_supermod hx.1 hy.1 t, h.score_le_H t (h.inf hx.1 hy.1)]

lemma opt_inf (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊓ y) := by
  refine ⟨h.inf hx.1 hy.1, (h.score_le_H t (h.inf hx.1 hy.1)).antisymm ?_⟩
  linarith [hx.2, hy.2, h.score_supermod hx.1 hy.1 t, h.score_le_H t (h.sup hx.1 hy.1)]

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : D.Opt t y) (hst : s < t) : y ≤ x := by
  by_contra hn
  have := mul_pos (sub_pos.mpr hst) ((gap_nonneg y x).lt_of_ne (Ne.symm (mt gap_eq_zero.mp hn)))
  linarith [hx.2, hy.2, h.gap_le hx.1 hy.1 s t]

lemma tangent_H (hx : D.Opt s x) (t : ℝ) :
    D.H s + (s-t) * len x ≤ D.H t := by
  rw [← hx.2]
  convert h.score_le_H t hx.1 using 1
  unfold score
  ring

/-- A horizontal bound for a regular comparison point via the transform. -/
lemma score_le (hx : D.Opt t x) (hy : D.Reg y) :
    D.score t y ≤ D.score t x :=
  hx.2.symm ▸ h.score_le_H t hy

variable [ContinuousLen L]

lemma isClosed_opt : IsClosed {p : ℝ × L | D.Opt p.1 p.2} := by
  have ch := h.continuous_H
  have cf : Continuous (fun p : ℝ × L => (p.2, D.H p.1 + p.1 * len p.2)) := by fun_prop
  convert h.closed.preimage cf using 1
  ext p
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx => (h.score_le_H p.1 hx).ge_iff_eq.symm.trans le_sub_iff_add_le

open Filter in
omit [LenZero L] in
lemma usc_score {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → L} {z v : ι → ℝ}
    (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t)) (tv : Tendsto v l (𝓝 c))
    (hp : ∀ᶠ i in l, D.Reg (p i) ∧ v i ≤ D.score (z i) (p i)) :
    D.Reg x ∧ c ≤ D.score t x := by
  rw [score, le_sub_iff_add_le]
  exact h.closed.mem_of_tendsto (tp.prodMk_nhds (tv.add (tz.mul tp.len)))
    (hp.mono fun _ ⟨a,b⟩ => ⟨a, le_sub_iff_add_le.mp b⟩)

open Filter in
lemma opt_limit {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → L} {z : ι → ℝ}
    (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t))
    (reg : ∀ᶠ i in l, D.Reg (p i))
    (top : Tendsto (fun i => D.score (z i) (p i)) l (𝓝 (D.H t))) :
    D.Opt t x := by
  obtain ⟨a,b⟩ := h.usc_score tp tz top (reg.mono fun _ r => ⟨r, le_rfl⟩)
  exact ⟨a, (h.score_le_H t a).antisymm b⟩

end Good

end

variable [Len L]

@[simp] lemma score_zero (D : Deg L ℝ) (x : L) : D.score 0 x = D.deg x := by simp [score]

@[simp] lemma reg_shift (c : ℝ) (x : L) : (D.shift c).Reg x ↔ D.Reg x := Iff.rfl

@[simp] lemma deg_shift (D : Deg L ℝ) (c : ℝ) (x : L) :
    (D.shift c).deg x = D.deg x + c * len x := rfl

lemma score_shift (D : Deg L ℝ) (c t : ℝ) (x : L) :
    (D.shift c).score t x = D.score (t-c) x := by
  rw [score, deg_shift, score]
  ring

@[simp] lemma H_shift (D : Deg L ℝ) (c t : ℝ) :
    (D.shift c).H t = D.H (t-c) := by
  rw [H, funext (D.score_shift c t)]
  rfl

@[simp] lemma opt_shift (c t : ℝ) (x : L) :
    (D.shift c).Opt t x ↔ D.Opt (t-c) x := by rw [Opt, score_shift, H_shift]; rfl

@[simp] lemma hi_shift [Nonempty L] (D : Deg L ℝ) (c t : ℝ) :
    (D.shift c).hi t = D.hi (t-c) := by simp only [hi, opt_shift]

@[simp] lemma lo_shift [Nonempty L] (D : Deg L ℝ) (c t : ℝ) :
    (D.shift c).lo t = D.lo (t-c) := by simp only [lo, opt_shift]

theorem H_eq_of_scores {M : Type*} [Len M] {E : Deg M ℝ} {s t : ℝ}
    (f : ∀ x, D.Reg x → ∃ y, E.Reg y ∧ D.score s x = E.score t y)
    (g : ∀ y, E.Reg y → ∃ x, D.Reg x ∧ D.score s x = E.score t y) : D.H s = E.H t := by
  unfold H
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := f x hx
    exact ⟨y, hy, e.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := g y hy
    exact ⟨x, hx, e⟩

theorem slope_eq_of_H {M : Type*} [Len M] {E : Deg M ℝ} (eq : D.H = E.H) :
    D.slope = E.slope := by rw [slope, slope, eq]

namespace Same
variable {E : Deg L ℝ} (e : D.Same E)
include e

lemma score (t : ℝ) {x : L} (hx : D.Reg x) : D.score t x = E.score t x :=
  congrArg (· - _) (e.eq hx)

lemma H : D.H = E.H := by
  ext t
  apply H_eq_of_scores
  · exact fun x hx => ⟨x, (e.iff x).mp hx, e.score t hx⟩
  · intro x hx
    rw [← e.iff] at hx
    exact ⟨x, hx, e.score t hx⟩

lemma slope : D.slope = E.slope := slope_eq_of_H e.H

lemma opt : D.Opt = E.Opt := by
  ext t x
  rw [Opt, Opt, e.H, ← e.iff]
  exact and_congr_right fun hx => by rw [e.score t hx]

lemma hi [Nonempty L] : D.hi = E.hi := by unfold Deg.hi; rw [e.opt]
lemma lo [Nonempty L] : D.lo = E.lo := by unfold Deg.lo; rw [e.opt]

end Same
end Deg
end OAI.NumberTheory.BSD.RADCOM
