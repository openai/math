module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Shape
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound
open scoped ENNReal

noncomputable section
namespace BSD.Depth

variable {C D ι κ : Type*}

/-- Total rank in absolute depth ≤ `h`. -/
def radiusRank (r : C → ℝ≥0∞) (X : DSeq C) (h : ℝ) : ℝ≥0∞ :=
  ∑' x, if |(X.d x : ℝ)| ≤ h then r (X.obj x) else 0

def PolyRank (r : C → ℝ≥0∞) (u : ι → ℝ) (X : ι → DSeq C) : Prop :=
  ∃ P : Growth, ∀ i, ∀ h : ℝ, 0 ≤ h →
    radiusRank r (X i) h ≤ ENNReal.ofReal (P (|u i| + h))

structure ThinSeq (r : C → ℝ≥0∞) (u n : ι → ℝ) (X : ι → DSeq C) : Prop where
  small : PolyRank r u X
  tiny : ∃ P : Growth, ∀ i, ∀ h t : ℝ, 0 ≤ h → 0 ≤ t →
    P (|u i| + ell h + t) < |n i| →
    radiusRank r (X i) h ≤ ENNReal.ofReal (Real.exp (-t))

abbrev ThinLanes (r : C → ℝ≥0∞) (X : ℤ → DSeq C) : Prop :=
  ThinSeq r (fun _ => 0) (fun n : ℤ => (n : ℝ)) X

section
variable (r : C → ℝ≥0∞) (X : DSeq C) (h : ℝ)

theorem radiusRank_mono : Monotone (radiusRank r X) := by
  intro h h' hh
  refine ENNReal.tsum_le_tsum fun x => ?_
  split
  next hx => simp [hx.trans hh]
  next => exact bot_le

theorem le_radiusRank (x : X.ι) (hx : |(X.d x : ℝ)| ≤ h) :
    r (X.obj x) ≤ radiusRank r X h := by
  unfold radiusRank
  refine le_trans ?_ (ENNReal.le_tsum x)
  simp [hx]

@[simp] theorem radiusRank_empty : radiusRank r (.empty C) h = 0 := by
  change (∑' _ : Empty, _) = 0
  simp

@[simp] theorem radiusRank_single (d : ℤ) (A : C) :
    radiusRank r (.single d A) h = if |(d : ℝ)| ≤ h then r A else 0 := by
  change (∑' _ : Unit, if |(d : ℝ)| ≤ h then r A else 0) = _
  simp

theorem radiusRank_nat (n : ℕ) :
    radiusRank r X n = ∑' x : X.Ball n, r (X.obj x) := by
  refine Eq.trans ?_ (tsum_subtype {x | (X.d x).natAbs ≤ n} (fun x => r (X.obj x))).symm
  refine tsum_congr fun x => ?_
  simp [Set.indicator, ← @Nat.cast_le ℝ]

@[simp]
theorem radiusRank_sum (Y : DSeq C) :
    radiusRank r (X.sum Y) h = radiusRank r X h + radiusRank r Y h :=
  Summable.tsum_sum ENNReal.summable ENNReal.summable

theorem radiusRank_restr_le (q : X.ι → Prop) :
    radiusRank r (X.restr q) h ≤ radiusRank r X h := by
  refine le_trans (tsum_subtype {x | q x}
    (fun x => if |(X.d x : ℝ)| ≤ h then r (X.obj x) else 0)).le ?_
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : q x <;> simp [hx]

theorem radiusRank_map_le (r' : D → ℝ≥0∞) (F : C → D)
    (hr : ∀ x, r' (F (X.obj x)) ≤ r (X.obj x)) :
    radiusRank r' (X.map F) h ≤ radiusRank r X h := by
  refine ENNReal.tsum_le_tsum fun x => ?_
  split <;> first | exact hr x | exact le_rfl
end

variable {r : C → ℝ≥0∞} {s : D → ℝ≥0∞}
  {u v n m : ι → ℝ} {X Y : ι → DSeq C} {Z : ι → DSeq D}

namespace PolyRank

theorem reindex (hx : PolyRank r u X) (f : κ → ι) :
    PolyRank r (fun j => u (f j)) (fun j => X (f j)) := by
  obtain ⟨_,h⟩ := hx
  exact ⟨_, fun j => h (f j)⟩

theorem mono (hx : PolyRank r u X) (hu : Poly v u) : PolyRank r v X := by
  obtain ⟨P,hP⟩ := hx
  obtain ⟨Q,hQ⟩ := hu
  refine ⟨P.comp (Q + Growth.id), fun i h hh => (hP i h hh).trans
    (ENNReal.ofReal_le_ofReal (P.mono ?_))⟩
  rw [Growth.add_apply, Growth.id_apply]
  exact add_le_add ((hQ i).trans (Q.mono (by simp [hh])))
    (le_trans (by simp) (le_max_right ..))

theorem of_le (hx : PolyRank r u X)
    (h : ∀ i, ∀ b : ℝ, 0 ≤ b → radiusRank s (Z i) b ≤ radiusRank r (X i) b) :
    PolyRank s u Z := by
  obtain ⟨P,hP⟩ := hx
  exact ⟨P, fun i b hb => (h i b hb).trans (hP i b hb)⟩

theorem restr (hx : PolyRank r u X) (p : ∀ i, (X i).ι → Prop) :
    PolyRank r u (fun i => (X i).restr (p i)) :=
  hx.of_le fun _ _ _ => radiusRank_restr_le ..

theorem sum (hx : PolyRank r u X) (hy : PolyRank r u Y) :
    PolyRank r u (fun i => (X i).sum (Y i)) := by
  obtain ⟨P,hP⟩ := hx
  obtain ⟨Q,hQ⟩ := hy
  refine ⟨P+Q, fun i b hb => ?_⟩
  rw [radiusRank_sum, Growth.add_apply, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hP i b hb) (hQ i b hb)

theorem thin (hx : PolyRank r u X) (hn : Poly u n) : ThinSeq r u n X where
  small := hx
  tiny := by
    obtain ⟨P,hP⟩ := hn
    refine ⟨P, fun i b t _ ht h => False.elim (h.not_ge ((hP i).trans (P.mono ?_)))⟩
    linarith [ell_nonneg b]

theorem ne_top (hx : PolyRank r u X) (i : ι) (x : (X i).ι) :
    r ((X i).obj x) ≠ ⊤ := by
  obtain ⟨P,hP⟩ := hx
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_radiusRank _ _ _ x le_rfl).trans (hP i _ (abs_nonneg _)))

end PolyRank

namespace ThinSeq

theorem reindex (hx : ThinSeq r u n X) (f : κ → ι) :
    ThinSeq r (fun j => u (f j)) (fun j => n (f j)) (fun j => X (f j)) where
  small := hx.small.reindex f
  tiny := by
    obtain ⟨_,h⟩ := hx.tiny
    exact ⟨_, fun j => h (f j)⟩

theorem mono (hx : ThinSeq r u n X) (hu : Poly v u)
    (hn : Poly (fun i => |v i| + |n i|) m) : ThinSeq r v m X where
  small := hx.small.mono hu
  tiny := by
    obtain ⟨P,hP⟩ := hx.tiny
    obtain ⟨Q,hQ⟩ := hu
    obtain ⟨R,hR⟩ := hn
    refine ⟨R.comp (Growth.id + P.comp (Q + Growth.id)), fun i b t hb ht h =>
      hP i b t hb ht (lt_of_not_ge fun h' => h.not_ge ((hR i).trans (R.mono ?_)))⟩
    rw [abs_of_nonneg (by positivity), Growth.add_apply, Growth.id_apply,
      max_eq_right (by positivity)]
    have hi : |v i| ≤ |v i| + ell b + t := by linarith [ell_nonneg b]
    refine add_le_add hi (h'.trans (P.mono ?_))
    rw [Growth.add_apply, Growth.id_apply, max_eq_right (by positivity)]
    linarith [(hQ i).trans (Q.mono hi), abs_nonneg (v i)]

theorem of_le (hx : ThinSeq r u n X)
    (h : ∀ i, ∀ b : ℝ, 0 ≤ b → radiusRank s (Z i) b ≤ radiusRank r (X i) b) :
    ThinSeq s u n Z where
  small := hx.small.of_le h
  tiny := by
    obtain ⟨P,hP⟩ := hx.tiny
    exact ⟨P, fun i b t hb ht hi => (h i b hb).trans (hP i b t hb ht hi)⟩

theorem restr (hx : ThinSeq r u n X) (p : ∀ i, (X i).ι → Prop) :
    ThinSeq r u n (fun i => (X i).restr (p i)) :=
  hx.of_le fun _ _ _ => radiusRank_restr_le ..

theorem map (hx : ThinSeq r u n X) (F : C → D)
    (h : ∀ i x, s (F ((X i).obj x)) ≤ r ((X i).obj x)) :
    ThinSeq s u n (fun i => (X i).map F) :=
  hx.of_le fun i _ _ => radiusRank_map_le _ _ _ _ _ (h i)

theorem sum (hx : ThinSeq r u n X) (hy : ThinSeq r u n Y) :
    ThinSeq r u n (fun i => (X i).sum (Y i)) where
  small := hx.small.sum hy.small
  tiny := by
    obtain ⟨P,hP⟩ := hx.tiny
    obtain ⟨Q,hQ⟩ := hy.tiny
    refine ⟨(P+Q).comp (Growth.id + 1), fun i b t hb ht h => ?_⟩
    rw [Growth.comp_apply, Growth.add_apply, Growth.add_apply, Growth.id_apply,
      Growth.one_apply, max_eq_right (by positivity), add_assoc _ t] at h
    rw [radiusRank_sum]
    refine le_trans (add_le_add (hP i b (t+1) hb (by positivity)
      (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h))
      (hQ i b (t+1) hb (by positivity)
        (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h))) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_two, show -t = -(t+1)+1 by linarith, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)

theorem map_double (hx : ThinSeq r u n X) (F : C → D)
    (h : ∀ i x, s (F ((X i).obj x)) ≤ 2 * r ((X i).obj x)) :
    ThinSeq s u n (fun i => (X i).map F) := by
  refine (hx.sum hx).of_le fun i b hb => ?_
  rw [radiusRank_sum, ← two_mul]
  unfold radiusRank
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split
  · exact h i x
  · exact bot_le

/-- It suffices to check polynomial growth including the lane number in the parameter. -/
theorem of_small_add (hx : PolyRank r (fun i => |u i| + |n i|) X)
    (ht : ∃ P : Growth, ∀ i, ∀ h t : ℝ, 0 ≤ h → 0 ≤ t →
      P (|u i| + ell h + t) < |n i| →
      radiusRank r (X i) h ≤ ENNReal.ofReal (Real.exp (-t))) :
    ThinSeq r u n X where
  tiny := ht
  small := by
    obtain ⟨P,hP⟩ := ht
    obtain ⟨Q,hQ⟩ := hx
    refine ⟨1 + Q.comp (Growth.id + P), fun i b hb => ?_⟩
    by_cases hi : P (|u i| + ell b + 0) < |n i|
    · refine (hP i b 0 hb le_rfl hi).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [neg_zero, Real.exp_zero, Growth.add_apply, Growth.one_apply]
      exact le_add_of_nonneg_right (by positivity)
    · refine (hQ i b hb).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_of_nonneg (by positivity), Growth.add_apply, Growth.one_apply]
      refine le_trans (Q.mono ?_) (le_add_of_nonneg_left zero_le_one)
      rw [Growth.add_apply, Growth.id_apply, max_eq_right (by positivity)]
      have : |n i| ≤ P (|u i| + b) := (not_lt.mp hi).trans
        (P.mono (by simpa [abs_of_nonneg hb] using ell_le b))
      linarith

end ThinSeq

theorem ThinLanes.shift {X : ℤ → DSeq C} (hx : ThinLanes r X) (z : ℤ) :
    ThinLanes r (fun n => X (n+z)) := by
  refine (hx.reindex fun n => n+z).mono (Poly.refl _) ?_
  refine Poly.congr (f := fun i : ℤ => ((i+z : ℤ) : ℝ) - z) ?_ ?_
  · growth_bound
  · simp

end BSD.Depth

end
end OAI.NumberTheory.BirchSwinnertonDyer
