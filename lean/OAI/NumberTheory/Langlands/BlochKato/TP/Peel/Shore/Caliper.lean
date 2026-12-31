module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

/-!
# AV Peel: widths, volumes, reclaim

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable (s : Shore K)

def gram : RR.Weight := { s.D.weight s.u with c := 1, nn := zero_le_one }

/-- Spectator volume factor. -/
def spec : ℝ := (s.gram.atBox s.d).coeff {s.x, s.y}

lemma width_add (t) (i) (a) : s.width (t + Finsupp.single i a) i =
    s.width t i + Pole.width a := by simp [width, boxWidth, add_assoc]

lemma width_sub (t) (i) (a) : s.width (t - Finsupp.single i a) i =
    s.width t i - Pole.width a := by simp [width, boxWidth, add_sub_assoc]

lemma width_add' {i j} (ne : i ≠ j) (t) (a) :
    s.width (t + Finsupp.single i a) j = s.width t j := by simp [width, boxWidth, ne]

lemma width_sub' {i j} (ne : i ≠ j) (t) (a) :
    s.width (t - Finsupp.single i a) j = s.width t j := by simp [width, boxWidth, ne]

lemma width_mono {t v} (h : t ≤ v) : s.width t ≤ s.width v :=
  fun i => add_le_add le_rfl (Pole.width_mono (h i))

lemma spec_nonneg : 0 ≤ s.spec := RR.Weight.coeff_nn ..

lemma vol_nonneg (t) : 0 ≤ s.vol t :=
  finprod_nonneg (fun i => div_nonneg (le_max_right ..) (s.D.pos i).le)

private lemma vol_eq (t) : s.vol t = (s.gram.atBox t).vol := by
  change _ = 1 * ∏ᶠ i, _
  rw [one_mul]
  refine finprod_congr fun i => ?_
  rw [RR.Weight.factors, ite_eq_right (Finset.notMem_empty _)]
  rfl

lemma vol_mono : Monotone s.vol := by
  intro t v h
  rw [vol_eq, vol_eq]
  change 1 * ∏ᶠ i, _ ≤ 1 * ∏ᶠ i, _
  rw [one_mul, one_mul]
  refine finprod_le_finprod₀ (RR.Weight.finite_factors ..) ?_ (RR.Weight.finite_factors ..) ?_ <;>
    intro i <;> simp only [RR.Weight.factors, ite_eq_right (Finset.notMem_empty _)]
  · exact div_nonneg (le_max_right ..) (s.D.pos i).le
  · exact div_le_div_of_nonneg_right (max_le_max (s.width_mono h i) le_rfl) (s.D.pos i).le

variable {s} {f g : ℝ} {t : ℕ →₀ Pole K}

lemma high_mono {v} (h : s.High t) (p : t ≤ v) : s.High v :=
  fun i => (h i).trans (s.width_mono p i)

lemma high_sub (h : s.High t) {a i} (p : Pole.width a ≤ s.width t i) :
    s.High (t - Finsupp.single i a) := by
  intro j
  change 0 ≤ s.width _ _
  by_cases e : i = j
  · subst j; rwa [width_sub, sub_nonneg]
  · rw [width_sub' _ e]; exact h _

lemma Placed.width (p : s.Placed f g t) (i) (x : i ≠ s.x) (y : i ≠ s.y) :
    s.width t i = s.width s.d i := by
  obtain ⟨_, _, _, _, rfl⟩ := p
  rw [width_add' _ (Ne.symm y), width_add' _ (Ne.symm x)]

lemma Placed.high (p : s.Placed f g t) (w : s.Warm)
    (x : 0 ≤ s.width t s.x) (y : 0 ≤ s.width t s.y) : s.High t := by
  intro i
  by_cases a : i = s.x
  · subst i; exact x
  by_cases b : i = s.y
  · subst i; exact y
  exact (w.high i).trans (p.width _ a b).ge

private lemma coeff_pair {P : Type*} [AddCommGroup P] [RR.Fuel P]
    (w : RR.Weight) (a b : RR.Box P) (x y : ℕ)
    (h : ∀ i, i ≠ x → i ≠ y → (w.atBox a).w i = (w.atBox b).w i) :
    (w.atBox a).coeff {x,y} = (w.atBox b).coeff {x,y} := by
  refine RR.Weight.coeff_congr _ rfl rfl fun i hi => ?_
  simp at hi
  exact h i hi.1 hi.2

lemma Warm.volume (w : s.Warm) (x : 0 ≤ s.width t s.x) (y : 0 ≤ s.width t s.y)
    (h : ∀ i, i ≠ s.x → i ≠ s.y → s.width t i = s.width s.d i) :
    s.vol t = s.width t s.x * s.width t s.y * s.spec := by
  rw [vol_eq, RR.Weight.vol_two _ w.ne]
  change max (s.width t _) 0 * max (s.width t _) 0 * _ = _
  rw [max_eq_left x, max_eq_left y]
  congr 1
  exact coeff_pair s.gram t s.d s.x s.y h

lemma Placed.vol (p : s.Placed f g t) (w : s.Warm) (h : s.High t) :
    s.vol t = s.width t s.x * s.width t s.y * s.spec :=
  w.volume (h _) (h _) p.width

variable {C : ℝ} (gauge : Swatch s.D.E s.D.b s.X s.m C s.low)
  {i : ℕ} {a b : Pole K} {r H : ℝ} {z y : s.A}

include gauge

/-- Unary marked reclaim. -/
lemma reclaim_read (h : s.High t) (r1 : 1 ≤ r) (hH : 2 ≤ H)
    (off : a ⊓ b = 0) (w : Pole.width b = s.width t i)
    (hz : z ∈ s.X t) (hy : y ∈ s.low (t + Finsupp.single i a) r)
    (read : z-y ∈ s.X (t + Finsupp.single i a - Finsupp.single i b)) :
    s.D.E.Force (C * s.vol t / H) (fun m => m • z ∈ s.low t (H^C * r)) := by
  have hb := off.ge.trans inf_le_right
  refine gauge.patch h i (.singleton hb) (by simpa [Grid.whole] using w) r1 z hz ?_ hH
  intro p hp
  obtain rfl := Finset.mem_singleton.mp hp
  exact ⟨_, _, off, hy, read⟩

/-- Unary reclaim. -/
lemma reclaim (h : s.High t) (r1 : 1 ≤ r) (hH : 2 ≤ H)
    (ha : 0 ≤ a) (hz : z ∈ s.X t) (low : z ∈ s.low (t + Finsupp.single i a) r) :
    s.D.E.Force (C * s.vol t / H) (fun m => m • z ∈ s.low t (H^C * r)) := by
  obtain ⟨_, off, w⟩ := Film.fresh_coin ha (h i)
  exact reclaim_read gauge h r1 hH off w hz low (by simp)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
