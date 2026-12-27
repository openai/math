module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Decay
public import Mathlib.Algebra.Order.Positive.Field

/-!
# Square-root growth levels

We index the realization by positive speeds (real rates).
For convenience at negative depths we use the *reciprocal* speed
with a minus sign. Thus at arbitrary depths every propagator acts
from any speed to all sufficiently large speeds. At nonnegative depths
we have the usual action as soon as
`exp(-delay/2) * inputSpeed < outputSpeed`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth

/-- Speed parameter (rate) for levels. -/
abbrev Speed := {s : ℝ // 0 < s}

lemma Speed.pos (s : Speed) : 0 < (s : ℝ) := s.property

def Speed.atDepth (s : Speed) (x : ℝ) : ℝ :=
  s * √x - (s : ℝ)⁻¹ * √(-x)

abbrev Shape.level (S : Shape) (s : Speed) (i : S.ι) : ℝ :=
  s.atDepth (S.d i)

instance : DenselyOrdered Speed :=
  inferInstanceAs (DenselyOrdered (Set.Ioi (0:ℝ)))

instance : NoMaxOrder Speed :=
  inferInstanceAs (NoMaxOrder (Set.Ioi (0:ℝ)))

namespace Speed

variable {s t : Speed} {x : ℝ}

lemma atDepth_nonneg (s : Speed) (hx : 0 ≤ x) :
    s.atDepth x = s * √x := by
  rw [atDepth, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx), mul_zero, sub_zero]

lemma atDepth_nonpos (s : Speed) (hx : x ≤ 0) :
    s.atDepth x = -((s : ℝ)⁻¹ * √(-x)) := by
  rw [atDepth, Real.sqrt_eq_zero_of_nonpos hx, mul_zero, zero_sub]

@[simp] lemma atDepth_zero (s : Speed) : s.atDepth 0 = 0 := by simp [atDepth]

lemma atDepth_mono (h : s ≤ t) (x : ℝ) : s.atDepth x ≤ t.atDepth x :=
  sub_le_sub (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (inv_anti₀ s.pos h) (Real.sqrt_nonneg _))

end Speed

lemma Shape.level_mono (S : Shape) {s t : Speed} (h : s ≤ t) (i : S.ι) :
    S.level s i ≤ S.level t i :=
  Speed.atDepth_mono h _

lemma Shape.Nonneg.level {S : Shape} (h : S.Nonneg) (s : Speed) (i : S.ι) :
    S.level s i = s * √(S.d i : ℝ) :=
  Speed.atDepth_nonneg s (by exact_mod_cast h i)

namespace Label

variable {x y : ℝ}

private lemma sqrt_triangle {z : ℝ} (h : x ≤ y + z) : √x ≤ √y + √z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans ?_⟩
  nlinarith only [(Real.sqrt_le_iff.mp (le_refl (√y))).2,
    (Real.sqrt_le_iff.mp (le_refl (√z))).2,
    mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z)]

lemma sqrt_input (l : Label) (x y : ℝ) :
    √x ≤ √(max (x - l.s y) 0) + Real.exp (-l.a/2) * √y := by
  have he : Real.exp (-l.a/2) * √y = √(l.s y) := by
    rcases le_total 0 y with h | h
    · rw [s_of_nonneg _ h, Real.sqrt_mul (Real.exp_pos _).le, Real.exp_half]
    · rw [s_of_nonpos _ h, Real.sqrt_mul (Real.exp_pos _).le,
        Real.sqrt_eq_zero_of_nonpos h, mul_zero, mul_zero]
  rw [he]
  exact sqrt_triangle (sub_le_iff_le_add.mp (le_max_left ..))

lemma sqrt_output (l : Label) (x y : ℝ) :
    Real.exp (-l.b/2) * √(-y) ≤ √(max (x - l.s y) 0) + √(-x) := by
  rcases le_total 0 y with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), mul_zero]; positivity
  rw [Real.exp_half, ← Real.sqrt_mul (Real.exp_pos _).le, mul_neg, ← s_of_nonpos l h]
  exact sqrt_triangle (by linarith [le_max_left (x - l.s y) 0])

lemma phi_sqrt (l : Label) (x y u : ℝ) :
    l.phi x y + u * √(max (x - l.s y) 0) ≤ u^2 * l.K / 4 := by
  unfold phi
  set d := max (x - l.s y) 0
  have hd : 0 ≤ d := le_max_right ..
  rw [neg_add_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ l.pos]
  nlinarith only [sq_nonneg (√d - u*l.K/2), Real.sq_sqrt hd]

variable {l : Label} {s t : Speed} {c : ℝ}

lemma level_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hst : ((s:ℝ) + c) * Real.exp (-l.a/2) ≤ (t:ℝ) - c) :
    l.phi x y ≤ ((s:ℝ) + c)^2 * l.K / 4 - c * (√|x| + √|y|) -
      s.atDepth x + t.atDepth y := by
  rw [abs_of_nonneg hx, abs_of_nonneg hy, Speed.atDepth_nonneg _ hx, Speed.atDepth_nonneg _ hy]
  linarith only [l.phi_sqrt x y ((s:ℝ)+c),
    mul_le_mul_of_nonneg_left (l.sqrt_input x y) (add_nonneg s.pos.le hc),
    mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg y)]

private lemma sqrt_abs (x : ℝ) : √|x| = √x + √(-x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h, zero_add]

lemma level_signed (x y : ℝ) (hc : 0 ≤ c)
    (ha : ((s:ℝ) + c) * Real.exp (-l.a/2) ≤ (t:ℝ) - c)
    (hb : (t:ℝ)⁻¹ + c ≤ ((s:ℝ)⁻¹ - c) * Real.exp (-l.b/2)) :
    l.phi x y ≤ ((s:ℝ) + (s:ℝ)⁻¹)^2 * l.K / 4 - c * (√|x| + √|y|) -
      s.atDepth x + t.atDepth y := by
  have hc' : 0 ≤ (s:ℝ)⁻¹ - c :=
    nonneg_of_mul_nonneg_left
      ((add_nonneg (inv_pos.mpr t.pos).le hc).trans hb) (Real.exp_pos _)
  rw [sqrt_abs, sqrt_abs, Speed.atDepth, Speed.atDepth]
  linarith only [l.phi_sqrt x y ((s:ℝ)+(s:ℝ)⁻¹),
    mul_le_mul_of_nonneg_left (l.sqrt_input x y) (add_nonneg s.pos.le hc),
    mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg y),
    mul_le_mul_of_nonneg_left (l.sqrt_output x y) hc',
    mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (-y))]

end Label

universe w v u₀

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {S : WSys.{w} C R} [S.Law]

namespace DWt

variable {I : Type w} {u : I → ℝ} {r : I → R} {w : I → ℝ}
    {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {l : I → Label}
    {s t : I → Speed} {c : I → ℝ}

lemma decay_level (h : DWt S u l r w F)
    (hX : ∀ i, (X i).toShape.Nonneg) (hY : ∀ i, (Y i).toShape.Nonneg)
    (hc : DecayRate u c)
    (hst : ∀ i, ((s i:ℝ) + c i) * Real.exp (-(l i).a/2) ≤ (t i:ℝ) - c i) :
    DecayWt S u F (fun i => (X i).level (s i)) (fun i => (Y i).level (t i)) c r
      (fun i => w i + ((s i:ℝ) + c i)^2 * (l i).K / 4) := by
  refine ⟨h.source, h.target, hc, h.entries.of_le fun e => ?_⟩
  rw [add_sub_assoc, add_sub_assoc, add_assoc]
  exact add_le_add le_rfl (Label.level_nonneg (by exact_mod_cast hX _ _) (by exact_mod_cast hY _ _)
    (hc.pos _).le (hst _))

lemma decay_level_const (h : DWt S u l r w F)
    (hX : ∀ i, (X i).toShape.Nonneg) (hY : ∀ i, (Y i).toShape.Nonneg)
    (hK : Poly u (fun i => (l i).K))
    {s t : Speed} {c : ℝ} (hc : 0 < c)
    (hst : ∀ i, ((s:ℝ) + c) * Real.exp (-(l i).a/2) ≤ (t:ℝ) - c) :
    DecayWt S u F (fun i => (X i).level s) (fun i => (Y i).level t) (fun _ => c) r w :=
  (h.decay_level hX hY (.const _ hc) hst).of_le_add
    (((Poly.const ..).mul hK).div_const 4) (fun _ => le_rfl)

lemma decay_level_signed (h : DWt S u l r w F)
    (hc : DecayRate u c)
    (ha : ∀ i, ((s i:ℝ) + c i) * Real.exp (-(l i).a/2) ≤ (t i:ℝ) - c i)
    (hb : ∀ i, (t i:ℝ)⁻¹ + c i ≤ ((s i:ℝ)⁻¹ - c i) * Real.exp (-(l i).b/2)) :
    DecayWt S u F (fun i => (X i).level (s i)) (fun i => (Y i).level (t i)) c r
      (fun i => w i + ((s i:ℝ) + (s i:ℝ)⁻¹)^2 * (l i).K / 4) := by
  refine ⟨h.source, h.target, hc, h.entries.of_le fun e => ?_⟩
  rw [add_sub_assoc, add_sub_assoc, add_assoc]
  exact add_le_add le_rfl (Label.level_signed _ _ (hc.pos _).le (ha _) (hb _))

end DWt

variable {s t : Speed} {a : ℝ}

/-- Margin available for decay at speeds `s`, `t`. -/
def Speed.margin (s t : Speed) (a : ℝ) : ℝ :=
  ((t:ℝ) - s * Real.exp (-a/2)) / (1 + Real.exp (-a/2))

lemma Speed.margin_pos (h : s * Real.exp (-a/2) < (t:ℝ)) : 0 < s.margin t a :=
  div_pos (sub_pos.mpr h) (by positivity)

lemma Speed.le_margin_iff (c : ℝ) :
    c ≤ s.margin t a ↔ ((s:ℝ) + c) * Real.exp (-a/2) ≤ (t:ℝ) - c := by
  rw [margin, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

lemma Speed.margin_spec (h : s * Real.exp (-a/2) < (t:ℝ)) {b : ℝ} (hb : a ≤ b) :
    ((s:ℝ) + s.margin t a) * Real.exp (-b/2) ≤ (t:ℝ) - s.margin t a :=
  (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -b/2 ≤ -a/2 by linarith))
    (add_nonneg s.pos.le (Speed.margin_pos h).le)).trans
    ((Speed.le_margin_iff _).mp le_rfl)

lemma DWt.decay_margin
    {I : Type w} {u : I → ℝ} {r : I → R} {w : I → ℝ}
    {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {l : I → Label}
    (h : DWt S u l r w F)
    (hX : ∀ i, (X i).toShape.Nonneg) (hY : ∀ i, (Y i).toShape.Nonneg)
    (hK : Poly u (fun i => (l i).K)) (ha : ∀ i, a ≤ (l i).a)
    (hst : s * Real.exp (-a/2) < (t:ℝ)) :
    DecayWt S u F (fun i => (X i).level s) (fun i => (Y i).level t)
      (fun _ => s.margin t a) r w :=
  h.decay_level_const hX hY hK (Speed.margin_pos hst)
    (fun _ => Speed.margin_spec hst (ha _))

section

variable {X Y : DSeq C} {F : Mat X Y} {r : R} {l : Label}

lemma DBound.decays (h : DBound S l r F)
    (hX : X.toShape.Nonneg) (hY : Y.toShape.Nonneg)
    (hst : s * Real.exp (-l.a/2) < (t:ℝ)) :
    Decays S F (X.level s) (Y.level t) :=
  ⟨_, _, h.decay_margin (fun _ => hX) (fun _ => hY) (.const ..) (fun _ => le_rfl) hst⟩

lemma DBound.decays_signed (h : DBound S l r F)
    (ha : s * Real.exp (-l.a/2) < (t:ℝ))
    (hb : (t:ℝ)⁻¹ < (s:ℝ)⁻¹ * Real.exp (-l.b/2)) :
    Decays S F (X.level s) (Y.level t) := by
  let d := ((s:ℝ)⁻¹ * Real.exp (-l.b/2) - (t:ℝ)⁻¹) / (1 + Real.exp (-l.b/2))
  let c := min (s.margin t l.a) d
  have hc : 0 < c := lt_min (Speed.margin_pos ha) (div_pos (sub_pos.mpr hb) (by positivity))
  refine (h.decay_level_signed (.const _ hc)
    (fun _ => (Speed.le_margin_iff _).mp (min_le_left ..)) ?_).decays .unit
  intro _
  have hin : c ≤ d := min_le_right ..
  unfold d at hin
  rw [le_div_iff₀ (by positivity)] at hin
  linarith only [hin]

lemma Decays.id (X : DSeq C) (h : s < t) :
    Decays S (Mat.id X) (X.level s) (X.level t) := by
  apply DBound.decays_signed (DWt.id (.const ..))
  · simpa using show (s:ℝ) < (t:ℝ) from h
  · simpa using inv_strictAnti₀ s.pos (show (s:ℝ) < (t:ℝ) from h)

end

section

variable {X Y : DCat S}

lemma Delayed.decays {f : X ⟶ Y} (hf : Delayed a f)
    (hX : X.seq.toShape.Nonneg) (hY : Y.seq.toShape.Nonneg)
    (hst : s * Real.exp (-a/2) < (t:ℝ)) :
    Decays S f.mat (X.seq.level s) (Y.seq.level t) := by
  obtain ⟨l,r,ha,h⟩ := hf
  exact h.decays hX hY ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -l.a/2 ≤ -a/2 by linarith)) s.pos.le).trans_lt hst)

lemma MatSystem.Hom.exists_decays (f : X ⟶ Y) (s : Speed) :
    ∃ t, Decays S f.mat (X.seq.level s) (Y.seq.level t) := by
  obtain ⟨l,r,h⟩ := f.bound
  let b := (s:ℝ)⁻¹ * Real.exp (-l.b/2)
  have hb : 0 < b := mul_pos (inv_pos.mpr s.pos) (Real.exp_pos _)
  obtain ⟨t,hta,htb⟩ := exists_gt (max (s * Real.exp (-l.a/2)) b⁻¹) |>.imp
    (fun _ => max_lt_iff.mp)
  exact ⟨⟨t,(inv_pos.mpr hb).trans htb⟩, h.decays_signed hta
    (by simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hb) htb)⟩

lemma MatSystem.Hom.eventually_decays (f : X ⟶ Y) (s : Speed) :
    ∀ᶠ t in Filter.atTop, Decays S f.mat (X.seq.level s) (Y.seq.level t) := by
  obtain ⟨u,hu⟩ := f.exists_decays s
  exact (Filter.eventually_ge_atTop u).mono fun _ h =>
    hu.adjust (fun _ => le_rfl) (Shape.level_mono _ h)

end

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
