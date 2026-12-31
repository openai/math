module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Carve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Rooms
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule

/-!
# Paying for the slots — single-step invocation

* `Budget`: tables of prices and precision.
* Two-frame comparisons: `Close.tracks`, `Tracks.tuned`.
* `PaidRoute`: protocol for the four slots (steps); prices and
  comparisons. In particular `Pass.pair` shows what kinds of
  precision on pairs of labels can be propagated.
* `PaidRoute.Sound`: shear width normalization in the clock slot.

The next task (sessions) is to check all these costs given the inlet
and shot rules for a whole chamber of slots.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer ApertureScript MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Tilt budget

Numerical allowances for the slot induction. Two budget tables,
one for P (used also in EP) and one for Q.

We budget modestly increasing cost through the two clearance
shots (used in the ordinary P case). A larger step up at the clock:
here there is a large signal and we have to maintain prices even
through the newly widened ray caps. The pointwise column loss
remains cheaper for horizontal columns than for the full matrix,
so we maintain a separate horizontal price. Pair precision may
also degrade somewhat from step to step.

Here are just the budgets of the leading shots; costs are separate
for preparing a booth and for non-leading terms.
-/

/-- The five nodes. -/
inductive Age where
  | one | two | clock | probe | done

def before : Cue → Age
  | .one => .one
  | .two => .two
  | .clock => .clock
  | .probe => .probe

def afterCue : Cue → Age
  | .one => .two
  | .two => .clock
  | .clock => .probe
  | .probe => .done

/-- Ready for a strong shot? -/
def Age.flex : Age → Prop
  | .one | .two | .clock => True
  | .probe | .done => False

lemma flex_before {q} (h : q ≠ .probe) : (before q).flex := by
  cases q <;> first | contradiction | exact trivial

lemma flex_of_after (q) : (afterCue q).flex → (before q).flex := by
  intro h
  cases q <;> first | exact trivial | exact h

inductive Budget where
  | P | Q

namespace Budget

def source : Budget → Source
  | .P => .ghost
  | .Q => .clear

variable [p : Params]

/-- Tilt scale. -/
abbrev b (m : Budget) := m.source.b

/-- Shear error budget. -/
def η : Budget → ℝ
  | .P => (price 320)⁻¹
  | .Q => (price 650)⁻¹

/-- Tiny wedge or probe amplitude. -/
def e : Budget → ℝ
  | .P => (price 361.9)⁻¹
  | .Q => (price 805)⁻¹

/-- Clock amplitude. -/
def beat : Budget → ℝ
  | .P => price 353.1
  | .Q => speeds 1.091

def amp (m : Budget) : Cue → ℝ
  | .one | .two => price 330.2
  | .clock => m.beat
  | .probe => 0

/-- Cost table. -/
def c : Budget → Age → ℝ
  | .P, .one => price 330.6
  | .P, .two => price 330.7
  | .P, .clock => price 330.9
  | .P, .probe => price 353.3
  | .P, .done => price 353.4
  | .Q, .one => price 351.3
  | .Q, .two => price 351.5
  | .Q, .clock => price 351.7
  | .Q, .probe => price 700.1
  | .Q, .done => price 700.2

/-- Precision on pairs. -/
def δ : Budget → Age → ℝ
  | m, .one => m.source.contrast
  | .P, .two => piScale (-2.30)
  | .P, .clock => piScale (-2.25)
  | .P, .probe => piScale (-2.20)
  | .P, .done => piScale (-2.15)
  | .Q, .two => ki (-0.93)
  | .Q, .clock => ki (-0.92)
  | .Q, .probe => ki (-0.91)
  | .Q, .done => ki (-0.90)

/-- Horizontal price, through all slots of a chamber. -/
abbrev h (m : Budget) := m.c .one

variable [FarApart] (m : Budget)

lemma tilt : 1 < m.b := by cases m <;> tfast

lemma eta : m.b⁻¹ ≤ m.η ∧ m.η < 1 := by cases m <;> constructor <;> tfast

lemma one_le : 1 ≤ m.h := by cases m <;> tfast

lemma top_le : m.c .done ≤ m.b := by cases m <;> tfast

lemma amp_nonneg (q) : 0 ≤ m.amp q := by
  cases q
  · tfast
  · tfast
  · cases m <;> tfast
  · exact le_rfl

lemma probe : m.b ^ 5 * m.source.probePrice ≤ m.e := by cases m <;> tfast

lemma tiny : 0 ≤ m.e ∧ m.e ≤ (m.b ^ 10000)⁻¹ := by cases m <;> constructor <;> tfast

private lemma coarse_gap : (m.c .done) ^ 1000000 < m.b := by cases m <;> tfast

private lemma root_contrast : (m.b ^ 3)⁻¹ ≤ m.δ .one := by cases m <;> tfast

private lemma top_contrast : m.δ .done ≤ 1 := by cases m <;> tfast

lemma worst : m.δ .done * (m.b ^ 2 * (m.c .done) ^ 2) < 1 := by cases m <;> tfast

private lemma cost_step (q) :
    (max (m.c (before q)) (m.amp q)) ^ 10000 ≤ m.c (afterCue q) := by
  cases m <;> cases q <;> tfast

lemma contrast_step (q) :
    m.c .done * m.δ (before q) ≤ m.δ (afterCue q) := by
  cases m <;> cases q <;> tfast

/- Bound a whole table by its first and last entries. -/
omit p [FarApart] in
private lemma table {f : Age → ℝ}
    (bridge : ∀ q, f .one ≤ f (before q) → f (before q) ≤ f (afterCue q))
    (a) : f a ∈ Icc (f .one) (f .done) := by
  have i := bridge .one le_rfl
  have j := bridge .two i
  have k := bridge .clock (i.trans j)
  have l := bridge .probe ((i.trans j).trans k)
  cases a
  · exact ⟨le_rfl, ((i.trans j).trans k).trans l⟩
  · exact ⟨i, (j.trans k).trans l⟩
  · exact ⟨i.trans j, k.trans l⟩
  · exact ⟨(i.trans j).trans k, l⟩
  · exact ⟨((i.trans j).trans k).trans l, le_rfl⟩

private lemma to_next (q) (h : 1 ≤ m.c (before q)) :
    max (m.c (before q)) (m.amp q) ≤ m.c (afterCue q) :=
  le_trans (le_self_pow₀ (h.trans (le_max_left ..)) (by decide)) (m.cost_step q)

lemma cap (a) : m.c a ∈ Icc m.h (m.c .done) :=
  table (fun q h => (le_max_left ..).trans (m.to_next q (m.one_le.trans h))) a

lemma one_c (a) : 1 ≤ m.c a := m.one_le.trans (m.cap a).1

lemma nonneg (a) : 0 ≤ m.c a := zero_le_one.trans (m.one_c a)

lemma c_le (a) : m.c a ≤ m.b := (m.cap a).2.trans m.top_le

lemma b_pos : 0 < m.b := zero_lt_one.trans m.tilt

lemma fine (a) : m.δ a ∈ Icc (m.δ .one) (m.δ .done) := by
  have u : 0 ≤ m.δ .one :=
    (inv_nonneg.mpr (pow_nonneg m.b_pos.le _)).trans m.root_contrast
  exact table (fun q h =>
    (le_mul_of_one_le_left (u.trans h) (m.one_c _)).trans (m.contrast_step q)) a

lemma contrast (a) : m.δ a ∈ Icc (m.b ^ 3)⁻¹ 1 :=
  ⟨m.root_contrast.trans (m.fine a).1, (m.fine a).2.trans m.top_contrast⟩

lemma precision (a) : 0 ≤ m.δ a :=
  (inv_nonneg.mpr (pow_nonneg m.b_pos.le _)).trans (m.contrast a).1

lemma slack (a) : (m.b ^ 100)⁻¹ ≤ m.δ a :=
  le_trans (inv_anti₀ (pow_pos m.b_pos 3)
    (pow_le_pow_right₀ m.tilt.le (by decide))) (m.contrast a).1

variable [Scale]

lemma gap {q} {s : Shot} (h : ‖s.σ‖ ≤ m.amp q) :
    (max (m.c (before q)) ‖s.σ‖) ^ 1000000 < m.b :=
  (pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_right ..))
      (((max_le_max le_rfl h).trans (m.to_next q (m.one_c _))).trans (m.cap _).2)
      _).trans_lt m.coarse_gap

lemma fee {q} {s : Shot} (h : ‖s.σ‖ ≤ m.amp q) :
    tax s (m.c (before q)) ≤ m.c (afterCue q) :=
  (pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_right ..))
      (max_le_max le_rfl h) _).trans (m.cost_step q)

end Budget

/-!
## Two-frame comparisons

For the induction of frame prices:

* At all depths, dropping into a more forgiving scaled box
  shows that **Close implies Tracks** (small relative frame change,
  additional loss here b² times cost factors).
* For checking local nonvanishing and cost of an elliptic mask,
  the covector denominator has to be compared across small-displacement
  pairs. Even for the nonconstant covectors in P, it is enough
  to have Tracks, provided the tags match and the triads are stable
  (in particular their vertical components are unchanged).
* Tracks is an equivalence relation on volume-preserving frames.
  So at great depths where we may just have Tracks and not Close
  at a pair of sites, the induction can use the deep single-site estimate.
-/

variable [Scale]

section
open Matrix

/-! ### Relative change -/

/-- Physical covector from a label covector. -/
def dual (F : AsymptoticMatrix3) (k : AsymptoticVector3) := F⁻¹ᵀ *ᵥ k

namespace Tracks

variable {p q r : Pose}

private lemma cocycle (hq : q.1.det = 1) (p r : Pose) :
    (r.1 * q.1⁻¹) * (q.1 * p.1⁻¹) = r.1 * p.1⁻¹ := by
  rw [mul_assoc, ← mul_assoc _ q.1, inv_mul_of_det_one hq, one_mul]

lemma symm (hp : p.1.det = 1) (hq : q.1.det = 1)
    (h : Tracks p q) : Tracks q p := by
  have g := norm_matMul_le (q.1 * p.1⁻¹ - 1) (p.1 * q.1⁻¹)
  rw [sub_mul, cocycle hp, one_mul, mul_nonsing_inv _ (by simp [hq])] at g
  exact um_symm_lt (g.trans_lt (by rw [← um_eq_rel h g, norm_one, mul_one]; exact h))

lemma trans (hq : q.1.det = 1) (h : Tracks p q) (j : Tracks q r) :
    Tracks p r := by
  refine um_trans_lt ?_ h
  have e := norm_matMul_le (r.1 * q.1⁻¹ - 1) (q.1 * p.1⁻¹)
  rw [sub_mul, cocycle hq, one_mul] at e
  exact e.trans_lt (by rw [um_eq_one h, mul_one]; exact j)

lemma dual_move (hq : q.1.det = 1)
    (h : Tracks p q) (k : AsymptoticVector3) :
    ‖dual q.1 k - dual p.1 k‖ ≤ ‖q.1 * p.1⁻¹ - 1‖ * ‖dual p.1 k‖ := by
  have e : (q.1 * p.1⁻¹ - 1)ᵀ *ᵥ dual q.1 k = dual p.1 k - dual q.1 k := by
    rw [transpose_sub, transpose_one, sub_mulVec, one_mulVec,
      dual, mulVec_mulVec, ← transpose_mul, ← mul_assoc,
      inv_mul_of_det_one hq, one_mul, dual]
  have g := norm_mulVec_le (q.1 * p.1⁻¹ - 1)ᵀ (dual q.1 k)
  rw [e, norm_transpose] at g
  rwa [um_eq_rel h g, norm_sub_rev]

end Tracks

/-! ### The coarse box -/

lemma Close.tracks {b R c δ : ℝ} {p q : Pose}
    (hb : 1 ≤ b) (hR : 1 ≤ R)
    (h : Bill R (rise (b ^ 2) R) c c p.1) (hd : p.1.det = 1) (hc : 0 ≤ c)
    (j : Close R (rise (b ^ 2) R) δ p q) (hδ : 0 ≤ δ)
    (fee : δ * (b ^ 2 * c ^ 2) < 1) :
    Tracks p q := by
  have e := Crate.relative hb hR h hd hc j.frame hδ
  rw [sub_mul, mul_nonsing_inv _ (by simp [hd])] at e
  exact e.trans_lt fee

/-! ### Covectors -/

/-- Covector read directly in flag coordinates; zero on d. -/
structure Pitch (f : GramTriple) (k : AsymptoticVector3) (a b : 𝓡) : Prop where
  x : k ⬝ᵥ f.x = a
  y : k ⬝ᵥ f.y = b
  d : k ⬝ᵥ f.d = 0

lemma strong_pitch {f : GramTriple} (h : f.Valid) (a : 𝓡) :
    Pitch f (a • f.ky) 0 a := by
  constructor <;> simp [smul_dotProduct, GramTriple.ky_d, GramTriple.ky_x, h.ky_y]

lemma probe_pitch {f : GramTriple} (h : f.Valid) (a : 𝓡) :
    Pitch f (RegistrationParameters.probeK a f) 1 a := by
  unfold RegistrationParameters.probeK
  constructor <;> simp [smul_dotProduct, add_dotProduct, h.kx_x, h.ky_y,
    GramTriple.kx_y, GramTriple.kx_d, GramTriple.ky_x, GramTriple.ky_d]

namespace Guise

variable {b c : ℝ} {f : GramTriple} {α : 𝓡} (h : Guise b c α f)

include h

private lemma axial_fee {x y : AsymptoticVector3} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) :
    ‖f.Ω • (x ⨯₃ y)‖ ≤ c ^ 2 := by
  rw [norm_smul, h.valid.norm_Ω, one_mul, sq]
  exact (norm_crossProduct_le ..).trans (Bound.prod hx hy)

/-- Price through measurements at the three legs. -/
lemma pay {k : AsymptoticVector3} {s : ℝ}
    (hx : ‖k ⬝ᵥ f.x‖ ≤ s) (hy : ‖k ⬝ᵥ f.y‖ ≤ s) (hd : ‖k ⬝ᵥ f.d‖ ≤ s) :
    ‖k‖ ≤ s * c ^ 2 := by
  obtain ⟨xy, d⟩ := max_le_iff.mp h.size
  obtain ⟨x, y⟩ := max_le_iff.mp xy
  rw [← h.valid.expansion_dual k]
  exact um_add (um_add
      (norm_smul_le_of_le hx (h.axial_fee y d))
      (norm_smul_le_of_le hy (h.axial_fee d x)))
    (norm_smul_le_of_le hd (h.axial_fee x y))

lemma probe (hb : 1 ≤ b) (hc : c ≤ b) {p : 𝓡} (hp : ‖p‖ ≤ b ^ 3) :
    ‖RegistrationParameters.probeK p f‖ ≤ b ^ 5 := by
  obtain ⟨e, v, d⟩ := probe_pitch h.valid p
  refine (h.more hc).pay (s := b ^ 3) ?_ ?_ ?_ |>.trans_eq ((pow_add b 3 2).symm)
  · rw [e, norm_one]
    exact one_le_pow₀ hb
  · rwa [v]
  · rw [d, norm_zero]; positivity

end Guise

/-- If the frames track one another and covectors remain in tune as
the lane flag varies slightly (preserving its vertical row), the
physical covector moves at low relative cost. Note we need column estimates on
just one of the two frames. -/
lemma Tracks.tuned {p q : Pose}
    (hp : p.1.det = 1) (hq : q.1.det = 1) (h : Tracks p q)
    {b R : ℝ} (hb : 1 ≤ b) (hR : 1 ≤ R)
    (cost : Bill R (rise (b ^ 2) R) b b p.1)
    {f g : GramTriple} {α}
    (hf : Guise b b α f) (hg : Guise b b α g)
    (near : ‖g - f‖ ≤ (b ^ 100)⁻¹)
    {s t : 𝓡} {k l : AsymptoticVector3}
    (p₁ : Pitch f k s t) (p₂ : Pitch g l s t) :
    ‖dual q.1 l - dual p.1 k‖ ≤ max b⁻¹ ‖q.1 * p.1⁻¹ - 1‖ * ‖dual p.1 k‖ := by
  refine um_via (dual q.1 k) ?_ ((h.dual_move hq _).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  let D := ‖dual p.1 k‖ * ((b ^ 100)⁻¹ * (b / R))
  -- Compare leg evaluations; leg drift is horizontal, so only costs
  -- a factor of order b/R.
  have step {u v : AsymptoticVector3} (e : k ⬝ᵥ u = l ⬝ᵥ v) (dv : v 2 = u 2)
      (m : ‖v - u‖ ≤ (b ^ 100)⁻¹) :
      ‖(k - l) ⬝ᵥ v‖ ≤ D := by
    rw [sub_dotProduct, ← e, ← dotProduct_sub, ← GramTriple.duality hp]
    exact (norm_dotProduct_le ..).trans
      (Bound.prod le_rfl (Bound.horizontal cost.hor (sub_eq_zero.mpr dv) m))
  obtain ⟨xy, d⟩ := max_le_iff.mp near
  obtain ⟨x, y⟩ := max_le_iff.mp xy
  have v : ‖k - l‖ ≤ D * b ^ 2 := hg.pay
    (step (p₁.x.trans p₂.x.symm) (hg.tilt.trans hf.tilt.symm) x)
    (step (p₁.y.trans p₂.y.symm) (by rw [hg.y, hf.y]) y)
    (step (p₁.d.trans p₂.d.symm) (hg.d.trans hf.d.symm) d)
  have fee : ‖p.1⁻¹ᵀ‖ ≤ R * (b ^ 2 * b ^ 2) :=
    (norm_transpose _).trans_le (Crate.raw hb hR cost hp (zero_le_one.trans hb))
  rw [norm_sub_rev, dual, dual, ← mulVec_sub]
  -- Measure the difference k-l using p's inverse: by tracking,
  -- it gives the same norm.
  change ‖dual q.1 (k - l)‖ ≤ _
  rw [um_eq_rel h (h.dual_move hq _)]
  refine (norm_mulVec_le_of_le fee v).trans ?_
  unfold D
  trop [hb, hR]

end

/-!
## Paying routes

Uniform-budget single-step invocation.
A test compares two paths through the same step but possibly
different labels and different activation. The test asks for:

* a high precision comparison at all not-too-deep times;
* a comparison at the time of interest (may allow a coarse comparison).

This way the induction can handle not only pairs within modified
K label caps (which jump on a suffix), but also some wider pairs of
special form needed for label shifts.
-/

/-! ### Changing prices -/

section

variable {h c h' c' : ℝ} {r : River} {p : Path} {a : Prop}

lemma River.ok_R (hr : r.OK) {t} (ht : t ∈ r.D) : 0 < r.R t :=
  lt_of_lt_of_le zero_lt_one (hr.one_le t ht)

lemma River.zero_Y (r : River) (t) : 0 ≤ r.Y t :=
  (sq_nonneg _).trans (le_max_right ..)

lemma Close.inflate (hr : r.OK) {t} (ht : t ∈ r.D) {x y}
    (hp : Close (r.R t) (r.Y t) c x y) (hc : c ≤ c') :
    Close (r.R t) (r.Y t) c' x y :=
  have e := mul_le_mul_of_nonneg_right hc (r.zero_Y t)
  ⟨hp.frame.relax (r.ok_R hr ht).le hc e, hp.rate.relax (r.ok_R hr ht).le hc e⟩

lemma Wear.inflate (hr : r.OK) (hp : Wear r p h c a)
    (hh : h ≤ h') (hc : c ≤ c') (h'c : h' ≤ c') :
    Wear r p h' c' a where
  toRuns := hp.toRuns
  one_le := hp.one_le.trans hh
  h_le := h'c
  size t ht := (hp.size t ht).relax (r.ok_R hr ht) (zero_lt_one.trans_le hp.one_le) hh
    (mul_le_mul_of_nonneg_right hc (r.zero_Y t))
  arcs t ht w hw :=
    let d := hp.arcs t ht w hw
    { toAir := d.toAir.mono hc
      horizontal i hi := (d.horizontal i hi).mono
        (div_le_div_of_nonneg_right hh (r.ok_R hr ht).le)
      sector := d.sector }

lemma Wear.seed (hr : r.OK) (hp : Wear r p h c a) (hc : c ≤ c') :
    Seed r.S r.R (r.b ^ 2) c' p :=
  have g := hp.inflate hr (hp.h_le.trans hc) hc le_rfl
  ⟨g.toRuns, g.size, fun t ht w hw => (g.arcs t ht w hw).toAir⟩

lemma Wear.point (hr : r.OK) (hp : Wear r p h c a) (hc : c ≤ c')
    {t} (ht : t ∈ r.D) : Point (r.R t) (r.Y t) c' (p t) :=
  (hp.seed hr hc).point ht (hr.zero _ ht)

end

/-! ### PaidRoute protocol -/

lemma Cast.increment {r p p' s n h c e flex}
    (a : Cast r p p' s n h c e flex) {t} (ht : t ∈ r.D) :
    (p t).1⁻¹ * (p' t).1 - 1 = s.U r n t := by
  rw [a.step t ht]
  change (p t).1⁻¹ * ((p t).1 * (1 + s.U r n t)) - 1 = _
  rw [← mul_assoc, inv_mul_of_det_one (a.det _ ht), one_mul, add_sub_cancel_left]

structure PaidRoute where
  m : Budget
  a : 𝓡
  S : MovingDomain.Sheet 𝓡
  R : 𝓡 → ℝ

namespace PaidRoute

variable [Params]

variable (r : PaidRoute)

abbrev river : River := ⟨r.S, r.a, r.R, r.m.b, r.m.η⟩

abbrev D := r.S.dom
abbrev OK := r.river.OK

abbrev Garb (j : Age) (p : Path) :=
  Wear r.river p r.m.h (r.m.c j) j.flex

/-- Paid edge, including the kick. -/
structure Pass (q : Cue) (p p' : Path) (s : Shot) (n : 𝓡 → AsymptoticVector3) : Prop where
  strength : ‖s.σ‖ ≤ r.m.amp q
  cast : Cast r.river p p' s n r.m.h (r.m.c (before q)) r.m.e (before q).flex
  next : r.Garb (afterCue q) p'
  kick : Kick r.river p p' s n (r.m.c (before q)) r.m.e

abbrev NearAt (j : Age) (p p' : Path) (t : 𝓡) :=
  Close (r.R t) (r.river.Y t) (r.m.δ j) (p t) (p' t)

abbrev High (t : 𝓡) := r.m.b ^ 100 < r.R t

variable {r} {p p' : Path}
variable [FarApart]

/-- Through all slots we have these late column caps at bounded depth;
the full frame is allowed an extra factor of order b². -/
lemma Garb.columns {j}
    (h : r.Garb j p) (ok : r.OK)
    {D H V t} (ht : t ∈ r.D) (hi : r.R t ≤ D)
    (a : r.m.c .done * D ^ 2 ≤ H)
    (b : (r.m.c .done)^2 * rise (r.m.b^2) D ≤ V) :
    Geo.Tang (p t).1 1 H ∧ ‖(p t).1‖ ≤ V := by
  have g := h.point ok (r.m.cap j).2 ht
  have lo := ok.one_le t ht
  have c := r.m.one_c .done
  refine ⟨⟨zero_lt_one, fun i hi' => ?_, ?_⟩, ?_⟩
  · trop [g.hor i hi', lo, c, hi, a]
  · trop [g.wedge, lo, c, hi, a]
  · have y : 1 ≤ r.river.Y t := (one_le_pow₀ lo).trans (le_max_left ..)
    refine (norm_fst_le _).trans ((g.bound (h.det t ht) lo y c).trans (le_trans ?_ b))
    exact mul_le_mul_of_nonneg_left (max_le_max
      (pow_le_pow_left₀ (zero_le_one.trans lo) hi 3) le_rfl) (sq_nonneg _)

lemma Pass.high {q s n} (pass : r.Pass q p p' s n)
    {t} (ht : t ∈ r.D) (high : r.High t) :
    Tracks (p t) (p' t) :=
  (pass.kick.deep t ht high).trans_lt (inv_lt_one_of_one_lt₀ r.m.tilt)

variable [StepAPI]

lemma step (hr : r.OK) {q s n}
    (h : Cast r.river p p' s n r.m.h (r.m.c (before q)) r.m.e (before q).flex)
    (amp : ‖s.σ‖ ≤ r.m.amp q) (ready : s.Ready r.river p (afterCue q).flex) :
    r.Pass q p p' s n := by
  obtain ⟨next, kick⟩ := StepAPI.step hr h ready (flex_of_after q)
  exact ⟨amp, h, next.inflate hr le_rfl (r.m.fee amp) (r.m.cap _).1, kick⟩

/-- Quoted drift of the 22 entry of relative increments on the right. -/
def Drift (r : PaidRoute) (p p' u u' : Pose) : Prop :=
  ‖(p.1⁻¹ * p'.1 - 1) 2 2 - (u.1⁻¹ * u'.1 - 1) 2 2‖ ≤ r.m.δ .done / r.m.b

lemma Pass.pair (hr : r.OK)
    {q s n} (pass : r.Pass q p p' s n)
    {s' n' u u'} (pass' : r.Pass q u u' s' n')
    (near : s.Near s' (r.m.δ (before q)))
    (low : ∀ t ∈ r.D, r.R t ≤ r.m.b ^ 100 → r.NearAt (before q) p u t)
    {t} (ht : t ∈ r.D) (now : r.NearAt (before q) p u t) :
    r.NearAt (afterCue q) p' u' t ∧
      r.Drift (p t) (p' t) (u t) (u' t) := by
  obtain ⟨close, change⟩ := StepAPI.pair hr pass.cast pass'.cast
    (r.m.contrast _).1 (r.m.contrast _).2 near low t ht now
  have fee := max_le (r.m.fee pass.strength) (r.m.fee pass'.strength)
  have budget := (mul_le_mul_of_nonneg_right (fee.trans (r.m.cap _).2)
    (r.m.precision _)).trans (r.m.contrast_step q)
  refine ⟨close.inflate hr ht budget, ?_⟩
  rw [Drift, pass.cast.increment ht, pass'.cast.increment ht]
  exact change.trans (div_le_div_of_nonneg_right
    (budget.trans (r.m.fine _).2) r.m.b_pos.le)

/-- A receipt accepted at the start of the chamber.
The prices are those of the respective sources, slightly different
between EP and the P campaign proper. -/
def Welcome (r : PaidRoute) (p : Path) : Prop :=
  ∃ Y c : ℝ, Seed r.S r.R Y c p ∧ Y ≤ r.m.b ^ 2 ∧ 1 ≤ c ∧ c ^ 2 ≤ r.m.h ∧
    ∀ t ∈ r.D, ∀ w ∈ r.S.dir t, ‖w‖ * c ≤ r.m.η

lemma Welcome.begin (hr : r.OK) (h : r.Welcome p)
    (e : EqOn p' p r.D) (j : Age) (hj : j.flex = True) :
    r.Garb j p' := by
  obtain ⟨_, _, seed, tall, one, cost, widths⟩ := h
  rw [Garb, hj]
  have g := seed.congr hr.raw (fun t ht w hw _ hz => ((hr.day t ht w hw).2 _ hz).1) e
  exact (StepAPI.openWear hr g tall one widths).inflate hr cost
    (cost.trans (r.m.cap j).1) (r.m.cap j).1

end PaidRoute

/-!
## Strength and shear normalization

Paper III §§RP.d / RQ.d.
For checking readiness at strong shots on the tilted islands.
At beacons we allow also variations (dominated, even in real
amplitude, by the calibrated strength). The gains to check are products of

* ray width;
* strength;
* length of the d-axis in physical space.

For clearance (and for ordinary lanes) there is plenty of room
on all ray widths; for the special beacon lanes we have to know
length with high accuracy in the exposure region. We use the
agreement from Calibration, to positive power accuracy.

No arc of this accuracy is needed in checking readiness.
-/

/-- Modulus within the closed unit disk up to infinitesimals. -/
def FitsUnity (s : 𝓡) := ∀ c : ℝ, 1 < c → |s| ≤ fixed c

private lemma little {s : 𝓡} (h : ‖s‖ < 1) {c : ℝ} (hc : 0 < c) :
    |s| ≤ fixed c :=
  (col_abs_lt (fixed_pos_iff.mpr hc).le (by rwa [norm_fixed hc.ne'])).le

lemma FitsUnity.of_tiny {s : 𝓡} (h : ‖s‖ < 1) : FitsUnity s :=
  fun _ hc => little h (zero_lt_one.trans hc)

lemma FitsUnity.of_approx {s : 𝓡} (h : ‖s - 1‖ < 1) : FitsUnity s := by
  intro c hc
  have t := little h (sub_pos.mpr hc)
  rw [fixed_sub, fixed_one] at t
  simpa using (abs_sub_abs_le_abs_sub _ (1 : 𝓡)).trans t

section

variable [p : Params]

namespace Budget

/-- Allowance for widths in full P or Q chambers.
(Not the extra-large allowance in the proto-P prelude.) -/
def capWidth : Budget → ℝ
  | .P => (price 352)⁻¹
  | .Q => speeds (-1.089)

/-- Ordinary lane amplitude. -/
def soft : Budget → ℝ
  | .P => price 348
  | .Q => speeds 1.076

def bulb : Budget → 𝓡
  | .P => cpowN (p.B 353)
  | .Q => cpowN (1.09 * p.B 700)

variable [FarApart] (m : Budget)

section

omit [Scale]

lemma soft_le : m.soft ≤ m.beat := by cases m <;> tfast

lemma allowance : m.capWidth * m.h ≤ m.η := by cases m <;> tfast

lemma quiet : price 330.2 ≤ m.soft := by cases m <;> tfast

lemma elbow : m.capWidth * m.soft * m.h ^ 2 ≤ m.η := by cases m <;> tfast

end

lemma bright : 0 < m.bulb ∧ ‖m.bulb‖ * price 300 ≤ m.beat := by
  cases m <;> constructor <;> tfast

end Budget

namespace PaidRoute

variable (r : PaidRoute)

/-- Ordinary full-chamber widths. -/
def Narrow : Prop :=
  ∀ t ∈ r.D, ∀ w ∈ r.S.dir t, ‖w‖ ≤ r.m.capWidth

/-- Either axis lengths are already cheap on this window
or we have exposure accuracy and the sharp width. -/
def Exposing (fee : ℝ) :=
  ∀ t ∈ r.D, ∀ w ∈ r.S.dir t,
    ‖w‖ * (‖r.m.bulb‖ * price 300) * (fee / r.R t) < 1 ∨
      t ∈ Ports.exposure ∧ |w| ≤ r.m.bulb⁻¹

/-- Strength and shear-amplitude tests. Specify d-axis lengths
to test (`recipe`); can also allow all lengths, subject as always
to the coarse length price. -/
structure Calibrated (s : 𝓡) (recipe : 𝓡 → 𝓡 → Prop) : Prop where
  loud : ‖s‖ ≤ r.m.beat
  gain (t) : t ∈ r.D → ∀ w ∈ r.S.dir t, ∀ D,
    ‖D‖ ≤ r.m.h ^ 2 / r.R t → recipe t D → FitsUnity (w * s * D)

/-- Calibration for the signal of the clock slot. -/
def Sound {n} (rig : RegistrationParameters n) (x : AsymptoticVector3) (root : Path) : Prop :=
  ∀ i, x ∈ rig.zone i → ∀ a ∈ (rig.score.lane i).keys,
    r.Calibrated ((rig.score.lane i).rate a x)
      (fun t d => rig.score.rinse = false → d = ((rig.lane i x).push (root t).1).D)

variable {r}

lemma Calibrated.turn {recipe} {s s'} (h : r.Calibrated s recipe)
    (le : |s'| ≤ |s|) :
    r.Calibrated s' recipe where
  loud := (norm_le_norm_of_abs_le_abs le).trans h.loud
  gain t ht w hw d hd reci c hc :=
    le_trans (by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left le (abs_nonneg _)) (abs_nonneg _))
        (h.gain t ht w hw d hd reci c hc)

lemma D_le {j q f} (h : r.Garb j q) (hf : Tilt f r.m.b r.m.h)
    {t} (ht : t ∈ r.D) :
    ‖(f.push (q t).1).D‖ ≤ r.m.h ^ 2 / r.R t := by
  rw [sq, mul_div_assoc]
  exact Bound.length (h.size t ht).hor hf.d ((norm_snd_le f).trans hf.size)

lemma gain_soft [FarApart] (hr : r.OK) (h : r.Narrow)
    {s : 𝓡} (hs : ‖s‖ ≤ r.m.soft)
    {t} (ht : t ∈ r.D) {w} (hw : w ∈ r.S.dir t)
    {d : 𝓡} (hd : ‖d‖ ≤ r.m.h ^ 2 / r.R t) :
    FitsUnity (w * s * d) ∧ ‖w * s * d‖ ≤ r.m.η := by
  have hd' := hd.trans (div_le_self (sq_nonneg _) (hr.one_le t ht))
  have e : ‖w * s * d‖ ≤ r.m.η :=
    (norm_mul_le_of_le (norm_mul_le_of_le (h t ht w hw) hs) hd').trans r.m.elbow
  exact ⟨FitsUnity.of_tiny (e.trans_lt r.m.eta.2), e⟩

/-! ### Ordinary lanes and beacon lanes -/

variable [FarApart]

lemma quiet (hr : r.OK) (h : r.Narrow) {recipe} {s : 𝓡} (hs : ‖s‖ ≤ r.m.soft) :
    r.Calibrated s recipe where
  loud := hs.trans r.m.soft_le
  gain _ ht _ hw _ hd _ := (gain_soft hr h hs ht hw hd).1

lemma beacon {fee} (h : r.Exposing fee)
    {recipe} {len : 𝓡} (cheap : ‖len⁻¹‖ ≤ price 300)
    (cost : ∀ t ∈ r.D, ∀ d : 𝓡, ‖d‖ ≤ r.m.h ^ 2 / r.R t → recipe t d →
      ‖d‖ ≤ fee / r.R t)
    (glow : ∀ t ∈ r.D ∩ Ports.exposure, ∀ d, recipe t d → ‖d / len - 1‖ < 1) :
    r.Calibrated (r.m.bulb / len) recipe := by
  have loud : ‖r.m.bulb / len‖ ≤ ‖r.m.bulb‖ * price 300 := by
    rw [div_eq_mul_inv]; exact norm_mul_le_of_le le_rfl cheap
  refine ⟨loud.trans r.m.bright.2, ?_⟩
  intro t ht w hw d hd reci
  rcases h t ht w hw with room | ⟨exposed, width⟩
  · apply FitsUnity.of_tiny
    exact (norm_mul_le_of_le (norm_mul_le_of_le le_rfl loud)
      (cost t ht d hd reci)).trans_lt room
  intro c hc
  rw [show w * (r.m.bulb / len) * d = (w * r.m.bulb) * (d / len) by ring, abs_mul]
  have small : |w * r.m.bulb| ≤ 1 := by
    rw [abs_mul, abs_of_pos r.m.bright.1]
    exact (mul_le_mul_of_nonneg_right width r.m.bright.1.le).trans_eq
      (inv_mul_cancel₀ r.m.bright.1.ne')
  exact (mul_le_of_le_one_left (abs_nonneg _) small).trans
    (FitsUnity.of_approx (glow t ⟨ht, exposed⟩ d reci) c hc)

omit [FarApart] in
lemma Calibrated.triplet {recipe s} (h : r.Calibrated s recipe) (i) :
    r.Calibrated ((Orr.fastBeats s lag).rate i) recipe :=
  h.turn (Orr.abs_fastBeats s Orr.slowing i)

variable {a : 𝓡} {S : MovingDomain.Sheet 𝓡} {R : 𝓡 → ℝ}
variable {x : AsymptoticVector3} {base : Path}

lemma beaconI [Badge] [Material.Farm] {fee}
    (h : Exposing ⟨.P, a, S, R⟩ fee)
    (cost : fee = Budget.P.h ^ 2 ∨
      (x ∈ landI → ∀ t ∈ S.dom, ‖((frameI x).push (base t).1).D‖ ≤ fee / R t))
    (glow : x ∈ landI → ∀ t ∈ Ports.exposure,
      ‖((frameI x).push (base t).1).D / bulbI - 1‖ < 1) :
    Sound ⟨.P, a, S, R⟩ rigI x base := by
  intro i hx j _
  refine Calibrated.triplet (s := Budget.P.bulb / bulbI)
    (beacon h (by tfast) ?_ ?_) j
  · intro t ht d hd e
    rcases cost with rfl | c
    · exact hd
    rw [e rfl]; exact c hx t ht
  · intro t ht d e
    rw [e rfl]; exact glow hx t ht.2

wvariable Lamp

lemma regular (hr : OK ⟨.P, a, S, R⟩) (h : Narrow ⟨.P, a, S, R⟩) (hx : x ∈ yard 8) :
    Sound ⟨.P, a, S, R⟩ rigO x base := fun i _ j hj =>
  quiet hr h ((Lamp.menuO i).fees j hj x hx).1.2

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Cadence.Act] [FinalInsertion.Collars]

lemma beaconQ {peak} (hr : OK ⟨.Q, a, S, R⟩) (wind : Narrow ⟨.Q, a, S, R⟩)
    (h : Exposing ⟨.Q, a, S, R⟩ (Budget.Q.h ^ 2))
    (hx : x ∈ yard 8)
    (glow : ∀ i, x ∈ landQ (cyan i) → ∀ t ∈ Ports.exposure,
      ‖((frameQ (cyan i)).push (base t).1).D / bulbQ (cyan i) x - 1‖ < 1) :
    Sound ⟨.Q, a, S, R⟩ (rigQ peak) x base := by
  intro i
  induction i using lanes
  · rename_i i
    intro _ j hj
    exact quiet hr wind ((Lamp.menuOrd i).fees j hj x hx).1.2
  · rename_i i
    intro hl j _
    change Calibrated _ (rateQ (cyan i) j x) _
    rw [rateQ, both_cyan]
    refine Calibrated.triplet (s := Budget.Q.bulb / bulbQ (cyan i) x)
      (beacon h ((Lamp.bulbQ _).fees x hx).2.norm (fun _ _ _ hd _ => hd) ?_) j
    intro t ht d e
    rw [e rfl]; exact glow i hl t ht.2

end PaidRoute
end

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
