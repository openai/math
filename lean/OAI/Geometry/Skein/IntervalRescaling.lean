import OAI.Geometry.Skein.CouponArray.PrismArrays
import OAI.Geometry.Skein.PhasedTangle.Plots

/-!
Ordered intervals give affine rescalings of a cylinder. Plot tests and smooth sliding families
control changes of the chosen heights.
-/

/-! Piecewise families by tests on compact bases. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {k l m n : ℕ} {h : PhaseMode} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X}
  {t : Set Q.X}
variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y Z : Manifold.Collars.OrientedManifold 2}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {D : Set E} {D' : Set F}

open OAI.Topology.AffinePlot

structure TestPlot (S : Type) where
  n : ℕ
  P : OpenManifold n
  [t2 : T2Space P.X]
  s : Set P.X
  cp : IsCompact s
  r : P.X → S

attribute [instance] TestPlot.t2

def TestPlot.map {S T : Type} (f : S → T) (p : TestPlot S) : TestPlot T :=
  ⟨p.n, p.P, p.s, p.cp, f ∘ p.r⟩

structure TestsPiece (q : Piece D) (p : TestPlot D) : Prop where
  maps : ∀ x, (p.r x).val ∈ q.v
  smooth : ∀ x ∈ p.s, SmoothGermWithin p.P (vec E) (Subtype.val ∘ p.r) p.s x

def plotFilter (D : Set E) : Filter (TestPlot D) where
  sets := {A | ∀ᶠ q in cover D, ∀ p, TestsPiece q p → p ∈ A}
  univ_sets := by
    simp only [mem_ofPred]
    exact .of_forall fun _ _ _ => trivial
  sets_of_superset h k := by
    simp only [mem_ofPred] at *
    exact h.mono fun _ m _ n => k (m _ n)
  inter_sets h k := by
    simp only [mem_ofPred] at *
    exact (h.and k).mono fun _ m _ n => ⟨m.1 _ n, m.2 _ n⟩

theorem plotFilter_iff {g : TestPlot D → Prop} :
    (∀ᶠ p in plotFilter D, g p) ↔ ∀ᶠ q in cover D, ∀ p, TestsPiece q p → g p :=
  Iff.rfl

theorem plotFilter_reindex {f : D → D'} (hf : IsPLMap f) :
    Tendsto (TestPlot.map f) (plotFilter D) (plotFilter D') := by
  intro A hA
  refine plotFilter_iff.mpr ((hf.base_change (plotFilter_iff.mp hA)).mono ?_)
  rintro q ⟨q', a, hq, sub, e⟩ p ht
  apply hq (TestPlot.map f p)
  have hc : SmoothChangeOn p.P (vec E) p.s q.v (Subtype.val ∘ p.r) :=
    ⟨fun _ _ => ht.maps _, ht.smooth⟩
  have ha : SmoothChangeOn (vec E) (vec F) q.v univ a :=
    ⟨mapsTo_univ .., fun x _ => (smoothAt_affine a x).smoothGermWithin⟩
  refine ⟨fun x => sub ⟨_, ht.maps x⟩, ?_⟩
  rw [show Subtype.val ∘ (TestPlot.map f p).r = a ∘ Subtype.val ∘ p.r from
        funext fun x => e ⟨_, ht.maps x⟩]
  exact (ha.comp hc).smooth

theorem TestsPiece.factor {q : Piece D} {p : TestPlot D} (ht : TestsPiece q p) :
    ∃ ρ : E → q.v, Retracts ρ ∧ ∃ r, SmoothChangeOn p.P (vec E) p.s q.v r ∧
        p.r = q.i ∘ ρ ∘ r := by
  obtain ⟨ρ, hρ⟩ := exists_retract q.cell.nonempty
  exact ⟨ρ, hρ, _, ⟨fun _ _ => ht.maps _, ht.smooth⟩,
    funext fun x => Subtype.ext (hρ.fix (ht.maps x)).symm⟩

theorem plotFilter_std {q : Piece D} {ρ : E → q.v} (hρ : Retracts ρ) :
    TestsPiece q (@TestPlot.mk D _ (vec E) (inferInstanceAs (T2Space E)) _ q.cell.compact
        (q.i ∘ ρ)) :=
  have h := (SmoothChangeOn.refl (P := vec E) (s := q.v)).congr
    (r' := fun x => (ρ x).val) (fun _ hx => (hρ.fix hx).symm)
  ⟨fun x => (ρ x).prop, h.smooth⟩

variable {A : OpenManifold 2} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
  {b : D → ∀ i, Background h (M i)} {c : D → Background h N}

theorem markedPoint_plotFilter {g : D → Boundary h A} :
    BoundaryPlot g ↔ ∀ᶠ p in plotFilter D, BoundaryFamilyOn p.P p.s (fun x => g (p.r x)) := by
  unfold BoundaryPlot
  rw [plotFilter_iff]
  refine eventually_congr (.of_forall fun q => ⟨?_, ?_⟩)
  · intro hq p ht
    obtain ⟨ρ, hρ, r, hr, e⟩ := ht.factor
    rw [e]
    exact (hq ρ hρ).reparam hr
  · intro hq ρ hρ
    exact hq _ (plotFilter_std hρ)

theorem signature_plotFilter {g : D → Background h N} :
    BackgroundPlot g ↔ ∀ᶠ p in plotFilter D, BackgroundFamilyOn p.P p.s (fun x => g (p.r x)) := by
  unfold BackgroundPlot
  rw [plotFilter_iff]
  refine eventually_congr (.of_forall fun q => ⟨?_, ?_⟩)
  · intro hq p ht
    obtain ⟨ρ, hρ, r, hr, e⟩ := ht.factor
    rw [e]
    exact (hq ρ hρ).reparam hr
  · intro hq ρ hρ
    exact hq _ (plotFilter_std hρ)

theorem act_plotFilter {g : ∀ x, DecoratedTangle (c x)} :
    DecoratedTanglePlot g ↔ ∀ᶠ p in plotFilter D, DecoratedTangleFamilyOn p.P p.s
      (fun x => g (p.r x)) := by
  unfold DecoratedTanglePlot
  rw [plotFilter_iff]
  refine eventually_congr (.of_forall fun q => ⟨?_, ?_⟩)
  · intro hq p ht
    obtain ⟨ρ, hρ, r, hr, e⟩ := ht.factor
    rw [e]
    exact (hq ρ hρ).reparam hr
  · intro hq ρ hρ
    exact hq _ (plotFilter_std hρ)

theorem op_plotFilter {g : ∀ x, Insertion (b x) (c x)} :
    InsertionPlot g ↔ ∀ᶠ p in plotFilter D, InsertionFamilyOn p.P p.s (fun x => g (p.r x)) := by
  unfold InsertionPlot
  rw [plotFilter_iff]
  refine eventually_congr (.of_forall fun q => ⟨?_, ?_⟩)
  · intro hq p ht
    obtain ⟨ρ, hρ, r, hr, e⟩ := ht.factor
    rw [e]
    exact (hq ρ hρ).reparam hr
  · intro hq ρ hρ
    exact hq _ (plotFilter_std hρ)

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open LittleDisks

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E}

open OAI.Topology.AffinePlot

/-- Evaluate any eventual panel property at a point. -/
def atTestPlot (z : D) : TestPlot D :=
  ⟨_, vec ℝ, {(0 : ℝ)}, isCompact_singleton, fun _ => z⟩

theorem at_plotFilter (z : D) {R : TestPlot D → Prop}
    (h : ∀ᶠ q in plotFilter D, R q) : R (atTestPlot z) := by
  let p : Piece D := ⟨{z.val}, ⟨singleton_nonempty _, isCompact_singleton,
    convex_singleton _⟩, singleton_subset_iff.mpr z.property⟩
  have hz : z.val ∈ p.v := rfl
  suffices ∀ a, Covered (fun r : Piece D => ∀ q : TestPlot D, TestsPiece r q → R q) a →
      z.val ∈ a → R (atTestPlot z) from
    this _ (cover_iff.mp (plotFilter_iff.mp h) p) hz
  intro a e
  induction e with
  | one q eq =>
    intro hz
    exact eq q Subset.rfl _ ⟨fun _ => hz, fun x _ => by
      change SmoothGermWithin (vec ℝ) (vec E) (fun _ => z.val) _ x
      exact (smoothAt_const _).smoothGermWithin⟩
  | union _ _ l r =>
    rintro (hz | hz)
    · exact l hz
    · exact r hz
  | empty => intro hz; exact hz.elim

end

def HeightFamily {k : ℕ} (P : OpenManifold k) (s : Set P.X) (b : P.X → LittleDisk ℝ) :=
  ∀ p ∈ s, Homothety.SmoothFamilyAt P (fun q => (b q).toHomothety) s p

namespace HeightFamily
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {b c : P.X → LittleDisk ℝ}

theorem const (b : LittleDisk ℝ) : HeightFamily P s (fun _ => b) :=
  fun _ _ => Homothety.smoothFamilyAt_const _

theorem mul (hb : HeightFamily P s b) (hc : HeightFamily P s c) :
    HeightFamily P s (fun p => b p * c p) :=
  fun p hp => (hb p hp).mul (hc p hp)

theorem radius (hb : HeightFamily P s b) (hs : IsCompact s) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ s, r ≤ (b p).r := by
  rcases s.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, by rw [e]; simp⟩
  have hc : ContinuousOn (fun p => (b p).r) s :=
    fun p hp => (hb p hp).r.continuous hp
  obtain ⟨p, _, h⟩ := hs.exists_isMinOn ne hc
  exact ⟨_, (b p).pos, fun _ hx => h hx⟩

/-- Collars stay collars when extended to the real axis and read through a height. Both inward
directions simultaneously. -/
theorem collar (hb : HeightFamily P s b) (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s, ∀ t : ℝ,
      (t < -1 + δ → (b p).toHomothety⁻¹.f t < -1 + ε) ∧
      (1 - δ < t → 1 - ε < (b p).toHomothety⁻¹.f t) := by
  obtain ⟨r, rp, le⟩ := hb.radius hs
  refine ⟨r * ε, mul_pos rp hε, fun p hp t => ⟨?_, ?_⟩⟩
  · intro h
    have bd := (b p).neg_one_le_lo
    rw [Homothety.lo_eq] at bd
    rw [← (b p).mono.lt_iff_lt, Homothety.f_inv, Homothety.f, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (le p hp) hε.le]
  · intro h
    have bd := (b p).hi_le_one
    rw [Homothety.hi_eq] at bd
    rw [← (b p).mono.lt_iff_lt, Homothety.f_inv, Homothety.f, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (le p hp) hε.le]

theorem reparam {l : ℕ} {Q : OpenManifold l} {t : Set Q.X} (hb : HeightFamily P s b)
    {f : Q.X → P.X} (hf : SmoothChangeOn Q P t s f) : HeightFamily Q t (b ∘ f) :=
  fun _ h => (hb _ (hf.maps h)).comp (hf.smooth _ h) h (hf.near _)

end HeightFamily

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E} {b : D → LittleDisk ℝ}

theorem interval_plotFilter (hs : Topology.AffinePlot.Cell D) :
    (LittleDisk.plot ℝ).IsPlot b ↔ ∀ᶠ p in plotFilter D, HeightFamily p.P p.s (b ∘ p.r) := by
  rw [plotFilter_iff]
  refine ⟨fun h => h.cover.mono ?_, fun h => Topology.AffinePlot.IsPlot.of_cover hs (h.mono ?_)⟩
  · intro q hq p hp
    obtain ⟨ρ, hρ, r, hr, e⟩ := hp.factor
    have hw : HeightFamily (vec E) q.v (b ∘ q.i ∘ ρ) := hq.admissible fun x => by
      simp only [Function.comp_apply, hρ x]
    rw [e]
    exact hw.reparam hr
  · intro q hq
    obtain ⟨ρ, hρ⟩ := exists_retract q.cell.nonempty
    exact ⟨_, hq _ (plotFilter_std hρ), fun x => show b (q.i (ρ x)) = b (q.i x) by rw [hρ x]⟩

end

theorem height_plotFilter {P : Topology.Prism} (b : CouponArray.Height P) :
    ∀ᶠ p in plotFilter P.s, HeightFamily p.P p.s (b.get ∘ p.r) :=
  (interval_plotFilter P.cell).mp b.pp

/-- Conjugation by reversal. -/
def flipScale (a : Homothety ℝ) : Homothety ℝ := ⟨-a.c, a.r, a.pos⟩

theorem flipScale_f (a : Homothety ℝ) (t : ℝ) :
    (flipScale a).f t = -a.f (-t) := by
  change -a.c+a.r*t = -(a.c+a.r*(-t))
  ring

theorem flipScale_inv_f (a : Homothety ℝ) (t : ℝ) :
    (flipScale a)⁻¹.f t = -a⁻¹.f (-t) := by
  apply (flipScale a).inj
  rw [Homothety.f_inv, flipScale_f, neg_neg, Homothety.f_inv, neg_neg]

def flipLittleDisk (a : LittleDisk ℝ) : LittleDisk ℝ := ⟨flipScale a.toHomothety, by
  change ‖-a.c‖ + a.r ≤ 1
  rw [norm_neg]
  exact a.bound⟩

theorem flipLittleDisk_lo (a : LittleDisk ℝ) : (flipLittleDisk a).lo = -a.hi := by
  change (flipScale a.toHomothety).f _ = -a.f _
  rw [flipScale_f, neg_neg]

theorem flipLittleDisk_hi (a : LittleDisk ℝ) : (flipLittleDisk a).hi = -a.lo :=
  flipScale_f ..

theorem flipLittleDisk_flip (a : LittleDisk ℝ) : flipLittleDisk (flipLittleDisk a) = a :=
  LittleDisk.ext (Homothety.ext (neg_neg _) rfl)

theorem flipLittleDisk_mul (a b : LittleDisk ℝ) :
    flipLittleDisk (a*b) = flipLittleDisk a * flipLittleDisk b := by
  apply LittleDisk.ext
  refine Homothety.ext ?_ rfl
  change -a.f b.c = (flipScale _).f (-b.c)
  rw [flipScale_f, neg_neg]

theorem flipLittleDisk_one : flipLittleDisk 1 = 1 :=
  LittleDisk.ext (Homothety.ext (neg_zero (G := ℝ)) rfl)

theorem HeightFamily.flip {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {b : P.X → LittleDisk ℝ} (hb : HeightFamily P s b) :
    HeightFamily P s (flipLittleDisk ∘ b) :=
  fun x hx => ⟨(hb x hx).c.neg, (hb x hx).r⟩

variable {P : Topology.Prism}

def flipHeight (b : CouponArray.Height P) : CouponArray.Height P :=
  ⟨fun p => flipLittleDisk (b.get p), (interval_plotFilter P.cell).mpr
      ((height_plotFilter b).mono fun _ h => h.flip)⟩

theorem flipHeight_flip (b : CouponArray.Height P) : flipHeight (flipHeight b) = b :=
  CouponArray.PlacementFamily.ext fun _ => flipLittleDisk_flip _

theorem flipHeight_mul (a b : CouponArray.Height P) :
    flipHeight (a*b) = flipHeight a * flipHeight b :=
  CouponArray.PlacementFamily.ext fun _ => flipLittleDisk_mul ..

theorem flipHeight_one : flipHeight (1 : CouponArray.Height P) = 1 :=
  CouponArray.PlacementFamily.ext fun _ => flipLittleDisk_one

theorem flipHeight_away {a b : CouponArray.Height P} (h : CouponArray.away a b) :
    CouponArray.away (flipHeight b) (flipHeight a) := by
  intro p
  change (flipLittleDisk _).hi ≤ (flipLittleDisk _).lo
  rw [flipLittleDisk_hi, flipLittleDisk_lo]
  exact neg_le_neg (h p)

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.CylinderReparam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Set Filter Cylinder FramedFamily Manifold.Gluing Manifold.Cutting

abbrev Interval := LittleDisk ℝ

def cutoff (t : ℝ) := max 0 (min 1 t)

lemma cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := le_max_left ..

lemma cutoff_le (t : ℝ) : cutoff t ≤ 1 := max_le zero_le_one (min_le_left ..)

lemma cutoff_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutoff t = t := by
  rw [cutoff, min_eq_right ht.2, max_eq_right ht.1]

lemma cutoff_zero : cutoff 0 = 0 := cutoff_eq ⟨le_rfl, zero_le_one⟩

lemma cutoff_one : cutoff 1 = 1 := cutoff_eq ⟨zero_le_one, le_rfl⟩

namespace Interval
variable (a b c : Interval)

private theorem ramp_bound (t : ℝ) :
    ‖(1-cutoff t)*a.c + cutoff t*b.c‖ + ((1-cutoff t)*a.r + cutoff t*b.r) ≤ 1 := by
  rw [Real.norm_eq_abs]
  refine (add_le_add_left (abs_add_le ..) _).trans ?_
  have h := cutoff_nonneg t
  have k := sub_nonneg.mpr (cutoff_le t)
  rw [abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg k]

  have u := a.bound
  have v := b.bound
  rw [Real.norm_eq_abs] at u v
  linarith only [mul_le_mul_of_nonneg_left u k, mul_le_mul_of_nonneg_left v h]

def slide (a b : Interval) (t : ℝ) : Interval :=
  ⟨⟨(1-cutoff t)*a.c + cutoff t*b.c, (1-cutoff t)*a.r + cutoff t*b.r, by
    rcases (cutoff_nonneg t).eq_or_lt with h|h
    · rw [← h]; simpa using a.pos
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (cutoff_le t)) a.pos.le) (mul_pos h b.pos)⟩,
    ramp_bound a b t⟩

lemma slide_c (t : ℝ) :
    (a.slide b t).c = (1-cutoff t)*a.c + cutoff t*b.c := rfl

lemma slide_r (t : ℝ) :
    (a.slide b t).r = (1-cutoff t)*a.r + cutoff t*b.r := rfl

lemma slide_f (t x : ℝ) :
    (a.slide b t).f x = (1-cutoff t)*a.f x + cutoff t*b.f x := by
  rw [Homothety.f, slide_c, slide_r]
  simp only [Homothety.f, smul_eq_mul]
  ring

lemma slide_lo (t : ℝ) :
    (a.slide b t).lo = (1-cutoff t)*a.lo + cutoff t*b.lo := slide_f ..

lemma slide_hi (t : ℝ) :
    (a.slide b t).hi = (1-cutoff t)*a.hi + cutoff t*b.hi := slide_f ..

lemma ext_f {a b : Interval} (h : ∀ x, a.f x = b.f x) : a = b :=
  LittleDisk.ext (Homothety.ext_real (h _) (h _))

lemma slide_zero : a.slide b 0 = a := ext_f fun _ => by rw [slide_f, cutoff_zero]; ring

lemma slide_one : a.slide b 1 = b := ext_f fun _ => by rw [slide_f, cutoff_one]; ring

lemma slide_self (t : ℝ) : a.slide a t = a := ext_f fun _ => by rw [slide_f]; ring

lemma slide_rev {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.slide b (1-t) = b.slide a t :=
  ext_f fun _ => by
    rw [slide_f, slide_f, cutoff_eq ht, cutoff_eq ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩]
    ring

lemma slide_mul (t : ℝ) :
    a.slide b t * c = slide (a*c) (b*c) t :=
  ext_f fun _ => by simp only [slide_f,LittleDisk.mul_f]

lemma mul_slide (t : ℝ) :
    a * b.slide c t = slide (a*b) (a*c) t :=
  ext_f fun _ => by
    simp only [slide_f, LittleDisk.mul_f]
    simp only [Homothety.f, smul_eq_mul]
    ring

lemma slide_le {a b c d : Interval} (h : a.hi ≤ c.lo) (k : b.hi ≤ d.lo) (t : ℝ) :
    (a.slide b t).hi ≤ (c.slide d t).lo := by
  rw [slide_hi, slide_lo]
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (cutoff_le t)))
    (mul_le_mul_of_nonneg_left k (cutoff_nonneg t))

lemma slide_family {k : ℕ} {P : OpenManifold k} {s : Set P.X} {a b : P.X → Interval} {t : P.X → ℝ}
    (ha : HeightFamily P s a) (hb : HeightFamily P s b)
    (ht : ∀ p ∈ s, SmoothGermWithin P R t s p) (h : MapsTo t s (Icc 0 1)) :
    HeightFamily P s (fun p => (a p).slide (b p) (t p)) := by
  intro p hp
  have ht' : SmoothGermWithin P R (fun q => cutoff (t q)) s p :=
    (ht p hp).congr ((Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono
      fun _ hq => (cutoff_eq (h hq)).symm)
  have hs := (smoothAt_const (B := R) (1 : ℝ)).smoothGermWithin.sub ht'
  exact ⟨(hs.smul (ha p hp).c).add (ht'.smul (hb p hp).c),
    (hs.mul (ha p hp).r).add (ht'.mul (hb p hp).r)⟩

lemma slide_high : HeightFamily R (@Icc ℝ _ (0 : ℝ) 1) (a.slide b) :=
  slide_family (.const _) (.const _) (fun _ _ => smoothAt_id.smoothGermWithin) (fun _ => id)

end Interval

structure OrderedPair where
  l : Interval
  r : Interval
  le : l.hi ≤ r.lo

namespace OrderedPair
variable (a b : OrderedPair)

lemma ext {a b : OrderedPair} (hl : a.l = b.l) (hr : a.r = b.r) : a = b := by
  cases a; cases b; congr

def slide (t : ℝ) : OrderedPair :=
  ⟨a.l.slide b.l t, a.r.slide b.r t, Interval.slide_le a.le b.le _⟩

lemma slide_zero : a.slide b 0 = a := ext (Interval.slide_zero ..) (Interval.slide_zero ..)

lemma slide_one : a.slide b 1 = b := ext (Interval.slide_one ..) (Interval.slide_one ..)

lemma slide_self (t : ℝ) : a.slide a t = a := ext (Interval.slide_self ..) (Interval.slide_self ..)

lemma slide_rev {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.slide b (1-t) = b.slide a t :=
  ext (Interval.slide_rev _ _ ht) (Interval.slide_rev _ _ ht)

def flip : OrderedPair :=
  ⟨flipLittleDisk a.r, flipLittleDisk a.l, by rw [flipLittleDisk_hi, flipLittleDisk_lo]; exact neg_le_neg a.le⟩

def early : OrderedPair :=
  ⟨⟨⟨-(2/3), 1/3, by norm_num⟩, by change ‖-(2/3 : ℝ)‖+1/3 ≤ _; norm_num⟩,
   ⟨⟨1/3, 2/3, by norm_num⟩, by change ‖(1/3 : ℝ)‖+2/3 ≤ _; norm_num⟩,
   by rw [Homothety.hi_eq,Homothety.lo_eq]; norm_num⟩

def late : OrderedPair :=
  ⟨⟨⟨-(1/3), 2/3, by norm_num⟩, by change ‖-(1/3 : ℝ)‖+2/3 ≤ _; norm_num⟩,
   ⟨⟨2/3, 1/3, by norm_num⟩, by change ‖(2/3 : ℝ)‖+1/3 ≤ _; norm_num⟩,
   by rw [Homothety.hi_eq,Homothety.lo_eq]; norm_num⟩

def half : OrderedPair :=
  ⟨⟨⟨-(1/2), 1/2, by norm_num⟩, by change ‖-(1/2 : ℝ)‖+1/2 ≤ _; norm_num⟩,
   ⟨⟨1/2, 1/2, by norm_num⟩, by change ‖(1/2 : ℝ)‖+1/2 ≤ _; norm_num⟩,
   by rw [Homothety.hi_eq,Homothety.lo_eq]; norm_num⟩

lemma flip_half : half.flip = half :=
  ext rfl (LittleDisk.ext (Homothety.ext (neg_neg _) rfl))

lemma half_l (x : ℝ) : half.l.f x = (x-1)/2 := by
  simp only [half, Homothety.f, smul_eq_mul]
  ring

lemma half_r (x : ℝ) : half.r.f x = (x+1)/2 := by
  simp only [half, Homothety.f, smul_eq_mul]
  ring

lemma alignL : late.l * half.l = early.l := by
  apply Interval.ext_f
  intro x
  rw [LittleDisk.mul_f, half_l]
  simp only [Homothety.f, late, early, smul_eq_mul]
  ring

lemma alignM : late.l * half.r = early.r * half.l := by
  apply Interval.ext_f
  intro x
  rw [LittleDisk.mul_f, LittleDisk.mul_f, half_r, half_l]
  simp only [Homothety.f, late, early, smul_eq_mul]
  ring

lemma alignR : late.r = early.r * half.r := by
  apply Interval.ext_f
  intro x
  rw [LittleDisk.mul_f, half_r]
  simp only [Homothety.f, late, early, smul_eq_mul]
  ring

variable {k : ℕ}

structure Family (P : OpenManifold k) (s : Set P.X) (f : P.X → OrderedPair) : Prop where
  l : HeightFamily P s (fun p => (f p).l)
  r : HeightFamily P s (fun p => (f p).r)

variable {P : OpenManifold k} {s : Set P.X} {f g : P.X → OrderedPair}

lemma Family.const : Family P s (fun _ => a) := ⟨.const _, .const _⟩

lemma slide_family : Family R (@Icc ℝ _ (0 : ℝ) 1) (a.slide b) :=
  ⟨Interval.slide_high _ _, Interval.slide_high _ _⟩

end OrderedPair

end

end OAI.Geometry.Skein.CylinderReparam
