module

public import OAI.NumberTheory.Langlands.BlochKato.Surveyed
public import OAI.NumberTheory.Langlands.BlochKato.Sideways

/-!
# Pricing phase windows in a corner

Partition the phase space into rectangles; on each pair of patches we
can test the local rectangular loss, simply given by the second difference
of the section stamp (even for sections only available by extension
from the base). Same-axis pairs on distinct primes are free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey

open Section Fam _root_.MeasureTheory Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes}

local notation "C" => B.corner p

/-- A pair of phase patches and depths. -/
structure Window (B : Surface G) (p : Nat.Primes) where
  s : Bool → Set (Phase G p)
  meas (i) : MeasurableSet (s i)
  a : Bool → ℝ
  nonneg (i) : 0 ≤ a i

namespace Window

variable (w : Window B p)

def region := w.s false ×ˢ w.s true

lemma region_meas : MeasurableSet w.region := (w.meas false).prod (w.meas true)

def density (r : ℝ) := ENNReal.ofReal (r * w.a false * w.a true)

def door (i) := (C).ax i (B.patch (w.meas i) (w.a i))

lemma door_nonneg (i) : 0 ≤ w.door i :=
  ((C).ax_nonneg i).mpr ((B.patch _).nonneg (w.nonneg i))

lemma door_le (i) : w.door i ≤ (C).pole i p (w.a i) :=
  (C).ax_mono i (B.patch_le_const _ (w.nonneg i))

lemma value {r} (hr : 0 ≤ r) :
    ENNReal.ofReal (r * polar ((C).D.deg (w.door false)) ((C).D.deg (w.door true))) =
      w.density r * legMeasure G p w.region := by
  rw [density, region, Measure.prod_prod]
  let μ := phaseMeasure G p
  rw [← ofReal_measureReal (μ := μ) (s := w.s false),
    ← ofReal_measureReal (μ := μ) (s := w.s true),
    ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg hr (w.nonneg _)) (w.nonneg _))]
  congr 1
  simp [door, polar, wp, μ]; ring

variable {W : Fam (B.corner p).D}

def kernel (x : W) :=
  W.cut (w.door false) x ⊔ W.cut (w.door true) x

lemma le_kernel (x : W) (i) : W.cut (w.door i) x ≤ w.kernel x := by
  cases i
  · exact le_sup_left
  · exact le_sup_right

/-- Full window. -/
def full {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Window B p where
  s _ := Set.univ
  meas _ := MeasurableSet.univ
  a i := eye i (a, b)
  nonneg := Bool.rec ha hb

lemma full_kernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : W) :
    (full ha hb).kernel x = W.rect p a b x := by
  simp [rect_pole,kernel,full,door,B.patch_univ,(C).pole_eq]

/-- Restrict along one axis. -/
def slice (i : Bool) {t : Set (Phase G p)} (ht : MeasurableSet t) : Window B p where
  a := w.a
  nonneg := w.nonneg
  s j := if i = j then w.s j ∩ t else w.s j
  meas j := by
    split
    · exact (w.meas _).inter ht
    · exact w.meas _

variable (i : Bool) {t : Set (Phase G p)} (ht : MeasurableSet t)

lemma region_slice : (w.slice i ht).region = (eye i ⁻¹' t) ∩ w.region := by
  ext; cases i <;> simp [region,slice] <;> tauto

lemma s_slice : (w.slice i ht).s i ⊆ t := by
  simp [slice]

lemma kernel_slice (x : W) : w.kernel x ≤ (w.slice i ht).kernel x := by
  have h (j) : (w.slice i ht).door j ≤ w.door j := by
    refine (C).ax_mono j (B.patch_mono _ _ ?_ (w.nonneg _))
    by_cases e : i = j
    · simp [slice,e]
    simp [slice,e]
  exact sup_le_sup (W.cut_anti (h _) x) (W.cut_anti (h _) x)

end Window

/-- Probe conditions for source X in a corner. -/
structure Pane {W : Fam (C).D} (J : Gap W) (x : W) (r : ℝ) : Prop where
  patch (w : Window B p) : J x (w.kernel x) = w.density r * legMeasure G p w.region
  fresh (i) {q} (hne : q ≠ p) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    J x (W.cut ((C).pole i p a) x ⊔ W.cut ((C).pole i q b) x) = 0

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI]

theorem section_pane (c : Corner F p) {J} (hJ : Total J) {M : F.Model} (hm : M.FiniteChi)
    {x y} (h : F.Cell x y) :
    Pane J (c.inc.hom (M.sect x y)) (rk y - rk x) := by
  let X := c.inc.hom (M.sect x y)
  have across {i j q} (hne : i ≠ j ∨ p ≠ q) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Across X ((C).pole i p a) ((C).pole j q b) := by
    simpa using (M.across (B.pole_inf_pole hne ha hb) x y).extend c.inc
  have S := (stamp_section hm h).transfer (fun w => (c.inc.ell ..).symm)
  have fixed {d} (hd : 0 ≤ d) : c.world.cut d (c.inc.hom (F.rep x)) = c.inc.hom (F.rep x) := by
    obtain ⟨e,he⟩ := B.pushP_exists_le p (-d)
    have ge : d ≤ B.pushP p (-e) := by simpa using neg_le_neg he
    exact le_antisymm (c.world.cut_le hd _)
      (by simpa only [← c.inc.cut, F.basic.cut_rep] using
        c.world.cut_anti ge (c.inc.hom (F.rep x)))
  have cost {d e} (hd : 0 ≤ d) (he : 0 ≤ e) (hw : Across X d e) :
      J X (c.world.cut d X ⊔ c.world.cut e X) =
        ENNReal.ofReal ((rk y - rk x) * polar ((C).D.deg d) ((C).D.deg e)) := by
    apply hJ.limit
    apply Stamp.tendsto
    exact S.rectangle (c.inc.le_iff.mpr (M.sect_lower h.le)) hd he (fixed hd) hw.swap
  change Pane J X _
  constructor
  · intro w
    rw [Window.kernel, ← w.value (sub_nonneg.mpr (rk_mono h.le))]
    refine cost (w.door_nonneg _) (w.door_nonneg _) ?_
    exact Across.shrink (across (.inl (by decide)) (w.nonneg false) (w.nonneg true))
      (w.door_nonneg _) (w.door_nonneg _) (w.door_le _) (w.door_le _)
  · intro i q hne a b ha hb
    rw [cost ((C).pole_nonneg _ _ ha) ((C).pole_nonneg _ _ hb) (across (.inr hne.symm) ha hb)]
    cases i <;> simp [polar, wp]

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey
