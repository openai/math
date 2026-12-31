module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom.Koszul
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey.Window

/-!
# Reading phase densities in width limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Zoom

open Transverse Survey

variable {p : Nat.Primes} {W : Fam (B.corner p).D}
  {j : PhasePair G p → Gap W}

abbrev full (w : Window B p) (X : W) :=
  W.rect p (w.a false) (w.a true) X

/-- Width and phase reading in the single-prime workspace.

In particular the gap of **any** two family-tests in a rectangle,
projected onto a phase patch, is the integral on that patch. This includes
all tests by the image, kernel, lattice and monomial translation calculations,
and applies on the whole phase space as one patch. -/
structure Print (J : Gap W) (j : PhasePair G p → Gap W)
    (X : W) (r : ℝ) : Prop extends Laws J X r where
  uniform (w : Window B p) (z) : j z X (full w X) = w.density r
  reading (w : Window B p) {x y : W} (hx : x ≤ X) (hy : full w X ≤ y) (v) :
    Tendsto (fun t => W.ell (diag t + v) x (y ⊔ w.kernel X)) atTop
      (𝓝 (∫⁻ z in w.region, j z x y ∂(legMeasure G p)))

variable {J : Gap W} (s : Scan J j)

local notation "C" => B.corner p

lemma kernel_le (w : Window B p) (X : W) : w.kernel X ≤ X :=
  sup_le (W.cut_le (w.door_nonneg _) _) (W.cut_le (w.door_nonneg _) _)

lemma full_le (w : Window B p) (X : W) : full w X ≤ w.kernel X := by
  rw [full, Fam.rect_pole]
  exact sup_le_sup (W.cut_anti (w.door_le _) _) (W.cut_anti (w.door_le _) _)

include s

lemma hide (w : Window B p) (X : W) (i) :
    ∀ᵐ z ∂legMeasure G p,
      (eye i z ∈ w.s i → j z (W.cut (w.door i) X) (full w X) = 0) ∧
      (eye i z ∉ w.s i → j z X (w.kernel X) = 0) := by
  let hi := (C).prime p (Mask.const (w.a i))
  let lo := B.patch (w.meas i) (w.a i)
  have eq : W.cut (w.door i) (W.cut ((C).ax i (hi-lo)) X) ≤ full w X := by
    rw [← W.cut_add,Window.door,← map_add,add_sub_cancel,
        full, Fam.rect_pole]
    cases i
    · exact le_sup_left
    · exact le_sup_right
  have nn : 0 ≤ lo := (B.patch _).nonneg (w.nonneg _)
  have diff : 0 ≤ hi-lo := sub_nonneg.mpr (B.patch_le_const _ (w.nonneg _))
  filter_upwards [s.off i nn,s.off i diff] with z hu hv
  constructor
  · intro hz
    refine nonpos_iff_eq_zero.mp (((j z).anti_right eq).trans_eq ?_)
    rw [s.cut]
    apply hv
    simp [hi,lo,hz]
  · intro hz
    refine nonpos_iff_eq_zero.mp (((j z).anti_right (w.le_kernel X i)).trans_eq ?_)
    apply hu
    simp [lo,hz]

lemma patch (w : Window B p) (X : W) {x y} (hx : x ≤ X) (hy : full w X ≤ y) :
    ∫⁻ z, j z x (y ⊔ w.kernel X) ∂legMeasure G p =
      ∫⁻ z in w.region, j z x y ∂legMeasure G p := by
  rw [← lintegral_indicator w.region_meas]
  apply lintegral_congr_ae
  filter_upwards [hide s w X false, hide s w X true] with z hf ht
  by_cases hz : z ∈ w.region
  · rw [Set.indicator_of_mem hz]
    have e : j z (w.kernel X) (full w X) = 0 :=
      (j z).sup_zero.mpr ⟨hf.1 hz.1,ht.1 hz.2⟩
    exact ((j z).anti_right le_sup_left).antisymm
      ((j z).anti_right_zero ((j z).sup_zero.mpr
        ⟨(j z).self _, (j z).zero_trans e ((j z).zero hy)⟩))
  · rw [Set.indicator_of_notMem hz]
    have e : j z X (w.kernel X) = 0 := by
      by_cases h : eye false z ∈ w.s false
      · exact ht.2 (fun h' => hz ⟨h,h'⟩)
      · exact hf.2 h
    exact nonpos_iff_eq_zero.mp (((j z).mono hx le_sup_right).trans_eq e)

lemma exact_read {X S : W}
    (e : J X S = ∫⁻ z, j z X S ∂legMeasure G p) (f : J X S < ∞)
    {x y} (hx : x ≤ X) (hy : S ≤ y) :
    J x y = ∫⁻ z, j z x y ∂legMeasure G p := by
  have split (g : Gap W) : g X S = g x y + g X (x ⊔ y) + g (X ⊓ y) S := by
    rw [g.split X hy,g.split' hx,add_comm (g x y)]
  rw [split] at f e
  have fs := ENNReal.add_lt_top.mp f
  simp_rw [split] at e
  rw [lintegral_add_right' _ (s.meas (X ⊓ y) S),lintegral_add_left' (s.meas _ _)] at e
  refine le_antisymm ?_ (s.cost x y)
  apply (ENNReal.add_le_add_iff_left (ENNReal.add_lt_top.mp fs.1).2.ne).mp
  rw [add_comm]
  apply (ENNReal.add_le_add_iff_right fs.2.ne).mp
  rw [e,add_comm (J X (x ⊔ y))]
  exact add_le_add (add_le_add le_rfl (s.cost ..)) (s.cost ..)

lemma Laws.print {X : W} {r}
    (h : Laws J X r) (pane : Pane J X r)
    (uniform : ∀ (w : Window B p) z, j z X (full w X) = w.density r) :
    Print J j X r where
  toLaws := h
  uniform := uniform
  reading w x y hx hy v := by
    have bill := pane.patch (Window.full (w.nonneg false) (w.nonneg true))
    rw [Window.full_kernel] at bill
    have region : (Window.full (B := B) (p := p) (w.nonneg false) (w.nonneg true)).region =
        Set.univ := by simp [Window.region,Window.full]
    rw [region] at bill
    change J X (full w X) = w.density r * _ at bill
    have e : J X (full w X) = ∫⁻ z, j z X (full w X) ∂legMeasure G p := by
      simp_rw [uniform]
      rw [bill,lintegral_const]
    have f : J X (full w X) < ∞ := by
      rw [bill]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)
    rw [← patch s w X hx hy, ← exact_read s e f hx (hy.trans le_sup_left)]
    exact h.width false ((B.patch _).nonneg (w.nonneg false))
      ((B.patch _).nonneg (w.nonneg true)) hx le_sup_right _

omit s

structure Seal (R : Radar F) (c : Corners F) : Prop where
  baseLine (M : F.Model) (x y) : Crossed (M.sect x y)
  baseKernel {a : B.D.pr} {d} (e : (a : B.D) ⊓ d = 0)
      {M N : F.Model} (mn : M ≤ N) (nm : N ≤ twist d M) (x y) :
    M.sect x y ⊓ F.cut a (N.sect x y) = F.cut a (M.sect x y)
  base {M : F.Model} (hm : M.FiniteChi) {x y} (h : F.Cell x y) :
    Laws R.J (M.sect x y) (rk y - rk x)
  opened (p : B.good) : let k := c.atPrime p
    Koszul k ∧
    ∃ J j, Scan J j ∧
      (∀ z u v, j z (k.inc.hom u) (k.inc.hom v) = R.j p z u v) ∧
      (∀ {M : F.Model}, M.FiniteChi → ∀ {x y}, F.Cell x y →
        Print J j (up k M x y) (rk y - rk x))


section

variable {g : Gap F} {U : F} {r : ℝ} (h : Laws g U r)
include h

/-- Length of any subdivision cell [c,a] × [d,b] in the grid. The new
piece is the simultaneous cut at (c,d), modulo the sum of cuts
at a and b as usual for rectangular jets; the same formula works
inside larger rectangles since terminal cuts are included in that sum. -/
lemma Laws.cell (inv : ∀ p x y, g (F.cut p x) (F.cut p y) = g x y)
    (i) {a b c d} (hc : 0 ≤ c) (ha : c ≤ a) (hd : 0 ≤ d) (hb : d ≤ b) :
    g (sl (sl U (!i) d) i c) (box U i a b) =
      ENNReal.ofReal (r * B.mass (a-c) * B.mass (b-d)) := by
  have na := sub_nonneg.mpr ha
  have swap t u : box U (!i) t u = box U i u t := by
    rw [box,box,Bool.not_not,sup_comm]
  have le := F.cut_le ((B.ax_nonneg (!i)).mpr hd) U
  have le' : sl (sl U (!i) d) i c ≤ sl U i c :=
    (F.cut _).monotone le
  have inv' x y k t : g (sl x k t) (sl y k t) = g x y := inv _ _ _
  rw [← g.trim_inf le', inf_comm,h.subdivide _ (hd.trans hb) hc ha, inv',
    ← swap, ← g.inf, h.subdivide _ na hd hb, inv', swap,
    h.area _ na (sub_nonneg.mpr hb)]

end

end Zoom
end OAI.NumberTheory.Langlands.BlochKato.Sheets
