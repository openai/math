module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Fresh
public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Rectangular jet laws for width limits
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

abbrev sl (U : F) (i : Bool) (a : B.Axis) := F.cut (B.ax i a) U

abbrev box (U : F) (i : Bool) (a b : B.Axis) :=
  sl U i a ⊔ sl U (!i) b

/-- Length, simultaneous surjectivity, and grid-subdivision,
for sections modulo the two terminal cut images, at all patches. -/
structure Laws (g : Gap F) (U : F) (r : ℝ) : Prop where
  area (i) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g U (box U i a b) = ENNReal.ofReal (r * B.mass a * B.mass b)
  width (i) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b)
      {x y} (xu : x ≤ U) (by_ : box U i a b ≤ y) (v) :
    Tendsto (fun t => F.ell (diag t + v) x y) atTop (𝓝 (g x y))
  /-- CRT: modulo one rectangle, no loss from first imposing
  a disjoint horizontal (or vertical) cut. -/
  release (i) {a b d} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hd : 0 ≤ d) (e : d ⊓ a = 0) :
    g U (box U i a b ⊔ sl U i d) = 0
  /-- First row at depth c≤a. Pullback of any further
  test inside U has the expected kernel on jets. Iterate,
  switching axes, to read rectangular subquotients in both directions. -/
  subdivide (i) {a b c} (hb : 0 ≤ b) (hc : 0 ≤ c) (ca : c ≤ a) :
    sl U i c ⊓ box U i a b = sl (box U i (a-c) b) i c

variable {U L : F} {g : Gap F} {r : ℝ}

structure Raw (g : Gap F) (L U : F) (r : ℝ) : Prop extends Fragment L U where
  hooks : ∃ J, Hooks (Fragment.cost U L) J
  area (i) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g U (box U i a b) = ENNReal.ofReal (r * B.mass a * B.mass b)
  free (i) {a d} (ha : 0 ≤ a) (hd : 0 ≤ d) (e : d ⊓ a = 0) :
    g U (sl U i a ⊔ sl U i d) = 0
  kos (i) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sl U i a ⊓ sl U (!i) b = sl (sl U (!i) b) i a
  kos' (i) {a d} (ha : 0 ≤ a) (hd : 0 ≤ d) (e : d ⊓ a = 0) :
    sl U i d ⊓ sl U i a = sl (sl U i a) i d


theorem Raw.laws (v : Raw g L U r) (m : MeanGap g) : Laws g U r where
  area := v.area
  release i _ _ _ ha _ hd e :=
    nonpos_iff_eq_zero.mp ((g.anti_right (sup_le_sup le_sup_left le_rfl)).trans_eq
      (v.free i ha hd e))
  subdivide i _ _ _ hb hc ca := by
    rw [box,inf_comm,sup_inf_assoc_of_le _ (F.cut_anti (B.ax_mono i ca) U),inf_comm,v.kos i hc hb]
    unfold box sl
    symm
    rw [OrderIso.map_sup,← F.cut_add,← map_add,add_sub_cancel]
  width i a b ha hb _ _ xu by_ d := by
    have l : L ≤ box U i a b := (v.low _).trans le_sup_left
    refine m.stable (fun _ => ((F.ell _).anti_right l).trans_lt (v.finite _)) ?_ xu by_ d
    intro z lz
    obtain ⟨_,h⟩ := v.hooks
    apply v.toFragment.stable h
    intro j
    obtain ⟨c,p,w⟩ : ∃ c, 0 ≤ c ∧ sl U j c ≤ z := by
      rcases show j = i ∨ j = (!i) from by cases i <;> cases j <;> simp with e|e
      · exact e.symm ▸ ⟨_,ha,le_sup_left.trans lz⟩
      · exact e.symm ▸ ⟨_,hb,le_sup_right.trans lz⟩
    refine ⟨B.ax j c,_,(B.ax_nonneg j).mpr p,B.mass_nonneg p, by simp, w, ?_⟩
    intro s hs
    obtain ⟨d,q,k,rfl⟩ := B.fresh_axis p hs
    exact ⟨B.ax j d,(B.ax_nonneg j).mpr q, by simp, v.kos' j p q ((inf_comm ..).trans k)⟩


/-- Width limit on simultaneous constraints in horizontally (or vertically)
disjoint rectangles, in particular uniform rectangles at distinct primes. -/
theorem Laws.crt (l : Laws g U r) {ι : Type}
    (Ω : Finset ι) (i) (a b : ι → B.Axis)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (dis : ∀ k s, k ∉ s → (∑ j ∈ s, a j) ⊓ a k = 0)
    (Y : ι → F) (yu : ∀ k, Y k ≤ U)
    (box_le : ∀ k, box U i (a k) (b k) ≤ Y k)
    (v) :
    Tendsto (fun t => F.ell (diag t + v) U (⨅ k ∈ Ω, Y k))
      atTop (𝓝 (∑ k ∈ Ω, g U (Y k))) := by
  classical
  let A s := ∑ k ∈ s, a k
  have pa s : 0 ≤ A s := Finset.sum_nonneg (fun k _ => ha k)
  let C s := ∑ k ∈ s, b k
  have pc s : 0 ≤ C s := Finset.sum_nonneg (fun k _ => hb k)
  have sub s : box U i (A s) (C s) ≤ (⨅ k ∈ s, Y k) := by
    refine le_iInf₂ fun k hk => le_trans (sup_le_sup
      (F.cut_anti (B.ax_mono _ (Finset.single_le_sum (fun k _ => ha k) hk)) U)
      (F.cut_anti (B.ax_mono _ (Finset.single_le_sum (fun k _ => hb k) hk)) U))
      (box_le k)
  suffices e : g U (⨅ k ∈ Ω, Y k) = ∑ k ∈ Ω, g U (Y k) by
    rw [← e]
    exact l.width i (pa Ω) (pc Ω) le_rfl (sub Ω) v
  induction Ω using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    let Z := ⨅ j ∈ s, Y j
    have sep : g U (Y k ⊔ Z) = 0 := nonpos_iff_eq_zero.mp
      ((g.anti_right (sup_le_sup (box_le k) (le_sup_left.trans (sub s)))).trans_eq
        (l.release i (ha k) (hb k) (pa s) (dis k s hk)))
    rw [Finset.sum_insert hk, ← ih, Finset.iInf_insert]
    have j := g.split' (yu k) Z
    rw [sep,zero_add] at j
    change g U (Y k ⊓ Z) = g U (Y k) + g U Z
    rw [j, ← g.add (yu k) inf_le_left, g.inf]

end Zoom

end OAI.NumberTheory.Langlands.BlochKato.Sheets
