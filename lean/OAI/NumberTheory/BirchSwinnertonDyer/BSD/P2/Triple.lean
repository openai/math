module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic

/-!
# Basic API for sharpness definitions

Algebra of lengths on triples, swap and width lemmas. Also `Profile.Density`
for extending the loss lemma to nonsmooth profiles.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat Filter

section Triple

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
variable (A B C : L)

lemma tripleSize_cycle : tripleSize A B C = tripleSize B C A := by
  rw [tripleSize, tripleSize, sup_assoc, sup_comm A]
  ring

lemma tripleSize_swap : tripleSize A B C = tripleSize A C B := by
  unfold tripleSize
  rw [sup_assoc, sup_comm B, ← sup_assoc]
  ring

lemma tripleSize_eq :
    tripleSize A B C = size (A ⊓ (B ⊔ C)) + size (B ⊓ C) := by
  rw [tripleSize, sup_assoc]
  linarith [size_inf_add_size_sup B C, size_inf_add_size_sup A (B ⊔ C)]

lemma tripleSize_nonneg : 0 ≤ tripleSize A B C := by
  rw [tripleSize_eq]
  exact add_nonneg (size_nonneg _) (size_nonneg _)

lemma tripleSize_mono {A B C A' B' C' : L}
    (ha : A ≤ A') (hb : B ≤ B') (hc : C ≤ C') :
    tripleSize A B C ≤ tripleSize A' B' C' := by
  rw [tripleSize_eq, tripleSize_eq]
  exact add_le_add (size_mono (inf_le_inf ha (sup_le_sup hb hc)))
    (size_mono (inf_le_inf hb hc))


lemma tripleSize_eq_sub :
    tripleSize A B C = size A + size (B ⊓ C) - dirDist A (B ⊔ C) := by
  rw [tripleSize_eq, dirDist]
  ring

lemma tripleSize_le : tripleSize A B C ≤ size A + size (B ⊓ C) := by
  rw [tripleSize_eq_sub]
  exact sub_le_self _ (dirDist_nonneg _ _)

lemma le_tripleSize_iff :
    size A + size (B ⊓ C) ≤ tripleSize A B C ↔ A ≤ B ⊔ C := by
  rw [tripleSize_eq_sub, le_sub_iff_add_le, add_le_iff_nonpos_right,
      ← dirDist_eq_zero (x:=A)]
  exact ⟨fun h => le_antisymm h (dirDist_nonneg ..), Eq.le⟩

lemma tripleSize_loss_le {A A' : L} (ha : A' ≤ A) :
    tripleSize A B C - tripleSize A' B C ≤ size A - size A' := by
  rw [tripleSize_eq_sub, tripleSize_eq_sub]
  linarith [dirDist_mono ha (le_refl (B ⊔ C))]

lemma le_tripleSize_loss {B B' : L} (hb : B' ≤ B) :
    size (A ⊓ B) - size (A ⊓ B') ≤ tripleSize A B C - tripleSize A B' C := by
  rw [← tripleSize_cycle, ← tripleSize_cycle C A B', tripleSize_eq, tripleSize_eq]
  linarith [size_mono (inf_le_inf (le_refl C) (sup_le_sup (le_refl A) hb))]

@[simp] lemma tripleSize_bot : tripleSize ⊥ B C = size (B ⊓ C) := by
  simp [tripleSize_eq]

lemma tripleSize_of_le {A B C : L} (hb : B ≤ A) (hc : C ≤ A) :
    tripleSize A B C = size B + size C := by
  rw [tripleSize, sup_eq_left.mpr hb, sup_eq_left.mpr hc]
  ring


/-- Modulo `W`, project triples onto the first coordinate; in the kernel
the other two coordinates are opposite. -/
lemma tripleSize_loss_slot (W : L) :
    tripleSize A B C - tripleSize (A ⊓ W) (B ⊓ W) (C ⊓ W) ≤
      dirDist A W + (size ((B ⊔ W) ⊓ (C ⊔ W)) - size W) := by
  have hj : dirDist (B ⊔ C) W ≤ size (A ⊔ B ⊔ C) -
      size (A ⊓ W ⊔ B ⊓ W ⊔ C ⊓ W) := by
    refine le_trans (dirDist_mono (show B ⊔ C ≤ A ⊔ B ⊔ C by
      rw [sup_assoc]; exact le_sup_right) le_rfl) ?_
    apply sub_le_sub_left (size_mono _) _
    exact le_inf (sup_le_sup (sup_le_sup inf_le_left inf_le_left) inf_le_left)
      (sup_le (sup_le inf_le_right inf_le_right) inf_le_right)
  rw [dirDist_eq_size_sup_sub] at hj
  have he := size_inf_add_size_sup (B ⊔ W) (C ⊔ W)
  rw [show B ⊔ W ⊔ (C ⊔ W) = B ⊔ C ⊔ W by ac_rfl] at he
  rw [dirDist, tripleSize, tripleSize]
  linarith [size_inf_add_size_sup B W, size_inf_add_size_sup C W]

end Triple

namespace Rx
variable {P Q : Rx}

lemma Good.add (hP : P.Good) (hQ : Q.Good) : (P+Q).Good :=
  ⟨add_nonneg hP.nonneg hQ.nonneg, hP.pinned.add hQ.pinned, hP.smooth.add hQ.smooth, hP.compact.add hQ.compact⟩


lemma Good.transpose (h : P.Good) : P.transpose.Good :=
  ⟨(transpose_nonneg _).mpr h.nonneg, h.pinned.transpose, h.smooth.transpose,
   h.compact.transpose⟩

lemma Good.smul (h : P.Good) {c : ℝ} (hc : 0 ≤ c) : (c • P).Good :=
  ⟨smul_nonneg hc h.nonneg, h.pinned.smul _, h.smooth.smul _, h.compact.smul _⟩

@[simp] lemma good_zero : Good 0 := by constructor <;> simp

lemma good_ofSeam {p : Profile} (hp : 0 ≤ p) (hs : p.Smooth) (hc : p.Compact) :
    (ofSeam p).Good := ⟨by simpa, by simp, hs, hc⟩

lemma good_ofX {x : Pole} (h : 0 ≤ x) (h' : x.IsPin) : (ofX x).Good := by
  constructor <;> simp [*]

lemma good_ofY {y : Pole} (h : 0 ≤ y) (h' : y.IsPin) : (ofY y).Good := by
  constructor <;> simp [*]

lemma Split.sum {V} (h : P.Split Q V) : (P+Q).Good := h.left.add h.right

lemma eventually_wide (P : Rx) : ∀ᶠ D in wideRects, P.Wide D :=
  eventually_widths_gt ..

variable {D E : Pole × Pole}

lemma Clear.wide (h : P.Clear D) : P.Wide D := by
  obtain ⟨q,s,hq,-,hs,-,-,-,-,hw⟩ := h
  exact hw.of_le ((le_add_of_nonneg_right (show 0 ≤ ofSeam q by simpa)).trans
    (le_add_of_nonneg_right (by simpa)))


lemma Clear.mono_width (h : P.Clear D) (hx : D.1.width ≤ E.1.width)
    (hy : D.2.width ≤ E.2.width) : P.Clear E := by
  obtain ⟨q,s,hq,hqs,hs,hss,hd,hqn,hsn,hw⟩ := h
  exact ⟨q,s,hq,hqs,hs,hss,hd,hqn,hsn,hw.1.trans_le hx,hw.2.trans_le hy⟩

lemma Clear.mono (h : P.Clear D) (hle : D ≤ E) : P.Clear E :=
  h.mono_width (Pole.width_le_width hle.1) (Pole.width_le_width hle.2)

lemma Clear.transpose (h : P.Clear D) : P.transpose.Clear D.swap := by
  obtain ⟨q,s,hq,hqs,hs,hss,hd,hqn,hsn,hw⟩ := h
  exact ⟨q.transpose,s.transpose,by simpa,hqs.transpose,by simpa,hss.transpose,
    by rw [← Profile.transpose_inf, hd]; simp, by simpa using hqn.transpose,
    by simpa using hsn.transpose, by simpa using hw.transpose⟩

lemma Wide.clear (h : P.Wide D) (hn : P.seam.IsNull) : P.Clear D := by
  refine ⟨0,0,?_⟩
  simp [h, hn]

lemma clear_add_pins (P : Rx) (D A : Pole × Pole) :
    (P + ofPins A).Clear D ↔ P.Clear (D-A) := by
  have he (q s : Rx) : P + ofPins A + q + s = P + q + s + ofPins A := by abel
  simp only [Clear, seam_add, seam_ofPins, add_zero, he, wide_add_pins]

lemma clear_absorb (P : Rx) (D : Pole × Pole) :
    P.Clear D ↔ (ofSeam P.seam).Clear (D-P.pins) := by
  rw [← clear_add_pins, decomp]

end Rx

namespace PairSheet

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {W : PairSheet C} {r : ℝ}
attribute [local instance 2000] Preorder.smallCategory

lemma size_vanish_swap (W : PairSheet C) (D p) :
    size (W.swap.vanish D p) = size (W.vanish D.swap p.transpose) := by
  rw [vanish_swap]

lemma size_kernel_swap (W : PairSheet C) (D P) :
    size (W.swap.kernel D P) = size (W.kernel D.swap P.transpose) := by
  rw [kernel_swap]

lemma IsTight.swap (h : W.IsTight r) : W.swap.IsTight r where
  lengths := h.lengths.swap
  nullLength {p} hp hs hn D := by
    rw [size_vanish_swap, h.nullLength (by simpa) hs.transpose hn.transpose]
    simp [mul_comm]
  pullback {p} hp hs D E le := by
    rw [vanish_swap, vanish_swap]
    exact h.pullback (by simpa) hs.transpose (show E.swap ≤ D.swap from ⟨le.2,le.1⟩)
  eventualLength {p} hp hs hc := by
    filter_upwards [tendsto_swap_wideRects.eventually (h.eventualLength (by simpa)
      hs.transpose hc.transpose)] with D he
    rw [size_vanish_swap, he, ← Rx.transpose_ofSeam, Rx.B_transpose]

    rw [Prod.swap_swap]

lemma IsSharp.swap (h : W.IsSharp r) : W.swap.IsSharp r :=
  ⟨h.toIsTight.swap,h.guardSwap,h.guardRule⟩

lemma PCrit.swap (h : W.PCrit r) : W.swap.PCrit r := by
  refine ⟨h.lengths.swap, ?_, h.lowerTripleSwap, h.lowerTriple⟩
  intro p hp0 hp hc
  obtain ⟨J,hj⟩ := h.lower (by simpa) hp.transpose hc.transpose
  refine ⟨fun D => J D.swap, ?_, ?_, ?_⟩
  · intro D
    rw [vanish_swap]
    exact hj.le _
  · intro D E he
    exact hj.pull (show E.swap ≤ D.swap from ⟨he.2, he.1⟩)
  intro D hw
  have := hj.size (D := D.swap) (by simpa using hw.transpose)
  rw [← Rx.transpose_ofSeam, Rx.B_transpose, Prod.swap_swap] at this
  exact this

end PairSheet

namespace Profile

/-- Positive smooth minorants capture the masses. This is the approximation
needed for the thin estimate with nonsmooth profiles. -/
@[expose] def Density (p : Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Profile, 0 ≤ q ∧ q.Smooth ∧ q ≤ p ∧
    p.mu ≤ q.mu + ε ∧ p.nu ≤ q.nu + ε

lemma Smooth.density {p : Profile} (h : p.Smooth) (h0 : 0 ≤ p) : p.Density :=
  fun _ he => ⟨p, h0, h, le_rfl, le_add_of_nonneg_right he.le, le_add_of_nonneg_right he.le⟩

lemma Density.add {p q : Profile} (hp : p.Density) (hq : q.Density) : (p+q).Density := by
  intro ε he
  obtain ⟨a,a0,ha,ha',am,an⟩ := hp _ (half_pos he)
  obtain ⟨b,b0,hb,hb',bm,bn⟩ := hq _ (half_pos he)
  refine ⟨a+b, add_nonneg a0 b0, ha.add hb, add_le_add ha' hb', ?_, ?_⟩
  · rw [mu_add, mu_add]
    linarith only [am,bm]
  · rw [nu_add, nu_add]
    linarith only [an,bn]

lemma Density.transpose {p : Profile} (hp : p.Density) : p.transpose.Density := by
  intro ε he
  obtain ⟨a,a0,ha,ha',am,an⟩ := hp _ he
  exact ⟨a.transpose, by simpa, ha.transpose, by simpa, by simpa, by simpa⟩

end Profile

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
