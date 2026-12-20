module
import Mathlib.Topology.Algebra.Group.Order
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Clean optimizers

An optimizer of a valuation in a rank lattice generally behaves badly for
subobjects. We call an optimizer clean if at its strike **all** score increments
below it are nonnegative, and **all** above it nonpositive. Clean optimizers, for
both signs of the valuation, yield a complementary decomposition splitting all
regular subobjects.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped Topology

variable {L : Type*} [RankLat L] {b d : Deg L ℝ} {s t : ℝ} {x y : L}

/-- A signed degree, used for the two choices of sign. -/
def twist (b : Deg L ℝ) (i : Bool) : Deg L ℝ where
  Reg := b.Reg
  deg := match i with
    | true => b.deg
    | false => fun x => -(b.deg x)

omit [RankLat L] in
lemma twist_deg (b : Deg L ℝ) (i : Bool) (x : L) :
    (twist b i).deg x = sign i * b.deg x := by
  cases i <;> simp [twist, sign]

lemma twist_interval (b : Deg L ℝ) (i : Bool) (x y : L) :
    twist (b.interval x y) i = (twist b i).interval x y := by
  cases i
  · unfold twist Deg.interval
    congr 1
    funext
    exact neg_sub' _ _
  · rfl

lemma Regular.full_twist (h : Regular b) (i : Bool) : (twist b i).Full := by
  cases i
  · exact h.full_neg
  · exact h.full

lemma Regular.cont_twist (h : Regular b) (i : Bool) :
    ContinuousOn (twist b i).deg {x | b.Reg x} := by
  cases i
  · exact h.continuous.neg
  · exact h.continuous

lemma Regular.interval (h : Regular b) [Fact (x ≤ y)] (hx : b.Reg x) (hy : b.Reg y) :
    Regular (b.interval x y) where
  full := h.full.full_interval hx hy
  mono ha hc l := sub_le_sub (h.mono ha hc l) le_rfl
  full_neg := by
    change (twist (b.interval x y) false).Full
    rw [twist_interval]
    exact (h.full_twist false).full_interval hx hy
  closed := h.closed.preimage continuous_subtype_val
  continuous := (h.continuous.comp continuous_subtype_val.continuousOn
    (fun _ h => h)).sub continuousOn_const

lemma score_interval (d : Deg L ℝ) [Fact (x ≤ y)] (t : ℝ) (z : Icc x y) :
    (d.interval x y).score t z = d.score t z - d.score t x := by
  change (d.deg z - d.deg x) - t * (len z.val - len x) = _
  unfold Deg.score
  ring

lemma Regular.modular (h : Regular b) (hx : b.Reg x) (hy : b.Reg y) :
    b.deg (x ⊓ y) + b.deg (x ⊔ y) = b.deg x + b.deg y := by
  apply le_antisymm _ (h.full.supermod hx hy)
  simpa only [Deg.map, ← neg_add, neg_le_neg_iff] using h.full_neg.supermod hx hy

lemma Regular.score_modular (h : Regular b) (hx : b.Reg x) (hy : b.Reg y) (t : ℝ) :
    b.score t (x ⊓ y) + b.score t (x ⊔ y) = b.score t x + b.score t y := by
  unfold Deg.score
  rw [sub_add_sub_comm, h.modular hx hy, ← mul_add, len_val, mul_add]
  abel

lemma score_neg (b : Deg L ℝ) (t : ℝ) (x : L) :
    (twist b false).score (-t) x = -(b.score t x) := by
  simp only [Deg.score, twist, neg_sub', neg_mul]

/-- At `z`, all increments below are nonnegative and all above nonpositive. -/
structure CleanAt (d : Deg L ℝ) (t : ℝ) (z : L) : Prop where
  below {x y : L} : d.Reg x → d.Reg y → x ≤ y → y ≤ z → d.score t x ≤ d.score t y
  above {x y : L} : d.Reg x → d.Reg y → x ≤ y → z ≤ x → d.score t y ≤ d.score t x

def Clean (d : Deg L ℝ) : Prop := ∀ t, CleanAt d t (d.hi t)

/-- Clean optimizers for both signs. -/
structure Sparkling (b : Deg L ℝ) : Prop extends Regular b where
  clean : Clean b
  clean_neg : Clean (twist b false)

namespace Sparkling

variable (h : Sparkling b)
include h

/-- Greatest optimizer restricts to greatest optimizer. -/
lemma sub_hi [Fact (⊥ ≤ x)] (hx : b.Reg x) (t : ℝ) :
    ((b.interval ⊥ x).hi t : L) = x ⊓ b.hi t := by
  have g := h.full.full_interval h.full.bot hx
  let y := (b.interval ⊥ x).hi t
  have hy : b.Reg y := g.hi_reg t
  have hm := (g.opt_iff.mp (g.hi_opt t)).2
  have ht := h.full.hi_reg t
  have hle : y.val ≤ b.hi t := by
    apply le_trans le_sup_left
    apply h.full.le_hi
    have hs := h.full.sup hy ht
    refine ⟨hs, le_antisymm (h.full.score_le_H t hs) ?_⟩
    rw [← (h.full.hi_opt t).2]
    have hh := hm ⟨_, bot_le, inf_le_left.trans y.property.2⟩ (h.full.inf hy ht)
    rw [score_interval, score_interval, sub_le_sub_iff_right] at hh
    exact le_of_add_le_add_left ((h.score_modular hy ht t).ge.trans (add_le_add_left hh _))
  have hle' := le_inf y.property.2 hle
  refine le_antisymm hle' ?_
  let z : Icc ⊥ x := ⟨x ⊓ b.hi t, bot_le, inf_le_left⟩
  have hz : b.Reg z := h.full.inf hx ht
  change z ≤ y
  apply g.le_hi
  refine g.opt_iff.mpr ⟨hz, fun u hu => (hm u hu).trans ?_⟩
  rw [score_interval, score_interval, sub_le_sub_iff_right]
  exact (h.clean t).below hy hz hle' inf_le_right

omit h in
private lemma squeeze (hst : s < t) (hxy : x ≤ y)
    (hs : b.score s y ≤ b.score s x) (ht : b.score t x ≤ b.score t y) :
    x = y := by
  apply eq_of_len_eq hxy
  apply le_antisymm (len_mono hxy)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
  unfold Deg.score at hs ht
  linarith only [hs, ht]

private lemma disjoint_gap (hst : s < t) :
    b.hi t ⊓ (twist b false).hi (-s) = ⊥ := by
  have hz := h.full.inf (h.full.hi_reg t) ((h.full_twist false).hi_reg (-s))
  apply Eq.symm
  refine squeeze hst bot_le ?_ ((h.clean t).below h.full.bot hz bot_le inf_le_left)
  simpa only [score_neg, neg_le_neg_iff] using
    (h.clean_neg (-s)).below h.full.bot hz bot_le inf_le_right

lemma disjoint (t : ℝ) :
    b.hi t ⊓ (twist b false).lo (-t) = ⊥ :=
  tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inf_nhds (((h.full_twist false).hi_right (-t)).comp tendsto_neg_nhdsLT))
    tendsto_const_nhds (mem_of_superset self_mem_nhdsWithin fun _ hs => h.disjoint_gap hs)

private lemma above_aux (hx : b.Reg x) (hy : b.Reg y) (hxy : x ≤ y) {u : L}
    (hu : b.Reg u) (hxu : y ⊓ u ≤ x) (t : ℝ) :
    b.score t y - b.score t x = b.score t (y ⊔ u) - b.score t (x ⊔ u) := by
  have heq : x ⊓ u = y ⊓ u :=
    le_antisymm (inf_le_inf hxy le_rfl) (le_inf hxu inf_le_right)
  have h1 := h.score_modular hx hu t
  rw [heq] at h1
  linarith only [h1, h.score_modular hy hu t]

private lemma cover_gap (hst : s < t) (hx : b.Reg x) :
    (x ⊓ b.hi s) ⊔ (x ⊓ (twist b false).hi (-t)) = x := by
  have hu := h.full.hi_reg s
  have hv := (h.full_twist false).hi_reg (-t)
  have hw := h.full.sup (h.full.inf hx hu) (h.full.inf hx hv)
  have hwx := sup_le (inf_le_left (b := b.hi s)) (inf_le_left (a := x)
    (b := (twist b false).hi (-t)))
  apply squeeze (b := b) hst hwx
  · rw [← sub_nonpos, h.above_aux hw hx hwx hu le_sup_left, sub_nonpos]
    exact (h.clean s).above (h.full.sup hw hu) (h.full.sup hx hu)
      (sup_le_sup hwx le_rfl) le_sup_right
  · rw [← sub_nonneg, h.above_aux hw hx hwx hv le_sup_right, sub_nonneg]
    simpa only [score_neg, neg_le_neg_iff] using
      (h.clean_neg (-t)).above (h.full.sup hw hv) (h.full.sup hx hv)
        (sup_le_sup hwx le_rfl) le_sup_right

lemma cover (t : ℝ) (hx : b.Reg x) :
    (x ⊓ b.hi t) ⊔ (x ⊓ (twist b false).lo (-t)) = x := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds.inf_nhds (h.full.hi_left t)).sup_nhds tendsto_const_nhds)
    tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨r, hsr, hrt⟩ := exists_between (show s < t from hs)
  exact le_antisymm (sup_le inf_le_left inf_le_left)
    ((h.cover_gap hsr hx).ge.trans (sup_le_sup le_rfl (inf_le_inf le_rfl
      ((h.full_twist false).lo_hi (neg_lt_neg hrt)))))

lemma sup_top (t : ℝ) :
    b.hi t ⊔ (twist b false).lo (-t) = ⊤ := by
  simpa using h.cover t h.full.top

end Sparkling
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
