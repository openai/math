module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Pressure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceCtrl

/-!
# Rates for time-sector construction

The pole tariff is linear in precision at the distinguished
place (`o`), bounded independently of precision elsewhere. It
also allows for an exact displacement. Here the precision
parameter in the estimates is `|N|`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rays

open _root_.CategoryTheory CategoryTheory BSD.Bound Depth Wide

variable {I V : Type}

/-- Pole tariff.
* `R`: exceptional places (normally contains o)
* `v`: geometric parameter (rate budget exponential)
* `c`: rate constant
* `m`: extra pole displacement, usually due to digits
* `N`: precision (larger is finer) -/
def tariff (o : V) (R : Finset V) (v c m N : ℝ) : Wide.Pole V := by
  classical
  exact Finsupp.onFinset R (fun p =>
    if p ∈ R then if p = o then |m| + rate v c * (1 + |N|) else rate v c else 0)
    (fun p => by split <;> simp_all)

section
variable {o : V} {R : Finset V} {p : V} {v c m N : ℝ}

lemma tariff_here (h : o ∈ R) : tariff o R v c m N o = |m| + rate v c * (1 + |N|) := by
  simp [tariff, h]

lemma tariff_bad (h : p ∈ R) (ne : p ≠ o) :
    tariff o R v c m N p = rate v c := by
  simp [tariff, h, ne]

lemma tariff_off (h : p ∉ R) : tariff o R v c m N p = 0 := by
  simp [tariff, h]

lemma tariff_rw [DecidableEq V] (o : V) (R : Finset V) (v c m N : ℝ) (p : V) :
    tariff o R v c m N p =
      if p ∈ R then if p = o then |m| + rate v c * (1 + |N|) else rate v c else 0 := by
  split
  · split
    · subst p; exact tariff_here ‹_›
    exact tariff_bad ‹_› ‹_›
  exact tariff_off ‹_›

lemma tariff_nonneg : 0 ≤ tariff o R v c m N := by
  classical
  have := rate_pos v c
  intro p; rw [Finsupp.coe_zero, Pi.zero_apply, tariff_rw]; split_ifs <;> positivity

lemma tariff_rate_le (h : p ∈ R) : rate v c ≤ tariff o R v c m N p := by
  by_cases e : p = o
  · subst p; rw [tariff_here h]
    nlinarith [abs_nonneg m, abs_nonneg N, rate_pos v c]
  exact (tariff_bad h e).symm.le

lemma tariff_le : tariff o R v c m N p ≤ |m| + rate v c * (1 + |N|) := by
  classical
  have := rate_pos v c
  rw [tariff_rw]
  split_ifs
  · exact le_rfl
  · nlinarith [abs_nonneg m, abs_nonneg N]
  · positivity

lemma tariff_other_le (h : p ≠ o) : tariff o R v c m N p ≤ rate v c := by
  by_cases e : p ∈ R
  · exact (tariff_bad e h).le
  exact (tariff_off e).le.trans (rate_pos ..).le

lemma tariff_support : (tariff o R v c m N).support ⊆ R :=
  fun _ h => by_contradiction (fun e => Finsupp.mem_support_iff.mp h (tariff_off e))

lemma tariff_mono {R' : Finset V} {v' c' m' N' : ℝ} (h : R ⊆ R')
    (e : rate v c ≤ rate v' c') (l : |m| ≤ |m'|) (n : |N| ≤ |N'|) :
    tariff o R v c m N ≤ tariff o R' v' c' m' N' := by
  intro p
  by_cases r : p ∈ R
  · by_cases eq : p = o
    · subst p; rw [tariff_here r, tariff_here (h r)]
      exact add_le_add l (mul_le_mul e (by linarith) (by positivity) (rate_pos ..).le)
    rw [tariff_bad r eq, tariff_bad (h r) eq]; exact e
  exact (tariff_off r).le.trans (tariff_nonneg p)

lemma tariff_later {N'} (h : |N| ≤ |N'|) :
    tariff o R v c m N ≤ tariff o R v c m N' :=
  tariff_mono le_rfl le_rfl le_rfl h

lemma tariff_costlier {d} (h : c ≤ d) :
    tariff o R v c m N ≤ tariff o R v d m N :=
  tariff_mono le_rfl (rate_mono _ h) le_rfl le_rfl

lemma tariff_append {d k} (h : rate v c + rate v k ≤ rate v d) :
    tariff o R v c m N + tariff o R v k 0 N ≤ tariff o R v d m N := by
  classical
  intro p
  rw [Finsupp.add_apply, tariff_rw, tariff_rw, tariff_rw]
  split_ifs
  · rw [abs_zero,zero_add,add_assoc,← add_mul]
    gcongr
  · exact h
  · simp

lemma tariff_faster {A d : ℝ} (hA : 1 ≤ A) (h : A * rate v c ≤ rate v d) :
    tariff o R v c m (A * N) ≤ tariff o R v d m N := by
  classical
  intro p; rw [tariff_rw, tariff_rw]; split_ifs
  · refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity)))
    rw [mul_comm A (rate v c), mul_assoc, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A)]
    refine mul_le_mul_of_nonneg_left ?_ (rate_pos ..).le
    linarith
  · exact (le_mul_of_one_le_left (rate_pos ..).le hA).trans h
  · exact le_rfl

end

variable {h : V → ℝ} {o : V} {u v m N : I → ℝ} {R : I → Finset V}

lemma small_tariff (hr : SmallSet h u R) (hv : Poly u v) (c : ℝ)
    (hm : Moderate u m) (hn : Moderate u N) :
    SmallPole h u (fun i => tariff o (R i) (v i) c (m i) (N i)) := by
  refine SmallPole.mk (hr.subset (fun _ => tariff_support)) ?_
  have hb := hm.abs.add (((rate_expLin _ c).moderate.mono hv).mul
    ((Moderate.const u 1).add hn.abs))
  refine (hb.comp Sigma.fst).of_le' fun x => ?_
  rw [abs_of_nonneg (tariff_nonneg _)]
  exact tariff_le

end BSD.P4.Rays
namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Classical

/-- Set of places where the cut approximants pay. -/
def reefTwo (x : Ribbon) : Finset (Place ℚ) := insert Place.two x.reef

variable {C : Context} {x y : Ribbon}

lemma reef_subset_reefTwo (x : Ribbon) : x.reef ⊆ x.reefTwo :=
  Finset.subset_insert ..

lemma two_mem_reefTwo (x : Ribbon) : .two ∈ x.reefTwo :=
  Finset.mem_insert_self ..

lemma Valid.infinite_mem_reefTwo (hx : x.Valid C) : .infinite () ∈ x.reefTwo :=
  x.reef_subset_reefTwo hx.infinite_mem_reef

lemma reefTwo_subset (h : x.reef ⊆ y.reef) : x.reefTwo ⊆ y.reefTwo :=
  Finset.insert_subset_insert _ h

lemma Shrink.reefTwo (h : x.Shrink y) (hx : x.Valid C) (hy : y.Valid C) :
    y.reefTwo ⊆ x.reefTwo :=
  reefTwo_subset (h.reef hx hy)

variable {I : Type} {u v : I → ℝ} {X : I → Ribbon}

lemma Geo.reefTwo_height (h : Geo u X) :
    ExpLin u (fun i => placeHeight Place.sizeR (X i).reefTwo) := by
  refine ((ExpLin.const _ (placeHeight Place.sizeR {Place.two})).add h.reef_height).of_le'
    fun i => ?_
  rw [abs_of_nonneg (placeHeight_nonneg ..),reefTwo,← Finset.singleton_union]
  exact placeHeight_union ..

lemma Speed.small_reefTwo (h : Speed C u v X) :
    SmallSet Place.sizeR u (fun i => (X i).reefTwo) :=
  h.toGeo.reefTwo_height.moderate.mono h.poly

end BSD.P4.Ribbon

namespace BSD.P4.Spoke

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2

/-- Maximum physical thickness in root units. -/
def rootmax (w : Spoke) : ℝ := ⨆ z : GQ × ℝ, Real.exp z.2 * w z.1 z.2

variable {w : Spoke}

private lemma cap_rootmax (h : w.Valid) (g : GQ) (t : ℝ) :
    Real.exp t * w g t ≤ Real.exp w.hi * w.seam.skin := by
  have n := w.seam.skin_nonneg
  by_cases m : 0 < w g t
  · refine mul_le_mul (Real.exp_le_exp.mpr (h.times_subset ⟨g,m⟩).2)
      ?_ m.le (Real.exp_nonneg _)
    rw [← h.apply ⟨t,g⟩]
    exact (le_abs_self _).trans (w.seam.abs_le_skin _)
  exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (not_lt.mp m)).trans
    (mul_nonneg (Real.exp_nonneg _) n)

lemma Valid.le_rootmax (h : w.Valid) (g : GQ) (t : ℝ) :
    Real.exp t * w g t ≤ w.rootmax := by
  refine le_ciSup (f := fun z : GQ × ℝ => Real.exp z.2 * w z.1 z.2) ?_ (g,t)
  exact ⟨_,Set.forall_mem_range.mpr (fun _ => cap_rootmax h _ _)⟩

lemma rootmax_le {r : ℝ} (b : ∀ g t, Real.exp t * w g t ≤ r) :
    w.rootmax ≤ r :=
  ciSup_le (fun _ => b _ _)

lemma Valid.rootmax_le_iff (h : w.Valid) {r : ℝ} :
    w.rootmax ≤ r ↔ ∀ g t, Real.exp t * w g t ≤ r :=
  ⟨fun b _ _ => (h.le_rootmax ..).trans b, rootmax_le⟩

lemma Valid.rootmax_nonneg (h : w.Valid) : 0 ≤ w.rootmax :=
  le_trans (mul_nonneg (Real.exp_nonneg _) ((w 1).nonneg 0)) (h.le_rootmax ..)

lemma Ctrl.rootmax {I : Type} {u : I → ℝ} {w : I → Spoke} (h : Ctrl u w) :
    ExpLin u (fun i => (w i).rootmax) :=
  (h.hi.exp.mul h.seam.skin).of_le' fun i => by
    rw [abs_of_nonneg (h.valid i).rootmax_nonneg]
    exact rootmax_le (cap_rootmax (h.valid i))

end BSD.P4.Spoke

namespace BSD.P4.Ribbon.Speed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context}
variable {I J : Type} {X : I → Ribbon} {u v : I → ℝ}
  (hx : Speed C u v X)

include hx in
lemma frame_tame : Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C) :=
  let ⟨_,e,c⟩ := hx.exists_ctrl
  c.frame_tame.mono e

include hx in
lemma wide_tame : Wide.Tame C.tame Place.sizeR u (fun i => (X i).wide C) :=
  hx.frame_tame.obj

include hx in
lemma test (r : J → I) {w} (e : Poly w (fun j => u (r j))) :
    Speed C w (fun j => v (r j)) (fun j => X (r j)) :=
  (hx.comp r).mono e

include hx in
lemma leaves_card_v : ExpLin v (fun i => (X i).leaves.card) :=
  hx.face_card_v.of_le' fun _ => by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact Finset.card_le_card fun _ e => (mem_leaves _ |>.mp e).1

include hx in
lemma basic_ceil : ExpLin v (fun i => ((X i).wide C).ceil) :=
  hx.toGeo.ceil hx.leaves_card_v C

end BSD.P4.Ribbon.Speed

namespace BSD.P4.Rays

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time Ribbon
variable {C : Context}

/-- Extra pole displacement at infinity due to a digit test:
maximum physical thickness times negative-log grid mesh (positive part). -/
def displacement (x : Ribbon) (j : ℝ) (g : Ticks) : ℝ :=
  g.loss * (x.star.spoke j).rootmax

lemma displacement_nonneg {x : Ribbon} (hx : x.Valid C) {j} (hj : j ∈ x.leaves)
    (g : Ticks) : 0 ≤ displacement x j g :=
  mul_nonneg (le_max_right ..) (hx.arithmetic j (x.mem_leaves.mp hj)).rootmax_nonneg

variable {I : Type} {u v j : I → ℝ} {X : I → Ribbon}

lemma moderate_displacement (hx : Speed C u v X) (hj : ∀ i, j i ∈ (X i).leaves)
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss)) :
    Moderate u (fun i => displacement (X i) (j i) (g i)) :=
  mg.mul ((hx.toGeo.spoke hj).rootmax.moderate.mono hx.poly)

end BSD.P4.Rays

end OAI.NumberTheory.BirchSwinnertonDyer
