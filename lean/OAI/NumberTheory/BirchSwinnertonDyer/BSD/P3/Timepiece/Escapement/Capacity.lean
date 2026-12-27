module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Urn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Venation.Ridge


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
open Ramp Set
open scoped Classical
variable {p : Nat.Primes} {f g : Prof p} {a r : ℝ}

namespace Venation
namespace Chart
variable {c : Chart p} {s t : Set c.G}

/-- Cut to a set of labels. -/
def piece (s : Set c.G) (f : Prof p) : Prof p :=
  f * ⟨_, c.lc.comp (fun i => if i ∈ s then (1 : ℝ) else 0)⟩

lemma piece_apply (s : Set c.G) (f : Prof p) (x : inert p) :
    piece s f x = if c.label x ∈ s then f x else 0 := by
  change f x * (if _ then 1 else 0) = _
  split <;> simp

lemma reads.onPiece (h : c.reads f) (nn : 0 ≤ f) (s : Set c.G) :
    On s (piece s f) where
  nn x := by
    change 0 ≤ piece s f x
    rw [piece_apply]
    exact ite_nonneg (nn x) le_rfl
  read x y e := by rw [piece_apply, piece_apply, h _ _ e, e]
  supp x n := by
    by_contra nm
    exact n (by rw [piece_apply, _root_.ite_eq_right nm])

lemma On.onPiece (h : On s f) (t : Set c.G) : On t (piece t f) :=
  h.read.onPiece h.nn t

lemma On.divide (h : On s f) (t : Set c.G) :
    f = Chart.piece t f + Chart.piece (s \ t) f := by
  ext x
  by_cases m : c.label x ∈ t
  · simp [piece_apply, m]
  by_cases z : f x = 0
  · simp [piece_apply, z]
  · simp [piece_apply, m, h.supp x z]

/-- At a singleton the second is proportional to the first (unless
the first is zero, when all scores are free). -/
lemma single (h : s.Subsingleton) (hf : On s f) (hg : On s g) (k : ℝ) :
    (urn p).Gain f g k (k * wd g) := by
  by_cases n : ∃ x, f x ≠ 0
  swap
  · push Not at n
    exact .free hf.nn hg.nn (show wd f = 0 by rw [show f = 0 from DFunLike.ext _ _ n, map_zero])
  obtain ⟨x, hx⟩ := n
  let u := g x / f x
  have e : g = u • f := by
    ext y
    change g y = u * f y
    by_cases hy : c.label y ∈ s
    · have e := h hy (hf.supp x hx)
      rw [hg.read _ _ e, hf.read _ _ e]
      exact (div_mul_cancel₀ _ hx).symm
    · have ef : f y = 0 := by_contra fun n => hy (hf.supp _ n)
      have eg : g y = 0 := by_contra fun n => hy (hg.supp _ n)
      rw [ef, eg, mul_zero]
  rw [e]
  exact .proportional hf.nn k (show 0 ≤ u from div_nonneg (hg.nn x) (hf.nn x))

/-- Gain within one cluster. -/
lemma Cluster.gain {K : ℝ} (h : Cluster s K) (hK : 1 ≤ K) (hf : On s f) (hg : On s g) :
    (urn p).Gain f g K (K * wd g) := by
  have wf : WellFounded ((· < ·) : Set c.G → _ → Prop) := wellFounded_lt
  induction s using wf.induction generalizing f g K with | _ s ih =>
  by_cases hn : s.Nontrivial
  swap
  · exact single (not_nontrivial_iff.mp hn) hf hg _
  -- Split at k(u) ≥ K, then lower the weight.
  obtain ⟨u, le, j, t, left, right, split⟩ := h.divide hn
  refine .down ?_ (zero_le_one.trans hK) le
  -- At the split weight, add the gains along g on each side,
  -- then merge the two f's by saturation.
  have localGain (y) (ys : y ⊂ s) :=
    ih y ys (j.subset ys.1).cluster (hK.trans le) (hf.onPiece y) (hg.onPiece y)
  rw [hf.divide t, hg.divide t, map_add, mul_add]
  exact .merge (split.spring (hf.onPiece _) (hf.onPiece _))
    ((localGain _ left).add (split.gain (hf.onPiece _) (hg.onPiece _) le_rfl))
    ((split.symm.gain (hf.onPiece _) (hg.onPiece _) le_rfl).add (localGain _ right))

/-!
## A whole tier
-/

def cosetRelation (c : Chart p) (r : ℝ) : Setoid c.G :=
  ⟨Near r, .mk Near.refl Near.symm Near.trans⟩

abbrev Coset (c : Chart p) (r : ℝ) := Quotient (cosetRelation c r)

variable {i j : c.Coset r}

def labels (i : c.Coset r) : Set c.G := {l | Quotient.mk _ l = i}

lemma out_mem (i : c.Coset r) : i.out ∈ labels i := i.out_eq

lemma club_labels (i : c.Coset r) : Club (labels i) r := by
  intro l hl m hm
  exact Quotient.exact (Eq.trans hl (Eq.symm hm))

lemma split_labels (ne : i ≠ j) :
    Split (labels i) (labels j) (fork i.out j.out) ∧ fork i.out j.out < r := by
  refine split_at_fork (club_labels i) (club_labels j) (out_mem i) (out_mem j) (fun h => ?_)
  exact ne (Eq.trans (Eq.symm i.out_eq) ((Quotient.sound h).trans j.out_eq))

/-- Truncated similarity. -/
def price (i j : c.Coset r) : ℝ :=
  if i = j then c.k r else c.k (fork i.out j.out)

lemma sum_piece [Fintype (c.Coset r)] (f : Prof p) :
    ∑ i : c.Coset r, piece (labels i) f = f := by
  ext x
  refine (map_sum (LocallyConstant.evalRingHom x) _ _).trans ?_
  change ∑ i : c.Coset r, piece (labels i) f x = _
  rw [Finset.sum_eq_single (Quotient.mk _ (c.label x))]
  · simp [piece_apply, labels]
  · intro i _ ne
    rw [piece_apply, _root_.ite_eq_right (show c.label x ∉ labels i from ne.symm)]
  · simp

lemma label_gain (hr : 0 ≤ r) (hf : On (labels i) f) (hg : On (labels j) g) :
    (urn p).Gain f g (c.k r) (price i j * wd g) := by
  unfold price
  split
  · subst j
    exact (club_labels i).cluster.gain (c.k_lower hr) hf hg
  · rename_i ne
    obtain ⟨h, lt⟩ := split_labels ne
    exact h.gain hf hg lt.le

lemma label_cable (ne : i ≠ j) (hf : On (labels i) f) (hg : On (labels j) g) :
    (urn p).Cable f g (c.k r) (price i j * wd g) := by
  obtain ⟨h, lt⟩ := split_labels ne
  rw [price, _root_.ite_eq_right ne]
  exact h.cable hf hg lt.le

/-- Truncated potential sees only the mass totals on the cosets.
The diagonal, too, is at its truncated similarity. -/
lemma reads.clipped_eq [Fintype (c.Coset r)] {x : inert p}
    (hg : c.reads g) (nn : 0 ≤ g) (hx : c.label x ∈ labels i) :
    clipped r x g = ∑ j, price i j * wd (piece (labels j) g) := by
  conv_lhs => rw [← sum_piece (c := c) (r := r) g, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold price
  split
  · subst j
    exact (hg.onPiece nn _).cost (club_labels i _ hx)
  · rename_i ne
    obtain ⟨h, lt⟩ := split_labels ne
    exact h.cost hx (hg.onPiece nn _) lt.le

end Chart

open Chart

lemma test_over (hr : 0 ≤ r) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ x, clipped r x g + a ≤ clipped r x f) :
    (urn p).Over f g a := by
  obtain ⟨c, h₁, h₂⟩ := exists_reads f g
  let := Fintype.ofFinite (c.Coset r)
  rw [← sum_piece (c := c) (r := r) g]
  refine .coalition (k := fun _ => c.k r) (b := fun i j => price i j * wd (piece (labels j) g))
    { first := fun _ _ => (h₂.onPiece hg _).nn
      second := hf
      angle := fun _ _ => c.k_lower hr
      cable := fun _ _ _ _ n => label_cable n (h₂.onPiece hg _) (h₂.onPiece hg _)
      gain := fun i hi => ?_ }
  -- Add the gains from all the parts of f on coset i of g.
  have found : (urn p).Gain (piece (labels i) g) f (c.k r)
      (∑ j, price i j * wd (piece (labels j) f)) := by
    nth_rw 1 [← sum_piece (c := c) (r := r) f]
    exact Market.Gain.sum (h₂.onPiece hg _).nn _ (fun _ _ =>
      label_gain hr (h₂.onPiece hg _) (h₁.onPiece hf _))
  refine found.anti ?_
  -- Enough to pay for all the neighboring lags and the width a.
  obtain ⟨x, hx⟩ := c.onto i.out
  have m : c.label x ∈ labels i := hx.symm ▸ out_mem i
  rw [← h₁.clipped_eq hf m]
  refine le_trans ?_ (h x)
  rw [add_assoc, add_comm a, h₂.clipped_eq hg m, ← Finset.add_sum_erase _ _ hi,
    show price i i = c.k r by simp [price]]
  exact le_rfl

/-- Apply the potential test: the coarsened profile plus a surcharge
of constant density suffices to clear width `a`. -/
lemma supplement (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (h : avg r g ≤ f) :
    (urn p).Over (f + LocallyConstant.const _ (a / (r + 1))) g a := by
  have hr' : 0 < r + 1 := by linarith
  refine test_over hr (add_nonneg ((avg_nonneg r hg).trans h)
    (fun _ => div_nonneg ha hr'.le)) hg (fun z => ?_)
  rw [map_add, clipped_const hr, mul_div_cancel₀ _ hr'.ne', ← clipped_avg r z g]
  exact add_le_add_left (clipped_mono r z h) _

end Venation

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : WSys C} {d : ℝ} {I : Prof p → W.Ink}

/-- The capacity estimate, using a common supplement in both ideals. -/
public theorem Ramp.WSys.License.capacity (h : W.License d (urn p) I)
    {r : ℝ} (hr : 0 ≤ r) {f g : Prof p} (hf : 0 ≤ f) (hg : 0 ≤ g) (R : Quad) :
    dist (I f R) (I g R) ≤ d * (R.x.w * wd |avg r (f - g)| + 2 * R.x.w^2 / (r + 1)) := by
  let P := avg r f ⊔ avg r g
  let S := P + LocallyConstant.const _ (R.x.w / (r + 1))
  refine (dist_triangle _ (I S R) _).trans ?_
  rw [dist_comm (I f R)]
  refine (add_le_add
    (h.dist_le (Venation.supplement hr R.x.w_nonneg hf le_sup_left) R le_rfl)
    (h.dist_le (Venation.supplement hr R.x.w_nonneg hg le_sup_right) R le_rfl)).trans ?_
  change d * R.x.w * (wd S - wd f) + d * R.x.w * (wd S - wd g) ≤ _
  have e : |avg r (f - g)| = (P - avg r f) + (P - avg r g) := by
    rw [map_sub]
    ext z
    change |avg r f z - avg r g z| =
      (max (avg r f z) (avg r g z) - _) + (max (avg r f z) (avg r g z) - _)
    rcases le_total (avg r f z) (avg r g z) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring
  rw [e]
  simp only [S, map_add, map_sub, wd_avg, wd_const]
  exact le_of_eq (by ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
