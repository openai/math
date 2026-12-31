module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Center

/-!
# Moving the ends of the seam — bookkeeping

The one-slot transition statements going into the final extrapolation.
Here we lift the transition conditions from slots to their product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

variable {D : ProbeData} {X : Type} [Finite X]

/-- An anchor in a swatch. -/
structure Cuts (anchor swatch : Probe D X) (cost : ℝ) : Prop where
  lower : anchor ≤ swatch
  upper : swatch ≤ anchor.shift cost

/-- Transition estimates in both directions, for given sample and
alphabet, together with unmeasured-end estimates. `ref` is the sense
of "reference subtraction" for the middle pattern; `err` and `cost`
are respectively a motion error and bound on stripping overhead. -/
structure Dance (g : Show)
    (ply : ℝ → ℝ → Probe D X)
    (top : ℝ → Probe D X)
    (high low : ℝ → Probe D X)
    (bottom above : Probe D X) (ref err cost : ℝ) : Prop where
  same : ∀ t, 0 < t → top t = high t
  left : ∃ r : ℝ, (ply g.z g.z * high g.z).price = r ∧
    ply g.z g.z ≤ (low g.z).shift ↑(r - g.z * ref)
  right : ∃ r : ℝ, (ply 1 g.κ * high 1).price = r ∧
    low 1 ≤ (ply 1 g.κ).shift ↑(ref - r + err)
  lower : Cuts bottom (ply 1 g.κ) cost
  upper : Cuts above (high 1) cost

lemma Cuts.mono {x y : Probe D X} {c d} (h : Cuts x y c) (le : c ≤ d) : Cuts x y d :=
  ⟨h.lower, h.upper.trans (Probe.shift_mono le_rfl (EReal.coe_le_coe le))⟩

namespace Dance

lemma mono {g pl t a b} {x y : Probe D X} {r e e' c c'}
    (h : Dance g pl t a b x y r e c) (he : e ≤ e') (hc : c ≤ c') :
    Dance g pl t a b x y r e' c' := by
  refine ⟨h.same, h.left, ?_, h.lower.mono hc, h.upper.mono hc⟩
  obtain ⟨u, hu, hle⟩ := h.right
  refine ⟨u, hu, hle.trans (Probe.shift_mono le_rfl ?_)⟩
  exact EReal.coe_le_coe (by gcongr)

open Line

section
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (g : Show) (x : Story) (s : ℕ) (B : Samples N) (a : Apt N)
variable (p : Nat.Primes) (j : B.sample p)

def Slot (i : x.Slot s) :=
  Dance g
    (fun u v => slot x s B a (-(v * g.H s)) u v i p j)
    (fun u => slot x s B a 0 u 0 i p j)
    (fun u => high x s B a i u p j)
    (fun u => low g x s B a i u p j)
    (B.record (0, -g.h s) id p j) (B.record 0 id p j)

def Seam :=
  Dance g
    (fun u v => sheet B a x s (-(v * g.H s)) u v p j)
    (fun u => sheet B a x s 0 u 0 p j)
    (fun u => top x s B a u p j)
    (fun u => swatch g x s B a u p j)
    (B.record (0, -g.h s) id p j) (B.record 0 id p j)

end

variable {N : Type}
variable {g : Show} {x : Story} {s : ℕ} {B : Samples N} {a : Apt N}
variable {p : Nat.Primes} {j : B.sample p}

section

variable {f t : ∀ i : x.Slot s, B.Pack (x.lab i)} {r : x.Slot s → ℝ}

lemma collect_ref (h : ∀ i, (f i p j * t i p j).price = r i) :
    (collect x s B f p j * collect x s B t p j).price = ↑(∑ᶠ i, r i) := by
  simpa only [← Pi.mul_apply, ← collect_mul, collect_price, ereal_coe_finsum]
    using finsum_congr h

lemma collect_cuts {z : Book N} (h : ∀ i, Cuts (B.record z id p j) (f i p j) (r i)) :
    Cuts (B.record z id p j) (collect x s B f p j) (∑ᶠ i, r i) := by
  rw [← collect_record]
  constructor
  · have := collect_le_shift (f := fun _ => B.record z id) (f' := f)
      (p := p) (j := j) (c := fun _ => 0) (fun i => by simpa using (h i).lower)
    simpa using this
  · exact collect_le_shift fun i => (h i).upper

end

variable [VerticalSystem] [Nontrivial N]
variable {ref err cost : x.Slot s → ℝ}

lemma collect_seam (h : ∀ i, Slot g x s B a p j i (ref i) (err i) (cost i)) :
    Seam g x s B a p j (∑ᶠ i, ref i) (∑ᶠ i, err i) (∑ᶠ i, cost i) := by
  let := Fintype.ofFinite (x.Slot s)
  simp only [Seam, top, swatch, sheet_eq]
  constructor
  · exact fun t ht => collect_congr _ _ fun i => (h i).same t ht
  · choose r hr hle using fun i => (h i).left
    refine ⟨_, collect_ref hr, ?_⟩
    rw [mul_finsum]
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib,
      ← finsum_eq_sum_of_fintype]
    exact collect_le_shift hle

  · choose r hr hle using fun i => (h i).right
    refine ⟨_, collect_ref hr, ?_⟩
    simp only [finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [← finsum_eq_sum_of_fintype]
    exact collect_le_shift hle
  · exact collect_cuts fun i => (h i).lower
  · exact collect_cuts fun i => (h i).upper

end Dance

/-! ## Applying dance estimates -/

variable {N : Type} {g : Show} {s : ℕ} {B : Samples N}
variable {p : Nat.Primes} {j : B.sample p}

section

def stitch (w : Probe D (X × X)) (x y : Probe D X) :=
  w * x.pull Prod.fst * y.pull Prod.snd

lemma seam_eq (w : B.Pack (X × X)) (x y) :
    seam w x y p j = stitch (w p j) (x p j) (y p j) := rfl

lemma stitch_le {w w' : Probe D (X × X)} {x x' : Probe D X} {b c}
    (hw : w ≤ w'.shift b) (hx : x ≤ x'.shift c) (y) :
    stitch w x y ≤ (stitch w' x' y).shift (b+c) := by
  rw [stitch, stitch, ← Probe.shift_mul]
  refine mul_le_mul_left (Probe.le_shift_mul hw ?_) _
  rw [← Probe.pull_shift]
  exact Probe.pull_mono _ hx

variable {w : Wire B X} {M : PF.Market B} {C K : ℝ}

private lemma stripped_eq :
    w.stripped (g.h s) 0 p j = stitch (w.short p j)
      (B.record (0, -g.h s) id p j) (B.record 0 id p j) := by
  unfold Wire.stripped stitch Samples.record Samples.score
  simp only [Pi.mul_apply, Scene.pull_score]
  rfl

lemma stitch_tip (hw : w.Valid M g s C) (hp : p ∈ g.E)
    {x y : Probe (B.loc p j).D.data X}
    (hx : Cuts (B.record (0, -g.h s) id p j) x (K * scale s ^ 2))
    (hy : Cuts (B.record 0 id p j) y (K * scale s ^ 2))
    {c : ℝ} (hc : (stitch (w.short p j) x y).price ≤ c) (f : X → ℝ) :
    (stitch (w.short p j) x y * tag B g s f p j).price ≤
      ((c + extraCost g s C (2*K) f : ℝ) : EReal) := by
  apply hw.tipped hp _ _ hc
  · rw [stripped_eq, stitch, stitch]
    gcongr
    · exact hx.lower
    · exact hy.lower
  · rw [stripped_eq, stitch, stitch, mul_assoc (2 : ℝ), two_mul, EReal.coe_add,
      mul_assoc, mul_assoc, ← Probe.mul_shift]
    refine mul_le_mul_right (Probe.le_shift_mul ?_ ?_) _
    · rw [← Probe.pull_shift]; exact Probe.pull_mono _ hx.upper
    · rw [← Probe.pull_shift]; exact Probe.pull_mono _ hy.upper

end

lemma sub_coe {x y : EReal} {z : ℝ} : x - z ≤ y ↔ x ≤ y + z :=
  EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

lemma le_sub_coe {x y : EReal} {z : ℝ} : x ≤ y - z ↔ x + z ≤ y :=
  EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

variable [VerticalSystem] [Nontrivial N] {x : Story} {a : Apt N}
variable {w : Wire B (x.Word s)} {M : PF.Market B} {C K ref err cost : ℝ}

open Line

lemma keep_bound (h : Dance.Seam g x s B a p j ref err cost)
    {τ : ℝ} (hl : τ ≤ left a w g p j) :
    ((τ + g.z * (ref + w.base) : ℝ) : EReal) ≤
      ((line g x s a w.support g.z *
        requests g x s B a (boxMap x s) g.z) p j).price := by
  obtain ⟨r, hr, hle⟩ := h.left
  rw [left, diff, seam_eq, h.same g.z g.zpos, hr, le_sub_coe,
    le_sub_coe] at hl
  have hw : w.support g.z p j ≤ (w.support g.z p j).shift 0 := by simp
  have hs := hl.trans (Probe.price_mono (stitch_le hw hle _))
  rw [zero_add, Probe.price_shift, ← sub_coe,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub] at hs
  rw [keep, Samples.vert, Scene.price_vert, seam_eq]
  convert hs using 2
  ring

lemma take_bound (h : Dance.Seam g x s B a p j ref err (K * scale s ^ 2))
    (hw : w.Valid M g s C) (hp : p ∈ g.E)
    {f : ℝ} (hr : right a w g p j ≤ f) :
    ((line g x s a w.long 1 * requests g x s B a (boxMap x s) 1) p j).price ≤
      ((f + (ref + w.base + err) : ℝ) : EReal) ∧
    ∀ u : x.Word s → ℝ, ((line g x s a w.long 1 * B.score 0 (Prod.fst : x.Word s × x.Word s → _) u *
      requests g x s B a (boxMap x s) 1) p j).price ≤
      ((f + (ref + w.base + err) + extraCost g s C (2*K) u : ℝ) : EReal) := by
  obtain ⟨r, he, hle⟩ := h.right
  rw [right, diff, seam_eq, h.same 1 zero_lt_one, he, sub_coe, sub_coe,
    ← EReal.coe_add, ← EReal.coe_add] at hr
  constructor
  · rw [Line.keep, Samples.vert, Scene.price_vert, seam_eq]
    apply (Probe.price_mono (stitch_le (hw.shorten p hp j) hle _)).trans
    rw [Probe.price_shift]
    apply (add_le_add_left hr _).trans
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact (by ring : _ = _).le
  intro u
  rw [Line.take, Samples.vert, Scene.price_vert, Pi.mul_apply, Pi.mul_apply, seam_eq]
  apply (Probe.price_mono
    (mul_le_mul_left (stitch_le (hw.shorten p hp j) hle _) _)).trans

  rw [Probe.shift_mul, Probe.price_shift]
  apply (add_le_add_left (stitch_tip hw hp h.lower h.upper hr _) _).trans
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact (by ring : _ = _).le

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
