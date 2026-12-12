module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Blocks
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Pricing a tagged family

* Lower bound for equal-priced payloads: the common price plus the
  price of the tag. This is the uniform-probability instance of `CopyLaw`.
* Upper bound on a union via some member of a partition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K S B X I : Type} [Field K] [Finite B] [Finite X]

lemma tagObj_eq_stamp [Fintype I] (b : B → S) (L : Layout S X) (t : I → X → K) :
    tagObj b L t = (stamp L t b).obj := by
  unfold stamp tagObj
  congr 2
  funext z
  simp [tag, finsum_eq_sum_of_fintype]

variable [Nonempty B] [Finite I]

/-- If each branch is nonzero of price `r`, the tagged tensor costs at
least `r` plus the price of an independent diagonal on `b`. -/
lemma tag_lower [PriceCorrespondence] (copy : CopyLaw) [Nonempty I]
    (p : Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (r : ℝ) (hne : ∀ i, (Raw.of L (t i)).obj ≠ 0)
    (he : ∀ i, p (Raw.of L (t i)).obj = r) :
    p.width b * bits I + r ≤ p (tagObj b L t) := by
  let := Fintype.ofFinite I
  let M := Layout.shared b I
  let d i : (B → I) → K := fun z => if z = fun _ => i then 1 else 0
  let u i := tmul (t i) (d i)
  have hd (i) : (Raw.of M (d i)).obj ≠ 0 :=
    Raw.obj_ne.mpr fun h =>
      one_ne_zero ((show d i (fun _ => i) = 1 from ite_eq_left rfl).symm.trans (congrFun h _))
  have hu (i) : u i ≠ 0 :=
    (Raw.obj_ne (r := (Raw.of L (t i)).prod (Raw.of M (d i)))).mp
      (mul_ne_zero (hne i) (hd i))
  have cost (i) : p (Raw.of (L.prod M) (u i)).obj = r := by
    have hd0 : p (Raw.of M (d i)).obj = 0 :=
      p.pure_cost _ (Layout.pure_eq M.local_id (M.local_const _ _))
    change p ((Raw.of L (t i)).obj * (Raw.of M (d i)).obj) = _
    rw [p.mul (hne i) (hd i), hd0, he, add_zero]
  have atTag (i : I) (z) (hz : u i z ≠ 0) : z.2 = fun _ => i := by
    by_contra h
    exact hz (by simp [u, d, h])
  have read (c) : Reads (L.prod M) u (b c) := by
    intro i j x y hx hy h
    have := h.2 c rfl
    rwa [atTag _ _ hx, atTag _ _ hy] at this
  rw [tagObj_eq_stamp]
  let w := (Fintype.card I : ℝ)⁻¹
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have avg (x : ℝ) : ∑ _i : I, w * x = x := by simp [w, hc]
  let q : Rates K S := ⟨_, PriceCorrespondence.rates p⟩
  have h : p.width b * (-(∑ _i : I, w * Real.logb 2 w)) +
      ∑ i, w * p (Raw.of (L.prod M) (u i)).obj ≤ p (stamp L t b).obj :=
    (copy q (L.prod M) u b read).2 (fun _ => w) (fun _ => inv_nonneg.mpr (by positivity))
      (fun i _ => hu i) (by simpa using avg 1)
  simp only [cost, avg] at h
  simpa [w, bits, Nat.card_eq_fintype_card, Real.logb_inv] using h

/-- Keep a high-price part of a partition of the tag values, losing at most width
times the log number of parts. The tag alphabet in the conclusion is the part itself. -/
lemma tag_partition {F D : Type} [Finite F] [Nonempty F] [Finite D] [Nonempty D]
    (p : Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (f : I → F) (sites : D → S)
    (hs : (L.prod (Layout.shared b I)).supp ⊆ Set.range sites)
    (hne : tagObj b L t ≠ 0) :
    ∃ a : F,
      tagObj b L (fun i : {i // f i = a} => t i) ≠ 0 ∧
      p (tagObj b L t) ≤
        p (tagObj b L (fun i : {i // f i = a} => t i)) + p.width sites * bits F := by
  let := Fintype.ofFinite F
  let u (a : F) := tag B (fun i => if f i = a then t i else 0)
  let c := Classical.arbitrary B
  have h : tag B t = ∑ a, u a := by
    funext (x, r)
    simp only [u, Finset.sum_apply, tag_formula _ _ _ c]
    split
    · simp [ite_apply]
    · simp
  unfold tagObj at hne ⊢
  rw [h] at hne ⊢
  obtain ⟨a, nz, ha⟩ := p.sum_hit _ _ _ hs hne
  -- The a-tag part pads locally to the summand `u a`.
  let Ia := {i // f i = a}
  let e (z : X × (B → Ia)) : X × (B → I) := (z.1, fun c => z.2 c)
  have he : (L.prod (Layout.shared b Ia)).Local (L.prod (Layout.shared b I)) e :=
    fun _ _ _ h => ⟨h.1, fun _ h' => congrArg Subtype.val (h.2 _ h')⟩
  have inj : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst X (B → I)) h)
      (funext fun c => Subtype.ext (congrFun (congrArg Prod.snd h) c))
  have on (z) : u a (e z) = tag B (fun i : Ia => t i) z := by
    rcases z with ⟨x, r⟩
    simp only [u, e, tag_formula _ _ _ c, Subtype.val_inj, (r c).property, ite_true]
  have off : ∀ z ∉ Set.range e, u a z = 0 := by
    rintro ⟨x, r⟩ hr
    rw [show u a _ = _ from tag_formula _ x r c]
    split
    · next h =>
        split
        · next h' =>
            exact (hr ⟨(x, fun _ => ⟨r c, h'⟩), Prod.ext rfl (funext h).symm⟩).elim
        · rfl
    · rfl
  have res := (tensorClass_eq.mp (tensorClass_embed he inj on off)).1
  exact ⟨a, res.ne nz, ha.trans (by gcongr; exact p.res res)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
