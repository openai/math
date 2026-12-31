module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadBasic

/-!
# A lower price certificate

To get a lower bound for the cost of a fresh pad accompanied by offers:

* tax its intercepts (can also drop some offers);
* pay for a last set of offers, the upgraded centers;
* use independence at upgraded centers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator

variable {p : ℕ} [Fact p.Prime] {N J L M : Type} [Finite L] [Finite M]
variable {c : LocalScene p N}

/-- Lower half of a robust price bound. -/
structure Lower (c : LocalScene p N) (P : Probe c.D.data L) (K A : Kit c.s p N L) (lo : ℝ) : Prop where
  bounds : ∀ {M : Type} [Finite M] (g : M → L)
    {H : Kit c.s p N M} (_ : H.Good) (_ : (K.pull g).Sub H)
    (_ : (K.pull g).Apart H (A.pull g))
    {T : Stamp c.s p N M} (_ : T.Legal H.osc),
    (total c (P.pull g) H T).shift lo ≤ total c (P.pull g) (H.union (A.pull g)) T

variable {bg : Probe c.D.data L} {K A : Kit c.s p N L} {x y z : ℝ}

lemma Lower.bounded (h : Lower c bg K A x) (g : Bounded c bg K A y z) :
    Bounded c bg K A x z where
  source := g.source
  target := g.target
  sub := g.sub
  bounds f _ hg hs ha _ ht := ⟨h.bounds f hg hs ha ht, (g.bounds f hg hs ha ht).2⟩

lemma Lower.mono (h : Lower c bg K A x) (hy : y ≤ x) : Lower c bg K A y where
  bounds f _ hg hs ha _ ht :=
    le_trans (Probe.shift_mono le_rfl (by exact_mod_cast hy)) (h.bounds f hg hs ha ht)

lemma Lower.at_source (h : Lower c bg K A x) (hk : K.Good) (hs : K.Sub A)
    {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    (total c bg K T).shift x ≤ total c bg A T := by
  simpa [hs.union_left] using h.bounds id hk (by simp) (by simp) ht

lemma Bounded.lower (h : Bounded c bg K A x y) : Lower c bg K A x where
  bounds f _ hg hs ha _ ht := (h.bounds f hg hs ha ht).1

lemma Lower.stock (h : Lower c bg K A x) {R : Kit c.s p N L}
    (e : A.osc = R.osc) (i : A.stock ⊆ R.stock) : Lower c bg K R x := by
  cases A; cases R; cases e
  constructor
  intro _ _ f _ hg hs ha _ ht
  exact (h.bounds f hg hs ha ht).trans
    (total_mono rfl (Set.union_subset_union Set.Subset.rfl (Set.image_mono i)))

lemma Lower.deduct {S} (h : Lower c bg K (A.add S) x) (hc : Charge c bg A S y)
    (hk : K.Sub A) : Lower c bg K A (x-y) := by
  constructor
  intro _ _ f H hg hs ha T ht
  have hu := h.bounds f hg hs ha ht
  rw [Kit.pull_add,Kit.union_add] at hu
  have k := ha.compat hs (hk.pull f)
  have hg' := hg.union (hc.good.pull f) k
  have hu' := hu.trans (hc.bound f hg' k.sub_union_right
    (Kit.sub_union_left.legal_stamp hg hg' ht))
  rw [sub_eq_add_neg,EReal.coe_add, ← Probe.shift_shift,Probe.shift_le_iff, EReal.coe_neg,neg_neg]
  exact hu'

namespace Pad

variable [Finite J]

/-- Offer-wise tax comparison. -/
def Taxes (c : LocalScene p N) (P : Pad J) (x : ℝ)
    (S S' : Set (Offer c.s p N L)) : Prop :=
  ∀ a ∈ S', ∃ b, {a with score := b} ∈ S ∧ P.Rescore c x a b

variable {S S' : Set (Offer c.s p N L)} {P : Pad J}

omit [Finite L] [Finite M] in
lemma Taxes.pull (h : P.Taxes c x S S') (g : M → L) :
    P.Taxes c x ((fun a => a.pull g) '' S) ((fun a => a.pull g) '' S') := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hr⟩ := h a ha
  exact ⟨b,⟨_,hb,rfl⟩, (hr : Filter.Eventually _ _).mono fun _ h l => h (g l)⟩

omit [Finite L] [Finite M] in
private lemma over_sub {H : Kit c.s p N M} (g : M → L)
    (hs : (K.pull g).Sub H) (hf : P.Fresh H) :
    ((P.over c K).pull g).Sub (P.over c H) := by
  rw [pull_over]
  exact (hs.trans (sub_over ..)).union hf.sub_over

variable [LawAt c]

lemma lower_tax
    (hp : P.Good) (hk : K.Good) (hf : P.Fresh K)
    (hs : (P.over c K).Legal S)
    (hs' : ((P.tax x).over c K).Legal S')
    (htax : P.Taxes c x S S')
    (h : Lower c bg K (((P.tax x).over c K).add S') y) :
    Lower c bg K ((P.over c K).add S) y := by
  constructor
  intro _ _ g H hg hsub ha T ht
  have ha₀ : (K.pull g).Apart H (P.over c (K.pull g)) := by rw [← pull_over]; exact ha
  have hf₀ := (hf.pull g).extend ha₀.symm
  apply (h.bounds g hg hsub ha ht).trans
  simp only [Kit.pull_add,pull_over,Kit.union_add,union_over _ hsub]
  unfold total
  gcongr _ * ?_
  exact LawAt.tax_le (c := c) P hp H hg hf₀ x
    ((hs.pull g).extend (over_sub g hsub hf₀) ((hp.over hk hf).pull g) (hp.over hg hf₀))
    ((hs'.pull g).extend (over_sub g hsub (hf₀.tax x))
      (((hp.tax x).over hk hf).pull g) ((hp.tax x).over hg hf₀))
    (htax.pull g) ht

end Pad

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
