module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Rate
public import Mathlib.Data.Setoid.Basic

/-!
# Labels, slack, information
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

/-- Varying finite index set along the clock. -/
structure Label (I : Type) where
  el : I → Type
  fin : ∀ i, Finite (el i)

attribute [instance] Label.fin

variable {I : Type}

instance : CoeFun (Label I) (fun _ => I → Type) := ⟨Label.el⟩

abbrev Label.prod (L K : Label I) : Label I where
  el i := L i × K i
  fin _ := inferInstance

scoped infixr:35 " ×ₗ " => Label.prod

abbrev Label.one : Label I where
  el _ := Unit
  fin _ := inferInstance

variable {L K M : Label I}

abbrev Label.Arr (L K : Label I) := ∀ i, L i → K i

abbrev Label.card (L : Label I) (i : I) : ℝ := Nat.card (L i)

/-- Size at most exponential with specified (inclusive) limiting rate. -/
structure Small (t : Timer I) (L : Label I) (a : ℝ) : Prop where
  bound : ExpLE t L.card a
  nonneg : 0 ≤ a

def Slack (t : Timer I) (L : Label I) (a : ℝ) : Prop :=
  ∃ b < a, Small t L b

def Modest (t : Timer I) (L : Label I) : Prop :=
  ∃ a, Small t L a

variable {t : Timer I} {a b : ℝ}

lemma Small.mono (h : Small t L a) (hab : a ≤ b) : Small t L b :=
  ⟨h.bound.mono hab,h.nonneg.trans hab⟩

lemma Small.prod (h : Small t L a) (k : Small t K b) :
    Small t (L ×ₗ K) (a+b) := by
  refine ⟨(h.bound.mul_plain k.bound).congr (.of_forall fun i => ?_),add_nonneg h.nonneg k.nonneg⟩
  exact ((congrArg Nat.cast (Nat.card_prod (L i) (K i))).trans (Nat.cast_mul ..)).symm

lemma Small.of_le (h : Small t L a) (k : ∀ᶠ i in t.fl, Nat.card (K i) ≤ Nat.card (L i)) :
    Small t K a :=
  ⟨h.bound.of_le (.of_forall fun _ => Nat.cast_nonneg _) (k.mono fun _ => Nat.cast_le.mpr),h.nonneg⟩

lemma small_one (t : Timer I) : Small t .one 0 := by
  refine ⟨(size_one t).expBound.congr (.of_forall fun _ => ?_),le_rfl⟩
  exact (by simp : (1 : ℝ) = Nat.card Unit)

lemma Small.slack (h : Small t L a) (hab : a < b) : Slack t L b :=
  ⟨a,hab,h⟩

lemma Slack.mono (h : Slack t L a) (hab : a ≤ b) : Slack t L b :=
  let ⟨_,hc,k⟩ := h
  k.slack (hc.trans_le hab)

lemma Slack.shrink (h : Slack t L a) : ∃ b < a, Slack t L b :=
  let ⟨_,hc,k⟩ := h
  let ⟨b,hb,hba⟩ := exists_between hc
  ⟨b,hba,k.slack hb⟩

lemma Slack.small (h : Slack t L a) : Small t L a :=
  let ⟨_,hc,k⟩ := h
  k.mono hc.le

lemma Slack.pos (h : Slack t L a) : 0 < a :=
  let ⟨_,hc,k⟩ := h
  k.nonneg.trans_lt hc

lemma Slack.by_small (h : Slack t L a) (k : Small t K b) :
    Slack t (L ×ₗ K) (a+b) :=
  let ⟨_,hc,l⟩ := h
  (l.prod k).slack (by gcongr)

lemma Slack.prod (h : Slack t L a) (k : Slack t K b) :
    Slack t (L ×ₗ K) (a+b) :=
  h.by_small k.small

lemma Small.modest (h : Small t L a) : Modest t L :=
  ⟨_,h⟩

lemma Modest.prod (h : Modest t L) (k : Modest t K) : Modest t (L ×ₗ K) :=
  let ⟨_,h⟩ := h
  let ⟨_,k⟩ := k
  (h.prod k).modest

/-! ## Information -/

/-- Equivalence relation per stage. Order: smaller = more information. -/
abbrev Info (L : Label I) := ∀ i, Setoid (L i)

namespace Info

def quotient (p : Info L) : Label I where
  el i := Quotient (p i)
  fin _ := inferInstance

abbrev read (p : Info L) : L.Arr p.quotient :=
  fun i => Quotient.mk (p i)

lemma read_eq (p : Info L) {i} {x y : L i} :
    p.read i x = p.read i y ↔ (p i).r x y :=
  ⟨Quotient.exact,Quotient.sound⟩

abbrev pull (p : Info L) (f : K.Arr L) : Info K :=
  fun i => Setoid.comap (f i) (p i)

abbrev ker (f : L.Arr K) : Info L :=
  fun i => Setoid.ker (f i)

lemma small_of_encoding (p : Info L) (f : L.Arr K)
    (hf : ker f ≤ p) (h : Small t K a) :
    Small t p.quotient a := by
  refine h.of_le (.of_forall fun i => ?_)
  change Nat.card (Quotient (p i)) ≤ _
  apply Nat.card_le_card_of_injective (fun x => f i x.out)
  intro x y e
  have g := @Quotient.sound _ _ x.out y.out (hf i e)
  simpa only [Quotient.out_eq] using g

lemma small (p : Info L) (h : Small t L a) : Small t p.quotient a := by
  apply p.small_of_encoding (fun _ => id) _ h
  intro i x y he
  cases he
  exact (p i).refl _

lemma modest (p : Info L) (h : Modest t L) : Modest t p.quotient :=
  let ⟨_,h⟩ := h
  (p.small h).modest

lemma small_top (t : Timer I) (L) : Small t (⊤ : Info L).quotient 0 :=
  small_of_encoding _ (fun _ _ => ()) le_top (small_one t)

end Info

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
