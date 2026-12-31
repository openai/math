module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Split

/-!
# Fresh sale layout

Choose Z, A so insertion factors for (X↪X′↩Z→Y′↩Y) are
positive tests with shared leading marker. At a small strictly
positive width increment q. Needs only one drawer.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Finset Filter LatticeModifications.Supply

/-- Internal layout. -/
structure Lot where
  Z : Tokens
  A : Tokens

namespace Lot
variable (t : Lot)

/-- Other insertion factor (from Z). -/
def W (X : Tokens) : Tokens := t.A ∪ X

/-- Insertion factor for X or Y. -/
def T : Tokens := t.W t.Z

/-- X′ or Y′. -/
def lift (X : Tokens) : Tokens := X ∪ t.T

/-- Local condition for arrows X ↪ X′ ← Z. -/
structure Ready (X : Tokens) : Prop where
  disjT : Disjoint X t.T
  disjW : Disjoint t.Z (t.W X)
  okT : 0 ≤ t.T.width
  okW : 0 ≤ (t.W X).width

lemma lift_eq (X : Tokens) : t.lift X = t.Z ∪ t.W X := by
  unfold lift T W
  ac_rfl

lemma Ready.left {t : Lot} {X : Tokens} (h : t.Ready X) : X.width ≤ (t.lift X).width := by
  rw [lift,Tokens.width_union h.disjT]; exact le_add_of_nonneg_right h.okT

lemma Ready.right {t : Lot} {X : Tokens} (h : t.Ready X) :
    t.Z.width ≤ (t.lift X).width := by
  rw [lift_eq, Tokens.width_union h.disjW]; exact le_add_of_nonneg_right h.okW

/-- Annual freshness; C may be a designated cell. -/
structure Fresh (F : Face) (K : Kit) (C : Tokens) (m : Marker) (z q : Col → ℚ) : Prop where
  sub : t.T ⊆ C
  fits : t.T.Fits F
  regular : t.T.Regular
  apart : Disjoint t.A t.Z
  markA : K.Marked t.A m
  markT : K.Marked t.T m
  valid : m.For F
  widthZ : t.Z.width = z
  widthA : t.A.width = q-z
  nonneg : 0 ≤ q

lemma Asub : t.A ⊆ t.T := subset_union_left
lemma Zsub : t.Z ⊆ t.T := subset_union_right

variable {t} {F : Face} {K : Kit} {C X : Tokens} {m : Marker} {z q : Col → ℚ}

lemma Fresh.widthT (h : t.Fresh F K C m z q) : t.T.width = q := by
  rw [T,W, Tokens.width_union h.apart,h.widthA,h.widthZ, sub_add_cancel]

lemma Fresh.markW (h : t.Fresh F K C m z q) (d : K.Before X C) :
    K.Marked (t.W X) m :=
  h.markA.union (d.mono (Subset.refl _) (h.markT.subset.trans h.sub))

lemma Fresh.disjA (h : t.Fresh F K C m z q) (d : K.Before X C) :
    Disjoint t.A X :=
  d.disjoint.symm.mono_left (t.Asub.trans h.sub)

lemma Fresh.ready (h : t.Fresh F K C m z q) (d : K.Before X C)
    (le : z ≤ X.width) : t.Ready X := by
  refine ⟨d.disjoint.mono_right h.sub, ?_, ?_, ?_⟩
  · exact disjoint_union_right.mpr ⟨h.apart.symm,d.disjoint.symm.mono_left (t.Zsub.trans h.sub)⟩
  · rw [h.widthT]; exact h.nonneg
  · rw [W, Tokens.width_union (h.disjA d), h.widthA]
    exact (le_trans h.nonneg <| (sub_add_cancel q z).symm.le.trans
      (add_le_add (le_refl _) le))
end Lot

/-- Reservation in a cell. -/
def reserve (F : Face) (l : Lane) (b j : ℕ) (z q : Col → ℚ) : Lot :=
  ⟨draw l b j F z 0, draw l b j F (q-z) (2*l.n) ∪ (l.marker F b j).word⟩

section yearly

variable {I : Type} {u : UFrame I} {F : Face} {K : I → Kit}
  {l : I → Lane} {b j : I → ℕ} {r : I → Set ℕ}
  {z q : I → Col → ℚ}

lemma fresh_reserve (g : Growing u l) (d : Drawer u K F l r b j)
    (w : Wallet u F l z) (v : Wallet u F l (fun i => q i-z i))
    (hq : ∀ᶠ i in u.f, 0 ≤ q i) :
    ∀ᶠ i in u.f, (reserve F (l i) (b i) (j i) (z i) (q i)).Fresh F (K i)
      ((l i).cell (b i) (j i)) ((l i).marker F (b i) (j i)) (z i) (q i) := by
  filter_upwards [d.lane, (d.marker g).2,w.current,w.grid,w.bound,v.current,v.grid,v.bound,hq]
    with i hi hm wz gz bz wa ga ba qi
  let m := (l i).marker F (b i) (j i)
  let t := reserve F (l i) (b i) (j i) (z i) (q i)
  let B := draw (l i) (b i) (j i) F (q i-z i) (2*(l i).n)
  have mf : m.For F := Lane.marker_for ..
  obtain ⟨zm,zf,zu,zw⟩ := draw_spec (b := b i) (j := j i) hi.2 wz gz bz (Nat.zero_le _)
  obtain ⟨bm,bf,bu,bw⟩ := draw_spec (b := b i) (j := j i) hi.2 wa ga ba le_rfl
  have x : (K i).Before B m.word := Lane.unmarked_before bm bu _ F 0
  have y : (K i).Before t.Z m.word := Lane.unmarked_before zm zu _ F 0
  have dis : Disjoint t.A t.Z := disjoint_union_left.mpr
    ⟨(draw_disjoint bz).symm, y.disjoint.symm⟩
  refine ⟨union_subset (union_subset bm hm) zm,(bf.union mf.2.2).union zf,
    (bu.regular.union mf.regular).union zu.regular,
    dis,x.marked,x.marked.union y,mf,zw,?_,qi⟩
  change (B ∪ m.word).width = _
  rw [Tokens.width_union x.disjoint, Marker.width, add_zero]
  exact bw

/-- Shape and currency of the sale vertices and increments, per endpoint X
(and similarly for Y). Final sale uses p=0; construction approaches via
arbitrarily small positive p. -/
structure Funded (u : UFrame I) (F : Face) (K : I → Kit) (r : I → Set ℕ)
    (t : I → Lot) (m : I → Marker) (X : I → Tokens) (z x p : Col → ℚ) : Prop where
  ready : ∀ᶠ i in u.f, (t i).Ready (X i)
  valid : ∀ᶠ i in u.f, (m i).For F
  markT : ∀ᶠ i in u.f, (K i).Marked (t i).T (m i)
  markW : ∀ᶠ i in u.f, (K i).Marked ((t i).W (X i)) (m i)
  usageT : Usage u K F r (fun i => (t i).T)
  usageW : Usage u K F r (fun i => (t i).W (X i))
  widthZ : HasWidth u F (fun i => (t i).Z) z
  widthT : HasWidth u F (fun i => (t i).T) p
  widthW : HasWidth u F (fun i => (t i).W (X i)) (p-z+x)

section
variable {t : I → Lot} {m : I → Marker} {X : I → Tokens}
  {z₀ x p : Col → ℚ}

lemma Funded.usageZ (h : Funded u F K r t m X z₀ x p) :
    Usage u K F r (fun i => (t i).Z) :=
  h.usageT.mono (Eventually.of_forall (fun i => (t i).Zsub))

lemma funded (d : Drawer u K F l r b j) (sz : F.supports z₀)
    (qp : Approaches u F q p)
    (fresh : ∀ᶠ i in u.f, (t i).Fresh F (K i) ((l i).cell (b i) (j i)) (m i) z₀ (q i))
    (before : ∀ᶠ i in u.f, (K i).Before (X i) ((l i).cell (b i) (j i)))
    (xu : Usage u K F r X) (xw : HasWidth u F X x) (zx : z₀ ≤ x) :
    Funded u F K r t m X z₀ x p := by
  have ot := d.usage (fresh.mono fun _ f => f.sub) (fresh.mono fun _ f => f.fits)
    (fresh.mono fun _ f => f.regular)
  have oa := ot.mono (Eventually.of_forall fun i => (t i).Asub)
  refine ⟨?_,fresh.mono (fun _ f => f.valid),fresh.mono (fun _ f => f.markT),?_,ot, oa.union xu,
    (Approaches.const sz).congr (fresh.mono fun _ f => f.widthZ.symm),
    qp.congr (fresh.mono fun _ f => f.widthT.symm),?_⟩
  · filter_upwards [fresh,before,xw.le] with _ f h l
    exact f.ready h (zx.trans l)
  · filter_upwards [fresh,before] with _ f h
    exact f.markW h
  · have qa : Approaches u F (fun i => q i-z₀) (p-z₀) := by
      simp only [sub_eq_add_neg]
      exact qp.add (.const sz.neg)
    exact (qa.congr (fresh.mono fun _ f => f.widthA.symm)).union xw
      ((fresh.and before).mono fun _ h => h.1.disjA h.2)
end

end yearly
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
