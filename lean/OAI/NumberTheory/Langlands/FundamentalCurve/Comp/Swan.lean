module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Penny
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.VertPolish

/-! Split one axis at the distinguished dyadic root 1. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type}
variable (d : s.Valid)

lemma Shirt.Valid.packet_res {I K : Box L} (l : K ≤ I) (w i P x) :
    (s.inc I K w).pull ((d.spindle I w i).pkt P x) =
      (d.spindle K w i).pkt P x := by
  change (s.inc I K w).pull ((s.active I w).incl.pull _) = _
  rw [←Mor.seq_pull,Shirt.inc,pinch_incl (d.res _ l),Mor.seq_pull]
  exact congrArg _ (Y.laws.res 1 w i P x l)

lemma Shirt.Valid.packet_motion (p I) {u w} (l : u ≤ w) (i P x) :
    (s.erase p I u w).push ((d.spindle I w i).pkt P x) ≤
      (d.spindle I u i).pkt P x := by
  change _ ≤ (s.active I u).incl.pull _
  rw [←Mor.push_le_iff,←Mor.seq_push,Shirt.erase,pinch_incl (d.radial p I l),Mor.seq_push]
  exact le_trans (Mor.push_mono _ (Mor.push_le_iff.mpr le_rfl))
    (Y.laws.rad _ _ _ _ _ _ l).le

def OnePt := Site.ofDyad 1

lemma dot_one : Dot OnePt := dot_root _

lemma one_inf : OnePt ≠ Site.infinity := by simp [OnePt, Site.ofDyad]

lemma match_one (p j) : Site.Matched p j OnePt OnePt := by
  have f : Function.IsFixedPt (Site.frob p) OnePt := by simp [Function.IsFixedPt,OnePt, Site.ofDyad,Site.frob]
  exact (f.iterate _).trans (f.iterate _).symm

lemma match_inf (p j) : Site.Matched p j .infinity .infinity :=
  let f : Function.IsFixedPt (Site.frob p) .infinity := rfl
  (f.iterate _).trans (f.iterate _).symm

variable [Fintype ι]

namespace Bobbin

def lyre (x : Set.Icc (0:ℝ) 1) : Stencil (((1 : Shape) 0) : ℝ) Bool where
  pt := Bool.rec OnePt Site.infinity
  inj := by rintro (_|_) (_|_) <;> simp [one_inf,one_inf.symm]
  d := Bool.rec (x : ℝ) (1-x)
  nn := by
    rintro (_|_)
    · exact x.2.1
    · exact sub_nonneg.mpr x.2.2
  sum := by simp

/-- Sector dye splitting off one packet. False = the packet. -/
abbrev swan (b : Bobbin s ι) (t : Shirt.Spool Y b.base) (i : ℕ)
    (x : Set.Icc (0:ℝ) 1) : Reed.Dye (b.stave d t) Bool where
  shade I w := (d.spindle I (b.base+w) i).tiles (lyre x)
  weight := (lyre x).d
  encounter := Eq

namespace Good
variable {b : Bobbin s ι} (h : b.Good) (t : Shirt.Spool Y b.base) (i : ℕ)

variable [ETape.DepthAPI] [B.Regular] [GroupingKit B.R] [∀ v : B.R.Place, v.canSpec.Good]
include h

lemma swan_rules (x : Set.Icc (0:ℝ) 1) :
    (b.swan d t i x).Rules := by
  have dot (j : Bool) : Dot ((lyre x).pt j) := by
    cases j
    · exact dot_one
    · exact dot_inf
  constructor
  · intro I w j
    refine ((d.spindle I _ i).rank ..).trans ?_
    rw [MDS.rel,MDS.clip_eq _ ((lyre x).nn _) ((lyre x).le _),
      show (d.spindle I (b.base+w) i).w = 1 from Rat.cast_one,
      div_one,mul_comm,Sb.rk_top]
    rfl
  · intro j
    have a := h.thrift d t (d.packet i ((lyre x).pt j) ((lyre x).d j))
    exact a
  · intro p I u w j _ _ l
    rw [h.stave_rad d t p I l]
    exact d.packet_motion p I (add_le_add le_rfl l) i _ _
  · intro I K w j l _
    rw [h.stave_res d t w l]
    exact Mor.push_le_iff.mpr (d.packet_res l ..).ge
  · intro p I w x' y k big
    exact h.polished d k big x' y I _ i _ dot
  · intro p j I K w a s z k big c
    refine ⟨z,rfl,h.packet_cross d k big _ _ c _ i (dot z) ?_ _⟩
    cases z
    · exact match_one ..
    · exact match_inf ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
