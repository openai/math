module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed.Dye
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shine
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy

/-! Cheap vertical packets at low frequency. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type}

omit [Full B.R] [Fintype G] in
lemma moment_formula (I : Box L) :
    I.moment = I.band.upper * (I.age * (1-Real.exp (-I.band.len))) := by
  unfold Box.moment FBand.moment FBand.lower FBand.upper FBand.len
  rw [neg_sub,Real.exp_sub]
  field_simp

def broad (I : Box L) (w) := I.age ≤ w

namespace Shirt.Valid

variable (d : s.Valid)

abbrev Penny (U : ∀ I w, (d.clean I w).Cut) :=
  Thrifty broad d.clean U

lemma top_penny : d.Penny (fun _ _ => ⊤) := by
  intro w h ℓ
  refine ⟨h*ℓ/s.g * (w+s.fare ℓ*h), ?_⟩
  rintro I rfl rfl l
  exact (d.clean_price (I.pos.le.trans l)).weaken (by unfold mass Box.mass; exact le_of_eq (by ring))

lemma careful : Careful broad d.clean := fun I w l =>
  Debit.of_mono ⟨_,(d.rational I w).subbundle_map⟩ (Sb.incl_monic _)
    (Y.debit 1 ((mass_small Y I).trans_le l))

lemma packet_aux (i P) {x} (k : x ∈ Set.Ioc (0:ℝ) 1) :
    d.Penny (fun I w => (d.spindle I w i).pkt P x) := by
  intro w h ℓ
  obtain ⟨A,hA⟩ := d.top_penny w h ℓ
  obtain ⟨n,o⟩ := (over_site P).exists
  let F := DyadRoot.cyclo n
  let C := h * (1-Real.exp (-ℓ)) * (1 : Shape).frac i x *
    (w + h*Price.rate F ℓ + ((1-x)*P.height + x*(3+Real.log (1/x))))
  refine ⟨A+C,fun I a b l => ?_⟩
  have cheap := Y.laws.cheap F 1 I w {i} (fun _ => P) (fun _ => x) (by simpa using And.intro o k)
  rw [Jets.rect,Finset.inf_singleton,Jets.rectQuote,Shape.mult_one,one_mul,Finset.prod_singleton,
    Finset.sum_singleton,Shape.one_apply,Rat.cast_one,moment_formula,a,b,mul_assoc,mul_assoc] at cheap
  have t : Bill (Y.bolt.S I w) (Y.pkt 1 I w i P x) (I.band.upper*C) := by
    rw [bill_iff (Y.laws.rational ..)]
    unfold C
    simpa only [mul_assoc] using! cheap
  have v := bill_pre ⟨_,(d.rational I w).subbundle_map⟩ (Y.debit 1 ((mass_small Y I).trans_le l))
    (hA I a b l) t
  rw [top_inf_eq,←mul_add] at v
  exact v

lemma packet (i P x) :
    d.Penny (fun I w => (d.spindle I w i).pkt P x) := by
  rcases le_or_gt x 0 with l|p
  · simp_rw [MDS.bot _ _ l]
    exact Thrifty.bot _ _
  rcases le_or_gt x 1 with l|q
  · exact d.packet_aux i P ⟨p,l⟩
  have h I w : (d.spindle I w i).w ≤ x := by change ((1 : ℚ) : ℝ) ≤ x; simpa using q.le
  simp_rw [MDS.top _ _ (h _ _)]
  exact d.top_penny

end Shirt.Valid

lemma Bobbin.Good.thrift [Fintype ι] {b : Bobbin s ι} (h : b.Good)
    (d : s.Valid) (t : Shirt.Spool Y b.base)
    {U} (u : d.Penny U) :
    Thrifty (b.stave d t).Wide (b.stave d t).S (fun I w => U I (b.base+w)) := by
  intro w z ℓ
  obtain ⟨C,c⟩ := u (b.base+w) z ℓ
  refine ⟨C,fun I a l wide => ?_⟩
  have m := (c I a l (wide.1.trans (le_add_of_nonneg_left h.nn))).move
    (h.enter d I _) ((IsoA.refl _).hom_isIso.monic)
  rwa [Mor.aid_push] at m

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
