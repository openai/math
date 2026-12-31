module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Salvage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tender
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Octave

/-! Transport costs at a fixed width. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {X Y : B.R.Bundle}


variable {Z : B.R.Bundle} {f : Mor X.gen Y.gen}
variable {p : Nat.Primes} {w : ℝ}

omit [Venue B] in
lemma send_twin (h : X.Budget Y f ((B.prime p).twist w)) (Z) :
    (X.tensor Z).Budget (Y.tensor Z) (f ▷ₐ _) ((B.prime p).twist w) := by
  simpa only [add_zero] using h.tensor Z.integral_aid.budget

lemma bill_prime (h : X.Budget Y f ((B.prime p).twist w)) (m : f.Monic)
    {x c} (b : Bill X x c) :
    Net Y w (f.push x) c := by
  apply (b.via h m).weaken
  rw [Cable.kept m,Place.deg_twist,Venue.weight]; linarith

lemma gain_prime (h : X.Budget Y f ((B.prime p).twist (-w))) (m : f.Monic)
    (d : Debit Y) {a} (l : a ≤ w) :
    ScaleRate X a := by
  intro x r
  have t := bill_prime h m (bill r)
  have k := (d.nn _).trans t.bound
  rw [Cable.kept m] at k
  linarith only [k,mul_le_mul_of_nonneg_right l (rk_nonneg x)]

namespace Cable
variable {L : ℝ} (t : Cable B L) (I : Box L)

lemma lean (n : Z.Neutral) (k : t.mass I ≤ w) :
    Debit ((t.S I w).tensor Z) :=
  .of_mono (((t.S I w).integral_map ..).tensor Z.integral_aid)
    ((t.inject I k).tensor ((IsoA.refl _).hom_monic))
    (((t.neutral ((t.mass_pos I).le.trans k)).tensor n).nonpos)

lemma keelRate (n : Z.Neutral) (k : t.mass I ≤ w) {a}
    (l : a ≤ I.lowerDepth t.p (w-t.mass I)) :
    ScaleRate ((t.S I w).tensor Z) a :=
  have d := t.law.damped I t.hp (t.mass_pos I).le k
  gain_prime (send_twin d.down Z) (d.iso.monic.tensor ((IsoA.refl _).hom_monic))
    (t.lean I n le_rfl) l

end Cable

lemma up_twin {u} (d : Damped X Y f p u w) {g} (e : f ≫ₐ g = aid _)
    {x c} (b : Bill (Y.tensor Z) x c) :
    Net (X.tensor Z) w ((g ▷ₐ _).push x) c := by
  obtain ⟨i,l,r,k⟩ := d.up
  have eq : g = i := by
    calc g = i ≫ₐ (f ≫ₐ g) := by rw [←Mor.seq_assoc,r,Mor.aid_seq]
         _ = _ := by rw [e,Mor.seq_aid]
  subst g
  have m : i.IsIso := ⟨_,r,l⟩
  exact bill_prime (send_twin k Z) (m.monic.tensor ((IsoA.refl _).hom_monic)) b

lemma net_weaken {x c} (h : Net X w x c) {a e b} (l : w ≤ a+e) (p : 0 ≤ e)
    (k : c+e*X.rank ≤ b) :
    Net X a x b :=
  h.weaken (by
    have m : rk x ≤ X.rank := (rk_mono le_top).trans (Sb.rk_top _).le
    linear_combination k + e*m + mul_le_mul_of_nonneg_right l (rk_nonneg x))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
