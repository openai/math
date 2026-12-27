module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Picket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Stick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chord.Slip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Hang.Hang

/-!
# Reading the sensor in local coordinates

The equation in finite frames, before arithmetic identification.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory Module Common P4 Petal Log
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (B : Bead C)
variable (V : Primary) (h : V.obj.DRWeights 0 1) {a : Rect.Caps} (ha : 0 ≤ a)
variable (p : Nat.Primes) (v : Matrix Unit V.obj.ι ℤ)

open Hang

include ha in
lemma square
    {z} (hz : Picket B V h a p v z) :
    ∃ m, Falls B V p m (rain V h p v) ∧
      z ≫ (B.bill double 2 a).toFinite p = (B.bill V 2 a).toFinite p ≫ m := by
  cases B with
  | mk spec axis =>
    obtain ⟨W,sub,i,x,e,data⟩ := hz
    let H : W.Header := ⟨W.b.bounded_finite,x,spec⟩
    have : axis = (H.bead i).x := Subtype.ext e.symm
    subst axis
    obtain ⟨ps,t,hx,hy,r,s,f,hf,rfl⟩ := data
    have k := quill V h v W x spec.hi
    obtain ⟨g,hg⟩ := (k.consistent (solid H V) (solid H double) p).exists
    exact ⟨hat H i p g, stick V h p v H i g hg,
      hang H i p ha k r s f g hf hg⟩

variable {ι : Type} [Fintype ι]

include ha in
public lemma route
    {z} (hz : Picket B V h a p v z)
    (b : Basis ι ℚ_[p] (V.tangent p))
    (d : ι → V.dR p) (hd : ∀ i, V.tan p (d i) = b i) :
    z ≫ (B.bill double 2 a).toFinite p ≫ dir B p =
      ∑ i, (B.bill V 2 a).toFinite p ≫ low B V p ≫ (B.jetJ V p).row (b.coord i) ≫
        B.liftS.finite p ≫ ink B p (rain V h p v (d i)) := by
  obtain ⟨m,hm,e⟩ := square B V h ha p v hz
  rw [← Category.assoc, e, Category.assoc, petals B V p hm b d hd,
    Preadditive.comp_sum]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
