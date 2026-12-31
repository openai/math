module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.SatArrow

/-! The translated slot at split primes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

section
variable {R : Arith} {v : R.Place} {A : R.Bundle} {X : A.Cut}

lemma printable_incl (v : R.Place) (x : A.Rational X) :
    v.Printable x.subbundle A X.incl :=
  Bundle.Integral.printable _ ⟨_,x.subbundle_map⟩

lemma incl_monic_red (v : R.Place) (x : A.Rational X) (a b) :
    (v.printMap a b x.subbundle A X.incl).Monic := by
  rw [←x.subbundle_map,Place.print_map]
  exact ((A.sat X).satMono_incl x.quotBundle.isBundle).reduce_monic ..

end

namespace Bobbin

variable (b : Bobbin s ι) (d : s.Valid) (p : Nat.Primes) (x y : ℝ)

def slip (I w) :=
  (B.prime p).printMap x y (b.fabric d I w) (Y.bolt.S I w) (s.active I w).incl

def cross (I K w) :
    Mor (B.P.reduce p x y (b.fabric d K w).obj) (B.P.reduce p x y (b.fabric d I w).obj) :=
  Classical.epsilon (fun f =>
    f ≫ₐ b.slip d p x y I w = b.slip d p x y K w ≫ₐ Y.bolt.cross p I K w x y)

end Bobbin

namespace Bobbin.Good
variable {b : Bobbin s ι} (h : b.Good) (d : s.Valid) {p} (a : p ∈ s.split) (x y : ℝ)
include h d a


lemma mirror (I w) :
    (B.prime p).Mirror (b.fabric d I w) (d.clean I w) (.refl _) := by
  have c : (B.prime p).Coprime (B.prime s.ray.r) :=
    Y.places.coprime (Set.mem_univ _) (Set.mem_univ _) (d.away a)
  exact ⟨(h.exit d I w).printable (c.twist_away (mul_nonneg I.band.upper_pos.le
    (mul_nonneg (by norm_num) h.nn))).split, (h.enter d I w).printable _⟩

lemma printable (I w) :
    (B.prime p).Printable (b.fabric d I w) (Y.bolt.S I w) (s.active I w).incl := by
  have k : (B.prime p).Printable (d.clean I w) _ (s.active I w).incl :=
    printable_incl _ (d.rational I w)
  simpa using (h.mirror d a I w).hom.seq k

lemma slip_monic (I w) : (b.slip d p x y I w).Monic := by
  let r := h.mirror d a I w
  have k : (B.prime p).Printable (d.clean I w) _ (s.active I w).incl :=
    printable_incl _ (d.rational I w)
  have e := Place.print_seq x y r.hom k
  simp at e
  rw [slip,e]
  exact (r.printIso x y).hom_isIso.monic.seq (incl_monic_red _ (d.rational I w) x y)


lemma slip_sp (I w) (U) :
    (b.slip d p x y I w).push (B.P.sp p x y (b.fabric d I w) U) =
    B.P.sp p x y (Y.bolt.S I w) ((s.active I w).incl.push U) := by
  have := Y.places.spec (Set.mem_univ p)
  exact (B.P.spec p).print_sp_monic x y (h.printable d a I w)
    (h.slip_monic d a x y I w) _

lemma slip_range (I w) :
    (b.slip d p x y I w).range = B.P.sp p x y _ (s.active I w) := by
  have := Y.places.spec (Set.mem_univ p)
  have k := h.slip_sp d a x y I w ⊤
  unfold PrimePlaces.sp at k
  simpa using k

variable {x y}

lemma crossing {j I K} (c : Cross p j I K x y) (w) :
    b.cross d p x y I K w ≫ₐ b.slip d p x y I w =
      b.slip d p x y K w ≫ₐ Y.bolt.cross p I K w x y := by
  obtain ⟨f,e⟩ := (h.slip_monic d a x y I w).exists_lift
    (b.slip d p x y K w ≫ₐ Y.bolt.cross p I K w x y)
    (by
      rw [Mor.range_seq,h.slip_range d a,h.slip_range d a]
      exact Mor.sends_iff_push.mp (d.crossing w a c))
  unfold cross
  exact Classical.epsilon_spec (p := fun g =>
    g ≫ₐ b.slip d p x y I w = b.slip d p x y K w ≫ₐ Y.bolt.cross p I K w x y) ⟨_,e⟩


end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
