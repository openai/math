module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Staff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-! Band subdivision, including through reduction at every split prime. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {s : Shirt Y G}
  {ι : Type} [Fintype ι]

structure Rows (I : Box L) where
  parts : Finset (FBand L)
  law : FBand.Partition parts I.band.lo I.band.hi

namespace Rows
variable {I : Box L} (r : Rows I)

abbrev index := (r.parts : Type)

def box (i : r.index) := I.withBand i

lemma sub (i) : r.box i ≤ I := ⟨r.law.bound i.property, le_rfl⟩

lemma mass : I.mass = ∑ i, (r.box i).mass := by
  simp only [box,Box.mass,Box.withBand_band,Box.withBand_age,←Finset.mul_sum]
  exact congrArg (I.age * ·) ((Finset.sum_attach r.parts FBand.len).trans r.law.sum_len).symm

omit [Venue B] in
lemma sizes (Y : Yard B L) (w) :
    (Y.bolt.S I w).rank = ∑ i, (Y.bolt.S (r.box i) w).rank := by
  simp only [(Y.valid 1).rankS, r.mass, Finset.mul_sum]

variable [ETape.StructureAPI]

lemma generic (Y : Yard B L) (w) :
    Plumb (fun i => Y.bolt.resG I (r.box i) w) := by
  apply plumb_gmix _ _ (r.sizes Y w)
  refine mix_top fun Z l => ?_
  exact ((Y.valid 1).structured.resG_subdivide w r.law).1.ge.trans
    (Finset.sup_le fun j hj => l ⟨j,hj⟩)

lemma at_place (Y : Yard B L) (w) (a : Span B) (ab : a.a ≤ a.b) :
    Plumb (fun i => a.red.map (Y.bolt.res I (r.box i) w)) := by
  apply plumb_smix _ _ _ (r.sizes Y w)
  refine mix_top fun Z l => ?_
  exact ((Y.valid 1).structured.resR_subdivide w r.law a.r ab).1.ge.trans
    (Finset.sup_le fun j hj => l ⟨j,hj⟩)

end Rows


namespace Bobbin.Pod
variable {b : Bobbin s ι} {p q : Nat.Primes} (z : b.Pod p q)
  {I K : Box L}


lemma square (w) (h : K ≤ I) :
    z.tape.resG I K w ≫ₐ (s.active I _).incl =
      (s.active K _).incl ≫ₐ Y.bolt.resG I K _ := by
  rw [z.inc w h]
  exact pinch_incl (z.d.res _ h)

lemma slip (w) (h : K ≤ I) (a : Span B) (p : a.r ∈ s.split) :
    a.red.map (z.tape.res I K w) ≫ₐ b.slip z.d a.r a.a a.b I _ =
      b.slip z.d a.r a.a a.b K _ ≫ₐ a.red.map (Y.bolt.res I K _) := by
  have u {A U : B.R.Bundle} (f : Mor A.obj U.obj) :
      (B.prime a.r).Printable A U (A.map U f) :=
    Bundle.Integral.printable _ ⟨_,rfl⟩
  have l := congrArg (a.place.printMap a.a a.b (z.tape.S K w) _) (z.square w h)
  have f := @u (z.tape.S K w) (z.tape.S I w) (z.tape.res I K w)
  let t := b.base+w
  have g := @u (Y.bolt.S K t) (Y.bolt.S I t) (Y.bolt.res I K t)
  erw [Place.print_seq _ _ f (z.good.printable z.d p I t),
       Place.print_seq _ _ (z.good.printable z.d p K t) g,
       Place.print_map,Place.print_map] at l
  exact l

lemma staff [ETape.StructureAPI] (r : Rows I) : Cable.Staff z.tape I r.box where
  sub := r.sub
  mass := by rw [Reed.mass,r.mass,Finset.sum_div]; rfl
  plumb {w} _ := (r.generic Y (b.base+w)).subsystem _ _
    (fun i => z.square w (r.sub i)) (Cable.kept (Sb.incl_monic _)) (fun _ => Cable.kept (Sb.incl_monic _))
  split a {w} p ab _ := (r.at_place Y (b.base+w) a ab).subsystem _ _
    (fun i => z.slip w (r.sub i) a p)
    (B.R.deg_push_of_monic (z.good.slip_monic z.d p _ _ _ _)) (fun _ => B.R.deg_push_of_monic (z.good.slip_monic z.d p _ _ _ _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
