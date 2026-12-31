module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Gather

/-!
# Catalyst splicing

Between two offers, insert a catalyst that correlates their labels by the
identity connector, or approximately so. Bounds via two steps in either order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Splice

open CategoryTheory.Langlands

variable {I : Type} {C : Ac.{0}} [Tensor C] {H : Type}
variable {L : Label I} (x y : Offer C H L)

/-- Through the middle catalyst wire, controlling agreement. -/
abbrev Thread (L : Label I) (U : I → C) :=
  ∀ i, L i → L i → Mor (U i) (U i)

open Classical in
/-- Identity thread. -/
def diag (L : Label I) (U : I → C) : Thread L U :=
  fun _ l k => if k = l then aid _ else 0

abbrev triple (A U B : Rack I C H) := (A.pair U).pair B
abbrev src (U) := triple x.src U y.src
abbrev tgt (U) := triple x.tgt U y.tgt

variable {U : I → C}

/-- Contraction over both labels. -/
abbrev join (a : Thread L U) (i) :=
  ∑ᶠ l, ∑ᶠ k, ((x.run i l ⊗ₐ a i l k) ⊗ₐ y.run i k)

lemma join_congr {a b : Thread L U} {i} (e : ∀ l k, a i l k = b i l k) :
    join x y a i = join x y b i := by
  unfold join; simp only [e]

lemma join_add (a b : Thread L U) (i) :
    join x y (a+b) i = join x y a i + join x y b i := by
  let := Fintype.ofFinite (L i)
  unfold join
  simp only [Pi.add_apply, tMap_add, add_tMap, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

lemma join_finsum {J : Type} [Finite J] (a : J → Thread L U) (i) :
    join x y (fun i l k => ∑ᶠ j, a j i l k) i = ∑ᶠ j, join x y (a j) i := by
  unfold join
  conv_rhs => rw [flip_finsum]
  refine finsum_congr fun l => ?_
  simp only [tMap_finsum, finsum_tMap]
  exact flip_finsum _

lemma join_diag (U : I → C) (i) :
    join x y (diag L U) i = ∑ᶠ l, ((x.run i l ▷ₐ U i) ⊗ₐ y.run i l) := by
  refine finsum_congr fun l => ?_
  rw [finsum_eq_single _ l]
  · simp [diag]
  · intro k hk
    simp [diag,hk]

variable [QLinear C] [Zero H] {w : World I C H}

private def turn {A U B : Rack I C H} (a : w.Valid A) (u : w.Valid U) (b : w.Valid B) :
    Link w (triple A U B) (U.pair (A.pair B)) :=
  ((Link.braid a u).tensor (.refl b)).trans (.assoc u a b)

private lemma turn_nat {A U B A' B' : Rack I C H} (a : w.Valid A) (u : w.Valid U)
    (b : w.Valid B) (a' : w.Valid A') (b' : w.Valid B')
    {i} (f : Mor (A.obj i) (A'.obj i)) (g : Mor (B.obj i) (B'.obj i)) :
    ((f ▷ₐ U.obj i) ⊗ₐ g) ≫ₐ (turn a' u b').map i =
      (turn a u b).map i ≫ₐ U.obj i ◁ₐ (f ⊗ₐ g) := by
  change _ ≫ₐ (tBraid ..).hom ▷ₐ B'.obj i ≫ₐ (tAssoc ..).hom =
    ((tBraid ..).hom ▷ₐ B.obj i ≫ₐ (tAssoc ..).hom) ≫ₐ _
  rw [← Mor.seq_assoc, ← tMap_seq, tBraid_nat, Mor.seq_aid,
    Mor.seq_assoc ((tBraid (A.obj i) _).hom ▷ₐ B.obj i),
    ← tAssoc_nat, ← Mor.seq_assoc, ← tMap_seq, Mor.aid_seq]

lemma call_diag {U : Rack I C H} (u : w.Valid U)
    (s : w.Safe (x.pair y).src (x.pair y).tgt (x.pair y).total)
    (k : w.Safe (src x y U) (tgt x y U) (join x y (diag _ _))) (z) :
    w.b.call (src x y U) (tgt x y U) (join x y (diag _ _)) z =
      w.mass U * w.b.call (x.pair y).src (x.pair y).tgt (x.pair y).total z := by
  rw [← w.spectator_left u s]
  refine congrFun (Link.call_eq (turn s.src.fst u s.src.snd) (turn s.tgt.fst u s.tgt.snd)
    k ((safe_id u).tensor s) (.of_forall fun i => ?_)) z
  rw [join_diag,Mor.finsum_seq,Offer.total,tMap_finsum,Mor.seq_finsum]
  exact finsum_congr fun _ => turn_nat ..

/-! ## Two steps -/

abbrev Step (L : Label I) (U V : I → C) :=
  ∀ i, L i → Mor (U i) (V i)

abbrev xy {V} (a : Step L U V) (b : Step L V U) : Thread L U :=
  fun i l k => a i l ≫ₐ b i k

abbrev yx {V} (a : Step L V U) (b : Step L U V) : Thread L U :=
  fun i l k => b i k ≫ₐ a i l

abbrev runX {V} (a : Step L U V) (i) :=
  ∑ᶠ l, x.run i l ⊗ₐ a i l

abbrev runY {V} (b : Step L U V) (i) :=
  ∑ᶠ k, b i k ⊗ₐ y.run i k

private abbrev liftY {V} (b : Step L U V) (A : I → C) (i) :=
  ∑ᶠ k, (A i ◁ₐ b i k) ⊗ₐ y.run i k

variable {x y}

abbrev TabX (w : World I C H) (x : Offer C H L) (U V : Rack I C H) (a) :=
  Tab w (x.src.pair U) (x.tgt.pair V) (runX x a)

abbrev TabY (w : World I C H) (y : Offer C H L) (U V : Rack I C H) (b) :=
  Tab w (U.pair y.src) (V.pair y.tgt) (runY y b)

abbrev Bill (w : World I C H) (x y : Offer C H L) (U : Rack I C H) (c) :=
  Tab w (src x y U) (tgt x y U) (join x y c)

variable {D E : Rack I C H} {z v r s : ℝ}

private lemma tab_liftY {b} (h : TabY w y D E b z r) {A} (a : w.Valid A) :
    Tab w (triple A D y.src) (triple A E y.tgt) (liftY y b A.obj) z (w.mass A * r) := by
  refine (((h.wl a).pre (.assoc a h.safe.src.fst h.safe.src.snd)).post
    (Link.assoc a h.safe.tgt.fst h.safe.tgt.snd).symm).eq (.of_forall fun i => ?_)
  change ((tAssoc ..).hom ≫ₐ A.obj i ◁ₐ runY y b i) ≫ₐ (tAssoc ..).inv = _
  rw [runY,tMap_finsum,Mor.seq_finsum,Mor.finsum_seq]
  refine finsum_congr fun k => ?_
  rw [← tAssoc_nat,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]

lemma bill_xy {a b}
    (h : TabX w x D E a z r) (k : TabY w y E D b v s) :
    Bill w x y D (xy a b) (z+v) (w.mass y.src*r + w.mass x.tgt*s) := by
  refine ((h.wr k.safe.src.snd).seq (tab_liftY k h.safe.tgt.fst)).eq (.of_forall fun i => ?_)
  rw [runX,liftY,finsum_tMap,Mor.finsum_seq]
  refine finsum_congr fun l => ?_
  rw [Mor.seq_finsum]
  refine finsum_congr fun m => ?_
  rw [← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq]

lemma bill_yx {a b}
    (h : TabX w x E D a z r) (k : TabY w y D E b v s) :
    Bill w x y D (yx a b) (z+v) (w.mass x.src*s + w.mass y.tgt*r) := by
  rw [add_comm z]
  refine ((tab_liftY k h.safe.src.fst).seq (h.wr k.safe.tgt.snd)).eq (.of_forall fun i => ?_)
  rw [runX,liftY,finsum_tMap,Mor.seq_finsum]
  refine finsum_congr fun l => ?_
  rw [Mor.finsum_seq]
  refine finsum_congr fun m => ?_
  rw [← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq]

end Splice

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
