module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track.TrackReal

/-!
# Loop contraction on the dial

Create upward paths by the cup. Rotate across the return path,
obtaining two dials, one spun and one not. The contraction uses
the cut on their diagonal. Its normalization will imply multiplicity
one via a local deformation from the spinning to a constant dial.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open CategoryTheory AG Space LatticeModifications Step

namespace Dial

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

/-- Cup maker. -/
def opener : Retrace p k d.U d.A := outward ..

/-- Contract by cap after rotating the cup. -/
def closer : Retrace p k d.B d.U := d.t.retrace d.t.next _ _

/-- Downward path in the order used for closing. -/
def lead : d.W ⟶ chain p k d.B :=
  d.t.next.liftPath d.endpt (toPt _ ≫ latSpace.stdHom ..) (fun x => (d.ends x).rev)

@[reassoc (attr := simp)]
lemma lead_src : d.lead ≫ chain.src .. = d.endpt := rfl

@[reassoc (attr := simp)]
lemma lead_tgt : d.lead ≫ chain.tgt .. = toPt _ ≫ latSpace.stdHom .. := rfl

@[reassoc (attr := simp)]
lemma lead_back : d.lead ≫ d.closer.back = d.path :=
  d.t.rev.chain_ext (by rw [Category.assoc, d.closer.src, lead_tgt, d.pathPB.w])
    (by rw [Category.assoc, d.closer.tgt, lead_src]; rfl)

lemma lead_spin :
    d.spin ≫ d.lead = d.path ≫ d.opener.back ≫ chain.F _ _ 1 θ d.A := by
  apply d.t.next.chain_ext
  · simp only [Category.assoc, lead_src, chain.F_src,
      (reassoc_of% d.opener.src)]
    rfl
  · simp only [Category.assoc, lead_tgt, chain.F_tgt,
      (reassoc_of% d.opener.tgt)]
    rw [← Category.assoc d.path, d.pathPB.w]
    exact Space.hom_ext fun _ _ => (latSpace.F_std 1 θ).symm

/-- Glue the two halves of the loop. -/
def sectors : d.W ×ₛ d.W ⟶ chain p k (d.B ++ d.U) :=
  chain.append (prod.fst ≫ d.lead) (prod.snd ≫ d.path)
    (by rw [Category.assoc, Category.assoc, lead_tgt, d.pathPB.w]; rfl)

@[reassoc (attr := simp)]
lemma sectors_left : d.sectors ≫ chain.left .. = prod.fst ≫ d.lead :=
  chain.append_left ..

@[reassoc (attr := simp)]
lemma sectors_right : d.sectors ≫ chain.right .. = prod.snd ≫ d.path :=
  chain.append_right ..

open Diag

lemma sectors_diagonal : diagonal _ ≫ d.sectors = d.lead ≫ d.closer.loop :=
  chain.append_ext (by simp; rfl) (by simp; rfl)

lemma sectorsPB :
    IsPullback d.sectors prod.fst (chain.left p k d.B d.U) d.lead := by
  apply IsPullback.of_right _ d.sectors_left (chain.isPullback ..).flip
  rw [sectors_right, lead_tgt]
  exact (prod.isPullback ..).flip.paste_horiz d.pathPB

lemma diagPB :
    IsPullback d.lead (diagonal _) d.closer.loop d.sectors := by
  apply IsPullback.of_bot _ d.sectors_diagonal.symm d.sectorsPB
  rw [Retrace.loop_left]
  exact .id_vert _

variable [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E]

/-- Orientation class of the dial space. -/
def omegaDial : Op (toPt d.W) := (chain.orient ..).base d.pathPB

/-- Contracting two dials. -/
def diagCut : Op (diagonal d.W) := d.closer.cut.base d.diagPB

theorem then_diagCut [ChainOrientationLaws p k n E] :
    (d.omegaDial.base (prod.isPullback ..).flip).thenAs d.diagCut
      (show diagonal _ ≫ prod.fst = 𝟙 _ from rfl) = Op.unit _ := by
  have e : d.omegaDial.base (prod.isPullback ..).flip =
      ((chain.orient ..).base (chain.isPullback ..).flip).base d.sectorsPB := by
    rw [omegaDial, Op.base_base, Op.base_base]
    exact (Op.base_congr _ d.sectors_right d.lead_tgt).symm
  have hrep := (chain.src_proper ..).rep.base (chain.isPullback p k d.B d.U).flip
  rw [e, diagCut, ← Op.thenAs_base _ _ hrep (hrep.of_section d.closer.loop_left) _ _ _
      (.id_vert _) (e := d.closer.loop_left),
    Retrace.then_cut, Op.unit_base]

/-- Intersect orientation with diagonal via graph. -/
def hit : Op (toPt (fixed d.spin)) :=
  d.omegaDial.thenAs (d.diagCut.base (fixedPB d.spin)) rfl

lemma hit_eq :
    d.hit = d.omegaDial.thenAs
      (d.closer.cut.base ((fixedPB d.spin).paste_horiz d.diagPB)) rfl := by
  rw [hit, diagCut, Op.base_base]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
