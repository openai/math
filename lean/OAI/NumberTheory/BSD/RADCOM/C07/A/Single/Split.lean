module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Stable

/-!
# Band splitting of the cone (and any span)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single.Frame.Regular
open Set

variable {Λ L : Type*} [Infinite Λ]
  [Lattice L] [IsModularLattice L] [SupSet L] [InfSet L]
  {F : Frame Λ L} {B : Box} {r : L → ℝ} {m a c : ℝ}
  (f : F.Regular B r m a c)
include f

theorem exact_rect {g y z} :
    Grid.BandExact B (F.rect g y z) := by
  intro A l r hA s
  have hl := s.left.trans hA
  have hr := s.right.trans hA
  unfold rect
  rw [← f.fans.right.inf_sup ((f.stable_z hl).sup (f.fans.stable_left ..))
    ((f.stable_z hr).sup (f.fans.stable_left ..)),
    ← f.fans.left.inf_sup (f.stable_y hl) (f.stable_y hr), f.grid.split_inf hA s]

theorem exact_span {P test} :
    Grid.BandExact B (F.span P test) := by
  intro A l r hA s
  apply le_antisymm _ (le_inf (f.nested_span.anti s.left hA)
    (f.nested_span.anti s.right hA))
  have hl := s.left.trans hA
  have hr := s.right.trans hA
  refine f.le_span hA (inf_le_left.trans (f.span_le_hi hl)) ?_
  intro g y z hg C le py
  rcases le_or_gt C.hi l.hi with cl|cl
  · exact inf_le_left.trans (f.span_le_rect hl
      ⟨⟨s.band.lo.le.trans le.1.1, cl⟩, le.2.trans s.h_left.ge⟩ hg py)
  rcases le_or_gt l.hi C.lo with cr|cr
  · exact inf_le_right.trans (f.span_le_rect hr
      ⟨⟨s.band.mid.ge.trans cr, le.1.2.trans s.band.hi.ge⟩, le.2.trans s.h_right.ge⟩ hg py)
  -- Split C itself.
  let L := C.withBand ⟨C.lo,l.hi,cr,(sub_le_sub cl.le le_rfl).trans C.small⟩
  let R := C.withBand ⟨l.hi,C.hi,cl,(sub_le_sub le_rfl cr.le).trans C.small⟩
  have sp : C.Bin L R := ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  have l' : L ≤ l := ⟨⟨s.band.lo.le.trans le.1.1, le_rfl⟩, le.2.trans s.h_left.ge⟩
  have r' : R ≤ r := ⟨⟨s.band.mid.ge, le.1.2.trans s.band.hi.ge⟩, le.2.trans s.h_right.ge⟩
  rw [← f.exact_rect (le.trans hA) sp]
  exact inf_le_inf
    (f.span_le_rect hl l' hg ⟨py.y_nonneg,py.z_nonneg, fun t ht =>
      py.le t (Band.cc_mono sp.left.1 ht)⟩)
    (f.span_le_rect hr r' hg ⟨py.y_nonneg,py.z_nonneg, fun t ht =>
      py.le t (Band.cc_mono sp.right.1 ht)⟩)

theorem coneSplit : F.ConeSplit B := fun _ _ _ _ h _ => f.exact_span h

end OAI.NumberTheory.BSD.RADCOM.Cones.Single.Frame.Regular
