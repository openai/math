module
public import OAI.NumberTheory.BSD.Cat.Neutral.Map
public import OAI.NumberTheory.BSD.C03.Strong.BundleOps
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Pi and neutral links
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.AC

variable (A : AC) {ι : Type} [Finite ι]

theorem nG_root_pi (X : ι → A.N.Obj) :
    AddFun.Link.pi (fun i => A.nG.root (X i)) = A.nG.root (A.N.pi X) :=
  (AddFun.Link.eq_pi fun i => A.nG.root_rel_map (eval X i)).symm

namespace Map

variable {A} {B : AC} (F : Map A B) [F.PresNeutral]
variable {X : ι → A.N.Obj} {Y : ι → B.N.Obj} (l : ∀ i, F.N.Link (X i) (Y i))

theorem nbLink_pi_fiber :
    (F.nbLink (.pi l)).fiber = AddFun.Link.pi (fun i => (F.nbLink (l i)).fiber) := by
  have h := AddFun.Square.Compat.pi (fun i => F.nbLink_compatG (l i))
  rw [A.nG_root_pi, B.nG_root_pi] at h
  exact (F.nbLink_compatG _).bottom_unique h

theorem nbLink_pi :
    F.nbLink (.pi l) = Link.pi (fun i => F.nbLink (l i)) :=
  Link.ext_fiber (F.nbLink_pi_fiber l)

end Map
end OAI.NumberTheory.BSD.AC
