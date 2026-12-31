module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Lease.Screen.LeaseSpoke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke.BeamTint

/-!
# Films give tints
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}

variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)



namespace Lease.Screen

variable [AptAPI.{0}] {L : Lease R U} (S : L.Screen V)

lemma shows_tablet {Z : Type} {l : I → Z} {r : J → Z}
    (hd : 0 < d) (x : Z → Sb (win d (R.wire A)))
    (hx : S.sp (x ∘ l) (x ∘ r)) :
    (S.spoke g).Shows l r (A:=A) (fun z => MC.tablet (x z)) := by
  refine ⟨CineCut.frame U (x ∘ l),
    (L.hub_frame g hd _).mpr (S.source hx), CineCut.rep U hd (x ∘ l), ?_⟩
  rw [S.spoke_frame g hd hx]
  exact CineCut.rep V hd (x ∘ r)

end Lease.Screen
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
