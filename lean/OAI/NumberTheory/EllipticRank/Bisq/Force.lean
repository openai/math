module
public import OAI.NumberTheory.EllipticRank.Bisq.Pile
public import OAI.NumberTheory.EllipticRank.Oscillator.Gobo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}

namespace Pile

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (x y : Pile z)

variable {I : NSA.Obj.{0}}

theorem perm (p : HPerm (Actor z.E))
    (e : ∀ a i, y.grain (ipair a (p i)) = x.grain (ipair a i)) :
    z.permActor p x.plant = y.plant := by
  apply driveActor_of_maps_cut _ x.paved.projects y.paved.projects
  intro t
  simp only [Dust.cut, cut]
  exact PaverOK.perm p fun a i => by rw [e]

theorem drive (tag : Actor z.E ⟶ᵢ I)
    (e : ∀ i j, tag (isnd i) = tag (isnd j) → x.grain i = x.grain j)
    {A : ActorMat z.E} (a : NF.Audition A) (supp : ∀ i j, A i j ≠ 0 → tag i = tag j) :
    z.driveActor A x.plant = x.plant := by
  apply driveActor_of_maps_cut _ x.paved.projects x.paved.projects
  intro t
  rw [Dust.cut, cut]
  exact PaverOK.drive tag (fun i j eq => by rw [e i j eq]) a supp

theorem gobo (tag : Span z.E ⟶ᵢ I)
    (e : ∀ i j, tag i = tag j → x.grain i = x.grain j)
    (b : ∀ i, (x.grain i).Box (steps 999)) :
    z.Gobo tag x.plant := by
  refine ⟨_, x.paved.projects, ⟨_, by trop, x.paved.toRaw_box 999 (x.box b)⟩, ?_⟩
  intro t M f supp
  rw [Dust.cut, cut]
  exact PaverOK.project tag (fun i j eq => by rw [e i j eq]) f supp
