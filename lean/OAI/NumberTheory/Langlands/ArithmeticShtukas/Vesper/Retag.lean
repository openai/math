module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.TouchPath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

/-! Rectangles are unchanged when placements are retagged at a guest venue. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable (V : Vox R p C) (v : Vesper l y) (Z : Finset ℕ) (w : Sigils)

def Admits : Prop :=
  ∀ (z : v.b.End) (g : Venue l y), v.Guest z.val Z g →
    ∀ (x : v.Placing Z) (P : g.Pose Z), x.Models z P →
      V.rect (v.atVenue _) w (x.pose z) = V.rect (v.atVenue g) w P

open Compression
set_option backward.isDefEq.respectTransparency.types false in
lemma admits [ShellAPI] (kin : l.Kinematics) (valid : V.choir.Valid)
    (covers : v.Covers Z w)
    (msg : ∀ i ∈ w, ∀ j r, (S.chassis.msg V.tuner (needle i) j r).Valid) :
    v.Admits V Z w := by
  intro z g guest x P models
  refine V.weave.tuck_congr _ _ _ (fun i hi => ?_)
  obtain ⟨slot,_,ord⟩ := covers i hi
  let c := v.base.sched.color i.1.col
  have ordered : c ∈ closure {t | FieldSetup.Ordered p (y i.1.slot) (v.base.sched.side i.1.col) t} :=
    subset_closure ord
  rw [V.signalCut_eq _ _ _ _ _ _ slot, V.signalCut_eq _ _ _ _ _ _ slot]
  refine V.weave.tuck_congr _ _ _ (fun j _ => ?_)
  have vibe : V.vibe ((x.pose z).songs v.base.sched i.1 slot (needle i) j) =
      V.vibe (P.songs v.base.sched i.1 slot (needle i) j) := by
    unfold Vox.vibe Choir.vibe
    refine congrArg Vibe.mk (funext fun r => ?_)
    refine congrArg (fun a => RateAtlas.Family.beamTens a _) (valid.sing_eq _ (msg i hi j r)
      (kin.song_sane ((x.pose z).site v.base.sched i.1 slot) ordered ..)
      (kin.song_sane (P.site v.base.sched i.1 slot) ordered ..) ?_)
    unfold Venue.Pose.site
    rw [show (x.pose z).offset = P.offset from models.1]
    exact path_touch kin (models.2 _) (guest _ slot) _ (kin.sorted ordered _) _ _ _
  change V.leaf i.1.chip ((x.pose z).songs v.base.sched i.1 slot (needle i) j) _ =
      V.leaf i.1.chip (P.songs v.base.sched i.1 slot (needle i) j) _
  unfold Vox.leaf Vox.signal
  rw [vibe]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
