module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Calibration for individual indices
-/

@[expose] public noncomputable section

/-! ## Receiving on one index by tuning to its spot

So far the lift theorem was for a point window (subsingleton index type).
At an active index in any family we can induce the calibrated movement
by going to the point window there. The coherence needed for this is
just agreement on points in the reindexing transaction with sonde tests.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Beam

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Beam t W i)


variable {x y : Word W}
local notation "V" => W.spot i

include a in
theorem active : Active t V () := ⟨(W.covers_spot i).one,a.axes⟩

section
variable (W i)

private abbrev place : Unit → W.α := fun _ => i

private theorem size : (W.b.comp (place W i)).LinLe (V).b :=
  Budget.linLe_finite _ _

private abbrev port : TMap W.T (V).T :=
  LegTwist.reindexMap (place W i) (size W i)

private abbrev row := House.pull (R := C.R) W.B (place W i) (size W i).le

variable (U) in
private def rail :
    Channel (Filter W U i) (Filter V U ()) (Obj.change (row W i)) (𝟭 _) :=
  Channel.strict (pick W i U) (pick V () U) (row W i) rfl

end
variable (i) (hx : W.Valid x)

private def hop : Txn (Obj.change (row W i)) (port W i)
    (W.station.X x) ((V).station.X (fun _ => x i)) :=
  (W.pullStep_fits (place W i) (size W i) hx).choose

private lemma fits (b : Power) {h' : (V).Valid (fun _ => x i)} (z) :
    (wave () b h').pt ((hop i hx).pt z) = (wave i b hx).pt z :=
  (W.pullStep_fits (place W i) (size W i) hx).choose_spec (s V () b) z

variable (W) in
private abbrev base (b : Power) : W.Probe :=
  (s V () b).atIndex i

private abbrev carrier (b : Power) :=
  (W.station.scan hx).test (base W i b)
private lemma joined (b : Power) {h' : (V).Valid (fun _ => x i)} :
    (hop i hx).chainChange (wave () b h') (base W i b).change rfl ((base W i b).tw W.dial) rfl =
      carrier i hx b := by
  let src := W.station.scan hx
  apply Txn.ext_pt ((base W i b).rays_tw W.dial) ((src.pmSense _).toIsWeak) src.pm.spannedHigh
  intro z
  rw [Txn.pt_chainChange, fits]
  rfl
  exact fun _ => HEq.rfl

variable (U)

private def passage (d : W.T) :
    Link (𝟭 _) (panel W i U x d) (panel V () U (fun _ => x i) (port W i d)) :=
  (rail W i U).atSec (hop i hx) d

private theorem join (d : W.T) (b : Power) {h' : (V).Valid (fun _ => x i)} :
    (aerial i U b hx d).iso.hom = (drop U b).map (passage i U hx d).iso.hom ≫
      (aerial () U b h' (port W i d)).iso.hom := by
  let G : (sensor V () b).P ⥤ _ := pickFin V () U b
  have : G.Additive := (inferInstance : (pickFin V () U b).Additive)
  have p := Channel.chain_pre_hom (F := pick W i U) (G := pick V () U)
    (H := G) (u := stripIso V () U b) (base W i b).change
    (hop i hx) (wave (W := V) () b h') rfl d rfl (stripIso W i U b) HEq.rfl
  erw [joined] at p
  exact p

private lemma through {D : Type*} [Category* D] {A B X Y : D}
    (l : Link (𝟭 _) A X) (k : Link (𝟭 _) B Y) (g : X ⟶ Y) :
    ∃ f, l.Reads k f g :=
  ⟨l.iso.hom ≫ g ≫ k.iso.inv,⟨by simp⟩⟩

variable {i U}

theorem heard_of_spot (hy : W.Valid y) (m : Paired t W i x y)
    (heard : a.active.Heard (W := V) (x := fun _ => x i) (y := fun _ => y i) m) :
    a.Heard hx hy m := by
  obtain ⟨g,k⟩ := heard
  refine a.heard_high hx hy m fun d e h _ _ => ?_
  have k' : Match t V () (port W i d) (port W i e) := ⟨h.src,h.tgt,h.match_twist⟩
  obtain ⟨f,p⟩ := through (passage i U hx d) (passage i U hy e) (g.Γ.app _ _ k')
  exact ⟨f,fun b => Link.chain p (k _ _ k' b) (join i U hx d b) (join i U hy e b)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Beam
