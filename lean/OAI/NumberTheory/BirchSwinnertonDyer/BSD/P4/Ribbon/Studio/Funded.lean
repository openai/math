module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FrameAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GaugeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Valid.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction

/-!
# Reduction of frame tameness

To show strict frame tameness on a reindexing-invariant class of
ribbons (with `Ctrl` as usual), it suffices to show:

* band objects tame;
* for every bump and target clip, a cheap cross-readout through
  sections.

See `Studio.Funded`. These tests need only be run on exponentially
linear geometry. In this file we set up the reduction over actual
ribbon wires, along with locality helpers.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ} {r : I → Ribbon}

private lemma law {X : Ribbon} (hx : X.Valid C) :
    Choice.Law X C := by
  have d := hx.wire.data
  intro a ha v k l hk
  exact (Choice.pilot_valid X C hx d).res_read
    (Choice.valid X C hx d) (.refl _) v l ha ha hk

lemma online {X : Ribbon} (hx : X.Valid C) : Online X (X.wide C) := by
  have d := hx.wire.data
  rw [wide,wire_def]
  exact Choice.calibrated X C hx d (law hx) (fun _ h => h.exists_frame)

abbrev run (C : Context) (r : I → Ribbon) := fun i => (r i).wide C

abbrev Running (C : Context) (u : I → ℝ) (r : I → Ribbon) :=
  Funded r u (run C r)

lemma pass (cx : Ctrl C u r)
    (h : ∀ {J} (a : J → I) {w}, Ctrl C w (r ∘ a) → Running C w (r ∘ a)) :
    Pass r u (run C r) :=
  .of_funded (fun i => online (cx.valid i))
    cx.ceil.moderate cx.floor.moderate cx (.refl _) (fun a _ => h a)

lemma frame_tame (cx : Ctrl C u r)
    (h : ∀ {J} (a : J → I) {w}, Ctrl C w (r ∘ a) → Running C w (r ∘ a)) :
    Wide.Frame.Tame C.tame Place.sizeR u (fun i => (r i).frame C) := by
  intro J v j e
  have p : Pass (r ∘ j) v (run C (r ∘ j)) :=
    .of_funded (fun i => online (cx.valid (j i)))
      ((cx.ceil.moderate.comp j).mono e) ((cx.floor.moderate.comp j).mono e)
      (cx.comp j) e (fun a _ => h (j ∘ a))
  have he : (fun i => (r (j i)).frame C) = (fun i => (p.online i).frame) := by
    funext i
    rw [frame_def]
    exact compile_online (p.online i) _
  rw [he]
  exact p.test_frame


open Log

section

variable {X Y : I → Raw C.R.A} {s : I → Set ℝ}

lemma exists_locally {P : ∀ i, (X i ⟶ Y i) → Prop}
    (h : Locally (fun r => ∃ g : ∀ j, X (r j) ⟶ Y (r j),
      Cheap C (u ∘ r) (s ∘ r) g ∧ ∀ j, P (r j) (g j))) :
    ∃ g, Cheap C u s g ∧ ∀ i, P i (g i) := by
  let Q (i : I) (f : X i ⟶ Y i) := f.over (C.inBlock (s i)) ∧ P i f
  obtain ⟨g,hg,p⟩ := TameSys.exists_locally (P:=Q) (T:=C.tame) (u:=u)
    (h.mono (fun _ ⟨f,hf,p⟩ => ⟨f,hf.tame,fun i => ⟨hf.over i,p i⟩⟩))
  exact ⟨g,⟨fun i => (p i).1,hg⟩,fun i => (p i).2⟩

end

lemma Running.locally
    (h : Locally (fun a => Running C (u ∘ a) (r ∘ a))) :
    Running C u r where
  band mc := .locally (h.mono (fun _ q => q.band (mc.comp _)))
  cross ms mc t := exists_locally (h.mono (fun _ q =>
    q.cross (ms.comp _) (mc.comp _) (fun _ => t _)))


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio
