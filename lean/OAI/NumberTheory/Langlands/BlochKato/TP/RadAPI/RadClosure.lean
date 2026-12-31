module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Protect
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Stretch.InflateProof
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.JointSound
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Seek.Detect
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Gap
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Transmute
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps
import OAI.NumberTheory.Langlands.BlochKato.TP.ZipFamily

/-!
# RAD proof

Closure of the principle.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem RadAPI.proved : RadAPI := by
  constructor
  · intro R U _ _ _ _ _ _ _ B E _ _ _ hr
    exact ⟨fun hx hy h => RadAux.orth hx hy h hr, RadAux.gap hr,
      RadAux.quiet_pair hr, fun h => RadAux.Stretch.inflation h hr⟩
  · intro R U _ _ _ _ _ _ _ B E _ _ _ hr S _ _ _ _ _
    refine ⟨fun h _ hi a b s t => RadAux.protect h hi a b s t,
      fun h => RadAux.Seek.pair h, RadAux.joint hr, ?_⟩
    intro X Y hx hy hs G _ _ a b t
    have anti {W : Shape B (S × ℝ)} (h : W.Sound E) :
        Antitone (fun i => W.cone .high a (b,i)) :=
      fun _ _ e => h.cone_mono le_rfl le_rfl ⟨le_rfl,e⟩
    refine RadAux.transmute (T := fun i => (X.joint Y).sensor a (b,i))
      G (anti hx) (anti hy)
      (fun i => RadAux.Seek.pair hx a (b,i)) (fun i => RadAux.Seek.pair hy a (b,i))
      (fun i => ?_) (RadAux.quiet_pair hr) hs t
    rw [← hx.joint_cone hy.toRegular (hx.zip hy)]
    exact RadAux.Seek.pair (RadAux.joint hr hx hy) ..

end OAI.NumberTheory.Langlands.BlochKato.TP
