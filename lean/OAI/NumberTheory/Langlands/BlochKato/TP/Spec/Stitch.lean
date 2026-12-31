module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Claim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Seed
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Grow
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Plain
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Supply
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Pass
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output.Close
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Tests
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Success

/-!
# Stitching the two passes
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

theorem stitch (germ : Point.Germination) {Good : (A : Type) → [Ring A] → Prop}
    (se : ∀ (ι : Type) [Fintype ι] [Nonempty ι], SE.TestClaim Good ι) :
    Engine Good := by
  intro ι C T _ _ _ _ _ _ b eqs F charge real upgrade
  have museum : Probe.Museum := Probe.museum germ
  have plain : CanTest (Frame.plain ι) b eqs False := tests_plain (by
    intro E he hf
    obtain ⟨extra,K,c,fin,s⟩ := Homog.supply real he hf
    apply se ι extra fin K c
    intro δ pos L₀
    obtain ⟨L,N,le₁,le₂,A,Atom,inst,fa,h⟩ := s δ pos L₀
    exact ⟨L,N,le₁,le₂,A,Atom,inst,fa,h⟩)
  obtain ⟨O⟩ := pass museum plain
  obtain ⟨P,closed⟩ := O.close (fun p => ⟨p,le_rfl⟩)
  obtain ⟨up⟩ := upgrade P
  exact pass museum (UPA.tests up (UPA.success P closed))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
