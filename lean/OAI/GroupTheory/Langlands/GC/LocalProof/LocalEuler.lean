module

public import OAI.GroupTheory.Langlands.GC.LocalCore
public import OAI.GroupTheory.Langlands.GC.Grid
public import OAI.NumberTheory.Langlands.Duality.LocalEuler.LocalAPI

/-!
# Local nonarchimedean Euler formula
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace LocalProof

open NumberTheory.Langlands

open Topology Filter CFT Function

variable {K L E : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    [NontriviallyNormedField E] [LocalFld E]
    [LocalFormation] [Duality.LocalEuler] [Duality.ProjectiveDevissage]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime]

theorem euler (X : DM p (roots K p)) :
    Nat.card (X.A.H 1) = Nat.card (X.A.H 0) * Nat.card (X.B.H 0) *
      Nat.card X.A ^ (if (resChar K).val = p then absDegree K else 0) := by
  obtain ⟨L,_,_,f,hf,s,r⟩ := split p X.hA
  let b := core p f s
  refine (quality p X).ordinary_card (b.zero ?_ X r)
  let j := f.incl ⊥ f.r f.fin f.self
  have w : Grid f f.cover j (.id _) (.id _) :=
    ⟨fun _ ↦ rfl,fun _ ↦ rfl,f.over _ _ _ _⟩
  let D := roots K p
  let k : KSeq p ((D.tor p).res (.id _)) := KSeq.tor p
  have := X.d.finite_tor
  have : Finite (((D.tor p).res j.r).H 1) := (w.seq k).local_one
  refine b.ordinary_euler w.o s _ _ X.d (fun V pr ↦ ?_)
  have := (f.base.ultra_iff hf).mp inferInstance
  let σ (g : f.Δ) (x : Additive Lˣ) := Additive.ofMul (unitAct f.base g x.toMul)
  have hs (g) (x) : ((σ g x).toMul : L) = g x.toMul := by rfl
  exact Duality.LocalEuler.formula f.base (f.base.isometry_of_continuous_local hf) f.gal hs
    (w.modSeq s (D.kills_tor p) (KBase.absolute (w.seq k)) hs) pr

end LocalProof

end OAI.GroupTheory.Langlands.GC
