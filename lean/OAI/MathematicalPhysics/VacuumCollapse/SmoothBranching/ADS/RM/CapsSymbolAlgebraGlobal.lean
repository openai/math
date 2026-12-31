module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolMesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo

/-!
# Extension of symbols

Extending with cutoffs from chart to cylinder and from cylinder to torus;
assembling mesh families of symbols; the global symbol produced by cutting
low frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Extension with cutoffs. -/
class GlobalAlg : Prop where

  cutLow [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : Symbol b A m a) :
    GlobalSymbol b A m (cutLow a)

  /-- Larger cube jet for global symbols (cf. `Symbol.jet_big`). -/
  jet_big [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : GlobalSymbol b A m a)
      (s : Hy Patch) (x p : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25 / 64)) :
    SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p

  toTor [HPeriod] {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {A B : Hy ℝ} {m : ℝ}
      {a : Hy (FSym I J)} {d : Hy (V 4 → ℝ)}
      (ha : GlobalSymbol b A m a) (s : Hy Patch) (hd : Bump b B d) :
    TorSymbol b (B * A) m (s.toTor d a)

  fromTor [HPeriod] {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {A B : Hy ℝ} {m : ℝ}
      {a : Hy (MSym 4 I J)} {d : Hy (V 4 → ℝ)}
      (ha : TorSymbol b A m a) (s : Hy Patch) (hd : Bump b B d) :
    GlobalSymbol b (B * A) m (s.fromTor d a)

  globalSymbol_mesh [HPeriod] {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {A B : Hy ℝ} {m : ℝ}
      {a : [UIdx] → Pane × Bool → MSym 4 I J}
      {d : [UIdx] → Pane × Bool → V 4 → ℝ}
      (ha : ∀ i : [UIdx] → Pane × Bool, TorSymbol b A m (a i))
      (hd : ∀ i : [UIdx] → Pane × Bool, Bump b B (d i)) :
    GlobalSymbol b (B * A) m (∑ i, (meshChart i).fromTor (d i) (a i))

export GlobalAlg (globalSymbol_mesh)

namespace Symbol
export GlobalAlg (cutLow)
end Symbol

namespace GlobalSymbol
export GlobalAlg (jet_big toTor)
end GlobalSymbol

namespace TorSymbol
export GlobalAlg (fromTor)
end TorSymbol

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
