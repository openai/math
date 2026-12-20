module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.OutputDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

namespace Rotor
variable {W : Coh} {G : QGroup}

/-- Canonical core action, independent of tapes. -/
class ActionRules (R : Rotor W G) : Prop where
  basic : R.action.Basic
  orbit_of_cancellation {A x} : W.Neutral A → (∀ z, W.Visible A (x z)) →
    W.Cheap A Z.early x →
    (∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
      R.action.Core S K ∧ R.action.Core (S * A) B ∧ len K < W.r S ∧
      ∀ z, dist (W.cyl S A (R.action.tr S K z) (x z)) (R.action.tr (S * A) B z)
        ≤ ε * (W.r S - len K)) →
    R.action.Orbit A x

  collapse_tr {A X} : R.action.Core A X →
    R.Collapse A (fun n => R.action.tr A X (Z.tau (-n))) X
  cyl {A B x y X Y} : R.Collapse A x X → R.Collapse B y Y →
    R.Collapse (A * B) (fun n => W.cyl A B (x n) (y n)) (W.cyl A B X Y)
  gap_le {A x Y X} {ε : ℝ} : R.Collapse A x Y → W.Visible A X →
    (∀ᶠ n in atTop, gap X (x n) ≤ ε) → gap X Y ≤ ε
  agree_len {A X Y} : R.action.Core A Y → W.Visible A X →
    ∀ F P, R.Agree A F P X Y (len X)
  exists_agree_thin {A Y} : R.action.Core A Y →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃z y : Z G⦄ ⦃X : W.G.Cut⦄ ⦃F P : Profile G⦄,
        W.Visible A X → X ≤ R.action.tr A Y z →
        F.ThinAt z δ → P.ThinAt y δ →
        R.Agree A F P X (R.action.tr A Y y) ε

/-- Operations on kernel inputs and core/fusion conclusions. -/
class KernelRules [W.Strict] (R : Rotor W G) : Prop where
  amplify {T : Kernel W G} {A} : T.Input R → W.Neutral A →
    0 < W.r A → (T.amplify A).Input R
  amplifyRight {T : Kernel W G} {A} : T.Input R → W.Neutral A →
    0 < W.r A → (T.amplifyRight A).Input R

  map {T : Kernel W G} {B f} : T.Input R → W.Integral T.obj B f →
    f.Iso → W.Neutral B → (T.map B f).Input R
  tag {T : Kernel W G} : T.Input R → ∀ r, (T.tag r).Input R
  core {T : Kernel W G} : T.Input R →
    ∀ P, R.action.Core T.obj (T.ker P)
  tr_ker {T : Kernel W G} : T.Input R →
    ∀ P z, R.action.tr T.obj (T.ker P) z = T.ker (P.rt z)
  collapse {T : Kernel W G} : T.Input R →
    ∀ M P : Profile G,
      R.Collapse T.obj (fun n => T.ker M ⊓ T.ker (P.rt (Z.tau (-n)))) (T.ker (M + P))
  agree_zero {T : Kernel W G} {F P D Q : Profile G} : T.Input R →
    (∀ (θ x y : Z G), 0 < P x → 0 < F (x * θ) → 0 < Q y →
      (x * θ).R * (F (x * θ) + P x) + (y * θ).R * Q y ≤ (y * θ).R * D (y * θ)) →
    R.Agree T.obj F P (T.ker D) (T.ker Q) 0

/-- Cumulative gain lemma. -/
class GainRules (R : Rotor W G) : Prop where
  gain {T A F P X Y D} : R.Agree A F P X Y D → Kernel.Normal T R → F.Lsc →
    R.Gain T A F X (W.cyl T.obj A (T.ker P) Y)
      (D * (P.mass + F.height * (kappa G).real P.support))
  gain_full {T A} : Kernel.Normal T R → W.Neutral A →
    ∀ F X, R.Gain T A F X (W.η.ob (T.obj * A)).full 0

  inf {T A F X U V L M} : R.Gain T A F X U L → R.Gain T A F X V M →
    R.Gain T A F X (U ⊓ V) (L + M)
  gain_closed (T A F X L) : IsClosed {U | R.Gain T A F X U L}
  bound {T A F X U L Y} : R.Gain T A F X U L → W.Reg (T.obj * A) Y →
    Y ≤ W.cyl T.obj A (T.ker F) X →
    W.deg (T.obj * A) Y + F.comass * len Y ≤ F.comass * (len U + L)
  clip {T A F X U L Y} : R.Gain T A F X U L → W.Reg (T.obj * A) Y →
    Y ≤ W.cyl T.obj A (T.ker F) X → W.Clear (T.obj * A) U →
    W.deg (T.obj * A) Y + F.comass * len Y ≤
      W.deg (T.obj * A) (Y ⊓ U) + F.comass * (len (Y ⊓ U) + L)
  nonpos {T : Kernel W G} {F : Profile G} {Y} : T.Normal R → F.Lsc →
    W.Reg T.obj Y → Y ≤ T.ker F →
    W.deg T.obj Y + F.comass * len Y ≤ 0

/-- Focus estimates. -/
class FocusRules (R : Rotor W G) : Prop where
  exists_focus {T : Kernel W G} : T.Normal R → 0 < T.width →
    ∀ (z : Z G) (ε : ℝ), 0 < ε →
      ∃ F, T.GoodFocus F z (W.η.ob T.obj).full ε
  exists_focus_mask [R.action.Scaling] {T : Kernel W G} {P : Profile G} :
    T.Normal R → P.mass < T.width → P.Lsc → W.Reg T.obj (T.ker P) →
    ∀ (z : Z G) (ε : ℝ), 0 < ε →
      ∃ F, T.GoodFocus F z (W.η.ob T.obj).full ε ∧
        ∀ᶠ n in atTop, T.GoodFocus F z (T.ker (P.rt (Z.tau (-n)))) ε

attribute [instance low] ActionRules.basic

end Rotor

/-! Projection aliases. -/
namespace Rotor
export ActionRules (orbit_of_cancellation)
export GainRules (gain_closed)
namespace Collapse
export ActionRules (cyl gap_le)
end Collapse
namespace Agree
export GainRules (gain)
end Agree
namespace Gain
export GainRules (inf bound clip)
end Gain
end Rotor
namespace CoreAction.Core
export Rotor.ActionRules (collapse_tr agree_len exists_agree_thin)
end CoreAction.Core
namespace Kernel.Input
export Rotor.KernelRules (amplify amplifyRight map tag core tr_ker collapse agree_zero)
end Kernel.Input
namespace Kernel.Normal
export Rotor.GainRules (gain_full nonpos)
export Rotor.FocusRules (exists_focus exists_focus_mask)
end Kernel.Normal

namespace C08

/-- Core part of the kernel theorem: all four sets of rules. -/
class CoreTheory : Prop where
  action {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.ActionRules
  kernel {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.KernelRules
  gain {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.GainRules
  focus {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G) [R.Law] : R.FocusRules

attribute [instance] CoreTheory.action CoreTheory.kernel CoreTheory.gain CoreTheory.focus

end C08
end OAI.NumberTheory.BSD.RADCOM
