module
public import OAI.NumberTheory.BSD.C02.Boreal.Decoder
public import OAI.NumberTheory.BSD.C02.Boreal.GaussianLift
public import OAI.NumberTheory.BSD.C02.Boreal.Stable

public section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G Ent

/-- Simultaneous decoding and lifting. -/
class BorealAPI : Prop where
  decode {P : Type} {ν : P → ℝ} {p : Stage ν → Prop}
    (stable : BorealStable p)
    {S : Stage ν} (hp : p S) (ht : S.Trimmed)
    {s : Ent.Scale} (c : Climate s S (Set.Ici 0)) :
    ∃ (M : Sys s ν) (T : Stage ν),
      p T ∧ T.Trimmed ∧ Witnessed T.tests T.h ∧ Robust T ∧
      M.FullEA ∧ Nonempty (Decoder c M) ∧ Nonempty (GaussianLift M T)

end OAI.NumberTheory.BSD.C02
