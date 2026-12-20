module

public import OAI.NumberTheory.RankCircuits.NSA.LegalRules

/-! # Legality of internal index objects -/

public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.FQ

open OAI.NumberTheory.RankCircuits.NSA

/-- Register the internal-space law under the index type used by the product rules. -/
scoped instance indexLaw : Law Obj.{0} (internalSpace Dyn.{1}) :=
  ⟨fun a => ibox (A := fixed (Type 0)) a⟩

scoped instance indexAllLegal : AllLegal Obj.{0} :=
  ⟨fun a P => (plot_internal (A := fixed (Type 0)) (fun _ : P => a)).mpr (isInternal_const P a)⟩

theorem plot_push_index {P : Probe} {Γ : Type*} {e : P → Transfer.Prog.Env Γ}
    {J : P → Obj.{0}} (he : Plot e) (hJ : Plot (fun p => (J p : (fixed (Type 0)).El))) :
    Plot (fun p => Transfer.Prog.push Γ (fun _ => Type) (fixed (Type 0)) (e p) (J p)) :=
  Transfer.Prog.plot_push Γ (fun _ => Type) he hJ

end OAI.NumberTheory.EllipticRank.FQ
