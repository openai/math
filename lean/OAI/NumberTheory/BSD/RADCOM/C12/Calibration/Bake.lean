module

public import OAI.NumberTheory.BSD.RADCOM.C12.BasisWitness
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Visible
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten

/-! Visibility on the flattened stage. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

def row {ι κ : Type*} {G : QGroup} (k : κ) (z : ZSeq G (κ × ι)) : ZSeq G ι :=
  z.comp (Prod.mk k)

class BakeThm : Prop where
  bake [UPTheory] {T : Tower}
    {ι κ : Type 1} {U : Ultrafilter ι} {H : Ultrafilter κ} [FreeUl U] [FreeUl H]
    {W V D₀ D : Coh} [W.Here] [V.Here] [D₀.Here] [D.Here] [D.C.Linear KB]
    {F : W.Strong V} {G : QGroup} {Φ : CoreAction W G}
    {L : Joint U V D₀} {R₀ : Rig F L Φ}
    {M : Joint H D₀ D}
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D}
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase D₀ a I (ZSeq G ι)}
    {p : c.Germ κ} {e : I → κ → Stencil T c.X} :
    Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N →
    (∀ k, Visible R₀ (p.unary k)) →
    p.Usable row e H →
    (p.stage row e M).Good (fun z => (z.lim (fubiniOn H (fun _ => U) Prod.mk)).s) →
    ∃ R : Rig F N Φ, (p.stage row e M).Valid R

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
