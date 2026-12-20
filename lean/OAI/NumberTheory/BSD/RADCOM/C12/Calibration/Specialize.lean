module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Germ
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-! Specialization of calibrated actions at one support point. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

open Filter Topology

/-- Spectator supply condition. Acting on a thick event after tensoring
by a neutral spectator gives visible actions, of rank one. -/
def CanPad (d : c.Condition) (g : Gauges c.S Z)
    (Vis : (Setting Z → D.LineAction c.X) → Prop) : Prop :=
  ∀ J, g.Thick J → ∃ A, D.Neutral A ∧ g.weight J * D.r A = 1 ∧
    ∀ ψ, Vis (fun ρ => (d.unary (ρ.remap ψ id) J).amp A)

class SpecializeThm : Prop where
  specialize {D : Coh} [D.Core] [D.C.Linear KB] [D.C.Compatible KB]
    {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
    {s : Z → ℍ} {s' : Z' → ℍ}
    {c : CalBase D a I Z} {L : c.FineLabel} {d : c.Condition}
    {g : Gauges c.S Z} {R l} {Vis}
    (hd : d.Good L) (hg : Calibrated L d g s R l) (hP : CanPad d g Vis)
    {κ : Type*} {H : Ultrafilter κ} [FreeUl H] {r : κ → Z' → Z}
    (hr : ∀ z, Tendsto (fun k => s (r k z)) H (𝓝 (s' z)))
    (h' : ∀ z, s' z ≠ 0) :
    ∃ p : c.Germ κ, p.Good r H s' ∧ ∀ k, Vis (p.unary k)

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
