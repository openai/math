module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Correction
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.SplitReady

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag

universe u

class PowerRealService [UPTheory] : Prop where
  grade {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W T D : Coh} [W.Here] [T.Here] [D.Here]
    {F : W.Strong T} [F.Here] {L : Joint U T D} [Shifted L]
    {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal] {M : Rig F L Φ}
    {P γ : Type} [Zero P] [Fintype γ] [LinearOrder γ] {β : ℝ} {t : P → Z G → P}
    {X : D.G.Ob} {f : D.G.Fil γ} {σ : P → γ → ℝ}
    {w : Words X P} {w' : Words f.gr P} {c c' : Corr P}
    {r : Realize G F L P} {v : Vis X} :
    0 < β → (∀ p, t p 1 = p) → σ 0 = 0 → (∀ p z, σ (t p z) = z.R • σ p) →
    w.Law → f.Chain → w.Grades f σ w' → c.Grades β w f σ c' →
    r.Sim w t β c v → r.Ready M →
    ∃ r' v', Realize.Sim r' w' t β c' v' ∧
      r'.SplitReady M f.stack (fun _ => (w'.chart 0).Reg)

end OAI.NumberTheory.BSD.RADCOM.C11
