module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Creator.Underwritten
public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark

/-!
# Postage: ceiling for all activated salaries (at the indicated donors)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup BoxOffice Wall Lab AG AG.Space

variable {F : Type} [Field F] [NumberField F]
    (g : Config F)

/-- The budget for maker claims when palette axes lift uniformly at
price `M`. A fixed number before slot tags. -/
def postage (M : ℝ) :=
  Fabric.ceiling (fun _ : Unit => g.postageProfile) (tariff g.setup.clock.totalDim) M

lemma postage_pos (M : ℝ) : 0 < g.postage M := Fabric.ceiling_pos ..

variable {p : Nat.Primes} (l : g.setup.Scope p)
    {S : Shape (l.roster Unit)} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Wall.Dial S σ}
    {V : Lab.Venue (orthant σ)}
    {B : (A.alcove d).Bounty V}
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws p l.ground.k g.n g.setup.Emb] [WTProgram (l.roster Unit)]

lemma salary_caps (shape : S.profile = fun _ => (g.slot l).profile false)
    (f : Creator S) (h : f.Underwritten A) {M : ℝ}
    (v : d.Valid) (basis : d.Basis M)
    (staff : V.Staffed) (pays : B.Pays (tariff g.setup.clock.totalDim)) :
    V.Caps f.j (g.postage M) (f.salary B) := by
  rw [postage, ← g.slot_profile l false, ← shape]
  exact h v basis staff pays

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
