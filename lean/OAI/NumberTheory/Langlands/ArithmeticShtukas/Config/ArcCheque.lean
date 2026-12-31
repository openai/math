module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.CapRoll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Underwrite
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Credit

/-!
# Cheques of a brocade give caps on the annual era poses
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup BoxOffice Wall Lab AG AG.Space

variable {F : Type} [Field F] [NumberField F]
    (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)
    [(l.roster Unit).Valid]
    [PostmarkAPI p l.ground.k g.n g.setup.Emb]
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [ProperCancel (Space l.ground.k)] [ChowPointAPI l.ground.k]
    [MarkActionLaws p l.ground.k g.n g.setup.Emb] [MarkProper p l.ground.k g.n g.setup.Emb]
    [WTProgram (l.roster Unit)] [WTBasicAPI (l.roster Unit)] [WTInjectAPI (l.roster Unit)]
    {n : ℕ+} {m : Brocade (g.arcForm l)}
    {D : Diadem (g.arcRise l)} {mark : m.Seal D.A.D}

lemma arc_cheque
    {c : (g.arcForm l).Center}
    {f : Creator (g.arcForm l)} (degree : f.j = g.clock.totalDim / 2)
    (ready : D.A.WTReady) (arm : D.A.Armed)
    (trade : m.Trade D.A mark n)
    (issues : ∀ {σ : Type} [Finite σ] (d : Wall.Dial (g.arcForm l) σ), d.Valid →
      m.Issues D.A d mark f.j c.ermine f.i f.make n)
    (aperture : m.aperture = 1/4) :
    f.Underwritten D.A := by
  have h : f.j = c.a.dim := by
    rw [degree, g.sash_degree l c.a]
    omega
  refine underwrite_by_service ?_ ready arm h m mark aperture.ge trade ?_
  · intro _ _ tr bd _ _ _ dv G _ pr va _ _ st _ hg _ hy ny _ hb bk bd'
    exact tr.award_cheap bd dv G pr va st hg hy ny hb bk bd'
  · intro σ _ d hv u lifts token
    filter_upwards [issues d hv u lifts token.U token.coin token.small] with X hX
    obtain ⟨v,w,s,hvalid,hstar,hprice,hvalue⟩ := hX
    refine ⟨⟨v,w,s⟩, hvalid,hstar,hprice, ?_⟩
    intro μ t
    exact (hvalue μ t).trans (μ.cost_apply ..).symm

variable [HaveLocale]

theorem arc_caps
    (ready : D.A.WTReady) (arm : D.A.Armed)
    (trade : m.Trade D.A mark n)
    {make}
    (issues : ∀ {σ : Type} [Finite σ] (d : Wall.Dial (g.arcForm l) σ), d.Valid →
      m.Issues D.A d mark (g.clock.totalDim / 2) (g.arcCenter l).ermine () make n)
    (aperture : m.aperture = 1/4)
    {σ : Type} [Finite σ] {d : Wall.Dial (g.arcForm l) σ} {M : ℝ}
    (v : d.Valid) (basis : d.Basis M)
    {V : Venue (orthant σ)} {B : (D.A.alcove d).Bounty V}
    (staff : V.Staffed) (pays : B.Pays (tariff g.clock.totalDim)) :
    V.Caps (g.clock.totalDim / 2) (g.postage M)
      (fun w Z => B.price () (g.clock.totalDim / 2) make Z (l.weightsUnit w)) :=
  g.rolled_caps l ⟨_,(),make⟩
    (g.arc_cheque l rfl ready arm trade issues aperture) v basis staff pays

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
