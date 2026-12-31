module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.PorchProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Unfurl
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Plant
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency.Circulation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Vantage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Spire

/-!
# First firing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} (h : Helm p r d)

open DG.Brand

attribute [local irreducible] DGCat.Obj.comp

theorem fire [SealLaw] [Carousel.TurnLaw] [Probe.ComparisonAPI] [Price.Brody]
    (e : h.Ready) : ∃ Q : Pot h, Q.CuredPot := by
  obtain ⟨P,_,qp,dp,H,porch,choirP,⟨iso⟩⟩ := e.gateau.bake h.a.pin
  have white : Fits (sig iso) ((turret p d).d.comp h.f.o) (H.comp dp) :=
    (Brand.fits iso).adjust (by rw [Currency.tur_d]; exact (h.f.o.eta_comp).symm) rfl
  obtain ⟨C,_,qc,F,j,t,u,sp,cured,blue⟩ :=
    unfurl e.anchored h.a.color.rich (e.speed.pre h.a.plain) h.song
  have choirC := h.a.color.source cured.rich cured.speed
  have scope := telescope e.anchored sp (vantage e.anchored sp cured)
  have o : Offer (Y := turret p d) (fun i => (h.κ i).reduce h.s.ten) h.f h.song :=
    fun i n => e.offer i (h.s.ten n)
  have : Stable r.pier.A := inferInstanceAs (Stable r.a.D)
  obtain ⟨pi,b,g,n,x,y,k⟩ := scope.plant choirP.rich h.a.pin.rich h.a.chime (Chart.fits p d)
    e.fits o blue cured.speed white porch.speed
  refine ⟨⟨⟨C,P,j,dp,pi,b,qc,qp⟩,t,F,H,y,u⁻¹,sig iso⟩,
    ?_, k,porch,cured, show t.To h.song F u⁻¹⁻¹ by rwa [inv_inv], n⟩
  exact ⟨g, Speed.one.mp sp, Speed.one.mp porch.face, fun l i => Speed.one.mp (x i) l,
    choirC.complete,choirP.complete,choirC.close,choirP.close⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
