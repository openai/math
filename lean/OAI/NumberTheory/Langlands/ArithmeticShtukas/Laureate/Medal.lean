module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Regalia
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Booth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Salt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tidal

/-!
# Commission to a prospective sovereign
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}



variable (p)
abbrev boothLeg (r : Derby z w F L) (W : Wake H r.a r.o r.η)
    (R : Antenna H ap ap') (m : S.Move) :
    Leg r.pier (turret p d).toPier := R.leg W m



variable {p}

structure Medal (r : Derby z w F L) (W : Wake H r.a r.o r.η)
    (R : Antenna H ap ap') (m : S.Move)
    (a : Chart p F d) (u : Cider p ap r.a m) : Prop where
  royal : Royal r R m
  ink : ap.Inked r.a m
  ink' : ap'.Inked r.o m
  ready : R.Ready W m
  route : Route a ap.stencil (boothLeg p r W R m)
  booth : Booth r.a a.onA (ap.lamp r.a m)
  pin : Booth r.o a.onO (ap'.lamp r.o m)
  spark : Sparkles p u
  offer : Offer (Y := turret p d) (lakes p r.a W m) (boothLeg p r W R m) u


variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw]
variable [WakeLaw] [AntennaLaw] [CertLaw] [SealLaw] [RoofLaw]
variable [Price.Brody]


theorem Royal.medal (h : Royal r R m) (W : Wake H r.a r.o r.η) (cur : Currency p) :
    ∃ (a : Chart p F d), ∃ u, Medal r W R m a u := by
  choose j pos e using fun i => h.opens.cover (safe i)
  let a : Chart p F d := ⟨j,pos,cur⟩
  have hm : Bay L m := h.snug.le
  have l := h.opens.inked W.left.ready hm
  have l' := h.opens'.inked W.right.ready hm
  have t := R.tune W h.opens h.opens' hm
  have rt : Route a ap.stencil (boothLeg p r W R m) :=
    ⟨e, fun i _ z f => Pace.one.mp (glowing l' i z (R.agreement ▸ f))⟩
  have c : Choir a.onA := aired d cur.source j pos
  obtain ⟨u,y⟩ := serve_cider l cur
  refine ⟨a,u,h,l,l',t,rt,?_,?_,y,?_⟩
  · exact booth W.left h.titled c.complete (fun i => glowing l i (pos i) (e i))
  · exact booth W.right h.titled' a.pin.complete (rt.speed a)
  · exact offer_lakes l l' t h.snug (fragrant l y)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
