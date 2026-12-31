module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.LaureateLaw.Laureate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Regalia.Royalty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Commission
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Vista
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Radiance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.King.Pendant
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Finale

/-!
# Palace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall


private theorem cash [InkLaw] [BUP.Law]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
    [Serre.Available.{0}] [Db.Law] [U.CI] [V.CI]
    {x : Brine K S U} {y : Brine K S V}
    {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    (p : SSP.Prize Λ g base core) : Currency p :=
  ⟨x.good.complete,p.complete,y.good.complete⟩

variable [InkLaw] [PIT.Rollout.Tools] [PrismLaw]
  [WakeLaw] [AntennaLaw] [CertLaw] [SealLaw] [RoofLaw]
  [BUP.Law] [Price.Brody] [Probe.ComparisonAPI] [Carousel.TurnLaw] [Fock.HotelLaw] [Probe.SubLine.PatchAPI.{0}]

section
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

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

variable [S.Pulls] [U.CI] [V.CI]

omit [AntennaLaw] [CertLaw] [RoofLaw] [Carousel.TurnLaw] in
theorem King.parade (q : King Q) :
    (∃ v : Enamel p Q.c, v.Gleams (lakes p r.a W m)) ∧
    ∃ l : Lyre p Q.c, l.Tuned ∧ (Crown.mk Q.c l Q.γ).Scores W ap m := by
  obtain ⟨c,mc⟩ := q.masquerade
  have lit := mc.litUp
  obtain ⟨_,gl⟩ := q.dawn lit
  obtain ⟨l,sh⟩ := q.pendant gl
  have spark : Chords.Sparks (castle r W R t a u).κ :=
    fun i s y _ _ f => lake_sheen p W i y q.medal.royal.snug s f
  refine ⟨⟨_,q.gleams gl⟩,_,?_,q.scores gl lit sh⟩
  have fr := mc.frostly
  obtain ⟨_,b,e⟩ := mc
  exact (Pot.diadem_shines q.fuel (q.gleams gl) spark sh fr b e).tuned

end

theorem coronation : LaureateLaw where
  currency p := cash p
  holds p := fun h => by
    obtain ⟨_,rfl,b,_,_,_,q⟩ := h.launch (cash p)
    obtain ⟨⟨_,gl⟩,_,t,s⟩ := q.parade
    exact ⟨_,q.invest b gl t s⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
