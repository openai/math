module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Mic.Soundcheck.MicCheck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays.Carillon

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable [SecondCountableTopology T.K]
variable [Rack.MarkGeoAPI.{0,0}] [HaveDiagFlat]
include hf

lemma soundcheck : ∀ d ∈ crowd T f g S, d.Soundcheck := by
  rintro _ ⟨d,_,_,s,hc,r,hr⟩
  obtain ⟨mix,m,v,o⟩ := hc.mixed
  exact ⟨((hf.ready _).member s hc.actual).toValid, mix, m,
    hr.chimes hc.chorus mix.watch (fun _ _ e => (v.domain e).1) (fun _ _ => o),
    v.on⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
