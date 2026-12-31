module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! # Issuer occasion and price -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open LatticeModifications Emission Supply PIT Cache

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
  {F G : Face} {m : S.Records} (h : Perch x U F G m)

abbrev labelX (v : h.seed) (p : h.tX.Packet) :=
  v.grain.width + p.val.tag.width

abbrev massX (v : h.seed) (p : h.tX.Packet) :=
  rank (x.machine m) U v.grain.box * rank (x.machine m) U p.val.box

abbrev unitX : h.tX.Packet := ⟨1, Parcel.one, trivial⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
