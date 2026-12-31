module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Helm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue.Slide

/-!
# Palette clay pot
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

structure Pot where
  c : Cup r
  t : h.s.HueAt p c.j
  γ : Lift c.venue (turret p d)

namespace Pot

variable {h} (Q : Pot h)

structure CuredPot : Prop where
  clear : Q.c.Clear
  fits : (Q.γ.withLeg h.f).Fits
  porch : Porch r.priceO Q.c.priceP h.a.onO Q.c.d h.f.o Q.γ.p
  cured : Cured .full Q.c.priceC h.a.onC Q.t.rep Q.γ.c
  small : Q.t.To h.song Q.γ.c Q.γ.blue⁻¹
  nod : Nods (X := Q.c.venue) Q.t (fun i => (h.κ i).reduce h.s.ten)

end Pot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
