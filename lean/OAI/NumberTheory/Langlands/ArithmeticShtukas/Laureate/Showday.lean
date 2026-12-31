module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Rising
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Warp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Yard

/-!
# Showday
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

open Camera Press DG.Brand
open scoped Ac

variable {G : Sweep.Grid} {s : Snapshot G r.a ap}
variable {X Y Z : x.Spool} {c : Q.Cycle} {l : Q.Pendant}

local notation "Rho" => rainbow p
local notation "star" => pearl Q s.y (tUnit _)
local notation "crown" => Q.diadem l c


set_option backward.isDefEq.respectTransparency.types false in
structure Showday (l : Q.Pendant) (c : Q.Cycle) (s : Snapshot G r.a ap) where
  q : King Q
  v : Enamel p Q.c
  gloss : Gloss Q v
  shine : l.Shiny v
  live (i : Pixel G) : ap.Sees s.y (s.pixel i)
  μ : S.Move
  n : S.Move
  fix : S.Agree core n 1
  prod : μ = m * n
  unit : y.Spool
  almost : Cover g (tUnit _) unit
  tail : (Luff.unit s.y μ).Ready W almost
  P : x.Spool
  P' : y.Spool
  cloth : Cover g P P'
  hem : (Strap.lay (Wind.id L) cloth).Ready W W
  height : 0 < x.Ws.rank P
  lead : Passport (guild p) Q.c.venue
  setting : lead.toLeg =
    ((Strap.lay (Wind.id L) cloth).leg W W).comp ((Luff.unit s.y μ).leg W almost)
  fits : lead.Fits
  k : Stroke S
  left : k.Left n
  k' : Stroke S
  warp : Warp m (lane p k) (lane p k')

  ties : Ties p L d z F
  sight : Sight Q
  prism : Prism c (lane p k) ties sight
  iso (X : x.Spool) : IsIso (Luff.cord r.a s.y μ X)

namespace Showday

variable (h : Showday l c s)

abbrev strap : Strap z g F L L := .lay (Wind.id L) h.cloth
abbrev luff := Luff.unit s.y h.μ
abbrev dress := h.strap.leg W W

abbrev take : Take crown r.a :=
  (crown).swatch s.y h.μ h.dress.a h.lead h.iso

lemma cued : h.take.Cued s := by
  intro X
  change Fits _ (h.lead.toLeg.a.ob _) _
  rw [h.setting]
  have := h.iso X
  with_unfolding_all exact (DG.Brand.fits (asIso (Luff.cord r.a s.y h.μ X))).push h.dress.a

abbrev hoop (X) := trail (h.strap.left.line r.a r.a s.y X)
abbrev band (X) := push Q.c.j (h.hoop X)

lemma hoop_fits (X) : Fits (h.hoop X) (h.dress.a.ob (s.source X)) (r.a.cell s.y (X ⊗ₒ h.P)) :=
  trail_fits _ (h.hem.left.iso ..)

end Showday

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
