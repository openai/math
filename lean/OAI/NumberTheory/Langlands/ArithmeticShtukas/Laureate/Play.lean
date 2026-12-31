module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Showday
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tether
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw.Flightplan

/-!
# Carrying the lead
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

namespace Showday

variable (h : Showday l c s)

abbrev throw : Throw Rho Unit r.a.cell :=
  (tether p r.a s.y h.μ h.n).seq (whale p r.a r.a h.strap.left 1) h.dress

lemma send (f : (Rho).arr X Y) :
    h.throw.send () f = (Rho).A.wr ((expand p h.n).map f) h.P := by
  change (Rho).A.wr ((Rho).stored.move (stretch p 1) ((expand p h.n).map f)) h.P = _
  have eq : stretch p 1 = 1 := U.cls_one
  rw [eq,Stored.move_one]

lemma hop (X) : h.throw.hop () X = h.take.cue X * h.hoop X := by
  change push h.dress.a (trail (Luff.cord r.a s.y h.μ X)) * _ = _
  have := h.iso X
  rw [trail_eq]; rfl

variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw] [WakeLaw]

lemma sings : Sings h.throw h.lead.toLeg (lakes p r.a W m) := by
  rw [h.setting]
  have b := h.q.medal.royal.snug
  exact (tether_sings p W s.y b _ _ _ h.tail h.prod h.fix).seq
    (whale_lands p W W h.strap (fun _ _ => rfl) (show 1*m=m*1 from by simp) b b h.hem)
    h.hem.fits


theorem leading (f : (Rho).arr X Y) :
    Across (h.take.ripple X * h.band X) (h.take.ripple Y * h.band Y)
      (h.lead.c.h.map (printWire Rho f)) (h.v.act s.y ((Rho).A.wr ((expand p h.n).map f) h.P)) := by
  have e := Sings.reveals (q := Lift.ofPassport h.lead) h.sings (h.q.gleams h.gloss) h.fits f
  rw [send,Sings.beat,Sings.beat,hop,hop,map_mul,map_mul, ← mul_assoc, ← mul_assoc] at e
  exact e

end Showday

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
