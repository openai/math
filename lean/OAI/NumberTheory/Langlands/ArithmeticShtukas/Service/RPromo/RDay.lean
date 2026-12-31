module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funded.FinaleKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent

/-!
# Promo finale in the regular case
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {R : RGov g K L} {G : GGov g L}

namespace Service.RPromo

variable {d : Donor K} {Q : Service g.setup L d.p} {r : Q.RHitch R}
variable {q : Fuel} {a : Hitch.Guide r}
variable (promo : Q.RPromo d r a) (sQ : Q.Standing d q) (up : RUp R q)
include promo sQ up

theorem goes {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {c : County g K I} {p : c.Port} {x y} {T : J → Terrain Q.scope y} {δ}
    (h : p.Arrives d b x T) (hd : Tendsto p.offset U.f (𝓝 δ)) (W) :
    (r.shift b (fun _ => ()) W).Goes
      (R.rPatch c x) (Q.film.patch T) x.shape (slotScale (g.clock.vol δ)) :=
  .of_fuel (up.scale U c x) (sQ.scale (h.fitting sQ.theta).season)
    (h.current hd).briefing.quotients (fun _ => promo.passage h)

theorem ovation : Q.ROvation d r where
  promo := ⟨_,promo⟩
  finale := by
    intro I J U V b c p x y T δ W h hd wide
    have k := h.board (stageStep V)
    exact sQ.finale_top (h.fitting sQ.theta) wide.lim (up.dawn h.eligible) (up.scale U c x)
      (k.current hd).briefing (promo.forge (wide.post (stageStep V))).1
      (fun _ => promo.passage k)

end Service.RPromo

end OAI.NumberTheory.Langlands.ArithmeticShtukas
