module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Cursor
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore

/-!
# Yearwise compatibility of cruises with slot routes and actor cursors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open LatticeModifications Supply Costume Filter
open scoped Ac

section Routes

variable {K : Ac.{0}} [Tensor K] {P : WireSys K} {Ω : Store.{0}} (x : Ship Ω P)

/-- A suite of slot routes on a ship. -/
structure Routing (r : Ω.Routes) where
  route : x.a.B.S.Routes
  place_eq (l) : route.place l = x.loc (r.place l)

end Routes

namespace Harbor

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
  [QLinear K] (d : Harbor M P Q σ) (r : S.Routes)

def southRoute : Routing d.south r :=
  ⟨r, fun _ => rfl⟩

def northRoute : Routing d.north r :=
  ⟨r, fun _ => rfl⟩

def polarRoute {L : Type} (A : UFrame L) : Routing (d.polar A) r :=
  ⟨(extent d.s A).routes fun _ => r, fun _ => rfl⟩

def vertRoute : Routing d.vert r :=
  ⟨d.s.U.routes fun _ => r, fun _ => rfl⟩

theorem Crew.routing {x} (h : d.Crew x) : Nonempty (Routing x r) := by
  cases h
  · exact ⟨d.southRoute r⟩
  · exact ⟨d.northRoute r⟩
  · exact ⟨d.polarRoute r _⟩
  · exact ⟨d.vertRoute r⟩

end Harbor

variable {B : Backdrop} {P Q : WireSys B.N} {Ω : Store.{0}}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
  {x : Ship Ω P.op} {y : Ship Ω Q.op}
  {v : I → x.View} {w : J → y.View} {b : U.Branch V}

namespace Cruise
variable {d : Cruise x v y w b} {u : Heading P Q J}

theorem Sound.cursor {i : I} (h : d.Sound u i) (s : g.Shop) :
    Tailor.Cursor s x.tailor (v i) (fun _ => y.tailor) w (d.tour s i) (d.cross i) where
  reel := rfl
  tracks {X _ _} hp := h.synchronized s (X := X.unop) hp

variable [Serre.Available.{0}] [TicketKit] {s : g.Shop} {r : Ω.Routes}

theorem adjusts (hf : d.Fair s) (h : ∀ᶠ i in U.f, d.Sound u i)
    (rx : Routing x r) (t : y.a.B.S.Routes)
    (le : ∀ l, y.loc (r.place l) ≤ t.place l) :
    (d.shift s).Adjusts (fun _ => rx.route) (fun _ => t) := by
  filter_upwards [hf, h] with i hf h
  intro l hl m n ok
  rw [rx.place_eq]
  refine (hf.printed.ticket _ _ ok).issues₂ ?_ (Eventually.of_forall fun _ => t.bank hl.nonempty)
  intro X p hp
  obtain ⟨q, hq, hs⟩ :=
    Leg.guards s (d.cross i) h.leg (r.bank hl.nonempty) X p hp
  exact ⟨q, hq, hs.mono fun _ e => e.mono (le _)⟩

end Cruise

theorem Ferry.OK.adjusts [RankQuotients.{0}] [Serre.Available.{0}] [TicketKit]
    {y : Ship Ω P.op} {w : J → y.View} {s : g.Shop} {r : Ω.Routes}
    {f : Ferry x v y w b} (h : f.OK) (hf : f.cruise.Fair s)
    (rx : Routing x r) (ry : Routing y r) :
    (f.shift s).Adjusts (fun _ => rx.route) (fun _ => ry.route) :=
  Cruise.adjusts hf h.sound rx _ fun l => (ry.place_eq l).ge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
