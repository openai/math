module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.JetLaw.Flying
public import OAI.NumberTheory.Langlands.Jets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.DomesticBase
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stands
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glinting

/-!
# Airborne gloss

Using annual audience (ep or slot). The special legs
made available by Flies are isomorphisms at each actual
echo in fog; thus they pass the joint EP/depth test
by naturality of the common-post emblems. No finiteness
of the length of the full leg source is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open CategoryTheory.Langlands
open Filter LatticeModifications Place Supply PIT Hangar
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable (a : Arena x t s U f D ι)

lemma audience_here [ActionRealization.{0}] : a.Audience := by
  intro q i Z
  have z : ((x.pose a.v q).probe i).Spectates Z := by
    cases q with
    | ep e s => exact t.epSpectates a.v _ _ (x.turns e s i) Z
    | slot k r e u => exact t.slotSpectates a.v _ _ k r ((u i).shoot t a.v (x.isle i) e) Z
  exact z.spectator (a.j.level i)

variable [VelocityKit.{0}] [AddCommGroup D]
variable {a} {β : a.Ballot}

private lemma warrant
    (h : a.Ground) (v : a.Vitrified) (l : a.office.Laws (a.edict β)) :
    Permit a.office (a.edict β) a.sleeve :=
  ⟨l,fun k => (v.stout k).toTight,a.dossier β h⟩

variable (post : ∀ c : a.Trail, c.Route) (w : a.Ceramic)
include post w

omit [VelocityKit] [AddCommGroup D] in
private lemma gleam
    {xs ys f}
    (tk : Ticketed a.office (a.edict β) xs ys f)
    (k : ∀ c : a.Trail, ∃ g, c.Wingbeat f g) :
    a.Flare β xs ys f := by
  intro c
  obtain ⟨g,o⟩ := k c
  let r := post c
  refine glint _ _ _ _ _ _ _ (c.office.map g) r.exactF r.exactG r.faithfulF
    (r.emblem w tk.source.swarm) (r.emblem w tk.target.swarm)
    o.iso.epic ?_ ?_ (c.march ys.box).visible
  · refine r.emblem_echo w tk.source.swarm tk.target.swarm ?_
    exact o.echo.mono fun _ z => z _ _ _
  · have e : beat a.office (a.edict β) a.kiosk.store (a.showtime c.policy) ys =
        c.dumbwaiterE.app (c.bisque ys.box) :=
      c.firing.map_eq (c.march ys.box)
    rw [e]
    exact r.emblem_tick w tk.target.swarm

private lemma beacon_ok
    (h : a.Ground) (p : Permit a.office (a.edict β) a.sleeve)
    {r} {b d} {u : Kite a.engine b d}
    (k : a.Beacon β r u) (q) :
    Vigil a.office (a.edict β) (a.watch q) r u := by
  refine ⟨k.toSepia,k.clear,fun z g dz rb rd => ?_⟩
  obtain ⟨ka,kb,kc,kd⟩ := k.watch z g dz rb rd
  exact ⟨fun tk ho => a.flare_iso β h p tk ho (gleam post w tk ka) q,
    fun tk ho => a.flare_iso β h p tk ho (gleam post w tk kb) q,
    fun tk ho => a.flare_iso β h p tk ho (gleam post w tk kc) q,
    fun tk ho => a.flare_iso β h p tk ho (gleam post w tk kd) q⟩

theorem airborne [ActionRealization.{0}] [CharterLaw] [Knot.Tools] [Rollout.Tools]
    (h : a.Ground) (v : a.Vitrified) (flies : a.Flies)
    (l : a.office.Laws (a.edict β)) (pad : 0 ≤ a.old.st.pad) : a.Gloss β := by
  have p := warrant h v l
  refine a.glossy β a.audience_here p pad ?_
  intro q m bank b d bal
  obtain ⟨u,k⟩ := flies β m bank bal
  exact ⟨u,beacon_ok post w h p k q⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
