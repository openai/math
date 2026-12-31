module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office

/-!
# Geometric license for a guest

The G-waves for transitioning live at speeds intermediate between
layers from consecutive years. For verifying the iteration, there are
crossing tests with the ordinary layers on either side.

* Current year needs to take account of movement in the guest packet.
  See `Diploma.guest`, `Diploma.beats`.
* The guest itself needs a portrait of earlier motions in the year
  ahead; we give a criterion to supply that from year-level information.

Here we spell out these licenses for the office that supplies the
transition waves. Its motion geometry is constant in the terrain,
though the program it provides can have displacement parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc Crown
open Stave (Reindexes)

variable [Zoom]

namespace D.G

/-- Changing parameters in a terrain with portraits. -/
theorem Portrait.On.relabel {β β' ρ ρ' : Type} {r a eye}
    {e : Palette β ρ} {P : Ground β ρ → Prop} {P' : Ground β' ρ' → Prop}
    (h : Portrait.On r a eye e P)
    (k : β' × (ρ' → K) → β × (ρ → K))
    (hk : Reindexes (Function.curry k) P P') : Portrait.On r a eye (e.relabel k) P' :=
  h.pull k (fun _ hp => hk _ hp) le_rfl Set.Subset.rfl (fun _ _ _ _ => Set.Subset.rfl) le_rfl

end D.G

namespace Silo.Passport

open Tabs D.G

variable [Request] [Design] [Forecast] [D.E.Size] [Office]
variable {ρ : Type}

/-- License for pens following the guest. -/
structure Welcome (P : Weather ρ) (t : Toll) (i : Issue) (u : Portfolio ρ)
    (s : Finset Year.Cell) : Prop where
  guest (j) : Admitted P t (fun _ => Office.geo i j)
  beats (j) : u.Beats P t s (fun _ => Office.geo i j)

/-- License for pens preceding the guest. -/
def Earlier (P : Weather ρ) (t : Toll) (i : Issue) (u : Portfolio ρ)
    (s : Finset Year.Cell) : Prop :=
  ∀ a ∈ s, ∀ e, Portrait (D.Depth.D0 i.y.x) i.area (Office.eye i) t.wide (u.ruling a e)
    (fun p => Cue P (Function.uncurry p))

variable {P Q : Weather ρ} {t : Toll} {i : Issue} {u : Portfolio ρ} {s s' : Finset Year.Cell}

theorem Welcome.mono (h : Welcome P t i u s) (hP : Q ⊆ P) (hs : s' ⊆ s) :
    Welcome Q t i u s' where
  guest j := (h.guest j).sub hP
  beats j a ha := (h.beats j a (hs ha)).sub hP

theorem Earlier.mono (h : Earlier P t i u s) (hP : Q ⊆ P) (hs : s' ⊆ s) :
    Earlier Q t i u s' :=
  fun a ha e => (h a (hs ha) e).mono (fun _ hp => hp.sub hP) le_rfl Set.Subset.rfl
    (fun _ _ _ _ => Set.Subset.rfl) le_rfl

/-- Portraits in the terrain from portfolios. Relaxing guards doesn't
affect them (even speeds are definitionally unchanged). -/
theorem Earlier.terrain {p : Plan} {v : Stand → Portfolio ρ}
    (h : Earlier P t i (v .ahead) p.ahead)
    {y r} (ht : t.Valid y r) (visits : p.visits) (f relax) {c : p.tune.Color}
    (hc : c.packet < (p.guestSeat visits).packet) :
    Portrait.On (D.Depth.D0 i.y.x) i.area (Office.eye i)
      (((Passport.terrain p v f).relax relax).palette t c) (Air P) := by
  cases c using p.colorCases with
  | guest j => exact (lt_irrefl _ hc).elim
  | pen a e =>
    rw [Terrain.palette_pen]
    have hs := a.lt_guest_iff.mp hc
    have h' : Earlier P t i (v a.stand) (p.cells a.stand) := by rw [hs]; exact h
    have hb : a.band t ≤ t.wide := by
      rw [Plan.Leaf.band, hs]
      exact (le_add_of_nonneg_right ht.fee_nonneg).trans (ht.fast_range a.cell).2
    exact (h' _ a.mem e).pull Prod.snd (fun _ hp => hp) le_rfl Set.Subset.rfl
      (fun _ _ _ _ => Set.Subset.rfl) hb

/-- Reindexed version. -/
theorem Earlier.terrain_pull {p : Plan} {v : Stand → Portfolio ρ}
    (h : Earlier P t i (v .ahead) p.ahead)
    {y r} (ht : t.Valid y r) (visits : p.visits) (f relax)
    {β ρ' : Type} {A : Ground β ρ' → Prop}
    {k : β × (ρ' → K) → Unit × (ρ → K)} (hk : Reindexes (Function.curry k) (Air P) A)
    {c : p.tune.Color} (hc : c.packet < (p.guestSeat visits).packet) :
    Portrait.On (D.Depth.D0 i.y.x) i.area (Office.eye i)
      ((((Passport.terrain p v f).reindex k).relax relax).palette t c) A := by
  change Portrait.On _ _ _
    ((((Passport.terrain p v f).relax relax).reindex k).palette t c) A
  rw [Terrain.palette_reindex]
  exact (h.terrain ht visits f relax hc).relabel k hk

end Silo.Passport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
