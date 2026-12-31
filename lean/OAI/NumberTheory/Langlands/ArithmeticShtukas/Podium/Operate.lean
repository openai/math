module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Ops
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.Water
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.AirAt

/-!
# Operating the permanent pencils
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission Galley

variable {K : Ac.{0}} [Tensor K] {S : Store} {r : S.Routes}
    [Serre.Available.{0}]
    {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
    {s : ℕ → ℕ} {d : ℕ} {x : Panel}
    {F : Face} {L : Layout S} {σ : Type} [Fintype σ] {D : Daylot σ}


/-- Issue the pencil on every larger face, already licensed for
small, big, cache and joint there as well. -/
private theorem issueLoops [LooperLaw] (h : e.Air s F) (ok : D.Ok F s) :
    ∃ (t : Looper a.port a.recd D) (t' : Looper o.port o.recd D),
      (∀ ⦃F'⦄, F ⊆ F' → a.Good s F' → t.Spans F') ∧
      (∀ ⦃F'⦄, F ⊆ F' → o.Good s F' → t'.Spans F') ∧
      t.Echo t' e.scope := by
  obtain ⟨_,l⟩ := h.left
  obtain ⟨_,r⟩ := h.right
  obtain ⟨t,t',tl,tr,echo⟩ := LooperLaw.issue a.port o.port
    rfl ok l r h.ignited.stable.calendar h.ignited.replicate
    (h.ignited.stable.accepts h.links l.sound r.sound)
  exact ⟨t,t', fun _ sub ⟨_,g⟩ => tl sub g, fun _ sub ⟨_,g⟩ => tr sub g, echo⟩

private theorem issueSeat [LooperLaw] (h : e.Seat s d x) (u : Arc e g) :
    ∃ ax : u.Arch s d x, ax.Paso := by
  obtain ⟨t,t',tl,tr,echo⟩ := issueLoops h.air h.ready.ok.pair
  obtain ⟨stamp⟩ := u.post h.sync
  obtain ⟨zip⟩ := echo.zip u.helm
  exact ⟨⟨t,t',stamp,zip⟩, h, tl le_rfl h.air.left, tr le_rfl h.air.right, echo, @tl, @tr⟩


private theorem ripe (h : a.Good s F) (l : PencilLayout r L) :
    a.port.Ripe a.recd F L := by
  obtain ⟨_,age⟩ := h.atLayout l.valid
  exact ⟨_,_,_,age⟩

private theorem souvenir [Shuttle.TicketLaw] (h : a.Good s F) (l : PencilLayout r L) :
    (a.dock F L).Souvenir s := by
  obtain ⟨_,age⟩ := h.atLayout l.valid
  exact age.gift

/-- An auxiliary full-grid pencil suffices to warm the room;
in particular we can open a dock on the joint face. -/
private theorem warmed [Shuttle.TicketLaw] [BrewLaw] (h : a.Good s F)
    {t : Looper a.port a.recd (D.pair F s)} (ok : D.Ok F s) (sp : t.Spans F) :
    a.Warmed s F where
  opened l :=
    let brewed := (ripe h l).brewed .direct
    ⟨l.valid, brewed.ready, _, _, _, (t.cup F).aperture,
      brewed.opens (sp.good l.valid l.roles) (ok.wash 0)⟩
  titled l := ⟨((ripe h l).brewed .direct).ready, trivial, s, souvenir h l⟩
  souvenir l := souvenir h l

private theorem warmBoth [LooperLaw] [Shuttle.TicketLaw] [BrewLaw] (h : e.Air s F) :
    a.Warmed s F ∧ o.Warmed s F := by
  let D : Daylot Empty := ⟨Empty.elim, Empty.elim⟩
  have ok : D.Ok F s := ⟨fun a => a.elim, fun a => a.elim⟩
  obtain ⟨_,_,l,r,-⟩ := issueLoops h ok.pair
  exact ⟨warmed h.left ok (l le_rfl h.left), warmed h.right ok (r le_rfl h.right)⟩

private theorem ready [Shuttle.TicketLaw] [BrewLaw]
    (h : a.Good s x.F) (hx : x.Ready s d)
    {t : Looper a.port a.recd (x.day s d)} (sp : t.Spans x.F) :
    a.PencilReady s d x t := by
  have good {L} (l : PencilLayout r L) := sp.good l.valid l.roles
  have shift (v : a.bow.Lad x.F Layout.R₂) : ((t.cup x.F).shift v).Good (small r) :=
    (good .big).shift (L := big r) v ⟨Set.subset_union_right, le_rfl⟩ Set.subset_union_left
      (Layout.disjoint.mono_left Layout.sub₂)
  exact {
    toWarmed := warmed h hx.ok sp
    good := good
    opens := fun l => (good l).opens (ripe h l) (hx.ok.wash 0) .direct
    shift_good := shift
    shift_opens := fun v =>
      (shift v).opens (ripe h .small) (hx.ok.wash (x.F.pack v.width + 0)) .direct
  }

/-- Bare emission chooses the wake on the standard representative. -/
private theorem awake [BareLaw] [LooperLaw] [Shuttle.TicketLaw] [BrewLaw]
    (u : Arc e g) (h : e.Air s F) (l : PencilLayout r L) :
    Nonempty (u.Awake F L) := by
  obtain ⟨lft,rgt⟩ := warmBoth h
  have emits : (e.projector F L).Emits .direct (a.dock F L).screen (o.dock F L).screen
      1 (e.send F L) :=
    (BareLaw.valid _ _).emits (k := e.shift L) (h.atLayout u.adjusts l.toAllowed)
  obtain ⟨carry⟩ := emits.carries
  exact ⟨{
    left := lft.opened l
    right := rgt.opened l
    le := show Seal.Mode.direct ≤ .direct from le_rfl
    runs := ⟨1, by rw [Link.pass, DG.DMap.mk_rep]; exact emits.shows⟩
    coast := u.coast l.toAllowed
    admits := emits.admits
    carry := carry
  }⟩

omit [Serre.Available] in
public theorem archLaw [BareLaw] [LooperLaw] [Shuttle.TicketLaw] [BrewLaw] : ArchLaw where
  works u := {
    awake := fun h _ => awake u h.air
    left_warm := fun h => (warmBoth h.air).1
    right_warm := fun h => (warmBoth h.air).2
    issue := fun h => issueSeat h u
    left_ready := fun h => ready h.seat.air.left h.seat.ready h.left
    right_ready := fun h => ready h.seat.air.right h.seat.ready h.right
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
