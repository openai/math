module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerDocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Eval

/-!
# Reframing a query

Interface from practices to symmetry of static-query outputs.
This handles changing snapshots and even the kind of survey (e.g.,
using cropped geometry). It suffices essentially to match the
bed, ink and cells, and the guest if present.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Crown Rotate

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [D.G.Office]
variable [Zoom]

/-- Changing the main survey (keeping both ledgers and all other parameters). -/
abbrev vary (b : Bundle) (q : Survey) : Bundle := { b with q }

/-! ## Comparing -/

namespace Practice

variable {b : Bundle} {z : Year} {q : Survey}
  {w : b.Rig z} {w' : (b.vary q).Rig z}
  {u : User w.agency} {u' : User w'.agency}
  {G : w.agency.board.Stack} {G' : w'.agency.board.Stack}
  (h : Practice w u G) (h' : Practice w' u' G')
  {φ : Map} {U : Set K4} {Y : Avg.Port} {c v v' : K}
include h h'

private theorem reply_of_sync {f : b.plan.tune.Note → Bool}
    {π : Equiv.Perm (b.alphabet z)}
    (k : ScoreSync φ U Y c f π w.agency.D (u.score (focus v)) (u'.score (focus v'))
      (u.ink 0 b.script.plays (focus v)) (u'.ink 0 (b.vary q).script.plays (focus v'))) :
    FieldMatch φ U (b.E v) ((b.vary q).E v') ∧
    PhaseMatch φ Y c 2 (b.H v) ((b.vary q).H v') := by
  let M (s t : MF × OH) := FieldMatch φ U s.1 t.1 ∧ PhaseMatch φ Y c 2 s.2 t.2
  have g := k.eval (d := w.agency.cap) fun _ h => h
  change M (b.E ((focus v).2 ()), b.H ((focus v).2 ()))
    ((b.vary q).E ((focus v').2 ()), (b.vary q).H ((focus v').2 ()))
  rw [← h.reply, ← h'.reply]
  have hu : IsLowerSet (Set.univ : Set b.plan.tune.Note) := fun _ _ _ _ => Set.mem_univ _
  exact ⟨g.e _ (.zero f), g.ham hu (.zero f)⟩

variable [Rotate.CrownTheory]

/-- Reply comparison. We only need to test pen ink in the slow stand.
The pilot and seed tests below concern only the guest, identified by
`Practice.single` and `Practice.pilot`. -/
theorem compare
    (f : Switch b.plan) (full : Bool)
    (pg : Equiv.Perm (Fin b.plan.cameo.colors))
    (dom : Domains φ U Y c Plate.fullBand Plate.fullBand)
    (bed : FieldMatch φ U (b.bed v) (b.bed v'))
    (slow : ∀ a (ha : a ∈ b.slow), CellMatch φ U Y c b.year b.t.slip.leaflet a
      (f.pen ⟨.now, a, ha⟩) full (b.t.lobby (b.l v) b.q) (b.t.lobby (b.l v') q))
    (fast : ∀ a (ha : a ∈ b.fast), CellMatch φ U Y c b.t'.slip.year b.t'.slip.leaflet a
      (f.pen ⟨.ahead, a, ha⟩) full (b.t'.lobby (b.l' v) .lite) (b.t'.lobby (b.l' v') .lite))
    (ink : ∀ a (ha : a ∈ b.slow), InkMatch φ U (b.year.pen a 20000)
      (f.pen ⟨.now, a, ha⟩) full (b.t.stave (b.l v) b.q a) (b.t.stave (b.l v') q a)
      b.staff (b.coat v a) (b.coat v' a))
    (pilot : ∀ g θ θ', PilotMatch φ U Y c f.guest Plate.fullBand Plate.fullBand
      ((u.guest g).line.pilot (focus v) θ) ((u'.guest g).line.pilot (focus v') θ'))
    (seed : ∀ g, GuestSeedMatch φ U f.guest pg
      ((u.guest g).single (focus v)) ((u'.guest g).single (focus v'))) :
    FieldMatch φ U (b.E v) ((b.vary q).E v') ∧
    PhaseMatch φ Y c 2 (b.H v) ((b.vary q).H v') := by
  suffices hm : CrownMatch φ U Y c f (fun _ => full)
      pg (badgePerm φ pg) w.agency.D u b.script.plays (focus v)
      u' (b.vary q).script.plays (focus v') from
    reply_of_sync h h' (hm.sync h.built.service.licensed h.built.booking h.use
      h'.built.service.licensed h'.built.booking h'.use)
  refine
    { domains := dom
      years := rfl
      leaflet i := ?_
      cell i := ?_
      guest g _ _ _ := pilot g _ _
      tone t := (b.silent t).elim
      coverage := ⟨h.built.service.licensed.down, fun _ h => h, ?_⟩
      token := TokenMatch.badge φ pg
      lambda := (φ.scalar_ofK _).symm
      bed := InSync.single 0 bed
      pen i _ _ _ := ?_
      guestSeed := seed
      toneSeed t := (b.silent t).elim }
  · change (w'.agency.terrain.stage (focus v') i).leaflet =
      (w.agency.terrain.stage (focus v) i).leaflet
    rw [h'.stage, h.stage]
    rcases i with ⟨_ | _, a, _⟩ <;> rfl
  · change CellMatch _ _ _ _ _ (w.agency.terrain.stage (focus v) i).leaflet ..
    rw [h.stage, h'.stage, h.years]
    rcases i with ⟨_ | _, a, ha⟩
    · exact fast a ha
    · exact slow a ha
  · intro n hn
    change (perm _ n).size ≤ b.year.depth
    rw [size_perm]
    exact hn
  · rw [h.stage, h'.stage]
    rcases i with ⟨_ | _, a, ha⟩
    · exact InkMatch.zero full
    · exact ink a ha

omit h' in
/-- Similar criterion for momentum dilation: only check the guest pilot. -/
theorem dilate
    (hc : 0 < c) (hy : PhaseDomain .ident Y c Plate.fullBand Plate.fullBand)
    (pilot : ∀ g θ, PilotMatch .ident Set.univ Y c false Plate.fullBand Plate.fullBand
      ((u.guest g).line.pilot (focus v) θ) ((u.guest g).line.pilot (focus v) θ)) :
    PhaseMatch .ident Y c 2 (b.H v) (b.H v) :=
  (reply_of_sync h (q := b.q) h <|
    (CrownGeometry.dilate h.built.service.licensed hc hy pilot
      (fun t => (b.silent t).elim)).sync_self
      h.built.service.licensed h.built.booking h.built.allows h.use).2

end Practice

/-! ## Varying the survey -/

variable [Rotate.CrownTheory] [Foyer.Seal] [Foyer.LinenTheory]

/-- For calls without guest, fast cells or ink. -/
theorem Quote.vary {b : Bundle} {ν e z ν' e' q}
    (h : b.Quote ν e z) (h' : (b.vary q).Quote ν' e' z) (v : K)
    (fast : b.fast = ∅) (guest : b.guest = false) (coat : b.coat v = 0)
    {U Y} (hd : Domains .ident U Y 1 Plate.fullBand Plate.fullBand)
    (cell : ∀ a ∈ b.slow, CellMatch .ident U Y 1 b.year b.t.slip.leaflet a false false
      (b.t.lobby (b.l v) b.q) (b.t.lobby (b.l v) q)) :
    Set.EqOn (b.E v) ((b.vary q).E v) U ∧ Set.EqOn (b.H v) ((b.vary q).H v) Y := by
  obtain ⟨_, _, _, p⟩ := h.practice
  obtain ⟨_, _, _, p'⟩ := h'.practice
  have no : ¬ b.plan.visits := by rw [Call.plan, guest]; exact Bool.false_ne_true
  obtain ⟨d, e⟩ := p.compare (v := v) (v' := v) p' .off false (Equiv.refl _) hd
    (by intro _ _; rw [Map.iso_ident, Iso.pos_ident, Map.mat_ident])
    cell (by intro _ ha; simp [fast] at ha)
    (by intro _ _; rw [coat]; exact InkMatch.zero false)
    (fun g => (no g).elim) (fun g => (no g).elim)
  constructor
  · intro x hx
    simpa using (d hx).symm
  · intro y hy
    simpa using (e hy).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bundle
