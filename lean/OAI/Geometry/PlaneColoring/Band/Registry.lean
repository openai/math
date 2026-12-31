module

public import OAI.Tactic.RelationalAlgebra.Front
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node
public import OAI.Geometry.PlaneColoring.BandScene
public import OAI.Geometry.PlaneColoring.Book.Base
public import OAI.Geometry.PlaneColoring.Angular.SweepHypotheses
public import OAI.Geometry.PlaneColoring.Angular.TuneCatalog
public import OAI.Geometry.PlaneColoring.Band.JointSweep
public import OAI.Geometry.PlaneColoring.Band.RayEscape
public import OAI.Geometry.PlaneColoring.Angular.OrientedSweep
public import OAI.Geometry.PlaneColoring.Band.RawRay
public import OAI.Geometry.PlaneColoring.Band.SpineSweep
public import OAI.Geometry.PlaneColoring.Angular.QuietPadding
public import OAI.Geometry.PlaneColoring.Angular.WitnessConditions
public import OAI.Geometry.PlaneColoring.Band.CanonicalCosets
public import OAI.Geometry.PlaneColoring.Band.Charge
public import OAI.Geometry.PlaneColoring.Band.NodePressure.Bounds
public import OAI.Geometry.PlaneColoring.Band.NodePressure.LexicographicPruning
public import OAI.Geometry.PlaneColoring.Band.Tree.LocalChecks
public import OAI.Geometry.PlaneColoring.Band.ArcConsistency
public import OAI.Geometry.PlaneColoring.Band.SupportIntersection
public import OAI.Geometry.PlaneColoring.SingleSymbolDemands
public import OAI.Geometry.PlaneColoring.Band.Lease
public import OAI.Geometry.PlaneColoring.Band.Projections
public import OAI.Geometry.PlaneColoring.Band.LinkRestriction
public import OAI.Geometry.PlaneColoring.Band.Star
public import OAI.Geometry.PlaneColoring.Band.Votes
public import OAI.Geometry.PlaneColoring.Band.Square.CornerTransport
public import OAI.Geometry.PlaneColoring.Band.Tube.Hearing
public import OAI.Geometry.PlaneColoring.Band.Tube.BeamPropagation
public import OAI.Geometry.PlaneColoring.Band.Tube.PinnedBar
public import OAI.Geometry.PlaneColoring.Band.Tube.PartialConstraints
public import OAI.Geometry.PlaneColoring.Band.Tube.Trial
public import OAI.Geometry.PlaneColoring.Band.Resolution
public import OAI.Geometry.PlaneColoring.Band.Air.Routes
public import OAI.Geometry.PlaneColoring.Band.Air.Support
public import OAI.Geometry.PlaneColoring.Band.Payoff.Obstructions

/-!
# Geometric rules used by the band certificate

Consider the arc-consistency rule `AC.arc`. Suppose a ray symbol `x` occurs
at a link. For every enabled query, `ArcConsistency.arc` gives a symbol `y`
that occurs together with `x` at that link. Their angular gap fits their
zones, and the query's candidate table contains a row with the key for `y`.
An enabled query with no compatible row therefore rules out `x`.

Each `rule` entry names the Lean theorem proving its conclusion from the
geometric hypotheses. All the entries use the same finite tables.
See `OAI.Tactic.RelationalAlgebra.Front` for how the registry associates
a Lean predicate with its packed representation.
-/

open OAI.Tactic

public section
namespace OAI.Geometry.PlaneColoring.Band

open Book Pipes Angular SIMD

ra_schema Registry where
  -- Shared tables and hypotheses
  param treeSize : Ctx
  param treeInfo : Table Tree.Entry
  param treeGroups : Table Bool
  param treeRoots : Table Ctx
  param treeMasks : Table Bool
  define d : Tree := ⟨treeSize, treeInfo, treeGroups, treeRoots, treeMasks⟩

  define A : Atlas := Book.base
  param normTable : Table GI
  param wantsTable : Table Wants
  define w : RayId → Wants := fun y => wantsTable.row y.toNat

  env (H : Cover) (s : Score H)
      [Sound] [Census s] [H.Good] [H.HasParity]
      [A.Correct] [A.Good s] [Angular.SweepHypotheses s]
      [d.Good] [CanonicalCosets.Good d normTable] (p : PreferredFrames d s)

  predicate N.Has := p.node.Has
  predicate N.Sym := p.node.Sym
  predicate N.Pair := p.node.Pair
  predicate N.Beat := p.node.Beat

  predicate E.Has := (edgeSetup A p w).Has
  predicate E.Sym := (edgeSetup A p w).Sym
  predicate E.Pair := (edgeSetup A p w).Pair
  predicate E.Beat := (edgeSetup A p w).Beat

  predicate Played := Played A p

  scalar J.d := fun (y : RayId) => (A.ray y).d

  -- Static tune catalog
  param catalogTunes : Table Tune
  param catalogBuckets : Table (BitVec 10)
  param catalogSlots : Table TuneId
  define catalog : Catalog := ⟨catalogTunes, catalogBuckets, catalogSlots⟩

  obligation catalogCheck : ∀ t, Catalog.Input A t → catalog.Listed t
  env (catalogOK : Catalog.Good A catalog)

  scalar Catalog.gid := catalog.gid
  scalar Catalog.rot := Catalog.rot
  scalar Catalog.get := catalog.get
  scalar Catalog.typ := Catalog.typ
  scalar Catalog.diag := Catalog.diag A
  scalar Catalog.edge := Catalog.edge A
  scalar Catalog.leFirst := Catalog.leFirst
  scalar Catalog.least := Catalog.least

  rule N.catalog := Catalog.rule A catalog catalogOK p.node

  -- Joint reachability and arc expansion
  predicate E.JReach := Joint.JReach A p w
  decreases E.JReach := Joint.jμ A p w
  scalar E.jsig := Joint.jsig A
  scalar E.jkey := Joint.jkey A
  scalar E.jgap := fun g => addCode g 2
  scalar E.jroot := Joint.jroot d
  rule E.pair_jl := Joint.pair_jl A p w
  rule E.pair_jr := Joint.pair_jr A p w
  rule E.jreach_root := Joint.jreach_root A p w

  predicate Cv.Arc := Joint.JointArc A p w
  rule Cv.pairs := Joint.pairs A p w
  rule Cv.expand := Joint.expand A p w
  rule Cv.start := Joint.start A p w

  -- Angular sweep
  scalar Six.rot := Six.rot (α := Q)
  scalar SlotId.flip := SlotId.flip

  scalar N.ty := (PreferredFrames.nodeParams d).ty
  scalar N.rev := (PreferredFrames.nodeParams d).rev
  scalar N.used := (PreferredFrames.nodeParams d).used
  scalar N.zone := (PreferredFrames.nodeParams d).zone
  scalar N.pipe := (PreferredFrames.nodeParams d).pipe
  scalar N.stones := (PreferredFrames.nodeParams d).stones
  scalar N.cells := (PreferredFrames.nodeParams d).cells
  scalar N.wants := (PreferredFrames.nodeParams d).wants

  predicate N.Serial := p.node.Serial
  predicate N.Parallel := p.node.Parallel
  predicate N.Note := p.node.Note
  predicate N.SReach := p.node.SReach
  predicate N.PReach := p.node.PReach
  decreases N.SReach := p.node.sμ
  decreases N.PReach := p.node.pμ

  rule N.has_demand := p.node.has_demand
  rule N.sym_facts := p.node.sym_facts
  rule N.sym_diag := p.node.sym_diag
  rule N.sym_demand := p.node.sym_demand
  rule N.pair_facts := p.node.pair_facts
  rule N.pair_swap := p.node.pair_swap
  rule N.sym_serial := p.node.sym_serial
  rule N.pair_serial := p.node.pair_serial
  rule N.serial_facts := p.node.serial_facts
  rule N.serial_note := p.node.serial_note
  rule N.parallel_note := p.node.parallel_note
  rule N.note_serial := p.node.note_serial
  rule N.note_parallel := p.node.note_parallel
  rule N.note_pin := p.node.note_pin
  rule N.parallel_facts := p.node.parallel_facts
  rule N.beat_facts := p.node.beat_facts
  rule N.beat_shift := p.node.beat_shift
  rule N.beat_pin := p.node.beat_pin
  rule N.beat_seed := p.node.beat_seed
  rule N.beat_demand := p.node.beat_demand
  rule N.beat_has := p.node.beat_has
  rule N.parallel_static := p.node.parallel_static
  rule N.serial_reach := p.node.serial_reach
  rule N.parallel_reach := p.node.parallel_reach
  rule N.sreach_step := p.node.sreach_step
  rule N.preach_step := p.node.preach_step
  rule N.note_pair := p.node.note_pair (fun _ _ _ => rfl)
  rule N.beat_pair := p.node.beat_pair (fun _ _ _ => rfl)
  rule N.beat_self := p.node.beat_self (fun _ _ _ => rfl)

  scalar E.ty := (edgeParams A w d).ty
  scalar E.rev := (edgeParams A w d).rev
  scalar E.used := (edgeParams A w d).used
  scalar E.zone := (edgeParams A w d).zone
  scalar E.pipe := (edgeParams A w d).pipe
  scalar E.stones := (edgeParams A w d).stones
  scalar E.cells := (edgeParams A w d).cells
  scalar E.wants := (edgeParams A w d).wants

  predicate E.Serial := (edgeSetup A p w).Serial
  predicate E.Parallel := (edgeSetup A p w).Parallel
  predicate E.Note := (edgeSetup A p w).Note
  predicate E.SReach := (edgeSetup A p w).SReach
  predicate E.PReach := (edgeSetup A p w).PReach
  decreases E.SReach := (edgeSetup A p w).sμ
  decreases E.PReach := (edgeSetup A p w).pμ

  rule E.has_demand := (edgeSetup A p w).has_demand
  rule E.sym_facts := (edgeSetup A p w).sym_facts
  rule E.sym_diag := (edgeSetup A p w).sym_diag
  rule E.sym_demand := (edgeSetup A p w).sym_demand
  rule E.pair_facts := (edgeSetup A p w).pair_facts
  rule E.pair_swap := (edgeSetup A p w).pair_swap
  rule E.sym_serial := (edgeSetup A p w).sym_serial
  rule E.pair_serial := (edgeSetup A p w).pair_serial
  rule E.serial_facts := (edgeSetup A p w).serial_facts
  rule E.serial_note := (edgeSetup A p w).serial_note
  rule E.parallel_note := (edgeSetup A p w).parallel_note
  rule E.note_serial := (edgeSetup A p w).note_serial
  rule E.note_parallel := (edgeSetup A p w).note_parallel
  rule E.note_pin := (edgeSetup A p w).note_pin
  rule E.parallel_facts := (edgeSetup A p w).parallel_facts
  rule E.beat_facts := (edgeSetup A p w).beat_facts
  rule E.beat_shift := (edgeSetup A p w).beat_shift
  rule E.beat_pin := (edgeSetup A p w).beat_pin
  rule E.beat_seed := (edgeSetup A p w).beat_seed
  rule E.beat_demand := (edgeSetup A p w).beat_demand
  rule E.beat_has := (edgeSetup A p w).beat_has
  rule E.parallel_static := (edgeSetup A p w).parallel_static
  rule E.serial_reach := (edgeSetup A p w).serial_reach
  rule E.parallel_reach := (edgeSetup A p w).parallel_reach
  rule E.sreach_step := (edgeSetup A p w).sreach_step
  rule E.preach_step := (edgeSetup A p w).preach_step

  rule E.sym_zone := (edgeSetup A p w).sym_zone
  rule E.sym_exit := (edgeSetup A p w).sym_exit (raySig A) (raySig_regular A p w)

  rule N.note_oriented := p.node.note_oriented
  rule N.preach_oriented := p.node.preach_oriented
  rule E.note_oriented := (edgeSetup A p w).note_oriented
  rule E.preach_oriented := (edgeSetup A p w).preach_oriented

  -- Coordinate normalizations for angular candidate joins.
  scalar Raw.ty := fun (k : Link) (r : Bool) => k.sp.ty r
  scalar Raw.g := fun (k : Link) (r : Bool) => (k.port r).g
  scalar Raw.q := fun (x : RayId) (r : Bool) => (A.ray x).q r
  scalar Raw.q' := portPipe A
  scalar Raw.inverse := fun (g : GI) (q : Q) => g.inv.q q
  scalar Raw.quiet := quiet
  scalar Raw.valid := Q.valid
  scalar Raw.tone := tone
  scalar Raw.relative := fun (g : GI) (b : Bool) => b ^^ g.rev
  scalar Raw.invTone := fun (g : GI) (t : Ty) (z : Tone) =>
    tone (g.inv.q (hush t z)) false
  scalar Raw.toneAct := fun (g : GI) (t : Ty) (z : Tone) =>
    tone (g.q (hush t z)) false
  scalar Raw.mask := fun (r : Demand EdgeMark) => (d.get r.mark.mark).mask

  rule E.raw := ray_legal A p w
  rule E.pair_port := pair_port A p w

  predicate E.SpineReach := (spineSetup A p w).SReach
  decreases E.SpineReach := (spineSetup A p w).sμ
  rule E.spine_step := spine_step A p w
  rule E.spine_reach := spine_reach A p w

  -- Canonical coset representatives
  param normTags : Table (Bool × Ty)
  obligation canonTag : ∀ i, CanonicalCosets.tagOk d normTags i
  obligation canonRep : ∀ k g, CanonicalCosets.repOk d normTable normTags k g
  obligation canonUnique : ∀ k g h, CanonicalCosets.uniqueOk d normTable normTags k g h

  -- Charges
  param chargeN : Charge.Id
  param chargeRows : Table Charge.Row
  param chargeIds : Table Charge.Id
  param chargeSides : Table Bool
  define charge : Charge := ⟨chargeN, chargeRows, chargeIds, chargeSides⟩
  obligation chargeStart : ∀ k p, charge.Start d k p
  obligation chargeSweep : ∀ i j y, charge.Sweep A i j y

  -- Node context pressure
  env [d.PriorOK] [d.Capacity s] [p.Optimal]

  scalar N.TreeGet := d.get
  scalar N.Flip := GapI.flip

  predicate N.Covered := NodePressure.Covered d
  predicate N.Deficit := NodePressure.Deficit p
  decreases N.Deficit := NodePressure.μ

  rule N.covered := NodePressure.covered d
  rule N.has_up := NodePressure.has_up p
  rule N.sym_up := NodePressure.sym_up p
  rule N.pair_up := NodePressure.pair_up p
  rule N.beat_up := NodePressure.beat_up p
  rule N.has_proj := NodePressure.has_proj p
  rule N.SymOK := NodePressure.sym_ok p
  rule N.sym_proj := @NodePressure.sym_proj _ _ _ _ p (show A.Good s from inferInstance)
  rule N.pair_proj := @NodePressure.pair_proj _ _ _ _ p (show A.Good s from inferInstance)
  rule N.pair_nonempty := @NodePressure.pair_nonempty _ _ _ _ p (show A.Good s from inferInstance)
  rule N.beat_proj := NodePressure.beat_proj p
  rule N.rotate := NodePressure.rotate p
  rule N.k_free := NodePressure.k_free p
  rule N.flip := NodePressure.flip p
  rule N.credit := NodePressure.credit p
  rule N.presence := NodePressure.presence p
  rule N.seek_one := NodePressure.seek_one p
  rule N.seek := NodePressure.seek p
  rule N.capacity := NodePressure.capacity p
  rule N.perturb := NodePressure.perturb p
  scalar N.Gaps := Base.gaps
  rule N.spark := NodePressure.spark p

  -- Lexicographic test with an anchor dyad
  predicate N.Lost := NodePressure.Lost p
  predicate N.Bad := NodePressure.Bad p
  decreases N.Bad := NodePressure.badSize
  rule N.lost_credit := NodePressure.lost_credit p
  rule N.bad_flip := NodePressure.bad_flip p
  rule N.bad_walk := NodePressure.bad_walk p

  -- Local checks on the context tree
  param treeInv : Table Ctx
  param treeRep : Table Ctx
  param treeKSize : BitVec 21
  param treeMSize : BitVec 34
  define treeHints : Tree.Checks.Hints := ⟨treeInv, treeRep, treeKSize, treeMSize⟩

  obligation treeRoot : ∀ t, Tree.Checks.atRoot d t
  obligation treeChildren : ∀ i, Tree.Checks.children d i
  obligation treeRootK : ∀ t g, Tree.Checks.rootK d t g
  obligation treeNode : ∀ i, Tree.Checks.atNode d treeHints i
  obligation treeClosureK : ∀ k g h, Tree.Checks.closureK d treeHints k g h
  obligation treeUpK : ∀ i g, Tree.Checks.upK d treeHints i g
  obligation treeMasksOK : ∀ i g p, Tree.Checks.masks d treeHints i g p

  -- Arc consistency
  rule AC.arc := ArcConsistency.arc A w p
  rule AC.pivot := ArcConsistency.pivot A p w

  scalar AC.hit := ArcConsistency.hit d
  scalar AC.key := ArcConsistency.key
  scalar AC.zone := ArcConsistency.zone A
  scalar AC.value := ArcConsistency.value A
  scalar AC.ok := ArcConsistency.ok A w
  scalar AC.query := ArcConsistency.query A d
  scalar AC.enabled := ArcConsistency.enabled d
  scalar AC.twice := ArcConsistency.twice d
  scalar AC.fits := ArcConsistency.fits
  scalar AC.sp := fun (x : RayId) => (A.ray x).sp
  scalar AC.dyad := Book.Base.gaps
  scalar AC.act := GI.q
  scalar AC.gap := GI.gap
  scalar AC.core := ArcConsistency.core d
  scalar AC.half := ArcConsistency.half d
  scalar AC.has := ArcConsistency.has
  scalar AC.port := Link.port
  scalar AC.q := fun (x : RayId) (r : Bool) => (A.ray x).q r
  scalar AC.fromPivot := fun (z : GapI) (r : Bool) => if r then z.opp else z
  scalar AC.middle := Spine.pivot

  rule AC.trim := @ArcConsistency.trim _ _ _ p w _ _ (inferInstanceAs A.Correct) (inferInstanceAs (A.Good s)) _

  -- Support intersections
  param bothEpoch : Epoch
  param bothCount : SupportIntersection.Idx
  param bothSlots : Table SupportIntersection.Slot
  param bothBounds : Table SupportIntersection.Idx
  param bothInfo : Table SupportIntersection.Info
  param bothSteps : Table (GI × GI)
  define bothD : SupportIntersection.Directory :=
    ⟨bothEpoch, bothCount, bothSlots, bothBounds, bothInfo, bothSteps⟩

  obligation bothStepCheck : ∀ k g, bothD.StepCheck normTable k g
  obligation bothCtxCheck : ∀ i, bothD.CtxCheck d i
  obligation bothSlotCheck : ∀ i, bothD.SlotCheck normTable i
  env (bothComplete : bothD.Complete p)

  predicate Both.Cross := SupportIntersection.Cross (s := s) A
  predicate Both.Seen := SupportIntersection.Seen A p bothD
  decreases Both.Seen := SupportIntersection.width

  rule Both.pair := SupportIntersection.pair A p w
  rule Both.seen := SupportIntersection.seen A p bothD bothComplete
  rule Both.join := SupportIntersection.join A p bothD
  rule Both.has := SupportIntersection.has A p w bothD
  rule Both.ray := SupportIntersection.ray A p w bothD
  rule Both.label := SupportIntersection.label A p bothD

  -- Single-symbol demands
  rule E.ask_zone := (edgeSetup A p w).ask_zone
  rule E.ask_mark := (edgeSetup A p w).ask_mark
  rule E.ask_hit := ask_hit A p w
  scalar Drop.ty := fun (ctx : Ctx) => d.ty ctx
  scalar Drop.mask := fun (m : Mark) => (d.get m).mask
  scalar Drop.gap := fun (x : RayId) (r : Bool) => (A.ray x).gap r

  -- Port whitelists
  param leaseInfo : Table Lease.Info
  param leaseKinds : Table Lease.Groups
  param leaseBound : BitVec 27
  define leaseDir : Lease.Directory := ⟨leaseInfo, leaseKinds, leaseBound⟩
  obligation leaseCheck : ∀ i, leaseDir.Ok d i
  env (leaseOK : leaseDir.Good d)

  predicate Lease.Station := Lease.Station p normTable
  scalar Lease.front := d.front
  rule Lease.arrive := Lease.arrive A p w normTable
  rule Lease.half := Lease.half A p w normTable
  rule Lease.node := Lease.node p normTable
  rule Lease.step := Lease.step p normTable leaseDir leaseOK

  -- Projections to nodes and lower contexts
  rule E.SymStatic := Projections.sym_static A p w
  rule E.Beat.node := Projections.beat_node A p w
  rule E.HasLower := Projections.has_lower A p w
  rule E.SymLower := Projections.sym_lower A p w
  rule E.HasNode := Projections.has_node A p w normTable
  rule E.SymNode := Projections.sym_node A p w normTable
  rule E.PairNode := Projections.pair_node A p w normTable
  rule E.SymFront := Projections.sym_front A p w normTable
  rule E.Play := Projections.play A p w

  -- Link restrictions
  rule E.HasSlice := has_slice A p w
  rule E.SymSlice := sym_slice A p w
  rule E.PairSlice := pair_slice A p w

  -- Triples at a star
  predicate E.Triple := Star.Triple s
  rule E.TripleReroot := Star.reroot s
  rule E.TripleLift := Star.lift A p w
  rule E.TripleProject := Star.project A p w

  rule Vote := Votes.challenge A p w normTable

  -- Corner transport in a square
  predicate Sq.Any := Square.Any A s
  predicate Sq.One := Square.One A p normTable
  predicate Sq.Two := Square.Two A p normTable
  predicate Sq.Full := Square.Full A p normTable

  scalar Sq.reached := Square.reached A
  scalar Sq.Ready := Square.Ready d normTable
  scalar Sq.port := Scene.port

  rule Sq.any_valid := Square.any_valid A s
  rule Sq.one_any := Square.one_any A p normTable
  rule Sq.one_double := Square.one_double A p normTable
  rule Sq.two_one := Square.two_one A p normTable
  rule Sq.two_swap := Square.two_swap A p normTable
  rule Sq.full_any := Square.full_any A p normTable
  rule Sq.full_one := Square.full_one A p normTable
  rule Sq.full_two := Square.full_two A p normTable
  rule Sq.full_played := Square.full_played A p normTable
  rule Sq.full_dummy := Square.full_dummy A p normTable
  rule Sq.any_extend := Square.any_extend A p normTable
  rule Sq.one_extend := Square.one_extend A p normTable
  rule Sq.two_extend := Square.two_extend A p normTable
  rule Sq.any_one := Square.any_one A p normTable

  rule Sq.any_bar := Square.any_bar A p w
  rule Sq.one_bar := Square.one_bar A p w normTable
  rule Sq.one_inverse := Square.one_inverse A p normTable
  rule Sq.two_bar := Square.two_bar A p w normTable
  rule Sq.edge_any := Square.edge_any A p w
  rule Sq.edge_two := Square.edge_two A p w normTable

  param turnCount : Square.TurnId
  param turnTable : Table Square.Turn
  param turnPos : Table (BitVec 6)
  param turnSteps : Table Square.Step
  define turns : Square.Turns := ⟨turnCount, turnTable, turnPos, turnSteps⟩
  obligation turnsCheck : ∀ j t, turns.Ok A j t
  env (turnsOK : ∀ j t, turns.Ok A j t)

  predicate Sq.Through := Square.Through A p
  rule Sq.edge_through := Square.edge_through A p w normTable
  rule Sq.turn_through := Square.turn_through A p w normTable turns turnsOK

  -- Square and ray data used in tube checks
  scalar Micro.pin := fun (u : SqId) => (A.square u).d
  scalar Micro.zone := fun (g : GapI) (z : Zone) => feasible g z.db z.da

  scalar Micro.guard := fun (u : SqId) (b : BarId) => b.ult A.nb && u == (A.bar b).sq
  scalar Micro.spine := Square.spine A
  scalar Micro.corner := fun (b : BarId) (r : Bool) => (A.bar b).ix r
  scalar Micro.frame := fun (b : BarId) (r : Bool) => (A.bar b).g r

  scalar Micro.sp := fun (y : RayId) => (A.ray y).sp
  scalar Micro.gap := fun (y : RayId) => (A.ray y).d
  scalar Micro.turn := fun (g : GI) (y : RayId) (r : Bool) => g.inv.q ((A.ray y).q r)

  -- Tube assignments
  scalar T.anchorHit := Tube.anchorHit A w d

  predicate T.Assign := Tube.Assign A p normTable

  rule T.assign_any := Tube.assign_any A p normTable
  rule T.assign_idx := Tube.assign_idx A p normTable
  rule T.assign_edge := Tube.assign_edge A p normTable
  rule T.assign_next := Tube.assign_next A p normTable
  rule T.assign_part := Tube.assign_part A p normTable
  rule T.assign_less := Tube.assign_less A p normTable
  rule T.start_one := Tube.start_one A p normTable
  rule T.start_two := Tube.start_two A p normTable
  rule T.entry := Tube.entry A p w normTable

  -- Pinned links
  scalar Pin.test := Tube.testLink d normTable A w
  scalar Pin.x := fun (t : BarId) => (A.bar t).y
  scalar Pin.delta := Tube.pinnedGap A
  scalar Pin.matchesRay := fun (t : BarId) (y : RayId) (x : Tube.Shot) =>
    y.ult A.nr && A.ray y == Tube.projected A t x

  rule T.pinned := Tube.pinned A p w normTable

  -- The tube sweep
  scalar T.q := Tube.Shot.q
  scalar T.sig := Tube.sig
  scalar T.form := Tube.form A
  scalar T.MarkValid := Tube.MarkValid d
  scalar T.MarkHit := Tube.MarkHit d
  scalar T.validHas := Tube.validHas A d
  scalar T.validSym := Tube.validSym A d
  scalar T.hit := Tube.hit d
  scalar T.atPort := Tube.atPort A
  scalar T.projectGap := Tube.projectGap A
  scalar T.projectPipe := Tube.projectPipe A

  predicate T.Has := (Tube.sweep A p).Has
  predicate T.Sym := (Tube.sweep A p).Sym
  predicate T.Pair := (Tube.sweep A p).Pair
  predicate T.Escape := (Tube.sweep A p).Escape Tube.sig
  decreases T.Escape := (Tube.sweep A p).escapeμ Tube.sig
  predicate T.Vote := Tube.Vote A p

  rule T.sym_facts := (Tube.sweep A p).sym_facts
  rule T.pair_facts := (Tube.sweep A p).pair_facts
  rule T.sym_escape := (Tube.sweep A p).sym_escape Tube.sig (Tube.sigRegular A p)
  rule T.escape_step := (Tube.sweep A p).escape_step Tube.sig

  rule T.enter := Tube.enter A p normTable
  rule T.node := Tube.node A p
  rule T.bar := Tube.bar A p w normTable
  rule T.hearing := Tube.hearing A p w normTable
  rule T.vote := Tube.vote A p
  rule T.has_need := Tube.has_need A p
  rule T.sym_need := Tube.sym_need A p

  -- Partial assignments
  scalar T.retain := Tube.retain
  predicate T.Part := Tube.Part A p
  rule T.has_part := Tube.has_part A p
  rule T.vote_part := Tube.vote_part A p
  rule T.part_full := Tube.part_full A p

  -- Compatibility and exit tests
  scalar T.compat := (Tube.parameters A d).compat
  scalar T.region := Tube.Test.region
  scalar T.atCorner := Tube.Test.atCorner
  scalar T.allowZone := Tube.ZFilter.allows
  scalar T.allowPipe := Tube.QFilter.allows d
  scalar T.needTest := Tube.needTest
  scalar T.windowTest := Tube.windowTest A
  scalar T.exitTest := Tube.exitTest

  predicate T.Trial := Tube.Trial A p
  decreases T.Trial := Tube.trialμ
  rule T.trial_less := Tube.trial_less A p
  rule T.resolve_mask := Resolution.mask (Tube.Trial A p)

  rule T.trial_pair := Tube.trial_pair A p
  rule T.trial_zone := Tube.trial_zone A p
  rule T.trial_pipe := Tube.trial_pipe A p
  rule T.trial_has := Tube.trial_has A p
  rule T.trial_vote := Tube.trial_vote A p
  rule T.trial_need := Tube.trial_need A p
  rule T.trial_exit := Tube.trial_exit A p

  -- Geometric supports for jets and sights
  predicate Air.Tests := Air.Tests
  predicate Air.Jet := Air.Jet p
  predicate Air.Draw := Air.Draw p
  predicate Air.Breeze := Air.Breeze p
  predicate Air.Post := Air.Post A p normTable
  predicate Air.Flight := Air.Flight A p normTable
  predicate Air.Sight := Air.Sight p

  rule Air.tests_imp := Air.tests_imp
  rule Air.jet_press := Air.jet_press A p normTable
  rule Air.project_jet := Air.project_jet A p normTable
  rule Air.draw_hits := Air.draw_hits p
  rule Air.breeze_wind := Air.breeze_wind p
  rule Air.flight_find := Air.flight_find A p normTable
  rule Air.two_path := Air.two_path A p normTable

  predicate Air.Spin := Air.Spin
  predicate Air.Station := Air.Station A s
  predicate Air.Deflect := Air.Deflect
  predicate Air.SightRow := Air.SightRow A s

  rule Air.spin_info := Air.spin_info
  rule Air.station_info := Air.station_info A s
  rule Air.deflect_info := Air.deflect_info
  rule Air.sightRow_info := Air.sightRow_info A s
  rule Air.post_course := Air.post_course A p normTable
  rule Air.sight_seek := Air.sight_seek A p normTable

  predicate Air.Aim := Air.Aim A p normTable
  rule Air.aim_info := Air.aim_info A p normTable
  rule Air.post_reach := Air.post_reach A p normTable

  -- Payoff inequalities for nodes, pipes, spacings and links
  param payRows : SIMD.Table Payoff.BiasRow
  param payIndex : SIMD.Table Payoff.Slot
  define biases : Payoff.Biases := ⟨payRows,payIndex⟩

  predicate PayNode := Payoff.FailNode p biases
  rule payNode := Payoff.FailNode.out (p := p) (t := biases)
  predicate PayPipe := Payoff.FailPipe p biases
  rule payPipe := Payoff.FailPipe.out (p := p) (t := biases)
  predicate PaySpacing := Payoff.FailSpacing p biases
  rule paySpacing := Payoff.FailSpacing.out (p := p) (t := biases)
  predicate PayLink := Payoff.FailLink p biases A w
  rule payLink := Payoff.FailLink.out (p := p) (t := biases) (A := A) (w := w)

end OAI.Geometry.PlaneColoring.Band
