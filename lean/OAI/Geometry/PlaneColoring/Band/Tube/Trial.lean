module

public import OAI.Geometry.PlaneColoring.Band.Tube.Hearing

/-!
# Single-shot challenges for Tube

A Trial isolates the search for a shot passing unary tests. Sometimes it
is conditioned on a previous anchor shot; we always keep a pair (possibly
the diagonal). This layer supports reasoning about conflicts among fields:
the zone and pipes of these shots, their gap, corner ports, and a test ticket.
Challenges on a shot may change anchor/test and recur with a smaller rank.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Tube
open Pipes Book Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s)

abbrev Letters := Mask × Mask × Mask × Mask

def letterAt (l : Letters) (i : Ix) : Mask :=
  if i == 0 then l.1 else if i == 1 then l.2.1 else if i == 2 then l.2.2.1 else l.2.2.2

def cellsOf (z : Zone) (side : Bool) : Cells :=
  ⟨cell z.da side, cell z.db side⟩

def zoneOpen (z : Zone) : Bool := isOpenGap z.da && isOpenGap z.db

abbrev Case := BitVec 3
def across (i : Ix) : Case := i.setWidth 3 + 1

/-- Test ticket. Tag zero: target zone. One: corner marker.
Two: project to a prescribed ray (axis, gap on that axis, two pipes).
Three: exit from prescribed signature. Unused fields padded. -/
structure Test where
  tag : BitVec 2 := 0
  zone : Zone := ⟨0,0⟩
  i : Ix := 0
  g : GI := 0
  m : Mark := 0
  axis : Bool := false
  gap : GapI := 0
  j : Ix := 0
  qi : Q := 0
  qj : Q := 0
  side : Bool := false
  cells : Cells := ⟨0,0⟩
  letters : Letters := (0,0,0,0)
  which : Case := 0
deriving Codec

structure ZFilter where
  tag : BitVec 2 := 0
  zone : Zone := ⟨0,0⟩
  axis : Bool := false
  gap : GapI := 0
  side : Bool := false
  cells : Cells := ⟨0,0⟩
  boundary : Bool := false
deriving Codec

structure QFilter where
  tag : BitVec 2 := 0
  g : GI := 0
  m : Mark := 0
  q : Q := 0
  side : Bool := false
  letter : Mask := 0
  turn : Bool := false
deriving Codec

def Test.region (t : Test) : ZFilter :=
  ⟨t.tag, t.zone, t.axis, t.gap, t.side, t.cells, t.which == 0⟩

def Test.atCorner (t : Test) (i : Ix) : QFilter :=
  if t.tag == 1 && i == t.i then { tag := 1, g := t.g, m := t.m }
  else if t.tag == 2 && (i == t.i || i == t.j) then
    { tag := 2, q := if i == t.i then t.qi else t.qj }
  else if t.tag == 3 then
    { tag := 3, side := t.side, letter := letterAt t.letters i, turn := t.which == across i }
  else {}

def ZFilter.allows (r : ZFilter) (z : Zone) : Bool :=
  if r.tag == 0 then z == r.zone
  else if r.tag == 2 then (if r.axis then z.db else z.da) == r.gap
  else if r.tag == 3 then cellsOf z (!r.side) == r.cells && !(zoneOpen z == r.boundary)
  else true

def QFilter.allows (d : Tree) (r : QFilter) (q : Q) : Bool :=
  if r.tag == 1 then d.hit r.m (r.g.q q)
  else if r.tag == 2 then q == r.q
  else if r.tag == 3 then
    q.letter (!r.side) == r.letter && (!r.turn || q.letter r.side != r.letter)
  else true

def Test.admits (d : Tree) (t : Test) (x : Shot) : Prop :=
  t.region.allows x.z ∧ ∀ i, (t.atCorner i).allows d (x.q i)

def needTest (k : Scene) (r : Need) : Test :=
  if r.cell then { zone := r.z }
  else { tag := 1, i := r.i, g := (k.port r.i).g, m := r.m }

lemma admits_need (k : Scene) (r : Need) (y : Shot) (h : hit d k r y) :
    (needTest k r).admits d y := by
  unfold needTest
  split
  next hr =>
    exact ⟨by simpa [hit, hr, Test.region, ZFilter.allows] using h, fun _ => rfl⟩
  next hr =>
    simp only [hit, hr] at h
    refine ⟨rfl, fun i => ?_⟩
    by_cases hi : i == r.i
    · have he := eq_of_beq hi
      subst i
      simpa [Test.atCorner, QFilter.allows, MarkHit] using h
    · simp [Test.atCorner,hi,QFilter.allows]

/-- Window ticket: ray equivalent information in canonical square coordinates. -/
def windowTest (b : BarId) (y : RayId) : Test :=
  let bar := A.bar b
  let h := (bar.g false).gap (A.ray y).d
  let g := if ixBit (bar.ix false) bar.j then h.opp else h
  let r := !((bar.ix false).ult (bar.ix true))
  { tag := 2, axis := bar.j, gap := g, i := bar.ix r, j := bar.ix (!r)
    qi := projectPipe A b r y, qj := projectPipe A b (!r) y }

private lemma back_gap (g : GI) (i : Bool) (d : GapI) (hd : d.valid) :
    let a := if i then d.opp else d
    let b := g.gap (g.gap a)
    d = if i then b.opp else b := by
  unfold GI.gap
  generalize g.rev = r
  revert r i d
  decide

lemma admits_window (b : BarId) (y : RayId) (x : Shot) (hy : Projects A b x y)
    (ha : x.z.da.valid) (hb : x.z.db.valid) :
    (windowTest A b y).admits d x := by
  let bar := A.bar b
  constructor
  · apply beq_iff_eq.mpr
    unfold windowTest Test.region
    dsimp only
    rw [hy.gap]
    apply back_gap
    split <;> assumption
  · intro i
    let r := !((bar.ix false).ult (bar.ix true))
    change (if i == bar.ix r || i == bar.ix (!r)
      then { tag := 2, q := if i == bar.ix r then projectPipe A b r y else projectPipe A b (!r) y }
      else {} : QFilter).allows d (x.q i) = true
    split
    next h =>
      apply beq_iff_eq.mpr
      change x.q i = if i == bar.ix r then _ else _
      split
      next hi => rw [eq_of_beq hi]; exact hy.pipe _
      next hi =>
        rw [eq_of_beq ((Bool.or_eq_true _ _).mp h |>.resolve_left hi)]
        exact hy.pipe _
    · rfl

def exitTest (k : Scene) (x : Shot) (side : Bool) (j : Case) : Test :=
  { tag := 3, side := side, cells := cellsOf x.z side, letters := sig k x side, which := j }

private lemma letterAt_sig (k : Scene) (x : Shot) (side : Bool) (i : Ix) :
    letterAt (sig k x side) i = (x.q i).letter side := by
  unfold letterAt Shot.q
  split
  · rfl
  split
  · rfl
  split <;> rfl

private lemma letters_ext (l l' : Letters) (h : ∀ i, letterAt l i = letterAt l' i) :
    l = l' :=
  Prod.ext (h 0) <| Prod.ext (h 1) <| Prod.ext (h 2) (h 3)

private lemma across_good : ∀ i, across i ≠ 0 ∧ (across i).ult 5 := by decide
private lemma across_inj : ∀ i j, across i = across j → i = j := by decide

variable [Sound] [Census s]

lemma exit_admitted [SweepHypotheses s] (k : Scene) (x : Shot) (side : Bool)
    (hx : (sweep A p).Sym k x) :
    ∃ y δ, ∃ j : Case, j.ult 5 ∧ (exitTest k x side j).admits d y ∧ (sweep A p).Pair k x δ y := by
  obtain ⟨y,δ,hp,hsig,_,hc,hex,hn⟩ :=
    (sweep A p).sym_exit sig (sigRegular A p) k x side hx
  have hc' : cellsOf y.z (!side) = cellsOf x.z side := hc
  have at_i (i : Ix) : (y.q i).letter (!side) = letterAt (sig k x side) i :=
    (letterAt_sig k y _ _).symm.trans (by rw [hsig])
  let Turn (j : Case) := ∀ i, j = across i →
    (y.q i).letter side ≠ letterAt (sig k x side) i
  have hexit : ∃ j : Case, j.ult 5 ∧ zoneOpen y.z = !(j == 0) ∧ Turn j := by
    cases hz : zoneOpen y.z
    · exact ⟨0, rfl, rfl, fun i h => ((across_good i).1 h.symm).elim⟩
    have hg : isOpenGap δ := by
      by_contra h
      have e : exactZone y.z := (hex h).2
      simp [zoneOpen] at hz
      simp [exactZone, hz] at e
    have ne := hn ⟨hg,hz⟩
    obtain ⟨i,hi⟩ : ∃ i, letterAt (sig k y side) i ≠ letterAt (sig k x side) i := by
      by_contra! h
      exact ne (letters_ext _ _ h)
    refine ⟨across i, (across_good i).2, by simpa using (across_good i).1, ?_⟩
    intro i' hi'
    rw [← across_inj i i' hi', ← letterAt_sig k]
    exact hi
  obtain ⟨j,jlt,jz,jt⟩ := hexit
  refine ⟨y,δ,j,jlt,⟨?_,?_⟩,hp⟩
  · simp [exitTest, Test.region, ZFilter.allows, hc', jz]
  · intro i
    change ((y.q i).letter (!side) == letterAt (sig k x side) i &&
      (!(j == across i) || (y.q i).letter side != letterAt (sig k x side) i)) = true
    rw [at_i]
    by_cases h : j = across i
    · simp [h, jt i h]
    · simp [h]

abbrev PortHint := BitVec 52
abbrev TagHint := BitVec 24
abbrev Fuel := BitVec 32

structure TrialKey where
  k : Scene
  x : Shot
  δ : GapI
  y : Shot
  test : Test
  ports : PortHint
  tag : TagHint
  fuel : Fuel
deriving Codec

def trialμ (t : TrialKey) : Nat := t.fuel.toNat

def Trial (t : TrialKey) : Prop :=
  (sweep A p).Pair t.k t.x t.δ t.y ∧ t.test.admits d t.y

lemma trial_less (t : TrialKey) (f : Fuel) :
    Trial A p t →
    f < t.fuel →
      trialμ { t with fuel := f } < trialμ t ∧ Trial A p { t with fuel := f } :=
  fun h lt => ⟨lt,h⟩

lemma trial_pair (t : TrialKey) :
    Trial A p t → (sweep A p).Pair t.k t.x t.δ t.y :=
  fun h => h.1

lemma trial_zone (t : TrialKey) :
    Trial A p t → t.test.region.allows t.y.z :=
  fun h => h.2.1

lemma trial_pipe (t : TrialKey) (i : Ix) :
    Trial A p t → (t.test.atCorner i).allows d (t.y.q i) :=
  fun h => h.2.2 i

lemma trial_has (k : Scene) (r : Need) (ports : PortHint) (tag : TagHint) (f : Fuel) :
    (sweep A p).Has k →
    ∃ y, validHas A d k r → Trial A p ⟨k,y,0,y,needTest k r,ports,tag,f⟩ := by
  intro h
  obtain ⟨y,hy,htry⟩ := has_need A p k r h
  exact ⟨y, fun hr => ⟨(sweep A p).sym_diag _ _ hy, admits_need k r y (htry hr)⟩⟩

lemma trial_vote (b : BarId) (k : Scene) (v : RayId)
    (ports : PortHint) (tag : TagHint) (f : Fuel) :
    Vote A p b k v →
    ∃ y, Trial A p ⟨k,y,0,y,windowTest A b v,ports,tag,f⟩ := by
  rintro ⟨y,hp,hy⟩
  refine ⟨y,(sweep A p).sym_diag _ _ hy,?_⟩
  obtain ⟨cfg,a,_,rfl⟩ := hy
  exact admits_window A b v _ hp (diff_valid ..) (diff_valid ..)

/-- From a trial one may demand coverage anchored at the target. -/
def again (t : TrialKey) (r : Need) (y : Shot) (δ : GapI) (tag : TagHint) (f : Fuel) : TrialKey :=
  ⟨t.k,t.y,δ,y,needTest t.k r,t.ports,tag,f⟩

lemma trial_need (t : TrialKey) (r : Need) (tag : TagHint) (f : Fuel) :
    Trial A p t →
    ∃ y δ, validSym A d t.k t.y r →
      (r.cell → δ = r.d) ∧
      (f < t.fuel →
        trialμ (again t r y δ tag f) < trialμ t ∧ Trial A p (again t r y δ tag f)) := by
  intro h
  have hs := ((sweep A p).pair_facts _ _ _ _ h.1).2.1
  obtain ⟨y,δ,hp,htry⟩ := sym_need A p _ _ r hs
  exact ⟨y,δ, fun hr => ⟨(htry hr).2, fun lf => ⟨lf,hp,admits_need _ _ _ (htry hr).1⟩⟩⟩

abbrev Fuels := Fuel × Fuel × Fuel × Fuel × Fuel

def selectFuel (fs : Fuels) (j : Case) : Fuel :=
  if j == 0 then fs.1 else if j == 1 then fs.2.1 else if j == 2 then fs.2.2.1
  else if j == 3 then fs.2.2.2.1 else fs.2.2.2.2

def leaving (t : TrialKey) (side : Bool) (y : Shot) (δ : GapI) (j : Case)
    (base : TagHint) (fs : Fuels) : TrialKey :=
  ⟨t.k,t.y,δ,y,exitTest t.k t.y side j,t.ports,base + j.setWidth 24,selectFuel fs j⟩

lemma trial_exit [SweepHypotheses s] (t : TrialKey) (side : Bool) (base : TagHint) (fs : Fuels) :
    Trial A p t →
    ∃ y δ, ∃ j : Case, j.ult 5 ∧
      (selectFuel fs j < t.fuel →
        trialμ (leaving t side y δ j base fs) < trialμ t ∧
        Trial A p (leaving t side y δ j base fs)) := by
  intro h
  have hs := ((sweep A p).pair_facts _ _ _ _ h.1).2.1
  obtain ⟨y,δ,j,hj,ha,hp⟩ := exit_admitted A p _ _ side hs
  exact ⟨y,δ,j,hj, fun lf => ⟨lf,hp,ha⟩⟩

end OAI.Geometry.PlaneColoring.Band.Tube
