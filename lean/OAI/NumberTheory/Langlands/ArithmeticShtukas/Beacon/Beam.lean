module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Call.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Glyph
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Optics
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! # Paired apertures: warming the dials and clearing a rack -/

@[expose] public section

noncomputable section

/-! ## Sγ implies smoke -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane

open Cache

/-- A fare quote implies a pipe for the raw functor, assuming
direct completeness of target and the extension criterion on
the source. This doesn't require identifying the bill at the tip. -/
theorem flue {R : DGCat.{0}} {X Y : Dial} {j : Enh R X.C}
    {d : ℕ} {K : Key} (ok : K.OK) (spin : X.Spins d)
    {a b k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) {i : Side}
    {F : Enh R Y.C} {bill : Y.C.Obj → ℂ}
    (hear : ∀ Z v, Arrives (X.price I) (j.comp Z) v →
      ∃ s, Heard K (fares X v) s i a b k Y bill (F.comp Z)) :
    Flue (X.price I) j (Y.price I) F := by
  obtain ⟨δ, M, h⟩ := crude_motion ok spin ha hk b I (Y.price I)
  refine ⟨δ, M, fun Z x u src => ?_⟩
  obtain ⟨_, _, ⟨y, f, sf, ⟨e⟩⟩, ans⟩ :=
    hear Z _ ⟨_, u, src, ⟨Iso.refl _⟩⟩
  have rate := ans.rates I I.im_pos
  rw [fares_coe, ← Price.fare_iso _ e] at rate
  obtain ⟨ge, low, mass⟩ := h (fares_coe X (x.ob 0) (origin K a b I)) rate
  exact ⟨y, f, sf, ⟨ge _, low _, mass⟩⟩

open PIT Supply Wall Rees Kiosk Cleaver

variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {x y : Pod S B}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type} {b : Bourse x y H K}

namespace Call
variable {L : Call w A b}

variable {h a : ℚ} {px : Deck x} {py : Deck y}
  {t : Twins w A b (L.cost h) a px py}

theorem Clear.pipe
    (c : L.Clear) (ha : 0 < a) (le : a ≤ h)
    (stove : Stove (L.X.price I) L.j)
    (dc : (L.Y.price I).DirectComplete)
    (good : px.Good) {m z} (one : px.One m z)
    {u : Enh (cpx w.Seed) L.Y.C}
    (tap : DMap.mk u ≫ L.θy = DMap.mk (L.playY t m)) :
    Pipe (L.X.price I) L.j (L.Y.price I) u := by
  have full := c.fully.directComplete
  apply (stove.works dc).reflect _ L.θy.rep _ (DMap.shows_one.mp (c.tickety I)) full
  apply ((stove.works full).criterion _).mpr
  refine flue c.key c.spin (a := a) (by exact_mod_cast ha.le) (c.pos ha)
    (b := L.turn z) (i := .Y) (bill := L.billy) ?_
  intro Z v ar
  obtain ⟨_, sc⟩ := c.fill v Z ar
  refine ⟨_, (sc.hearY t ha le good one).iso ((Z.pre _).h.mapIso (DMap.isoOfEq ?_))⟩
  rw [DMap.mk_comp, DMap.mk_rep, tap]

theorem Glyph.smokes
    {κ : Type} {S : Test κ}
    {p : Diag px.shape S.T}
    {sx : Enh (cpx w.Seed) (S.Rep L.Y.C)}
    (g : Glyph t p (DMap.mk sx))
    (c : L.Clear) (ha : 0 < a) (le : a ≤ h)
    (stove : Stove (L.X.price I) L.j)
    (dc : (L.Y.price I).DirectComplete)
    (good : px.Good)
    {f} (pos : S.cone.Pos (qr f))
    (cover : ∀ z : ℚ, ∃ i m,
      S.rank i = 1 ∧ S.label i = z • f ∧ px.One m z ∧
      Nonempty (S.gen.obj i ≅ p.ob (px.point m))) :
    Smokes (L.X.price I) L.j S (L.Y.price I) sx := by
  refine ⟨f, pos, Filter.Eventually.of_forall fun z => ?_⟩
  obtain ⟨i, m, rank, label, one, ⟨e⟩⟩ := cover z
  refine ⟨i, rank, label, c.pipe (t := t) ha le stove dc good one ?_⟩
  rw [DMap.mk_comp, Category.assoc]
  exact g.tap e

theorem Clear.all (c : L.Clear) (hearth : Hearth (L.X.price I) L.j)
    (v : L.X.C.Obj) :
    ∃ Z s, L.Scored v Z s := by
  obtain ⟨cone, _, ess⟩ := hearth.pres.cone
  obtain ⟨⟨Z, hZ⟩, i⟩ := ess.mem_essImage v
  exact ⟨Z, c.fill v Z ⟨_, _,
    (Price.StrongSeq.src_iff hZ hearth.dc).mpr (cone.colim ⟨Z, hZ⟩), i⟩⟩

variable (L)

structure Warm : Prop extends L.Clear where
  hearth : Hearth (L.X.price I) L.j
  direct : (L.Y.price I).DirectComplete

/-- One score, through the whole call (all apertures, simultaneous). -/
def score (v : L.X.C.Obj) : Score :=
  letI : Nonempty Score := ⟨⟨0, 0, 0⟩⟩
  Classical.epsilon (fun s => ∃ Z, L.Scored v Z s)

def Record (i : Peak.Side) (a z : ℚ) {D : Dial}
    (fee : D.C.Obj → ℂ) (f : L.X.C.Obj → D.C.Obj) : Prop :=
  ∀ v, Answer L.q.K (fares L.X v) (L.score v) i a (L.turn z) (L.amount a)
    (fares D (f v)) (fee (f v))

def RecordsX (a z : ℚ) (f : L.X.C.Obj → L.X.C.Obj) :=
  L.Record .X a z (D := L.X) (fun u => L.billx (L.θx.obj u)) f

def RecordsY (a z : ℚ) (f : L.X.C.Obj → L.Y.C.Obj) :=
  L.Record .Y a z (D := L.Y) (fun u => L.billy (L.θy.obj u)) f

/-- The `β` receipt in the T direction at a fixed static packet. -/
def Receipt (cost a : ℚ) (r : y.edict.Packet)
    (n : Nick K L.X.C L.X.C) : Prop :=
  ∃ t : Bets w x K A,
    Nonempty (Bill b cost a r t) ∧
    Nonempty ((n.pre L.j).post L.θx.rep ≅ t.post L.showx.rep)

variable {L}

theorem Warm.page (c : L.Warm) (v) : ∃ Z, L.Scored v Z (L.score v) := by
  apply Classical.epsilon_spec (p := fun s => ∃ Z, L.Scored v Z s)
  exact exists_comm.mp (c.toClear.all c.hearth v)

theorem Warm.ok (c : L.Warm) (v) : (L.score v).OK L.q.K (fares L.X v) L.q.η :=
  (c.page v).choose_spec.ok

theorem Record.hint {i a z D fee f} (r : L.Record i a z (D := D) fee f) :
    L.Hint i a z D f := fun v => ⟨_, _, r v⟩

theorem Warm.receipt
    (c : L.Warm) (ha : 0 < a) (le : a ≤ h)
    (good : py.Good) {m z} (one : py.One m z)
    {n : Nick K L.X.C L.X.C}
    {t0 : Nick K (cpx w.Seed) L.X.C} (e : Nonempty (n.pre L.j ≅ t0))
    (tg : t.TGamma L.showx.rep m (t0.post L.θx.rep))
    (mb : (L.X.price I).MapBounded (L.X.price I) n.tgt.h) :
    L.RecordsX a z n.tgt.ob ∧ L.Receipt (L.cost h) a (py.f.obj m) n := by
  obtain ⟨e⟩ := e
  constructor
  · intro v
    obtain ⟨_, sc⟩ := c.page v
    refine sc.quoteX (t := t) c.toClear ha le good one mb ?_
    rw [← playX_of_gamma tg, ← DMap.mk_eq.mpr ⟨Row.tgtIso e⟩]
    exact (Category.assoc _ _ _).symm
  · obtain ⟨t, _, bill, ⟨i⟩⟩ := tg
    exact ⟨t, bill, ⟨Nick.postIso e _ ≪≫ i⟩⟩

theorem Glyph.record
    {κ : Type} {S : Test κ}
    {p : Diag px.shape S.T}
    {sx : Enh L.X.C (S.Rep L.Y.C)}
    (g : Glyph t p (DMap.mk L.j ≫ DMap.mk sx))
    (c : L.Warm) (ha : 0 < a) (le : a ≤ h)
    (good : px.Good) {m z} (one : px.One m z)
    {i : S.Packet} (e : S.gen.obj i ≅ p.ob (px.point m))
    (mb : (L.X.price I).MapBounded (L.Y.price I)
      ((S.atPacket _ i).enh.comp sx).h) :
    L.RecordsY a z ((S.atPacket _ i).enh.comp sx).ob := by
  intro v
  obtain ⟨_, sc⟩ := c.page v
  refine sc.quoteY (t := t) c.toClear ha le good one mb ?_
  rw [DMap.mk_comp, Category.assoc, ← Category.assoc (DMap.mk L.j)]
  exact g.tap e

end Call
/-! ## Collecting a score through a pair of glasses -/

open Probe ArithmeticGeometry.Langlands.Slot

namespace Station

variable (P : Station w A b)

/-- Warmth, studio validity and rank classification, through apertures. -/
structure Lit : Prop extends P.call.Warm where
  validx : ∃ d, P.x0.Valid (orthant _) d
  validy : ∃ d, P.y0.Valid (orthant _) d
  rankx : P.x0.test.Ranked
  ranky : P.y0.test.Ranked

variable [RoofLaw]

/-- Cleaving data at an aperture. No estimate claims here. Here `a`
is the position of the aperture, `h` the budgeted width (`0 < a ≤ h`).
`t` supplies both the oxygen in direction X and the oxygen in
direction Y (oriented convention of Rees.Kiosk; X direction is to
receive an object of X at a fixed static y). -/
structure Beam {h a : ℚ} {dx : x.F → ℕ} {dy : y.F → ℕ}
    (px : Glass x P.x0 dx) (py : Glass y P.y0 dy)
    (t : Twins w A b (P.call.cost h) a px.deck py.deck) : Prop where
  pos : 0 < a
  le : a ≤ h
  gx : px.Good
  gy : py.Good
  both : Both (b := b) t.left t.right
  vx : (w.rack x y (P.call.cost h) .Y px.deck).Valid
  vy : (w.rack x y (P.call.cost h) .X py.deck).Valid
  echoes : ∃ N F,
    px.Echo P.q.left A.metal P.fx .direct P.θx N F ∧
    py.Echo P.q.right A.metal P.fy .direct P.θy N F

variable {P}
variable {h a : ℚ} {dx : x.F → ℕ} {dy : y.F → ℕ}
  {px : Glass x P.x0 dx} {py : Glass y P.y0 dy}
  {t : Twins w A b (P.call.cost h) a px.deck py.deck}

omit [RoofLaw] in
theorem Lit.cone (l : P.Lit) : P.x0.test.cone.Pos (qr x.H) := by
  have inside := l.validx.choose_spec.inside (point_upper l.left.heading I)
  have im : Lab.im (point x.H I) = qr x.H := by ext; simp [point]
  exact im ▸ (inside : P.x0.test.cone.Pos (Lab.im (point x.H I)))

/-- Smokes, without requiring that the raw S has already extended. -/
theorem Beam.smokes [StoveLaw]
    (e : P.Beam px py t) (l : P.Lit)
    {sx : Enh (cpx w.Seed) (P.x0.test.Rep P.Y.C)}
    (g : Call.Glyph t px.bare.arm (DMap.mk sx)) :
    Smokes (P.X.price I) P.j P.x0.test (P.Y.price I) sx :=
  g.smokes l.toWarm.toClear e.pos e.le (StoveLaw.stove l.hearth) l.direct
    e.gx.deck l.cone (fun z => ⟨bar px z, mark px z,
      (overt e.gx z).1, (overt e.gx z).2, deck_one e.gx z, ⟨eqToIso (at_bar px z).symm⟩⟩)

theorem Beam.invoice
    (e : P.Beam px py t) (l : P.Lit)
    {z : ℚ} {n : Nick K P.X.C P.X.C}
    {r : Nick K (cpx w.Seed) P.X.C}
    (fit : Nonempty (n.pre P.j ≅ r))
    (tg : t.TGamma P.call.showx.rep (mark py z) (r.post P.θx.rep))
    (mb : (P.X.price I).MapBounded (P.X.price I) n.tgt.h) :
    P.call.RecordsX a z n.tgt.ob ∧
    P.call.Receipt (P.call.cost h) a (py.paid.f.obj (mark py z)) n :=
  l.toWarm.receipt e.pos e.le e.gy.deck (deck_one e.gy z) fit tg mb

variable {M : Type} {rack : Cache.Rack M P.X.C P.Y.C P.x0.test P.y0.test}

/-- Embarking on an extended rack. Raw glyph and compatibility
`DMap.mk P.j ≫ DMap.mk rack.S.tgt = DMap.mk sx` suffice for `glyph`. -/
structure Crew
    (rack : Cache.Rack M P.X.C P.Y.C P.x0.test P.y0.test)
    (px : Glass x P.x0 dx) (py : Glass y P.y0 dy)
    (t : Twins w A b (P.call.cost h) a px.deck py.deck) : Prop
    extends P.Beam px py t where
  glyph : Call.Glyph t px.bare.arm (DMap.mk P.j ≫ DMap.mk rack.S.tgt)
  bound (i) : (P.X.price I).MapBounded (P.Y.price I) (rack.SAt i).tgt.h

theorem Crew.output (e : Crew rack px py t) (l : P.Lit)
    {i z} (hi : Overt x P.x0 i z) :
    P.call.RecordsY a z (rack.SAt i).tgt.ob :=
  e.glyph.record l.toWarm e.pos e.le e.gx.deck (deck_one e.gx z)
    (hi.iso l.rankx e.gx).some (e.bound i)

variable [CanvasLaw] [FundingAPI] [KiteAPI] [Price.Brody]
    {D : DGCat.{0}} [Stable D] {d : ℕ}
    {m : Drum D} {tx : Tuner P.X P.x0.test D} {ty : Tuner P.Y P.y0.test D}

/-- Static reading and flight. No identification of bills claimed at
the static rays; we don't need to have a rack T at those rays.
Only the fares are used. -/
theorem Crew.fly (e : Crew rack px py t) (l : P.Lit)
    (ex : Due x.H tx.σ) (ey : Due y.H ty.σ)
    (ready : (P.kite rack m tx ty).Ready d) :
    (P.kite rack m tx ty).Flies d (gear P.d P.q.K) (-P.sat) a (P.call.amount a)⁻¹ := by
  obtain ⟨N, F, ⟨_, Jx, _, _, _, shines, delayX, _⟩,
    ly, Jy, lyGood, mN, shows, _, delayY, ticket⟩ := e.echoes
  obtain ⟨p⟩ := ready.x.rod
  obtain ⟨q⟩ := ready.y.rod
  let r := pivot y P.y0 ty.σ (Mint.mk A.metal ly) F
  let s := r.sonar (drum N mN) q
  have tr : s.TruePrice := pivot_true
    l.validy.choose_spec l.right.heading lyGood shows mN ey q
  refine Call.fly l.toWarm.toClear e.pos ready p s tr ?_ ?_
  · intro z
    have hi := overt e.gx z
    exact ⟨_, hi.tuned ex, Call.Record.hint (e.output l hi)⟩
  · intro z v
    obtain ⟨_, sc⟩ := l.toWarm.page v
    exact ⟨_, sc.crossing e.pos e.le ready p s tr e.glyph e.vx e.vy e.both
      (lift_paid _) (lift_paid _)
      (fx := Jx) (fy := Jy) (q := F) delayX delayY e.gy.deck (deck_one e.gy z)
      (pivot_tap l.ranky e.gy ey ticket mN q z)
      px.bare.staged (point_upper l.left.heading)
      (fun z => (e.gx.sb _).trans (ex z).symm)
      (shines_point mN e.gx l.left.heading shines) e.bound⟩

end Station
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
