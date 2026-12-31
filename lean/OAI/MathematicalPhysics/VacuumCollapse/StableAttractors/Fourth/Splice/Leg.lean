module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Graph
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Landing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT

/-!
# Geometry of legs

* `Stage.entry_good'`, `exit_good'`: both legs inherit the bin geometry.
* `Stage.fio`, `Leg.Good.good`: the FIO on a leg,
  with mixed domain defined using slightly enlarged marker ranges.
* `Stage.Aim`: for aimed points (satisfying robust move rule),
  the FIO relation produces admissible exits.
* `Leg.Good.reconcile`: the flux can be frozen to high accuracy.
  Similarly for the rate bounds on the two legs.
* `Stage.relay`: transmission through the window, split as ordinary + spill.
* `Stage.Cone`: output frequency localization; together with
  position localization this will give aim.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW Price VDom

open Ep (K)
open Run
open scoped Accelerate

set_option synthInstance.maxSize 512

variable [Epoch] {R : Region} {k : Shape}
variable {s : Stage R k} {L : ℋ (Leg R)} {i j : ℋ R.Tile}

namespace Stage

variable (s)

lemma rep : Ev (s.bin.rep ∈ s.bin.tiles) :=
  s.valid.setup.mono fun h => h.rep

lemma DK : s.c.D.Lift K :=
  .of_le (by dominance only [s.valid.clock.sub, Ev.all K.pos])

lemma SK : s.c.S.Lift K := .of_le s.valid.rich.r_le_k

/-! ## A priori pool of tiles -/

def stock [Cur] := R.grid.through (K.val ^ (2 * s.m))

lemma stock_card : K.Bd (10 * s.m) (Nat.cast (R := ℝ) s.stock.card) := by
  have count := Ev.all (R.grid.card_through (Real.rpow_pos_of_pos K.pos (2 * s.m)).le)
  simp only [Grid.card_cell, Nat.cast_mul, Fin.prod_univ_three] at count
  have count := count.mono fun h =>
    (Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) s.stock.card)).le.trans h
  dominance! only [count, R.grid_mag 0, R.grid_mag 1, R.grid_mag 2, s.rates]

lemma stock_link {t : ℋ ℝ} {x : ℋ (X 4)} {ξ : ℋ (X 3)}
    (h : Bin.Link s.c s.bin t i x ξ) : Ev (i ∈ s.stock) := by
  have m := (s.valid.atom h (k := k) default).2
  change K.Mag s.m (len (Torus.lat i.2)) at m
  unfold stock
  simp only [Grid.mem_through]
  dominance only [m, s.rates]

lemma card {t : ℋ (Finset R.Tile)} (h : Ev (∀ i ∈ t, i ∈ s.stock)) :
    K.Bd (10 * s.m) (Nat.cast (R := ℝ) t.card) := by
  have le := h.mono fun hh => Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hh)
  vdom! [s.stock_card, le]

lemma received (h : Ev (s.Sends j (s.exit.spot j))) :
    ∃ (i : ℋ R.Tile) (spill : ℋ Bool), Ev (i ∈ s.bin.tiles) ∧
      Ev (s.bin.Exit s.c.S spill i j (s.exit.spot j)) := by
  obtain ⟨i, h⟩ := Ev.exists_dep.mp h
  obtain ⟨hi, hj⟩ := Ev.and_iff.mp h
  obtain ⟨spill, hs⟩ := Ev.exists_iff.mp hj
  exact ⟨i, spill, hi, hs⟩

lemma chosen : Ev (∀ j ∈ s.outs, s.Sends j (s.exit.spot j)) := by
  exact Ev.all (fun j (hj : ∃ q, _) => by rw [exit]; simpa [dite_eq_left hj] using hj.choose_spec)

lemma outs_stock : Ev (∀ j ∈ s.outs, j ∈ s.stock) := by
  refine Ev.forall_dep.mpr (fun j => Ev.imp_iff.mpr fun hj => ?_)
  have h : Ev (s.Sends j (s.exit.spot j)) := by
    evt [s.chosen, hj] with e h
    exact e _ h
  obtain ⟨_, _, hi, ex⟩ := s.received h
  exact s.stock_link (s.valid.output hi ex)

lemma mem_exit : Ev (∀ j, j ∈ s.exit.tiles ↔ j ∈ s.outs) := by
  evt [s.outs_stock] with h
  have hf : s.outs.Finite := s.stock.finite_toSet.subset h
  simp [exit, hf]

lemma sends' : Ev (∀ j ∈ s.exit.tiles, s.Sends j (s.exit.spot j)) := by
  evt [s.mem_exit, s.chosen] with e h
  exact fun j hj => h _ ((e j).mp hj)

/-! ## Marker bounds -/

/-- Properties used to generate the mixed phase patch. -/
structure Patch (q : ℋ Spot) : Prop where
  near : K.Bd (-0.06 * δ) (q.x - (s.bin.spot s.bin.rep).x)
  nearτ : K.Bd (s.m - 0.06 * δ) (q.τ + s.bin.M)
  trans : s.c.D.g.Dom q.ξ s.bin.M

variable {q : ℋ Spot}

lemma error_pos : Ev (0 < Spot.error) :=
  Ev.all (Real.rpow_pos_of_pos shutter_pos _)

lemma error_mag : K.Mag (-0.27 * δ) Spot.error := by
  unfold Spot.error
  dominance only [Ev.all shutter_pos, shutter_mag]

namespace Patch

variable {s} (h : s.Patch q)
include h

lemma magτ : K.Mag s.m q.τ := by
  vdom [h.nearτ, s.valid.freq, s.ready.pos]

lemma move {q' : ℋ Spot} {spill : ℋ Bool} (hm : Ev (q.Moves s.c.S s.bin.deck s.bin.free spill q')) :
    s.Patch q' := by
  have hc := hm.mono (fun m => m.close.1)
  have ht := hm.mono (fun m => m.close.2)
  have he := error_mag
  refine ⟨?_, ?_, ?_⟩
  · vdom [hc, he, h.near, s.ready.pos]
  · vdom [ht, he, h.nearτ, h.magτ, s.ready.pos]
  · dominance only [hm.mono fun m => m.ratio, h.trans, s.valid.clock.domS, Ev.all s.c.S.pos]

end Patch

lemma input_patch (hi : Ev (i ∈ s.bin.tiles)) : s.Patch (s.bin.spot i) := by
  have h : Ev ((s.bin.spot s.bin.rep).Close (Ep.shutter ^ (0.1 : ℝ)) (s.bin.spot i)) := by
    evt [hi, s.valid.setup] with hi setup
    exact setup.bin i hi
  have m : K.Mag (-0.1 * δ) (Ep.shutter ^ (0.1 : ℝ)) := by
    dominance only [Ev.all shutter_pos, shutter_mag]
  refine ⟨?_, ?_, s.valid.trans _ hi⟩
  · vdom [m, s.ready.pos, h.mono fun e => e.1]
  · have hm := s.valid.freq
    unfold Bin.M at hm ⊢
    vdom [m, hm, s.ready.pos, h.mono fun e => e.2]

lemma entry_good' : Leg.Good s s.entry := by
  refine ⟨Ev.all (.inl ⟨rfl, rfl⟩), s.card ?_, s.valid.setup.mono (fun h => h.mark),
    fun hi => s.valid.input hi, fun hi => (s.input_patch hi).near, fun hi => s.valid.trans _ hi,
    fun hi => (s.input_patch hi).nearτ⟩
  exact Ev.forall_dep.mpr (fun _ => Ev.imp_iff.mpr (fun hi => s.stock_link (s.valid.input hi)))

lemma exit_good' : Leg.Good s s.exit := by
  have recd {j : ℋ R.Tile} (hj : Ev (j ∈ s.exit.tiles)) := s.received (j := j) (by
    evt [s.sends', hj] with h hj
    exact h j hj)
  have patch {j : ℋ R.Tile} (hj : Ev (j ∈ s.exit.tiles)) : s.Patch (s.exit.spot j) := by
    obtain ⟨_, _, hi, ex⟩ := recd hj
    exact (s.input_patch hi).move (ex.mono fun e => e.2)
  refine ⟨Ev.all (.inr ⟨rfl, rfl⟩), s.card ?_, ?_, ?_, fun hj => (patch hj).near,
    fun hj => (patch hj).trans, fun hj => (patch hj).nearτ⟩
  · evt [s.outs_stock, s.mem_exit] with h e
    exact fun _ hj => h _ ((e _).mp hj)
  · refine Ev.forall_dep.mpr (fun _ => Ev.imp_iff.mpr fun hj => ?_)
    obtain ⟨_, _, _, ex⟩ := recd hj
    exact ex.mono fun e => e.1
  · intro j hj
    obtain ⟨_, _, hi, ex⟩ := recd hj
    exact s.valid.output hi ex

end Stage

/-! ## Periodic localization -/

lemma Leg.stable (i : ℋ R.Tile) : PosStable K δ (Leg.Pos L i) := by
  rintro x y ⟨n, hn⟩ m hm
  refine ⟨n + m, ?_⟩
  simp only [Torus.step_add]
  vdom [hn, hm, toll_pos]

namespace Leg.Good
variable (h : Leg.Good s L)
include h

lemma small (hi : Ev (i ∈ L.tiles)) : Ev (‖X.tail (L.spot i).x‖ ≤ 1 / 4) := by
  vdom! [s.valid.tight (h.link hi).inner, Ev.all (X.norm_tail_le (L.spot i).x)]

lemma near_of_pos' (hi : Ev (i ∈ L.tiles)) {y : ℋ (X 3)}
    (hp : Leg.Pos L i y) (hy : Ev (y ∈ Torus.cube 3)) :
    K.Bd (-0.35 * δ) (y - X.tail (L.spot i).x) := by
  obtain ⟨n, hn⟩ := hp
  have tiny : Ev (‖y - Torus.step n‖ ≤ 1) := by vdom [hn, toll_pos, h.small hi]
  have e : Ev (n = 0) := by
    evt [hy, tiny]
    exact Torus.eq_zero_of_step_mem_cube
      (Torus.mem_cube_of_lt (tiny.trans_lt (by price only [Real.two_le_pi]))) (by simpa)
  evrw [e] at hn
  simpa only [Torus.step_zero, sub_zero] using hn

lemma inner_pos (hi : Ev (i ∈ L.tiles)) {y : ℋ (X 3)}
    (hy : ¬ K.Lo 0 (y - X.tail (L.spot i).x)) :
    Ev (‖y‖ ≤ 1 ∧ y ∈ Torus.cube 3) := by
  have le : Ev (‖y‖ ≤ 1) := by vdom [hy, h.small hi]
  exact le.mono fun a => ⟨a, Torus.mem_cube_of_lt (a.trans_lt (by price only [Real.two_le_pi]))⟩

end Leg.Good

lemma Port.Lit.pos' {w : ℋ (ColorMap k)} {p : ℋ (Port R k)}
    (h : Port.Lit s w L p) (hi : Ev (i ∈ L.tiles))
    (f : Fiber k) (b : k.Pair) (j : Slot k b) :
    s.scene.Loc (Leg.Pos L i) (p.data i f b j) := by
  intro y hy
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp (Ev.all (Torus.existsUnique_cube y).exists)
  have e := (h.ready hi f b j).reg.per.mono (fun a => a y n)
  have near := h.loc hi hn f b j (by evrw [e]; exact hy)
  unfold Leg.Near at near
  refine ⟨-n, ?_⟩
  simp only [Torus.step_neg]
  vdom [near, s.rates]

/-! ## Leg as a mixed phase patch -/

open Seam

namespace Stage

variable (s)

section Internal
variable [Cur]

abbrev flab := s.bin.slab s.c.d

abbrev box := s.bin.deck.host

abbrev ref := (s.bin.spot s.bin.rep).x

def mixedBack (L : Leg R) (q : Spot) : FIO.Phase :=
  s.box.traceBack R.geo L.seam q.x (s.bin.M⁻¹ • q.ξ)

/-- Mixed coordinates of the landing given by a tangential spot. -/
def mix (L : Leg R) (q : Spot) : FIO.Phase :=
  (X.tail q.x, (s.mixedBack L q).2)

/-- Internal bounds leaving a bit of room around the markers on this leg:
momentum magnitude subpower times M, position and longitudinal clustered
around the input representative. -/
structure Ticket (L : Leg R) (q : Spot) : Prop where
  sect : q.x 0 = L.u
  loc : ‖q.x - s.ref‖ ≤ K.val ^ (-0.05 * δ)
  long : |q.τ + s.bin.M| ≤ s.bin.M / 2
  trans : ‖q.ξ‖ ≤ s.c.D.val * s.bin.M

end Internal

/-- Setup for the FIO estimates on a leg.
Mixed domain: landings at all ticketed spots, not necessarily coming from
any given tile. Enough coverage for the right inverse on the exit leg. -/
abbrev fio (L : ℋ (Leg R)) : FIO.Setup where
  K := K
  x := s.m
  m := R.mesh
  C := {
    M := s.bin.M
    φ := s.box.phase R.geo L.seam L.u
    D := {z | ∃ q, s.Ticket L q ∧ s.mix L q = z}
    grid := R.grid
    tiles := L.tiles
  }

variable {s} {q : ℋ Spot}

lemma Patch.ticket (h : s.Patch q) (hu : Ev (q.x 0 = L.u)) : Ev (s.Ticket L q) := by
  have l : Ev (‖q.x - (s.bin.spot s.bin.rep).x‖ ≤ K.val ^ (-0.05 * δ)) := by
    dominance only [h.near, s.ready.pos]
  have t : Ev (|q.τ + s.bin.M| ≤ s.bin.M / 2) := by
    dominance only [h.nearτ, s.valid.freq, s.valid.M_pos, s.ready.pos]
  have b : Ev (‖q.ξ‖ ≤ s.c.D.val * s.bin.M) := by
    dominance only [h.trans, s.valid.M_pos]
  evt [hu, l, t, b]
  exact ⟨hu, l, t, b⟩

lemma inner (h : Ev (s.Ticket L q)) : Bin.Inner s.bin q.x := by
  unfold Bin.Inner
  have l := h.mono fun e => e.loc
  unfold ref at l
  dominance only [l, s.ready.pos]

lemma output (h : Ev (s.Ticket L q)) : Output K s.flab s.box q.x (s.bin.M⁻¹ • q.ξ) := by
  have l := h.mono fun e => e.long
  have neg : Ev (q.τ < 0) := by vdom [l, s.valid.M_pos]
  have lo : K.Lo s.m q.τ := by vdom [l, s.valid.freq]
  refine ⟨s.valid.optical (inner h), ?_, ?_, ?_⟩
  · dominance only [h.mono fun e => e.trans, s.valid.freq, s.valid.clock.sub]
  · evt [s.valid.M_pos, neg] with m n
    exact mul_neg_of_pos_of_neg (inv_pos.mpr m) n
  · change K.Lo 0 (s.bin.M⁻¹ * q.τ)
    dominance only [s.valid.freq, lo]

end Stage

lemma Stage.mapdom {x : ℋ (X 4)} (hx : Ev (x ∈ s.bin.deck.host.dom)) : Ev (x ∈ s.bin.deck.dom) := by
  evt [s.valid.stage.valid, hx] with v hx
  rwa [v.same] at hx

namespace Leg.Good
variable (h : Leg.Good s L)
include h

local notation "P" => s.fio L

lemma time : Ev (L.seam ∈ s.flab.I) := by
  evt [h.ends, s.valid.left, s.valid.right] with e l r
  rcases e with e|e
  · rw [e.1]; exact l
  · rw [e.1]; exact r

lemma land {q : ℋ Spot} (hq : Ev (s.Ticket L q)) :
    Landing K s.flab s.box L.seam (s.mixedBack L q) q.x (s.bin.M⁻¹ • q.ξ) :=
  s.valid.section_ok.landing_back s.valid.rich.r_le_k h.time (Stage.output hq)

lemma graph : Graph P s.c.S R.soft s.flab s.box L.seam L.u := by
  refine ⟨s.valid.section_ok, s.valid.rich, ?_, s.valid.cube,
    fun hx => s.valid.stage.radius _ (Stage.mapdom hx.dom),
    h.time, R.mesh_pos, show 1000 * R.mesh ≤ s.m by fees s,
    show 2 * R.soft ≤ R.mesh by fees s,
    s.valid.M_pos, s.valid.freq, R.grid_mag, Ev.all rfl, ?_⟩
  · exact (View.band_zero_of R.soft_pos.le).mpr
      (fun _ hx => (s.valid.stage.jac_host (Stage.mapdom hx)).sym)
  · intro z hz
    change Ev (∃ q, s.Ticket L q ∧ s.mix L q = z) at hz
    obtain ⟨q, hq⟩ := Ev.exists_iff.mp hz
    obtain ⟨t, e⟩ := Ev.and_iff.mp hq
    have x : Ev (X.cons L.u z.1 = q.x) := by
      evt [e, t]
      rw [← e, ← t.sect]
      exact X.cons_tail _
    have z' : Ev ((s.mixedBack L q).2 = z.2) := e.mono fun e => by rw [← e]; rfl
    refine ⟨?_, (s.mixedBack L q).1, s.bin.M⁻¹ • q.ξ, ?_⟩
    · evrw [x]
      exact s.valid.room (Stage.inner t)
    · evrw [x, ← z']
      exact h.land t

lemma patch (hi : Ev (i ∈ L.tiles)) : s.Patch (L.spot i) :=
  ⟨h.near hi, h.nearτ hi, h.trans hi⟩

lemma sect (hi : Ev (i ∈ L.tiles)) : Ev ((L.spot i).x 0 = L.u) := by
  evt [h.mark, hi] with m hi
  exact (m i hi).section_eq

omit h in
/-- Mixed-phase point for a tile via its chosen marker. -/
abbrev anchor [Cur] (s : Stage R k) (L : Leg R) (i : R.Tile) : FIO.Phase :=
  (X.tail (L.spot i).x, (s.bin.normZ i).2)

lemma anchor_at (hi : Ev (i ∈ L.tiles)) : (P).At i (anchor s L i) := by
  have l := (h.link hi).landing
  have u := h.sect hi
  constructor
  · have b : Ev (s.mixedBack L (L.spot i) = s.bin.normZ i) :=
      s.valid.section_ok.back_eq s.valid.rich.r_le_k l
    evt [(h.patch hi).ticket u, b] with t e
    exact ⟨_, t, by rw [Stage.mix, e]⟩
  · have e : Ev ((P).C.left (anchor s L i) = (P).C.center i) :=
      (h.graph.mixed l u).mono fun e => e.1
    unfold FIO.Setup.Close
    vdom! [e]

/-- FIO setup is good on the entire mixed domain (collar included). -/
lemma good : (P).Good :=
  h.graph.good fun _ hi => ⟨_, h.anchor_at hi⟩

lemma close_iff_near (hi : Ev (i ∈ L.tiles)) {q : ℋ FIO.Phase} {y : ℋ (X 3)}
    (hq : (P).At i q) : (P).Close y q.1 ↔ Leg.Near L i y := by
  have c := (h.good.at_close hq (h.anchor_at hi)).fst
  exact ⟨fun hy => hy.trans c, fun hy => FIO.Setup.Close.trans hy c.symm⟩

end Leg.Good

/-! ## Steering via graph geometry at exit -/

namespace Stage

variable (s)
local notation "P" => s.fio s.exit

def spot [Cur] (z : FIO.Phase) : Spot := ⟨X.cons s.bin.exit z.1, s.bin.M • z.2⟩

/-- Every point mesh-close satisfies the steering relation. -/
def Aim (spill : Bool) (i : ℋ R.Tile) (z : ℋ FIO.Phase) : Prop :=
  ∀ z' : ℋ FIO.Phase, (P).Close z' z →
    Ev ((s.bin.spot i).Moves s.c.S s.bin.deck s.bin.free spill (s.spot z'))

variable {s} {spill : Bool} {z : ℋ FIO.Phase}

/-- An aimed exit point lifts to the canonical graph. -/
lemma Aim.lift (h : s.Aim spill i z) (hi : Ev (i ∈ s.bin.tiles)) :
    ∃ q : ℋ FIO.Phase, Ev (q ∈ (P).C.D) ∧ (P).Close ((P).C.right q) z := by
  have t : Ev (s.Ticket s.exit (s.spot z)) :=
    ((s.input_patch hi).move (h z .refl)).ticket (Ev.all rfl)
  have g := s.exit_good'.graph.mixed (s.exit_good'.land t) (Ev.all rfl)
  refine ⟨s.mix s.exit (s.spot z), t.mono (fun t => ⟨_, t, rfl⟩), ?_⟩
  have e : Ev ((P).C.right (s.mix s.exit (s.spot z)) = z) := by
    evt [g, s.valid.M_pos] with g m
    rw [mix, g.2.1]
    simp only [spot, X.tail_cons, inv_smul_smul₀ m.ne', Prod.mk.eta]
  unfold FIO.Setup.Close
  vdom! [e]

/-- For any related tile perturb to its exact center; this forces
the tile to be active and reachable via a permitted exit. -/
lemma Aim.exit (h : s.Aim spill i z) (hi : Ev (i ∈ s.bin.tiles)) (hj : (P).Rel j z) :
    Ev (∃ p, s.bin.Exit s.c.S spill i j p) := by
  obtain ⟨q, hq, hz⟩ := hj
  have close : K.Bd (-R.mesh) (s.bin.normZ j - (P).C.left q) := hq.2.symm
  have g := s.exit_good'.graph
  obtain ⟨x, ξ, l, u⟩ := g.chart.perturb s.valid.rich.r_le_k (g.landing hq.collar)
    (g.room hq.collar) (z' := s.bin.normZ j) (u := s.bin.exit)
    (by dominance only [close, R.mesh_pos])
    (by change ¬ K.Lo 0 (s.bin.exit - s.bin.exit); vdom [])
  have c : (P).Close (X.tail x, ξ) ((P).C.right q) := by
    have lip := g.chart.lip s.valid.rich.r_le_k l (g.landing hq.collar)
    evrw [u] at lip
    have c := lip.trans (Close.pair close.dom .rfl).norm
    exact Scale.Bd.of_dom ((Close.fst c).tail.pair (Close.snd c))
  have m := h _ (c.trans hz)
  have e : Ev (s.spot (X.tail x, ξ) = ⟨x, s.bin.M • ξ⟩) := by
    evt [u]
    simp only [spot, ← u, X.cons_tail]
  evrw [e] at m
  have inn := Stage.inner (((s.input_patch hi).move m).ticket (L := s.exit) u)
  have marks := s.valid.marks (x := x) (ξ := ξ) (s := s.bin.t) (i := j) ⟨l, inn⟩ u
  evt [m, marks]
  exact ⟨_, marks, m⟩

end Stage

/-! ## Frozen flux

The conversion from window energy to seam energy uses one density
frozen over the entire bin. We check its compatibility with the
FIO graph half density on all relevant columns.
-/

namespace Stage
variable (s)

/-- Normalized section flux of the representative. -/
def density [Cur] : ℝ := s.box.flux s.ref (-1)

/-- Half density in the normalization from window data to FIO. -/
def freeze [Cur] : ℝ := √(s.bin.M * s.density)

lemma ref_opt : Optical s.flab s.box s.ref :=
  (s.valid.input s.rep).landing.output.toOptical

lemma density_mag : K.Mag 0 s.density ∧ Ev (0 < s.density) :=
  let f := s.valid.section_ok.flux_low s.ref_opt
  ⟨s.SK.mag f.1, f.2⟩

lemma freeze_mag : K.Mag (s.m / 2) s.freeze := by
  unfold freeze
  dominance only [s.density_mag, s.valid.freq, s.valid.M_pos]

lemma freeze_pos : Ev (0 < s.freeze) := by
  unfold freeze
  evt [s.valid.M_pos, s.density_mag.2] with m f
  exact Real.sqrt_pos.mpr (mul_pos m f)

end Stage

namespace Leg.Good

local notation "P" => s.fio L
set_option quotPrecheck false -- field projections in local notation

local notation "C" => (s.fio L).C

variable (h : Leg.Good s L) (hi : Ev (i ∈ L.tiles))
include h hi

lemma carrier (f : Fiber k) :
    Ev (∀ y, L.carr s.bin i f y = (C).osc (y, (C).p i)) := by
  have mag : K.Mag s.m (L.atom i f).M := (s.valid.atom (h.link hi) f).2
  have pos : Ev (0 < (L.atom i f).M) := by
    have le : Ev (0 ≤ (L.atom i f).M) := Ev.all (len_nonneg _)
    dominance only [le, mag]
  evt [pos, s.valid.M_pos] with pos m
  intro y
  change Complex.exp (Complex.I * ↑(L.atom i f).M *
      ↑(plane R.geo L.seam ((L.atom i f).M⁻¹ • (L.atom i f).z.2) (L.event s.bin y))) =
    Complex.exp (Complex.I * ↑(s.bin.M *
      plane R.geo L.seam (s.bin.M⁻¹ • (L.atom i f).z.2) (L.event s.bin y)))
  rw [plane_smul (inv_pos.mpr pos), mul_assoc, ← Complex.ofReal_mul,
      plane_smul (inv_pos.mpr m), mul_inv_cancel_left₀ pos.ne', mul_inv_cancel_left₀ m.ne']

variable {y : ℋ (X 3)} (hy : Leg.Near L i y)
local notation "z₀" => (y, (C).p i)
local notation "ξ" => ((C).right z₀).2
local notation "x" => (X.cons L.u y)
include hy

lemma close_anchor : (P).Close z₀ (anchor s L i) :=
  (h.anchor_at hi).pair hy

lemma collar : (P).Collar z₀ :=
  h.good.move_close (h.anchor_at hi).collar (h.close_anchor hi hy)

-- Stability from close to anchor on the seam side, then clustering bounds.

lemma cluster :
    K.Bd (-0.06 * δ) (x - s.ref) ∧ K.Bd (-0.06 * δ) ((ξ) 0 - (-1)) := by
  have a := h.anchor_at hi
  have left : K.Bd (-R.mesh) ((C).left z₀ - s.bin.normZ i) :=
    (h.good.close_left a.collar (h.close_anchor hi hy)).trans a.2
  have lip := h.graph.chart.lip s.valid.rich.r_le_k
    (h.graph.landing (h.collar hi hy)) (h.link hi).landing
  evrw [h.sect hi] at lip
  have left := left.mono (show -R.mesh ≤ -0.06 * δ by fees s)
  have c := lip.trans (Close.pair left.dom .rfl).norm
  refine ⟨(Scale.Bd.of_dom (Close.fst c)).sub_tri (h.near hi),
    (Scale.Bd.of_dom ((Close.snd c).coord 0)).sub_tri ?_⟩
  apply ((s.valid.freq.inv.bd.mul (h.nearτ hi)).mono ?_).congr
  · evt [s.valid.M_pos] with m
    rw [mul_add, inv_mul_cancel₀ m.ne', sub_neg_eq_add]
    rfl
  · price only

lemma cluster_density : K.Bd (-0.06 * δ) (s.box.flux x ((ξ) 0) - s.density) := by
  have hx := (h.graph.landing (h.collar hi hy)).output.toOptical
  have sub : K.Bd (-0.06 * δ) (s.box.flux x (-1) - s.density) := by
    have c := s.SK.dom (h.graph.chart.flux_lip hx s.ref_opt)
    exact .of_dom (c.trans (h.cluster hi hy).1.dom.norm)
  have f : K.Mag 0 (s.box.flux x (-1)) := s.SK.mag (h.graph.chart.flux_low hx).1
  have e : Ev (s.box.flux x ((ξ) 0) - s.density =
      (s.box.flux x (-1) - s.density) - s.box.flux x (-1) * ((ξ) 0 - (-1))) := by
    evt []
    unfold Box.flux
    ring
  dominance only [e, sub, f, (h.cluster hi hy).2]

lemma bump_foot (f : Fiber k) :
    Ev (foot R.geo L.seam (L.event s.bin y, (L.atom i f).z.2) = ((C).left z₀).1) := by
  have l := h.graph.landing (h.collar hi hy)
  have ft := h.graph.chart.foot_endpt l.time l.when (z := (C).left z₀) l.input.near l.input.ne
  evrw [l.lands.mono fun e => e.1] at ft
  change Ev (foot R.geo L.seam (L.event s.bin y, s.bin.M⁻¹ • (L.atom i f).z.2) = _) at ft
  evt [ft, s.valid.M_pos] with ft m
  rwa [foot_smul (inv_pos.mpr m)] at ft

variable (f : Fiber k)
local notation "μ" => (mass R.geo L.seam (L.atom i f).z.2 (L.event s.bin y))
local notation "Δ" => |((C).hess z₀).det|

lemma mass_id :
    Ev (0 < μ) ∧ K.Mag s.m μ ∧ Ev (Δ * μ = s.bin.M * s.box.flux x ((ξ) 0)) := by
  let m : ℋ ℝ := mass R.geo L.seam ((C).p i) (L.event s.bin y)
  have l := h.graph.landing (h.collar hi hy)
  have mlow : K.Mag 0 m :=
    h.graph.chart.mass_mag l.time s.valid.rich.r_le_k l.output.core l.input.mag
  have mix : Ev (Δ * m = s.box.flux x ((ξ) 0)) :=
    (h.graph.mixed l (Ev.all rfl)).mono fun a => a.2.2
  have mp : Ev (0 < m) :=
    (h.graph.chart.toShort.valid l.time l.output.core l.input.ne).mono fun v => v.mass_pos
  have sc : Ev (μ = s.bin.M * m) := by
    have a := (h.graph.chart.smul l.time l.output.core l.input.ne s.valid.M_pos).mono
      fun a => a.2.2.2
    change Ev (mass R.geo L.seam (s.bin.M • s.bin.M⁻¹ • (L.atom i f).z.2)
      (L.event s.bin y) = s.bin.M * m) at a
    evt [a, s.valid.M_pos] with a mp
    rwa [smul_inv_smul₀ mp.ne'] at a
  refine ⟨?_, by dominance only [mlow, sc, s.valid.freq], ?_⟩
  · dominance only [mp, sc, s.valid.M_pos]
  evt [mix, sc]
  rw [sc, ← mix, mul_left_comm]

/-- Conversion of half-densities. The factor √μ used for the principal
profile approximation can be replaced by the frozen factor if we also
insert √Δ on the principal side. Uniformly small error. -/
lemma reconcile :
    Ev (0 < √μ) ∧ K.Bd 0 (s.freeze / √μ) ∧
    K.Bd (-0.06 * δ) (s.freeze / √μ - √Δ) := by
  have dif := h.cluster_density hi hy
  obtain ⟨pos, mag, e⟩ := h.mass_id hi hy f
  refine ⟨pos.mono (fun a => Real.sqrt_pos.mpr a),
    by dominance only [pos, mag, s.freeze_mag], ?_⟩
  have t : Ev ((s.freeze / √μ - √Δ) * (s.freeze / √μ + √Δ) * μ =
      -(s.bin.M * (s.box.flux x ((ξ) 0) - s.density))) := by
    evt [e, pos, s.valid.M_pos, s.density_mag.2] with e pos m d
    unfold Stage.freeze
    rw [mul_comm (_ - _) (_ + _), ← sq_sub_sq, div_pow, Real.sq_sqrt (mul_nonneg m.le d.le),
      Real.sq_sqrt pos.le, Real.sq_sqrt (abs_nonneg _),
      sub_mul, div_mul_cancel₀ _ pos.ne', e]
    ring
  dominance only [t, pos, mag, s.freeze_mag, s.freeze_pos, s.valid.freq, dif]

end Leg.Good

/-! ## Leg rates -/

lemma Stage.between (s : Stage R k) {x : ℋ (X 4)} (hx : Bin.Inner s.bin x) :
    Ev (s.box.y x 0 ∈ Set.Icc s.bin.s s.bin.t) := by
  evt [s.valid.gap hx] with a
  have : 0 < s.c.d := inv_pos.mpr s.c.D.pos
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans a.1,
    a.2.trans (sub_le_self _ (by positivity))⟩

namespace Stage
variable (s)

def mid [Cur] := s.box.y s.ref 0

def inRate [Cur] := Real.exp (k.rate R * (s.mid - s.bin.s))
def outRate [Cur] := Real.exp (k.rate R * (s.bin.t - s.mid))

lemma rate_product [Cur] :
    s.inRate * s.outRate = Real.exp (k.rate R * (s.bin.t - s.bin.s)) := by
  rw [inRate, outRate, ← Real.exp_add]; congr 1; ring

lemma rates_pos : Ev (0 < s.inRate ∧ 0 < s.outRate) :=
  Ev.all ⟨Real.exp_pos _, Real.exp_pos _⟩

lemma rates_bd : K.Bd 0 s.inRate ∧ K.Bd 0 s.outRate := by
  have h : Ev (|s.mid - s.bin.s| ≤ 2 ∧ |s.bin.t - s.mid| ≤ 2) := by
    have b : Ev (s.mid ∈ Set.Icc s.bin.s s.bin.t) :=
      s.between (s.valid.input s.rep).inner
    evt [b, s.valid.setup] with b t
    have d : s.c.d ≤ 1 := inv_le_one_of_one_le₀ s.c.D.one_lt.le
    price only [d, t.sep.2, b.1, b.2]
  have aux {x : ℋ ℝ} (a : Ev (|x| ≤ 2)) : K.Bd 0 (Real.exp (k.rate R * x)) := by
    have le : Ev (Real.exp (k.rate R * x) ≤ Real.exp (2 * |k.rate R|)) := by
      evt [a]
      exact Real.exp_le_exp.mpr (by price only [a])
    vdom [le, Ev.all (Real.exp_pos (k.rate R * x))]
  exact ⟨aux (h.mono And.left), aux (h.mono And.right)⟩

end Stage

lemma Leg.Good.shift (h : Leg.Good s L) (hi : Ev (i ∈ L.tiles)) :
    K.Bd (-0.06 * δ) (L.center s.bin i 0 - s.mid) := by
  have lip := h.graph.chart.y_lip (h.link hi).landing.output.dom s.ref_opt.dom
  exact .of_dom (Close.coord ((s.SK.dom lip).trans (h.near hi).dom.norm) 0)

private lemma adjustRate {x y : ℋ ℝ} (bd : K.Bd 0 (Real.exp y))
    (d : K.Bd (-0.06 * δ) (x - y)) :
    Ev (Real.exp x + K.val ^ (-blur / 2) ≤ Real.exp y + K.val ^ (-δ / 500)) := by
  have le : Ev (|x - y| ≤ 1) := by dominance only [d, toll_pos]
  have e := le.mono (fun a => Real.abs_exp_sub_one_le a)
  have f : Ev (Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1)) := by
    evt []
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have b : K.Bd (-0.06 * δ) (Real.exp x - Real.exp y) := by dominance only [f, e, bd, d]
  vdom [b, toll_pos]

namespace Port.Lit
variable {w : ℋ (ColorMap k)} {p : ℋ (Port R k)}

lemma inLamp (h : Port.Lit s w s.entry p) (hi : Ev (i ∈ s.entry.tiles)) (b : k.Pair) :
    Ev (‖(p.lamp i b).toContinuousLinearMap‖ ≤ s.inRate + K.val ^ (-δ / 500)) := by
  have e := adjustRate (x := k.rate R * (s.entry.center s.bin i 0 - s.bin.s))
    s.rates_bd.1 (by
      simp only [← mul_sub, sub_sub_sub_cancel_right]
      dominance only [s.entry_good'.shift hi])
  evt [s.between (s.entry_good'.link hi).inner, h.forward hi b, e] with t a e
  exact (a t.1).trans e

lemma outLamp (h : Port.Lit s w s.exit p) (hi : Ev (i ∈ s.exit.tiles)) (b : k.Pair) :
    Ev (‖(p.lamp i b).symm.toContinuousLinearMap‖ ≤ s.outRate + K.val ^ (-δ / 500)) := by
  have e := adjustRate (x := k.rate R * (s.bin.t - s.exit.center s.bin i 0))
    s.rates_bd.2 (by
      simp only [← mul_sub, sub_sub_sub_cancel_left]
      vdom [s.exit_good'.shift hi])
  evt [s.between (s.exit_good'.link hi).inner, h.backward hi b, e] with t a e
  exact (a t.2).trans e

end Port.Lit

/-! ## Localization through the window -/

namespace Stage
variable (s)

local notation "ξ₀" => (Spot.ξ (s.bin.spot i))

def ratio [Cur] (i : R.Tile) := ‖(s.bin.spot i).ξ‖ / s.bin.M

/-- Allow thick turn; also unconstrained turn (besides longitudinal
and ratio bounds) for Born spill. -/
def Steering (spill : Bool) (i : ℋ R.Tile) (p : ℋ (X 3)) : Prop :=
  s.scene.Turns (Leg.Pos s.entry i) (s.bin.spot i).ξ p ∨ (spill ∧ Ev s.win.Born)

/-- Output frequency localization we get from window transmission.
`turn`: can change angle appreciably via the two mechanisms.
Free bin: in fact must stay close, by trace matching.
See `relay_mic` for the derivation, `Cone.move` for conversion
to the Run criterion on markers. -/
structure Cone (spill : Bool) (i : ℋ R.Tile) (p : ℋ (X 3)) : Prop where
  long : s.scene.NearT (s.bin.spot i).ξ p
  ratio : s.scene.Ratio s.c.S.g (s.ratio i) p
  turn : s.Steering spill i p
  free : Ev s.bin.free → s.scene.Near (s.bin.spot i).ξ p

section
variable {s} {spill : Bool} {p : ℋ (X 3)}
local notation "a₀" => s.bin.spot i

section Ratio
variable (s) (hi : Ev (i ∈ s.bin.tiles))
include hi

lemma input_mag : K.Mag s.m ξ₀ := by
  have m := (s.input_patch hi).magτ
  unfold Spot.τ at m
  vdom [s.valid.freq, m, s.DK.dom (s.valid.trans _ hi)]

lemma input_half : Ev (s.bin.M / 2 ≤ ‖ξ₀‖) := by
  have m := (s.input_patch hi).nearτ
  unfold Spot.τ at m
  vdom [s.valid.freq, m, s.ready.pos]

lemma angles : s.scene.Angles s.c.S.g (s.ratio i) := by
  have le : Ev (1 / 2 ≤ s.ratio i) := by
    evt [s.valid.M_pos, s.input_half hi] with m a
    exact (le_div_iff₀ m).mpr (by price only [a])
  have h := s.valid.stage.easy
  refine ⟨?_, ?_, ?_, fun x hx => Scale.Bd.zero_iff.mp (h.lapse x hx),
    fun x hx => Scale.Bd.zero_iff.mp (h.lapse_inv x hx),
    fun x hx i j => Scale.Bd.zero_iff.mp (h.gamma x hx i j), h.ell⟩
  · change K.Mag 0 (‖ξ₀‖ / s.bin.M)
    dominance only [s.input_mag hi, s.valid.freq]
  · intro x hx j
    change s.c.S.g.Dom (s.bin.deck.host.shift j x) _
    dominance only [h.shift x hx j, le]
  · intro x hx
    change s.c.S.g.Dom (s.bin.deck.host.v x) _
    dominance only [h.v x hx, le]

omit hi in
lemma ratio_iff : s.scene.Ratio s.c.S.g (s.ratio i) p ↔ s.c.S.g.Dom (X.tail p) ‖ξ₀‖ := by
  have e : Ev (s.ratio i * s.win.τ = -‖ξ₀‖) := by
    evt [s.valid.M_pos] with m
    change (_ / _) * -_ = _
    rw [mul_neg, div_mul_cancel₀ _ m.ne']
  unfold Window.Scene.Ratio
  evrw [e]
  constructor <;> intro h <;> dominance only [h]

lemma small {E : Type} [NormedAddCommGroup E] {x : ℋ E} (hx : K.Bd (s.m - 0.35 * δ) x) :
    Ev (‖x‖ ≤ ‖ξ₀‖) := by
  dominance only [hx, s.input_mag hi, s.ready.pos]

lemma near_cone (a : s.scene.Near ξ₀ p) : s.Cone spill i p := by
  change K.Bd (s.m - 0.35 * δ) (p - ξ₀) at a
  refine ⟨Scale.Bd.of_dom (Close.coord a.dom 0), s.ratio_iff.mpr ?_, .inl (.inl a), fun _ => a⟩
  vdom [s.small hi a, Ev.all (X.norm_tail_le p)]

end Ratio

-- slack between external bounds and internal marker tolerance

lemma pos_error {x y : ℋ (X 4)} (d : K.Bd (-0.35 * δ) (x - y)) :
    Ev (dist x y ≤ Spot.error) := by
  simp only [dist_eq_norm]
  dominance only [d, error_pos, error_mag, toll_pos]

lemma freq_error {m : ℝ} {τ : ℋ ℝ} (h : K.Mag m τ) {E : Type} [NormedAddCommGroup E] {x : ℋ E}
    (d : K.Bd (m - 0.35 * δ) x) :
    Ev (‖x‖ ≤ Spot.error * |τ|) := by
  dominance only [h, d, error_pos, error_mag, toll_pos]

namespace Cone
variable (h : s.Cone spill i p) (hi : Ev (i ∈ s.bin.tiles))
include h hi

lemma bound : s.c.S.g.Dom p ‖ξ₀‖ := by
  have t : K.Bd (s.m - 0.35 * δ) (p 0 - ξ₀ 0) := h.long
  have e : Ev (‖p‖ = max ‖p 0‖ ‖X.tail p‖) :=
    Ev.all (by intro; rw [← X.norm_cons, X.cons_tail])
  vdom [s.small hi t, s.ratio_iff.mp h.ratio, e]

omit h in
lemma position {x : ℋ (X 4)} (hy : K.Bd (-0.35 * δ) (X.tail x - X.tail (a₀).x))
    (hu : K.Bd (-δ) (x 0)) : K.Bd (-0.35 * δ) (x - (a₀).x) := by
  have u : K.Bd (-δ) ((a₀).x 0) := by
    have e : Ev ((a₀).x 0 = -3 * s.bin.deck.w) := s.entry_good'.sect hi
    dominance only [e, s.ready.shutter]
  have c := Close.cons (d := K.val ^ (-0.35 * δ)) (q := x 0) (q' := (a₀).x 0)
    (by unfold Close; dominance only [u, hu, s.ready.pos]) hy.dom
  simp only [X.cons_tail] at c
  exact .of_dom c

omit h in
lemma fan {q : ℋ Spot} (f : NearFan K s.bin.deck s.m δ (Leg.Pos s.entry i) q.ξ)
    (loc : K.Bd (-0.35 * δ) (q.x - (a₀).x)) (t : K.Mag s.m q.τ) :
    Ev (q.Fan s.bin.deck) := by
  obtain ⟨x, hx, cube, pos, tr⟩ := f
  have j : Ev (|x 0| ≤ s.bin.deck.w) := by
    evt [hx, s.valid.stage.strong_info] with hx a
    exact (a x hx).2.1
  have cube' : Ev (X.tail x ∈ Torus.cube 3) := cube.mono fun c i => c i.succ
  have l := position hi (s.entry_good'.near_of_pos' hi pos cube')
    (by dominance only [j, s.ready.shutter])
  have ds := pos_error (l.sub_tri loc.sub_flip)
  have b : Ev (∀ k, |s.bin.deck.host.transverse x q.ξ k| ≤ Spot.error * |q.τ|) :=
    eventually_all.mpr fun k => freq_error t (tr k)
  evt [hx, ds, b]
  exact ⟨x, hx, ds, b⟩

/-- Robust conversion to the internal move rule. -/
lemma move {q : ℋ Spot}
    (loc : K.Bd (-0.35 * δ) (q.x - (a₀).x)) (d : K.Bd (s.m - 0.35 * δ) (q.ξ - p)) :
    Ev ((a₀).Moves s.c.S s.bin.deck s.bin.free spill q) := by
  have t := (s.input_patch hi).magτ
  have dt : K.Bd (s.m - 0.35 * δ) (q.τ - (a₀).τ) :=
    (Scale.Bd.of_dom (Close.coord d.dom 0)).sub_tri h.long
  have close : Ev ((a₀).Close Spot.error q) :=
    Ev.and_iff.mpr ⟨pos_error loc.sub_flip, freq_error t dt.sub_flip⟩
  have ratio : Ev (‖q.ξ‖ ≤ s.c.S.val ^ (0.01 : ℝ) * ‖ξ₀‖) := by
    vdom [s.small hi d, h.bound hi]
  by_cases near : s.scene.Near ξ₀ p
  · have m : Ev (dist q.ξ ξ₀ ≤ Spot.error * |(a₀).τ|) := by
      simp only [dist_eq_norm]
      exact freq_error t (d.sub_tri near)
    evt [close, ratio, m]
    exact ⟨close, ratio, .inl m⟩
  have nf : Ev (s.bin.free = false) :=
    (Ev.not_iff.mpr (mt h.free near)).mono Bool.eq_false_iff.mpr
  have po : Ev (0 < s.bin.deck.ℓ) := s.valid.stage.scales.mono fun v => v.1
  rcases h.turn with thick | ⟨spilled, born⟩
  · obtain ⟨high, f, g⟩ := thick.resolve_left near
    change 1.32 * s.h < s.m at high
    have l : Ev (s.bin.deck.ℓ ^ (-1.3199 : ℝ) ≤ |(a₀).τ|) := by
      dominance only [t, s.waist, po, high, show 0 < s.h by fees s]
    -- thick turn: verify fan tests at both ends
    have t' : K.Mag s.m q.τ := by vdom [dt, t, s.ready.pos]
    have u := fan hi f .sub_diag t
    have v := fan hi (g.slide s.scene.table d) loc t'
    evt [close, ratio, nf, u, v, l]
    exact ⟨close, ratio, .inr ⟨nf, .inl ⟨u, v, l⟩⟩⟩
  · have low : s.m ≤ 1.003 * s.h := s.scene.born_le born
    have l : Ev (|(a₀).τ| ≤ s.bin.deck.ℓ ^ (-1.004 : ℝ)) := by
      dominance only [t, s.waist, po, low, show 0 < s.h by fees s]
    evt [close, ratio, nf, l]
    exact ⟨close, ratio, .inr ⟨nf, .inr ⟨spilled, l⟩⟩⟩

lemma aim {z : ℋ FIO.Phase} (loc : K.Bd (-0.35 * δ) (z.1 - X.tail (a₀).x))
    (d : K.Bd (s.m - 0.35 * δ) (s.bin.M • z.2 - p)) :
    s.Aim spill i z := by
  intro z' c
  apply h.move hi
  · apply position hi
    · exact ((show K.Bd (-R.mesh) _ from c.fst).mono (by fees s)).sub_tri loc
    · change K.Bd (-δ) s.bin.exit
      have e : Ev (|s.bin.exit| ≤ 5 * s.bin.deck.w) := s.ready.exit.mono And.right
      dominance only [s.ready.shutter, e]
  · have c₂ : K.Bd (-R.mesh) (z'.2 - z.2) := c.snd
    have a : K.Bd (s.m - 0.35 * δ) (s.bin.M • z'.2 - s.bin.M • z.2) := by
      simp only [← smul_sub]
      dominance only [c₂, s.valid.freq, s.rates]
    exact a.sub_tri d

end Cone

end

/-! ## Relay and its localizations -/

open Torus Window

def tailMap [Cur] : Signals k →ₗ[ℂ] Data k where
  toFun u b j := atU s.bin.exit (u b j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev full [Cur] := s.tailMap.comp (s.win.pass s.C')
abbrev leadOut [Cur] := s.tailMap.comp (s.win.lead s.C')

/-- The ordinary relay uses the leading part; the spill is the correction.
Same formula for free bins (then exit = entry section). -/
def relay [Cur] : Bool → Data k →ₗ[ℂ] Data k
  | false => s.leadOut
  | true => s.full - s.leadOut

lemma relay_sum [Cur] (d : Data k) :
    s.full d = s.relay true d + s.relay false d :=
  (sub_add_cancel _ (s.leadOut d)).symm

variable {d : ℋ (Data k)}

lemma relay_reg (hd : s.scene.Ready d) (spill : Bool) (b : k.Pair) (j : Slot k b) :
    K.RegT (s.relay spill d b j) := by
  have w := s.scene.solved s.admits hd
  have l := (w.lead.inlet b j _ s.ready.exit).reg
  cases spill
  · exact l
  · exact (w.full.inlet b j _ s.ready.exit).reg.sub l

lemma relay_loc {pos : (ℋ (X 3)) → Prop} (st : PosStable K δ pos)
    (hd : s.scene.Ready d) (l : ∀ b j, s.scene.Loc pos (d b j))
    (spill : Bool) (b : k.Pair) (j : Slot k b) :
    s.scene.Loc pos (s.relay spill d b j) := by
  intro x
  refine not_imp_comm.mpr fun n => ?_
  have w := s.scene.solved s.admits hd
  have v := not_imp_comm.mp (w.lead.loc _ st l b j (X.cons s.bin.exit x)) n
  cases spill
  · exact v
  · exact (not_imp_comm.mp (w.full.loc _ st l b j (X.cons s.bin.exit x)) n).sub v

lemma relay_mic (hd : s.scene.Ready d) (hi : Ev (i ∈ s.bin.tiles))
    (l : ∀ b j, s.scene.Loc (Leg.Pos s.entry i) (d b j))
    (m : ∀ b j, s.scene.Mic (s.scene.Near ξ₀) (d b j))
    (spill : Bool) (b : k.Pair) (j : Slot k b) :
    s.scene.Mic (s.Cone spill i) (s.relay spill d b j) := by
  intro z hz
  change K.Spec _ _ at hz
  have c : ∀ b j, s.scene.Mic (s.Cone spill i) (d b j) :=
    fun b j p hp => s.near_cone hi (m b j p hp)
  have w := s.scene.solved s.admits hd
  -- Common part of full and lead argument.
  have finish {u : ℋ (Signals k)} (r : s.scene.Bounds d u)
      (tr : K.VanishT (atU s.win.start (u b j) - d b j))
      (h : K.Spec (s.tailMap u b j) z) (t : s.Steering spill i (lat z)) :
      s.Cone spill i (lat z) := by
    refine ⟨r.long _ (fun b j z e => (c b j z e).long) b j _ s.ready.exit z h,
      r.ratio _ _ (s.angles hi) (fun b j z e => (c b j z e).ratio) b j _ s.ready.exit z h,
      t, fun a => m b j z (h.transfer (r.inlet b j _ s.ready.exit).reg (hd b j).reg ?_)⟩
    have e : Ev (s.bin.exit = s.win.start) := a.mono fun h => by rw [Bin.exit, ite_eq_left h]
    evrw [← e] at tr
    exact tr
  have lead (g : K.Spec (s.leadOut d b j) z) : s.Cone spill i (lat z) :=
    finish w.lead (w.lead_trace b j) g
      (.inl (w.turns _ _ (Leg.stable _) l m b j _ s.ready.exit z g))
  cases spill
  · exact lead hz
  · change K.Spec (s.full d b j - s.leadOut d b j) z at hz
    rcases hz.of_sub (w.full.inlet b j _ s.ready.exit).reg
        (w.lead.inlet b j _ s.ready.exit).reg with g | g
    · by_cases born : Ev s.win.Born
      · exact finish w.full (w.trace b j) g (.inr ⟨rfl, born⟩)
      have e : Ev (s.full d = s.leadOut d) := by
        evt [Ev.not_iff.mpr born, w.thick] with n t
        exact congrArg s.tailMap (t n)
      evrw [e] at g
      exact lead g
    · exact lead g

end Stage

open Torus

namespace Port.Lit
variable {w : ℋ (ColorMap k)} {p : ℋ (Port R k)}
variable (h : Port.Lit s w s.entry p) (hi : Ev (i ∈ s.entry.tiles))
include h hi

lemma relay_limited (spill : Bool) (f : Fiber k) (b : k.Pair) (j : Slot k b)
    {y : ℋ (X 3)} (cy : Ev (y ∈ cube 3))
    (n : ¬ K.Negl (s.relay spill (p.data i f) b j y)) :
    K.Bd (-0.35 * δ) (y - X.tail (s.entry.spot i).x) ∧ Ev (‖y‖ ≤ 1) := by
  have pos := s.relay_loc (Leg.stable i) (h.ready hi f) (h.pos' hi f) spill b j y n
  have d := s.entry_good'.near_of_pos' hi pos cy
  exact ⟨d, (s.entry_good'.inner_pos hi (by dominance only [d, toll_pos])).mono And.left⟩

lemma relay_cone (spill : Bool) (f : Fiber k) (b : k.Pair) (j : Slot k b) :
    s.scene.Mic (s.Cone spill i) (s.relay spill (p.data i f) b j) :=
  s.relay_mic (h.ready hi f) hi (h.pos' hi f) (h.mic hi f) spill b j

end Port.Lit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
