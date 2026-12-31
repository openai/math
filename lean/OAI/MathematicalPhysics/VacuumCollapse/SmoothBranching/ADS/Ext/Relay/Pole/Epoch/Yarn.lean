module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch.Mug
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise

/-!
# The pole pen at the year parameters

The color, construction of the two pens, and repertoire
of translations. The `Yard` kits attach to the actual production
via `Dressed`; `Paint` is the resulting receipt for sleeve users.

Before probing the width budgets and the pace of the years,
we already have the ward geometry at each snapshot. And the
translations, including the weft repeat. Note that the
time translation affects only the 0 label; its sign depends
on the cap (one cap was built in a reversed frame).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc DSL Rotate Silo Stage Stave Set Paint
open scoped Matrix

variable [Zoom]

/-! ## Time translations -/

def jump3 (t : K) : Launch K := ![t,0,0]
def jump4 (t : K) : V4 K := ![t,0,0,0]
def addTick (a : Coord K) (t : K) : Coord K := (a.1 + jump3 t, a.2)

theorem flip_tick (b) (t : K) : bitSign b * (bitSign b * t) = t := by
  cases b <;> simp [bitSign]

theorem iso_matrix (t) : (Iso.az t 0).m = 1 := by simp

theorem iso_pos (t x) : (Iso.az t 0).pos x = x + jump4 t := by
  rw [Iso.pos, iso_matrix, Matrix.one_mulVec]
  rfl

theorem jump3_first (l t) : (l + jump3 t) 0 = l 0 + t := rfl
theorem jump4_first (x t) : (x + jump4 t) 0 = x 0 + t := rfl

theorem jump3_1 (x t) : (x + jump3 t) 1 = x 1 := add_zero _
theorem jump3_2 (x t) : (x + jump3 t) 2 = x 2 := add_zero _
theorem jump4_1 (x t) : (x + jump4 t) 1 = x 1 := add_zero _
theorem jump4_2 (x t) : (x + jump4 t) 2 = x 2 := add_zero _
theorem jump4_3 (x t) : (x + jump4 t) 3 = x 3 := add_zero _

theorem berth_jump (x t) : x + jump4 t ∈ berth ↔ x ∈ berth := by
  unfold berth; simp only [mem_ofPred, jump4_1, jump4_2, jump4_3]

theorem cushion_jump (x t) : x + jump4 t ∈ cushion ↔ x ∈ cushion := by
  unfold cushion; simp only [mem_ofPred, jump4_1, jump4_2, jump4_3]

theorem withLast_jump (l t v) :
    withLast (l + jump3 t) v = withLast l v + jump4 t :=
  ext4 rfl rfl rfl (jump4_3 _ _).symm

section
variable (B : Bay K)

theorem tile_jump (l t) : B.tile (l + jump3 t) = B.tile l := by
  rw [Bay.tile, jump3_1]; rfl

theorem normLabel_jump (l t) :
    B.normLabel (l + jump3 t) = B.normLabel l + jump3 t := by
  apply ext3
  · rfl
  · rw [jump3_1, Bay.normLabel, tile_jump]; rfl
  · rw [jump3_2, Bay.normLabel, jump3_2]; rfl

theorem label_jump (l t) : B.label (l + jump3 t) = B.label l + jump3 t := by
  apply ext3
  · rfl
  · rw [jump3_1, Bay.label, jump3_1]; rfl
  · rw [jump3_2, Bay.label, jump3_2]; rfl

theorem norm_jump (a t) :
    B.normCoord gloss (addTick a t) = B.normCoord gloss a + jump4 t := by
  simp only [Bay.normCoord, addTick, normLabel_jump, withLast_jump]

theorem cartesian_jump (s t r q) :
    B.cartesian gloss (s+t) r q = B.cartesian gloss s r q + jump4 (bitSign B.south * t) := by
  apply ext4
  · simp only [jump4_first, Bay.cartesian, Sizes.orient, Matrix.cons_val_zero]
    exact mul_add _ _ _
  · rw [jump4_1]; unfold Bay.cartesian Bay.orient; split <;> rfl
  · rw [jump4_2]; unfold Bay.cartesian Bay.orient; split <;> rfl
  · rw [jump4_3]; unfold Bay.cartesian Bay.orient; split <;> rfl

theorem start_jump (l t) :
    B.start gloss (l + jump3 t) = B.start gloss l + jump4 (bitSign B.south * t) := by
  unfold Bay.start Bay.cart foot
  rw [jump3_first, jump3_1, jump3_2]
  exact cartesian_jump _ (l 0) t _ _

end

/-! ## The weaving

Lattice coordinates are (time in turns, other labels).
Only the first matters in comparisons.
-/

variable [Request] [Design] [Forecast]

def network (A : Almanac K) : Weft.Knitting K := Kit.net (2 * K.pi) A

def Silk (A : Almanac K) (m : Weft.Pattern K) : Prop :=
  Weft.Laces m (network A)

variable {A : Almanac K} {m : Weft.Pattern K}

theorem network_mul (A : Almanac K) (t) :
    (network A).frame *ᵥ jump3 t = jump3 (t / (2 * K.pi)) := by
  simp only [network, Kit.net, jump3]
  apply ext3
  all_goals simp [Matrix.mulVec_diagonal, div_eq_inv_mul]

omit [Request] [Design] [Forecast] in
theorem int_jump3 {t : K} (h : IntK t) (i) : IntK (jump3 t i) := by
  fin_cases i
  · exact h
  · exact IntK.zero
  · exact IntK.zero

theorem Silk.knit (H : Silk A m) (l) {t} (h : IntK (t / (2 * K.pi))) (i) :
    IntK (m.knit (l + jump3 t) i - m.knit l i) := by
  refine Weft.Laces.knit H ?_ i
  rw [add_sub_cancel_left, network_mul]
  exact int_jump3 h

theorem Silk.fine (H : Silk A m) (l) {t} (h : IntK (t / (2 * K.pi))) :
    let z := A.leaflet.ratio cell
    IntK ((z * (l + jump3 t) 0 + m.fine (l + jump3 t)) - (z * l 0 + m.fine l)) := by
  intro z
  refine Weft.Laces.fine H ?_ ?_
  · rw [add_sub_cancel_left, network_mul]
    exact int_jump3 h
  · rw [add_sub_cancel_left, network_mul, jump3_first, mul_add, add_sub_cancel_left,
      Sizes.dot3]
    change z * t = (2 * K.pi * z) * (t / _) + 0*0 + 0*0
    have u : (2 * K.pi) ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
    rw [mul_comm (2 * K.pi) z, mul_assoc, mul_div_cancel₀ _ u, zero_mul, add_zero, add_zero]

/-! ## Echo between two snapshots -/

variable {B : Bay K} {β w : ℝ} {k k' : Kit K} {f g : Half K}

namespace Drawn

variable (s : Drawn B A k m f) (s' : Drawn B A k' m g)

include s

theorem tile : f.fringe.tile = B.tile := by rw [s.fringe, ← s.bay]; rfl

theorem clockwork : f.fringe.base = (· 0) := by rw [s.fringe]; rfl

theorem theta (l) : f.shot.theta l = B.tile l / A.leaflet.tau cell := by
  change f.fringe.tile _ / f.tau = _
  rw [s.tile, s.tau]

theorem theta_jump (l t) :
    f.shot.theta (l + jump3 t) = B.tile l / A.leaflet.tau cell := by
  rw [s.theta, tile_jump]

include s'

theorem theta_echo (l t) : g.shot.theta (l + jump3 t) = f.shot.theta l := by
  rw [s'.theta_jump, s.theta]

theorem repeatMesh (H : Silk A m) {t} (h : IntK (t / (2*K.pi))) (l) :
    f.bare.Repeat (A.leaflet.ratio cell) g.bare l (l + jump3 t) where
  theta := by
    change IntK (g.shot.theta _ - f.shot.theta _)
    rw [s.theta_echo s', sub_self]
    exact IntK.zero
  knit i := by
    change IntK (g.knit _ _ - f.knit _ _)
    rw [s.knit, s'.knit]
    exact H.knit _ h _
  mask := by
    change IntK ((_ * g.fringe.base _ + g.fine _) - (_ * f.fringe.base _ + f.fine _))
    rw [s'.clockwork, s.clockwork, s.fine, s'.fine]
    exact H.fine _ h

theorem echoPaint {a t} (u : stamp B k' (addTick a t) = stamp B k a) :
    f.EchoPaint g a (addTick a t) := by
  have eq (d j e) : coat gloss B A d j e (addTick a t) = coat gloss B A d j e a := by
    simp only [coat, trimPlus, norm_jump, jump4_1, jump4_2, jump4_3]
  have eg : g.flag (addTick a t) = f.flag a := by rw [s.flag, s'.flag, eq]
  exact {
    haze := fun i => by rw [s.haze, s'.haze, eg]
    mark := fun i => by rw [s.mark, s'.mark, eq]
    flag := eg
    light := by rw [s.light, s'.light, eq]
    shine := by
      rw [s.shine_at a, s'.shine_at (addTick a t), norm_jump, jump4_1, jump4_2]
    plus := by rw [s.plus, s'.plus, u]
    minus := by rw [s.minus, s'.minus, u]
    canvas := by rw [s.canvas, s'.canvas, eq]
    hinge := by rw [s.hinge, s'.hinge, u]
  }

theorem point (l t) :
    g.guide.q (l + jump3 t) =
      (Iso.az (bitSign B.south * t) 0).pos (f.guide.q l) := by
  rw [s.guide, s'.guide, iso_pos]
  change k'.fan.bay.start gloss (k'.fan.bay.normLabel _) =
    k.fan.bay.start gloss (k.fan.bay.normLabel _) + _
  rw [s'.bay, s.bay, normLabel_jump, start_jump]

variable {t : K} (R : Repeat k k' t)
include R

theorem data_echo {a} (ha : B.normCoord gloss a ∈ berth) :
    let l := a.1
    let l' := l + jump3 t
    k'.fan.charge.lead l' = k.fan.charge.lead l ∧
    k'.fan.charge.tilt l' = k.fan.charge.tilt l ∧
    k'.fan.charge.focus l' = k.fan.charge.focus l := by
  have e := R.launch ha
  have j : fireLabel (B.normCoord gloss a) = B.normLabel a.1 :=
    ext3 rfl rfl rfl
  change k'.fan.table (_ + jump3 t) = _ at e
  simp only [Fan.table, s.bay, s'.bay, j, label_jump, s.positive.label_normLabel,
    Prod.mk.injEq] at e
  exact e

theorem fringe_echo {a} (ha : B.normCoord gloss a ∈ berth)
    (l : Launch K) :
    g.fringe.probe (g.fringe.tile (l + jump3 t)) (g.fringe.base (l + jump3 t))
        (a.1 + jump3 t) =
      f.fringe.probe (f.fringe.tile l) (f.fringe.base l) a.1 := by
  obtain ⟨_, x, y⟩ := s.data_echo s' R ha
  simp only [Geod.Fringe.probe, s.tile, s'.tile, tile_jump, s.clockwork, s'.clockwork,
    jump3_first, add_sub_add_right_eq_sub]
  rw [s.fringe, s'.fringe]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext x (Prod.ext y rfl)))

end Drawn

namespace Mug

variable (s : Mug β w B A k m f) (s' : Mug β w B A k' m g)
variable {t : K} (R : Repeat k k' t)

include s s' R

theorem fringe_match {a} (ha : B.normCoord gloss a ∈ cushion) :
    f.fringe.Match g.fringe a.1 (jump3 t) := by
  refine ⟨0+β, fun l hl => ?_⟩
  have h : B.normCoord gloss (l,a.2) ∈ berth := by
    have e : High (0+β) ((l,a.2)-a) := by
      change High _ (l - a.1, a.2 - a.2)
      rw [sub_self]
      exact High.pair hl .zero
    exact bunk_subset (disc_to_bunk ha (s.temper.normCoord e))
  exact (s.fringe_echo s'.toDrawn R h a.1).symm

theorem echoLaunch {a} (ha : B.normCoord gloss a ∈ cushion) :
    f.bare.EchoLaunch (Iso.az (bitSign B.south * t) 0) g.bare a.1 (a.1 + jump3 t) := by
  obtain ⟨x, y, _⟩ := s.data_echo s'.toDrawn R (bunk_subset (cushion_subset ha))
  refine {
    point := s.point s'.toDrawn _ _
    lead := ?_
    j := ?_
    q := (congrFun s'.q _).trans (congrFun s.q _).symm
    p := (congrFun s'.p _).trans (congrFun s.p _).symm
    fringe := ?_
    knit := .of_forall fun d => ?_
    fine := .of_forall fun d => ?_
  }
  · rw [iso_matrix, Matrix.one_mulVec]
    change g.guide.lead _ = f.guide.lead _
    rw [s.guide, s'.guide]
    exact x
  · change g.guide.j _ = f.guide.j _
    simp only [s.guide, s'.guide, Fan.guide, Fan.guideAt, s.bay, s'.bay, y]
  · rw [add_sub_cancel_left]
    exact s.fringe_match s' R ha
  · change g.knit _ - g.knit _ = f.knit _ - f.knit _
    rw [s.knit, s'.knit, m.knit_add (_ + _) d, add_sub_cancel_left,
        m.knit_add _ d, add_sub_cancel_left]
  · change g.fine _ - g.fine _ = f.fine _ - f.fine _
    rw [s.fine, s'.fine, m.fine_add (_ + _) d, add_sub_cancel_left,
        m.fine_add _ d, add_sub_cancel_left]

theorem reprise (H : Silk A m) (int : Prop)
    (hi : int → IntK (t / (2*K.pi))) (c : K) :
    f.reprise (Iso.az (bitSign B.south * t) 0) int (A.leaflet.ratio cell)
      (fun _ => c) (fun _ => c) g (jump3 t) := by
  intro l d _ a b ha
  have e : B.normCoord gloss a ∈ cushion := by
    rcases ha with h|h
    · exact s.protect (lit_one (s.ink_check (.inl h)))
    · have g : B.normCoord gloss (addTick a t) ∈ cushion :=
        s'.protect (lit_one (s'.ink_check (.inl h)))
      rw [norm_jump, cushion_jump] at g
      exact g
  have u : stamp B k' (addTick a t) = stamp B k a := by
    rw [stamp, norm_jump]
    exact R.pulse (bunk_subset (cushion_subset e))
  exact ⟨s.echoPaint s'.toDrawn u, s.echoLaunch s' R e,
    fun i => s.repeatMesh s'.toDrawn H (hi i) _, rfl⟩

end Mug

/-! ## Wiring to the actual year -/

def pattern (t : Ticket) := Weft.woven (Kit.weave t.print)

theorem network_link {y : Year} (good : A.leaflet.Good y)
    {p : Hy Print} (L : A.Link p.year) :
    (network A).Link (Kit.weave p) where
  frame := by
    simp only [network, Kit.net, Kit.weave]
    intro i j
    rw [Matrix.diagonal_apply]
    by_cases h : i = j
    · rw [ite_eq_left h]
      subst j
      refine Reads.congr ?_ (.of_forall (Matrix.diagonal_apply_eq ..).symm)
      fin_cases i
      · exact ((Reads.ofNat _).mul Reads.pi_const).inv
          (mul_ne_zero (by norm_num) K.pi_pos.ne')
      all_goals exact Reads.one
    · rw [ite_eq_right h]
      exact (Reads.zero).congr (.of_forall (Matrix.diagonal_apply_ne _ h).symm)
  mask := by
    simp only [network, Kit.net, Kit.weave]
    intro i
    fin_cases i
    · exact ((Reads.ofNat _).mul Reads.pi_const).mul (L.leaflet.ratio good cell)
    all_goals exact Reads.zero
  mesh := L.leaflet.knob good cell _

theorem network_paid {y : Year} (good : A.leaflet.Good y)
    (H : Silk A m) {σ : ℝ} (hσ : 0 ≤ σ) :
    m.Paid (y.pen cell 45000) σ := by
  refine Weft.Laces.paid H ?_ (good.knob_pos ..) (good.knob ..) ?_ ?_
  · exact (y.width_pos ..).le
  · apply Price.mono (p := 0) _ (neg_nonpos.mpr hσ)
    simp only [network, Kit.net]
    intro i j
    rw [Matrix.diagonal_apply]
    split
    · fin_cases i
      · change Price _ (2*K.pi)⁻¹; zprice []
      all_goals exact Price.one
    · exact Price.zero
  · apply Low.mono _ hσ
    simp only [network, Kit.net, Matrix.det_diagonal, Fin.prod_univ_three]
    change Low _ ((2*K.pi)⁻¹ * 1 * 1)
    zprice []

structure Ours (y : Brochure) (a : Take) : Prop where
  role : a.role = .pole
  color : a.color = Pole.color
  year : a.b = y

variable {y : Brochure} {a : Take}

namespace Ours
variable (h : Ours y a)

include h

theorem cell : a.cell = Pole.cell := by rw [Take.cell,h.role,h.color]; rfl

theorem rank : a.role.rank = 9 := by rw [h.role]

theorem tiled : a.role.tiled = true := by rw [h.role]; rfl

theorem ratio : a.ratio = y.slip.leaflet.ratio Pole.cell := by
  rw [Take.ratio,h.year,h.cell]

theorem tau : a.tau = y.slip.leaflet.tau Pole.cell := by
  rw [Take.tau,h.year,h.cell]

variable [PiecerAll]

theorem half_deck (b v) : a.half b v = (deckOf y v).half a.crop b := by
  rw [Take.half,h.role,h.color,h.year]; rfl

variable [Yard] [Dressed]

theorem plays : a.plays := by
  rw [Take.plays,h.role,h.color,Dressed.colors]
  exact Finset.mem_singleton.mpr rfl

theorem half (b v) : a.half b v = (kit y b v).half y.print := by
  rw [h.half_deck,deckOf,Dressed.zoom]
  rfl

theorem band (v) : a.band v = fun _ => 1 / 10^100 := by
  rw [Take.band,h.role,Dressed.zoom]
  rfl

omit h in
theorem of_plays (r : a.role = .pole) (p : a.plays) (e : a.b = y) : Ours y a := by
  rw [Take.plays,r,Dressed.colors] at p
  exact ⟨r,Finset.mem_singleton.mp p,e⟩

end Ours

variable [Block] [Grain] [Yard]

def capBay (y : Brochure) (b : Bool) := cape y.hall b
def book (y : Brochure) := y.slip.toAlmanac

/-- Parameters in order at one year, for this pencil. No joint
width coverage yet. -/
structure Supplied (β w : ℝ) (y : Brochure) : Prop where
  board (b) : OnBoard y b β w
  date : (book y).Link y.print.year
  narrow : 0 < (book y).width.narrow
  pole : 0 < (book y).width.pole
  leaflet : (book y).leaflet.Good y.slip.year
  healthy (v x) : Healthy (y.nom v x)

namespace Supplied

variable (s : Supplied β w y)
include s

theorem silk : Silk (book y) (pattern y.toTicket) :=
  Weft.woven_laces (network_link s.leaflet s.date) (s.leaflet.knob_pos ..).ne'

theorem weave : (pattern y.toTicket).Link (Kit.weave y.print).weft :=
  Weft.woven_link (network_link s.leaflet s.date) (s.leaflet.knob_pos ..).ne'

theorem pack (b v) : Unpacked y b v β w (kit y b v) := (s.board b).pack v

theorem seed (b v) : Mug β w (capBay y b) (book y) (kit y b v) (pattern y.toTicket)
    ((kit y b v).half y.print) := by
  have p := s.pack b v
  have T : Lode.Temper (capBay y b) β := by
    rw [capBay, ← p.bay]
    exact p.temper
  exact {
    toDrawn := drawn y.print p.bay p.year T.toPositive s.narrow s.pole p.shape
    temper := T
    healthy := fun x => by rw [p.g]; exact s.healthy ..
    chamber := p.chamber
    fires := fun h => by rw [capBay, ← p.bay]; exact p.fires h
  }

variable [PiecerAll] [Dressed]

theorem deck (v b c) :
    Mug β w (capBay y b) (book y) (kit y b v) (pattern y.toTicket) ((deckOf y v).half c b) := by
  rw [deckOf, Dressed.zoom]
  exact s.seed b v

theorem onDeck : OnDeck y where
  painted v b c := (s.deck v b c).painted
  band v c := by rw [deckOf, Dressed.zoom]; rfl

theorem onDeckPair {β' w' z} (s' : Supplied β' w' z)
    (e : y.toTicket = z.toTicket) : OnDeckPair y z := by
  intro v v' b c c'
  refine (s.deck v b c).same ?_
  rw [capBay, book, e]
  exact (s'.deck v' b c').toDrawn

variable (h : Ours y a)
include h

theorem mug (b v) :
    Mug β w (capBay y b) (book y) (kit y b v) (pattern y.toTicket) (a.half b v) := by
  rw [h.half]
  exact s.seed b v

theorem tau (b v) : (a.half b v).tau = a.tau :=
  (s.mug h b v).tau.trans h.tau.symm

theorem metric (b v) : (a.half b v).guide.g = a.b.nom v := by
  rw [(s.mug h b v).guide, h.year]
  exact (s.pack b v).g

theorem render [Geod.Theory] {r : Gear}
    (t : Till β w (book y) (pattern y.toTicket) r)
    {v} {l : Hy (Ledger ℝ)} (L : (a.b.ledger v).Link l) (b) :
    (a.half b v).Render (((Piecer.piece a.role).deckRaw a.b.print l a.color).half a.crop b) := by
  simp only [h.year] at L
  rw [h.role,Dressed.raw,h.year]
  exact (s.mug h b v).render ((s.pack b v).link L) t s.leaflet y.print s.weave

theorem theta (b v l) :
    (a.half b v).shot.theta l = (capBay y b).tile l / a.tau :=
  (s.mug h b v).theta l |>.trans (by rw [h.tau]; rfl)

/-- Pure time shifts are the only ones tested in this layer. -/
def rhyme (t : K) : Rhyme := fun b => jump3 (bitSign b * t)

theorem theta_rhyme (b v l t) :
    (a.half b v).shot.theta (l + rhyme t b) = (capBay y b).tile l / a.tau := by
  rw [s.theta h, rhyme, tile_jump]

theorem spin {v v' t z : K} (c : a.CanSpin v v' t z) :
    a.Spin v v' t z (rhyme t) := by
  have e : z = 0 := by
    by_contra e
    exact (c.2.2 e).1 h.rank
  subst z
  have nom : NomMatch (Iso.az t 0) univ (y.nom v) (y.nom v') := by
    rw [← h.year]
    exact c.1
  have n : inTime (y.nom v) (y.nom v') t := by
    intro x _
    have e := nom (mem_univ x)
    rw [iso_pos, iso_matrix, Matrix.transpose_one, mul_one, one_mul] at e
    exact e
  intro b
  rw [Bool.xor_false, h.ratio, h.band, h.band]
  have r := (s.board b).echo (v := v) (v' := v') (dt := bitSign b * t) (by rwa [flip_tick])
  have j : looped t 0 → IntK (bitSign b * t / (2*K.pi)) := by
    intro i
    cases b
    · simpa [bitSign] using i.1
    · simpa [bitSign, neg_div] using i.1.neg
  have rep := (s.mug h b v).reprise (s.mug h b v') r s.silk _ j (1 / 10^100)
  rw [show (capBay y b).south = b from rfl, flip_tick] at rep
  exact rep

theorem reprise : a.Reprise where
  spin _ _ _ _ c := ⟨_, s.spin h c⟩
  rev _ _ c := (c.2.1 h.rank).elim

end Supplied

variable [PiecerAll] [Dressed]

section
omit [Grain]
section
omit [Block]

theorem Ours.port (h : Ours y a) (b v) : (a.half b v).port = 1 / 10^8 := by
  rw [h.half]; rfl

theorem Ours.stave_port (h : Ours y a) (v) : (a.stave v).port = 1 / 10^8 :=
  h.port false v

end

theorem Ours.refresh {z : Brochure} {a' : Take}
    (h : Ours y a) (h' : Ours z a') :
    a.Refresh a' where
  port := (h.stave_port 0).trans (h'.stave_port 0).symm
  crop e _ _ _ := .of_eq
    (fun _ => by rw [h.half,h'.half,← h.year,← h'.year,e])
    (by rw [h.band,h'.band])

end

omit [Grain] in
theorem refresh [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar] :
    Role.pole.Refresh :=
  fun _ _ _ _ r same a b =>
    Ours.refresh (.of_plays r a.plays rfl) (.of_plays (same.role.symm.trans r) b.plays rfl)

/-! ## When we have widths -/

/-- With widths paid through both caps. -/
structure Secure (β w γ : ℝ) (y : Brochure) : Prop extends Supplied β w y where
  margin : 0 ≤ γ
  low_narrow : Low γ (book y).width.narrow
  low_pole : Low γ (book y).width.pole
  pulse (b z) :
    Hol (fun x : K × V4 K => (kit y b x.1).pulse x.2) (disc γ z)
  pose (b) (z : K × V4 K) : z.2 ∈ berth →
    Swirl (around γ z) γ (scene (capBay y b) (kit y b))

namespace Secure
open scoped ZoomCalc.ZRead

variable {γ : ℝ} {t : Toll}
variable (s : Secure β w γ y) (h : Ours y a)
include s h

theorem company (b) :
    Company β w γ (capBay y b) (book y) (kit y b) (pattern y.toTicket) (a.half b) where
  mug := s.mug h b
  dry := (s.board b).dry
  pulse := ⟨(s.board b).pulse, s.pulse b⟩
  lifts := (s.board b).track
  pose := s.pose b
  margin := s.margin
  narrow := s.low_narrow
  pole := s.low_pole

variable [Geod.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable (e : Afford β w γ (book y) (pattern y.toTicket) (a.gear t))
include e

theorem fit : (a.costume t).Fit a.band where
  fee := rfl
  broad b := (s.company h b).broad e
  duo v := duo (fun b => s.mug h b v) (fun _ => rfl) e.toTill
  metric := s.metric h
  lifts := by rw [funext h.band]; exact LiftsOn.const _
  band _ := by
    rw [funext h.band]
    have p : ExactPrice 0 (1 / (10:K)^100) := by zprice []
    intro _ _
    exact ⟨by positivity, p.price.mono (neg_nonpos.mpr e.ask_nn),
      p.low.mono e.ask_nn, Hol.const _⟩

theorem solo : a.Solo t where
  fit := s.fit h e
  sharp _ b := (s.company h b).sharpThrough e
  tau := s.tau h
  half := s.render h e.toTill
  band _ := by
    rw [h.band, h.role, Dressed.raw]
    intro _ _ _ _
    change Reads (1 / (10:K)^100) (1 / (10:ℝ)^100)
    zread
    positivity

end Secure

end

section
open Ultra ZoomCalc Stage Silo Stave Set
open scoped Matrix

/-! ## Paying the widths -/

variable [Request] [Design] [Forecast] [Block]

section
open scoped RealArith
variable [Zoom] [Desk] [Calendar]

/-- Global joint width, including pulse and poses.
Each use of the pen pays considerably more than this. -/
def bill (a : Stagebill) : ℝ :=
  Calendar.dw * s 650 + a.w + a.b.slip.fee.pole

theorem spin_nn : 0 ≤ spin := mul_nonneg Calendar.dw_nonneg (by eprice [])

theorem spin_le : spin ≤ Calendar.dw * s 650 :=
  mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg

variable [Bell] [AlmanacTables]

structure Fund (a : Stagebill) : Prop where
  audit : Audit a
  nonneg : 0 ≤ a.w

structure Patron (t : Toll) (a : Stagebill) (k : Crop) : Prop extends Fund a where
  means : Means a.b.slip a.w k 9 t

variable {a : Stagebill} {t : Toll} {k : Crop}

namespace Fund

variable (f : Fund a)
include f

theorem patron (h : Fees t a.i a.b.slip a.w k 9) : Patron t a k := ⟨f, f.audit.means h⟩

theorem capital : Capital a.b.slip := f.audit.capital

theorem tailored : a.b.slip.Tailored := f.capital.tailored

theorem patterns : a.b.slip.Patterns Calendar.dw := f.capital.patterns

theorem eta : spin < a.b.slip.year.η := by rarith [spin_le, spin_nn, f.capital.η]

theorem delta : a.b.slip.year.η < a.b.slip.dialPrices.Δ := by
  have c : (1:ℝ) < c 60 := by eprice []
  rarith [spin_nn, f.eta, (spin_nn.trans_lt f.eta) * c, f.capital.Δ]

theorem pole : a.b.slip.fee.pole ≤ bill a :=
  le_add_of_nonneg_left (add_nonneg (spin_nn.trans spin_le) f.nonneg)

theorem spin_base : spin ≤ base a := le_add_of_nonneg_right f.nonneg

theorem base_bill : base a ≤ bill a :=
  (add_le_add_left spin_le _).trans (le_add_of_nonneg_right f.tailored.pole_pos.le)

theorem bill_nn : 0 ≤ bill a := f.tailored.pole_pos.le.trans f.pole

theorem spin_bill : spin ≤ bill a := f.spin_base.trans f.base_bill

theorem w_bill : a.w ≤ bill a := (le_add_of_nonneg_left spin_nn).trans f.base_bill

theorem narrow_pole : a.b.slip.fee.narrow < a.b.slip.fee.pole :=
  (Calendar.margin_mul f.tailored.narrow_pos).trans f.tailored.narrow_pole

theorem wide_bill : 2 * a.b.slip.fee.wide ≤ bill a := by
  have c : (2:ℝ) < Calendar.margin := by eprice []
  rarith [f.tailored.wide_pos * c, f.tailored.wide_narrow, f.narrow_pole, f.pole]

theorem low_narrow : Low (bill a) a.b.slip.width.narrow :=
  f.tailored.stamps.narrow.low.mono (f.narrow_pole.le.trans f.pole)

theorem low_pole : Low (bill a) a.b.slip.width.pole :=
  f.tailored.stamps.pole.low.mono f.pole

end Fund

namespace Patron

variable (f : Patron t a k)
include f

theorem charge :
    10^100 * (Calendar.dw * s 650 + a.w + a.b.slip.dialPrices.Δ) < t.charge := by
  rarith [f.tailored.finer_pos, f.means.charge]

theorem bill_charge : 10^99 * bill a < t.charge := by
  unfold bill
  rarith [f.charge, f.means.pole rfl, spin_nn, spin_le, f.eta, f.delta, f.nonneg]

theorem charge_pos : 0 < t.charge := by rarith [f.bill_charge, f.bill_nn]

theorem spin_eta : spin ≤ t.η / 100 := by rarith [spin_nn, spin_le, f.means.η]

theorem eta_nn : 0 ≤ t.η := by rarith [spin_nn, f.spin_eta]

theorem eta_le : t.η ≤ t.charge := by
  rarith [f.means.η_bound, f.delta, f.eta_nn, spin_nn, spin_le, f.nonneg, f.charge]

theorem fee_nn : 0 ≤ t.fee := by
  rcases f.means.fee with e | ⟨_,e⟩ <;> rw [e]
  exact f.eta_nn

theorem cap_nn : 0 ≤ t.cap := f.fee_nn.trans f.means.cap_fee

theorem cap_le : t.cap ≤ t.charge := by rarith [f.cap_nn, f.means.cap_charge]

theorem fee_le : t.fee ≤ t.charge := f.means.cap_fee.trans f.cap_le

theorem pitch : 10^6 * t.charge < a.b.slip.year.pen cell 20000 := by
  rarith [f.capital.pitch cell, f.means.upper, f.charge_pos]

theorem stitch : 10^6 * a.b.slip.year.pen cell 20000 < a.b.slip.year.pen cell 45000 := by
  rarith [f.pitch, f.capital.stitch cell, f.charge_pos]

end Patron

def payGear (t : Toll) (y : Brochure) : Gear :=
  t.gear y.slip.year y.slip.leaflet cell (1/10^8) true

namespace Patron

variable (f : Patron t a k)
include f

theorem valid : (payGear t a.b).Valid where
  η_nonneg := f.eta_nn
  cost_nonneg := f.fee_nn
  offset_nonneg := f.fee_nn
  cap_nonneg := f.cap_nn
  η_le := f.eta_le
  cost_le := f.fee_le
  offset_le := f.fee_le
  cap_le := f.cap_le
  lt_pitch := f.pitch
  lt_stitch := f.stitch
  port_pos := by change 0 < (1:K) / _; positivity
  port_le := by change (1:K) / _ ≤ _; norm_num
  port_low := by change Low t.fee (1/10^8); zprice [f.fee_nn]

theorem bid : 10^20 * bill a ≤ bid (payGear t a.b) := by
  change _ ≤ t.charge / _
  rarith [f.bill_charge, f.bill_nn]

theorem ask : 10^20 * bill a ≤ ask (payGear t a.b) := by
  change _ ≤ t.charge / _
  rarith [f.bill_charge, f.bill_nn]

theorem afford {m} (silk : Silk (book a.b) m) :
    Afford spin (base a) (bill a) (book a.b) m (payGear t a.b) where
  beta := spin_nn
  base := f.spin_base
  bid := by unfold Lode.cost; rarith [f.bid, f.base_bill, f.bill_nn]
  eta := f.spin_eta
  valid := f.valid
  port := rfl
  tiled := rfl
  tau_pos := f.capital.leaflet.knob_pos ..
  tau := f.capital.leaflet.knob ..
  paid := network_paid f.capital.leaflet silk (by rarith [f.ask, f.bill_nn])
  labels := by rarith [f.ask, f.spin_bill, f.bill_nn]

end Patron

variable [PiecerAll] [Yard] [Dressed] {r : Take}

/-- Reservation for one take at this stage. -/
structure Booked (a : Stagebill) (r : Take) (t : Toll) : Prop
    extends Ours a.b r, Patron t a r.crop

omit [Block] [Desk] [Calendar] [Bell] [AlmanacTables] in
theorem Ours.gear {y} (h : Ours y r) : r.gear t = payGear t y := by
  rw [Take.gear,h.cell,h.year,h.tiled,h.port]
  rfl

theorem Fund.booked (f : Fund a) (hr : r.role = .pole) (h : r.Pays a t) : Booked a r t := by
  refine ⟨.of_plays hr h.plays h.eq, f.patron ?_⟩
  have e := h.fees
  rw [hr,h.eq] at e
  exact e

theorem Booked.afford (h : Booked a r t) {m} (silk : Silk (book a.b) m) :
    Afford spin (base a) (bill a) (book a.b) m (r.gear t) := by
  rw [h.gear]
  exact h.toPatron.afford silk

theorem Booked.bulk (h : Booked a r t) : 10^20 * bill a ≤ bid (r.gear t) := by
  rw [h.gear]
  exact h.bid

end

/-! ## At the prescribed parameters -/

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Grain] [Yard]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Kit and environment. -/
structure Lot (p : Province) (a : Stagebill) : Prop
    extends Fund a, Supplied spin (base a) a.b where
  depot : p.Depot
  event : a.OK p

end

variable [Margin] [Rider] [Province.Trust] [Cash] [Cellar]
variable [Warden.DriftTheory] [Warden.LowTheory]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

variable {p : Province} {a : Stagebill}

theorem lot (hp : p.OK) (h : a.OK p) : Lot p a := by
  have f := Cash.audit hp h
  have d := hp.depot
  refine {
    depot := d
    event := h
    audit := f
    nonneg := h.nonneg
    board := Cellar.board hp h
    date := h.edition.date
    leaflet := f.capital.leaflet
    narrow := f.capital.tailored.stamps.narrow.pos
    pole := f.capital.tailored.stamps.pole.pos
    healthy := ?_
  }
  intro v x
  obtain ⟨_,g⟩ := d.budget
  have err : p.hall.err ≤ 1e-100 := by
    rw [Hall.err,d.lane,ite_eq_left rfl]
    exact (pow_le_of_le_one d.d_pos.le (d.d_small.trans (by norm_num))
      (s_pos (by decide) |>.ne')).trans d.d_small
  exact (h.taut.wholesome err v x (g.wholesome x)).healthy (by norm_num) (by zprice [])

end

variable [PiecerAll] [Dressed]

theorem paint : Pole.Paint where
  colors := Dressed.colors
  single hp h := (lot hp h).onDeck
  pair hp h h' := (lot hp h).onDeckPair (lot hp h').toSupplied

theorem plays [AlmanacTables] [Zoom] [Desk] [Calendar] :
    Role.pole.Reprise := by
  intro p hp a r g
  obtain ⟨i,w,e⟩ := g.event
  exact (lot (a := ⟨i,a.b,w⟩) hp e).reprise (.of_plays r g.plays rfl)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.Epoch.paint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch
