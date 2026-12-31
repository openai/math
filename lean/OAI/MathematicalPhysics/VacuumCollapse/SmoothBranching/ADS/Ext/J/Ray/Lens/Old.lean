module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerMovement

/-!
# Building the coordinates

* Invert: Inverting the phase chart in the oscillator plane
* Bags: The core phase chart
* New: Target rendering
* Old: Source rendering
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Invert: Inverting the phase chart in the oscillator plane

In one direction we solve `∂x F = m` for the new momentum. In
the other we solve `∂r F = X` for the old position. Both are
simple contractions (the phase has a nonvanishing mixed second
derivative).
-/

section

open ZoomCalc

open T.Glide Osc

variable [Zoom]

/-- Slots in which to solve the inverse problem. -/
inductive Slot | x | r

namespace Slot

def direction : Slot → Loc
  | .x => dr
  | .r => dx
def fill : Slot → Loc → K → Loc
  | .x => withX
  | .r => withR
def target : Slot → Loc → K
  | .x => fun y => y.2.2.1
  | .r => fun y => y.2.2.2

variable (j : Slot)

theorem target_price {y} {p} (hy : Price p y.2) : Price p (j.target y) := by
  cases j; exact hy.snd.fst; exact hy.snd.snd

theorem price {y} {p} {u} (hy : Price p y.2) (hu : Price p u) : Price p (j.fill y u).2 := by
  cases j
  · exact hy.fst.pair (hu.pair hy.snd.snd)
  · exact hy.fst.pair (hy.snd.fst.pair hu)

theorem sub_price (y) {p} {u v} (h : Price p (u-v)) :
    Price p (j.fill y u - j.fill y v) := by
  cases j <;> simpa [fill,withX,withR,price_prod_iff]

theorem first (y u) : (j.fill y u).1 = y.1 := by cases j <;> rfl

theorem dir_price : Price 0 j.direction := by cases j; exact dr_price; exact dx_price

end Slot

variable [Request] [Design] [Forecast]

variable (s : Tour)

/-- Linear size in transverse coordinates with no loss. -/
def Sized (U : reduced s) : Prop :=
  ∀ i y, inTile s y → ∀ v, d s ≤ v → Price v y.2 → Price v (U i y)

structure Note (U : reduced s) : Prop where
  good : Good (tile s) U
  period : Period (oscillator s) U
  sized : Sized s U

structure Matches (F : reduced s) (j : Slot) (U : reduced s) : Prop extends Note s U where
  solve (i y) : inTile s y → ∀ v, High (d s) v →
    (difZ (F i) (j.fill y v) j.direction = j.target y ↔ U i y = v)

/-- Everything needed specifically about the mixed solve. -/
structure Chord where
  p : s.Pilot
  F : reduced s
  X : reduced s
  R : reduced s

structure Concert (c : Chord s) : Prop extends Tuned s where
  song : Score s (ham s) c.F c.p
  getX : Matches s c.F .x c.X
  getR : Matches s c.F .r c.R

variable {s}

theorem Sized.high {U} (u : Sized s U) (i) {y} (hy : inTile s y) :
    High (d s) (U i y) := by
  obtain ⟨_,e,k⟩ := hy
  exact ⟨_,e,u i y ⟨_,e,k⟩ _ e.le k⟩

namespace Slot

variable (j : Slot)

theorem inFill {y u} (hy : inTile s y) (hu : High (d s) u) :
    inTile s (j.fill y u) :=
  let ⟨_,e,k⟩ := hy.pair hu
  ⟨_,e,j.price k.fst k.snd⟩

theorem target_good : Good (tile s) (fun _ => j.target) := by
  cases j; exact Good.id.snd.snd.fst; exact Good.id.snd.snd.snd

theorem fill_good {u} (g : Good (tile s) u) :
    Good (tile s) (fun i y => j.fill y (u i y)) := by
  cases j
  · exact Good.id.fst.pair (Good.id.snd.fst.pair (g.pair Good.id.snd.snd.snd))
  · exact Good.id.fst.pair (Good.id.snd.fst.pair (Good.id.snd.snd.fst.pair g))

end Slot

def retry (s : Tour) (F : reduced s) (j : Slot) (i : s.index) (y : Loc) (u : K) :=
  u + (pl s i).ρ y.1 * (j.target y - difZ (F i) (j.fill y u) j.direction)

namespace Score

variable [ArcTheory] {p : s.Pilot} {H F : reduced s} (a : Score s H F p)
include a

theorem sized_dif {v} (hv : Price 0 v) :
    Sized s (fun i y => difZ (F i) y v) := by
  intro i y hy r hr py
  have m : disc r y ⊆ tile s i y.1 :=
    (disc_anti hr).trans (disc_subset (own_tile (i:=i) hy))
  rw [show r = 2*r + 0 - r by ring]
  refine ((a.good.hol _ _).mono m).price_difZ_disc ?_ mem_disc_self hv
  intro z hz
  exact a.price _ _ (mem_tile.mp (m hz)).2 _ hr (by simpa using (mem_disc.mp hz).price.snd.add py)

theorem note_dif [TransferTheory] [FilterTheory] {v} (hv : Price 0 v) :
    Note s (fun i y => difZ (F i) y v) :=
  ⟨a.good.dif (open_tiles _) _,a.periodic.dif a.good _,a.sized_dif hv⟩

variable [PlaneTheory] (h : Tuned s) (j : Slot)
include h

omit a in
theorem slope0 (i y u v) :
    difZ (phase0 s i) (j.fill y u) j.direction -
      difZ (phase0 s i) (j.fill y v) j.direction = (u-v) / (pl s i).ρ y.1 := by
  cases j with
  | x =>
    have d z : difZ (phase0 s i) z dr = χ s i z := by
      simpa using! (h.phase_dif i z 0 0 1).difZ
    simp only [Slot.direction,d,χ,Slot.fill,withX]
    ring
  | r =>
    have d z : difZ (phase0 s i) z dx = mom s i z := by
      simpa using! (h.phase_dif i z 0 1 0).difZ
    simp only [Slot.direction,d,mom,χ,Slot.fill,withR]
    ring

theorem next_sized {U} (u : Sized s U) : Sized s (fun i y => retry s F j i y (U i y)) := by
  intro i y hy r hr py
  have b := u i _ hy _ hr py
  have c := a.sized_dif j.dir_price i _ (j.inFill hy (u.high i hy)) _ hr (j.price py b)
  exact b.add (by simpa using ((h.bounds i).ρ_unit y.1).price.mul ((j.target_price py).sub c))

variable [TransferTheory] [FilterTheory]

omit [PlaneTheory] in
theorem next_good {U} (gu : Good (tile s) U) (u : Sized s U) :
    Good (tile s) (fun i y => retry s F j i y (U i y)) := by
  refine gu.add ((h.base h.good_ρ).mul (j.target_good.sub
    ((a.note_dif j.dir_price).good.bind (j.fill_good gu) ?_)))
  intro i z y hy
  obtain ⟨b,k⟩ := mem_tile.mp hy
  exact mem_tile.mpr ⟨by rwa [j.first],j.inFill k (u.high i k)⟩

theorem contract (i) {y u v} (hy : inTile s y) (hu : High (d s) u) (hv : High (d s) v)
    {q} (b : Price q (u-v)) :
    Price (q + fee s) (retry s F j i y u - retry s F j i y v) := by
  let D z := difZ (fun z => F i z - phase0 s i z) z j.direction
  have g0 := h.good_phase0
  have g := a.good.sub g0
  have hz : Hol D (tile s i y.1) := (g.dif (open_tiles _) _).hol i _
  have pz z (k : z ∈ tile s i y.1) : Price (2*d s - 52*fee s) (D z) :=
    let b := (mem_tile.mp k).2
    a.cubic.dif g i b le_rfl b.price j.dir_price
  have m {x} (k : High (d s) x) : j.fill y x ∈ tile s i y.1 :=
    mem_tile.mpr ⟨by simp [j.first],j.inFill hy k⟩
  have e z (k : inTile s z) : difZ (F i) z j.direction =
      D z + difZ (phase0 s i) z j.direction := by
    unfold D; rw [(at_in a.good i k).difZ_sub (at_in g0 i k),sub_add_cancel]
  have r := (h.bounds i).ρ_unit y.1
  rw [retry,retry,e _ (j.inFill hy hu),e _ (j.inFill hy hv),add_sub_add_comm,
    ← mul_sub,sub_sub_sub_cancel_left,← neg_sub (_+_) (_+_),add_sub_add_comm,
    slope0 h, mul_neg, mul_add,mul_div_cancel₀ _ r.ne]
  have pd := hz.price_sub_disc pz (m hu) (m hv) (j.sub_price y b)
  rw [neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  exact (r.price.mul pd).neg.mono (by zprice [w_fee s,h.pos])

theorem invert : ∃ U, Matches s F j U := by
  let G (u : reduced s) i y := retry s F j i y (u i y)
  have z : Sized s 0 := fun _ _ _ _ _ _ => .zero
  have base : Over (tile s) (d s) (G 0) 0 := by
    intro i _ y hy
    simpa [G] using ((a.next_sized h j z).high i (mem_tile.mp hy).2).price
  obtain ⟨U,g,u,id⟩ := fixed (F := G) h.fee_pos z base
    (fun p c i y hy v hv py => (c i _ _ (own_tile hy)).price
      (Filter.Eventually.of_forall fun n => p n i y hy v hv py))
    (fun g p => ⟨a.next_good h j g p, a.next_sized h j p⟩)
    (fun {_ _} _ pf _ pg {_} _ k i _ y hy =>
      let b := (mem_tile.mp hy).2
      a.contract h j i b (pf.high i b) (pg.high i b) (k _ _ _ hy))
  have solve (i y) (hy : inTile s y) (v : K) (hv : High (d s) v) :
      difZ (F i) (j.fill y v) j.direction = j.target y ↔ U i y = v := by
    have eq : retry s F j i y (U i y) = U i y := (id i _ y (own_tile hy)).symm
    constructor
    · intro k
      have r : retry s F j i y v = v := by simp [retry,k]
      by_contra ne
      obtain ⟨q,p⟩ := exists_exact (sub_ne_zero.mpr ne)
      have c := a.contract h j i hy (u.high i hy) hv p.price
      rw [eq,r] at c
      zprice [p,c,h.fee_pos]
    · rintro rfl
      symm
      simpa [retry,((h.bounds i).ρ_unit y.1).ne, sub_eq_zero] using eq
  refine ⟨U,⟨g,?_,u⟩,solve⟩
  intro i y hy v hv
  have hi := u.high i hy
  refine (solve i (clock y v) hy _ hi).mp ?_
  have e w : j.fill (clock y v) w = clock (j.fill y w) v := by cases j <;> rfl
  have t : j.target (clock y v) = j.target y := by cases j <;> rfl
  rw [e,t]
  exact ((a.note_dif j.dir_price).period i _ (j.inFill hy hi) _ hv).trans
    ((solve i y hy _ hi).mpr rfl)

end Score

theorem Tuned.concert [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] [FourierTheory] (h : Tuned s) :
    ∃ c, Concert s c := by
  obtain ⟨F,p,a⟩ := h.solve h.perturbed
  obtain ⟨X,b⟩ := a.invert h .x
  obtain ⟨R,c⟩ := a.invert h .r
  exact ⟨⟨p,F,X,R⟩,h,a,b,c⟩

end

/-!
# Bags: The core phase chart

We use triples of variable sets (the two sides of the canonical
transformation and the mixed variables), each encoded as a bag.
The bags have conventions chosen so that at the axis, our core
transformations map the tiles **exactly** onto each other.
The bookending changes of coordinates, between these variables
and those of the actual chart, will be somewhat more costly.

* A bag contains a position tuple `(Y,U,x,a)`, and a momentum
  tuple.
* The position is either that for the unscaled moving coordinates
  (source or mixed bag), in particular with the original circuit
  clock, or the new position in a normalized moving frame, with `x`
  now an oscillator coordinate and `a` the new clock (target bag).
* The momentum tuple reads `(t,N,m,l)` (source) or `(t,N,r,k)`
  (mixed or target). The first, third and fourth entries are
  normalized to second moving momentum one; but `N` keeps track
  of the actual physical axial momentum.
-/

section

open ZoomCalc

open T.Glide Osc

variable [Zoom]

abbrev Bag := X4 × X4

def loc (b : Bag) : Loc := (b.1 3,b.2 0,b.1 2,b.2 2)

def ax (N : K) : X4 := ![0,N,0,0]
def setClock (y : X4) (a : K) : X4 := ![y 0,y 1,y 2,a]

structure Stem where
  y : X4
  N : K
  axis : y 2 = 0
  pos : 0 < N
  exact : ExactPrice 0 N

/-- Stem-centered tiles (always jointly indexed by the station). -/
abbrev cover {I X : Type} [Sub X] [Prices X] (x : I → Stem → X) (q : ℝ) :
    Tiles (fun _ : I => Stem) X := fun i n => disc q (x i n)

variable [Request] [Design] [Forecast] (s : Tour)

def bud (_ : s.index) (n : Stem) : Bag := (n.y,ax n.N)
def branch (i : s.index) (n : Stem) : Bag :=
  (setClock n.y ((pl s i).θ (n.y 3)),ax n.N)

abbrev buds := cover (bud s)
abbrev branches := cover (branch s)

/-- Loc incorporating the clock correction on input from the target. -/
def pre (i : s.index) (b : Bag) : Loc := ((pl s i).iθ (b.1 3),(loc b).2)

variable {s}

namespace Chord

variable (c : Chord s)

/-- Mixed to source. -/
def src (i : s.index) (b : Bag) : Bag :=
  let a := b.1 3; let y := loc b
  (b.1, ![b.2 0,b.2 1,difZ (c.F i) y dx,
    speed s i a * b.2 3 + difZ (c.F i) y da])

def debit (i : s.index) (y : Loc) :=
  c.F i y - y.2.1 * difZ (c.F i) y dt - y.2.2.2 * difZ (c.F i) y dr

/-- Mixed to target. -/
def tgt (i : s.index) (b : Bag) : Bag :=
  let y := loc b
  (![b.1 0 + difZ (c.F i) y dt,b.1 1 + c.debit i y,
    difZ (c.F i) y dr,(pl s i).θ (b.1 3)],b.2)

def findR (i : s.index) (b : Bag) : Loc := withR (loc b) (c.R i (loc b))
def findX (i : s.index) (b : Bag) : Loc := withX (pre s i b) (c.X i (pre s i b))

/-- Source to mixed. -/
def fromSrc (i : s.index) (b : Bag) : Bag :=
  let y := c.findR i b
  (b.1, ![b.2 0,b.2 1,y.2.2.2,
    (b.2 3 - difZ (c.F i) y da) / speed s i y.1])

/-- Target to mixed. -/
def fromTgt (i : s.index) (b : Bag) : Bag :=
  let y := c.findX i b
  (![b.1 0 - difZ (c.F i) y dt,b.1 1 - c.debit i y,y.2.2.1,y.1],b.2)

end Chord

/-! ## Membership in the axial tiles -/

omit [Request] [Design] [Forecast] in
theorem disc_four {x y : X4} {q} :
    x ∈ disc q y ↔ High q (x 0 - y 0) ∧ High q (x 1 - y 1) ∧
      High q (x 2 - y 2) ∧ High q (x 3 - y 3) := by
  rw [mem_disc,high_pi_iff]
  exact ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩,fun ⟨a,b,c,d⟩ => Plane.byFour a b c d⟩

omit [Request] [Design] [Forecast] in
theorem disc_ax {x : X4} {N} {q} :
    x ∈ disc q (ax N) ↔ High q (x 0) ∧ High q (x 1 - N) ∧ High q (x 2) ∧ High q (x 3) := by
  simp [disc_four,ax]

variable {i : s.index} {n : Stem} {b : Bag} {q : ℝ}

theorem buds_mem : b ∈ buds s q i n ↔ b.1 ∈ disc q n.y ∧ b.2 ∈ disc q (ax n.N) := by
  simp only [buds,cover,bud,disc_prod,Set.mem_prod]

theorem branches_mem : b ∈ branches s q i n ↔
    b.1 ∈ disc q (branch s i n).1 ∧ b.2 ∈ disc q (ax n.N) := by
  simp only [branches,cover,branch,disc_prod,Set.mem_prod]

theorem loc_high (hb : b ∈ buds s q i n) : High q (loc b).2 := by
  rw [buds_mem,disc_ax,disc_four,n.axis,sub_zero] at hb
  exact hb.2.1.pair (hb.1.2.2.1.pair hb.2.2.2.1)

theorem pre_high (hb : b ∈ branches s q i n) : High q (pre s i b).2 := by
  rw [branches_mem,disc_ax,disc_four,
    show (branch s i n).1 2 = 0 from n.axis,sub_zero] at hb
  exact hb.2.1.pair (hb.1.2.2.1.pair hb.2.2.2.1)

theorem loc_mem (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    loc b ∈ tile s i (n.y 3) :=
  mem_tile.mpr ⟨(disc_four.mp (buds_mem.mp hb).1).2.2.2.mono le,
    (loc_high hb).mono le⟩

theorem Sized.smaller {U} (u : Sized s U) (le : d s ≤ q)
    {y : Loc} (hy : High q y.2) : High q (U i y) :=
  let ⟨_,k,p⟩ := hy
  ⟨_,k,u i y ⟨_,le.trans_lt k,p⟩ _ (le.trans k.le) p⟩

omit [Request] [Design] [Forecast] in
theorem dt_price : Price 0 dt := by simp [dt,price_prod_iff,Price.one]

omit [Request] [Design] [Forecast] in
theorem da_price : Price 0 da := by simp [da,price_prod_iff,Price.one]

namespace Concert

variable {c : Chord s} (h : Concert s c)
include h

theorem findR_high (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    High q (c.findR i b).2 :=
  let k := loc_high hb
  k.fst.pair (k.snd.fst.pair (h.getR.sized.smaller le k))

theorem findX_high (le : d s ≤ q) (hb : b ∈ branches s q i n) :
    High q (c.findX i b).2 :=
  let k := pre_high hb
  k.fst.pair ((h.getX.sized.smaller le k).pair k.snd.snd)

theorem findR_mem (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.findR i b ∈ tile s i (n.y 3) :=
  mem_tile.mpr ⟨(mem_tile.mp (loc_mem le hb)).1,(h.findR_high le hb).mono le⟩

section
variable [PlaneTheory]

theorem sourceClock (hb : b ∈ branches s q i n) :
    (pre s i b).1 ∈ disc q (n.y 3) := by
  change (pl s i).iθ (b.1 3) ∈ disc q (n.y 3)
  rw [← (h.calculus i).iθ_θ (n.y 3), h.disciθ]
  exact mem_disc.mpr (disc_four.mp (branches_mem.mp hb).1).2.2.2

theorem pre_mem (le : d s ≤ q) (hb : b ∈ branches s q i n) :
    pre s i b ∈ tile s i (n.y 3) :=
  mem_tile.mpr ⟨(mem_disc.mp (h.sourceClock hb)).mono le,(pre_high hb).mono le⟩

theorem findX_mem (le : d s ≤ q) (hb : b ∈ branches s q i n) :
    c.findX i b ∈ tile s i (n.y 3) :=
  mem_tile.mpr ⟨(mem_disc.mp (h.sourceClock hb)).mono le,(h.findX_high le hb).mono le⟩

end

/-! ## Core coverage at any radius -/

section
variable [ArcTheory]

theorem debit_high (le : d s ≤ q) {y : Loc} (hy : High q y.2) :
    High (2*q) (c.debit i y) := by
  have f : High (2*q) (c.F i y) :=
    let ⟨v,k,p⟩ := hy
    ⟨_, by gcongr, h.song.price i y ⟨_,le.trans_lt k,p⟩ v (le.trans k.le) p⟩
  unfold Chord.debit
  rw [two_mul] at f ⊢
  exact (f.sub (hy.fst.mul (h.song.sized_dif dt_price |>.smaller le hy))).sub
    (hy.snd.snd.mul (h.song.sized_dif dr_price |>.smaller le hy))

variable [PlaneTheory]

theorem src_mem (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.src i b ∈ buds s q i n := by
  have k := loc_high hb
  rw [buds_mem,disc_ax] at hb ⊢
  refine ⟨hb.1, hb.2.1, hb.2.2.1, (h.song.sized_dif dx_price).smaller le k,
    High.add ?_ ((h.song.sized_dif da_price).smaller le k)⟩
  simpa using (h.speed_exact i (b.1 3)).price.mul_high hb.2.2.2.2

theorem fromSrc_mem (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.fromSrc i b ∈ buds s q i n := by
  have k := h.findR_high le hb
  rw [buds_mem,disc_ax] at hb ⊢
  refine ⟨hb.1,hb.2.1,hb.2.2.1,k.snd.snd,?_⟩
  have p := hb.2.2.2.2.sub ((h.song.sized_dif da_price).smaller (i:=i) le k)
  simp only [Chord.fromSrc,Plane.getFour]
  zprice [p,h.speed_exact i (c.findR i b).1]

theorem tgt_mem (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.tgt i b ∈ branches s q i n := by
  have k := loc_high hb
  rw [buds_mem,disc_four] at hb
  rw [branches_mem,disc_four]
  simp only [Chord.tgt,branch,setClock,Plane.getFour,n.axis,sub_zero]
  rw [add_sub_right_comm,add_sub_right_comm (b.1 1)]
  exact ⟨⟨hb.1.1.add ((h.song.sized_dif dt_price).smaller le k),
    hb.1.2.1.add ((h.debit_high le k).mono (by zprice [le,h.pos])),
    (h.song.sized_dif dr_price).smaller le k,
    mem_disc.mp ((h.discθ i q _ _).mpr (mem_disc.mpr hb.1.2.2.2))⟩,hb.2⟩

theorem fromTgt_mem (le : d s ≤ q) (hb : b ∈ branches s q i n) :
    c.fromTgt i b ∈ buds s q i n := by
  have k := h.findX_high le hb
  have z := h.sourceClock hb
  rw [branches_mem,disc_four] at hb
  rw [buds_mem,disc_four]
  simp only [Chord.fromTgt,Plane.getFour,n.axis,sub_zero]
  rw [sub_right_comm,sub_right_comm (b.1 1)]
  exact ⟨⟨hb.1.1.sub ((h.song.sized_dif dt_price).smaller le k),
    hb.1.2.1.sub ((h.debit_high le k).mono (by zprice [le,h.pos])),
    k.snd.fst,mem_disc.mp z⟩,hb.2⟩

end

/-! ## The inverses -/

theorem recoverR (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    difZ (c.F i) (c.findR i b) dx = b.2 2 :=
  let k := (mem_tile.mp (loc_mem le hb)).2
  (h.getR.solve i _ k _ (h.getR.sized.high i k)).mpr rfl

theorem recoverX [PlaneTheory] (le : d s ≤ q) (hb : b ∈ branches s q i n) :
    difZ (c.F i) (c.findX i b) dr = b.1 2 :=
  let k := (mem_tile.mp (h.pre_mem le hb)).2
  (h.getX.solve i _ k _ (h.getX.sized.high i k)).mpr rfl

section

variable [PlaneTheory]

theorem src_fromSrc (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.src i (c.fromSrc i b) = b := by
  refine Prod.ext rfl (funext ?_)
  apply Plane.byFour
  · rfl
  · rfl
  · exact h.recoverR le hb
  · let y := c.findR i b
    let v := difZ (c.F i) y da
    change speed s i y.1 * ((b.2 3 - v) / speed s i y.1) + v = _
    rw [mul_div_cancel₀ _ (h.speed_exact i y.1).ne_zero,sub_add_cancel]

theorem tgt_fromTgt (le : d s ≤ q) (hb : b ∈ branches s q i n) :
    c.tgt i (c.fromTgt i b) = b := by
  refine Prod.ext (funext ?_) rfl
  apply Plane.byFour
  · exact sub_add_cancel _ (difZ (c.F i) (c.findX i b) dt)
  · exact sub_add_cancel _ (c.debit i (c.findX i b))
  · exact h.recoverX le hb
  · exact (h.calculus i).θ_iθ _

variable [ArcTheory]

theorem fromSrc_src (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.fromSrc i (c.src i b) = b := by
  have j := (mem_tile.mp (loc_mem le hb)).2
  have k := (mem_tile.mp (loc_mem le (h.src_mem le hb))).2
  have e : c.R i (loc (c.src i b)) = b.2 2 :=
    (h.getR.solve i _ k _ j.snd.snd).mp rfl
  have f : c.findR i (c.src i b) = loc b := by rw [Chord.findR,e]; rfl
  refine Prod.ext rfl (funext ?_)
  rw [Chord.fromSrc,f]
  apply Plane.byFour
  · rfl
  · rfl
  · rfl
  · simp [Chord.src,loc, mul_div_cancel_left₀ _ (h.speed_exact i (b.1 3)).ne_zero]

theorem fromTgt_tgt (le : d s ≤ q) (hb : b ∈ buds s q i n) :
    c.fromTgt i (c.tgt i b) = b := by
  have j := (mem_tile.mp (loc_mem le hb)).2
  have k := (mem_tile.mp (h.pre_mem le (h.tgt_mem le hb))).2
  have wx : withX (pre s i (c.tgt i b)) (b.1 2) = loc b := by
    simp [pre,Chord.tgt,withX,loc,(h.calculus i).iθ_θ]
  have e : c.X i (pre s i (c.tgt i b)) = b.1 2 := by
    refine (h.getX.solve i _ k (b.1 2) j.snd.fst).mp ?_
    simp only [Slot.fill,wx]
    rfl
  rw [Chord.fromTgt,Chord.findX,e,wx]
  refine Prod.ext (funext ?_) rfl
  apply Plane.byFour
  · exact add_sub_cancel_right _ (difZ (c.F i) (loc b) dt)
  · exact add_sub_cancel_right _ (c.debit i (loc b))
  · rfl
  · rfl
end

/-! ## Regularity -/

omit h in
theorem goodLoc : Good (buds s q) (fun _ => loc) :=
  (Good.id.fst.apply 3).pair ((Good.id.snd.apply 0).pair
    ((Good.id.fst.apply 2).pair (Good.id.snd.apply 2)))

omit h in
theorem loc_pull (le : d s ≤ q) {U : reduced s} (g : Good (tile s) U) :
    Good (buds s q) (fun i b => U i (loc b)) :=
  g.comp goodLoc (fun _ n => ⟨n.y 3,fun _ => loc_mem le⟩)

theorem goodFindR (le : d s ≤ q) : Good (buds s q) c.findR :=
  goodLoc.fst.pair (goodLoc.snd.fst.pair (goodLoc.snd.snd.fst.pair (loc_pull le h.getR.good)))

section
variable [PlaneTheory]

theorem goodPre (le : d s ≤ q) : Good (branches s q) (pre s) :=
  (h.good_iθ.comp (Good.id.fst.apply 3) (fun i n => ⟨(branch s i n).1 3,fun _ hb =>
    mem_disc.mpr ((disc_four.mp (branches_mem.mp hb).1).2.2.2.mono (h.geo_le.trans le))⟩)).pair
    ((Good.id.snd.apply 0).pair ((Good.id.fst.apply 2).pair (Good.id.snd.apply 2)))

theorem goodFindX (le : d s ≤ q) : Good (branches s q) c.findX :=
  let g := h.goodPre le
  let k := h.getX.good.comp g (fun _ n => ⟨n.y 3,fun _ => h.pre_mem le⟩)
  g.fst.pair (g.snd.fst.pair (k.pair g.snd.snd.snd))
end

section

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem gd (v : Loc) : Good (tile s) (fun i y => difZ (c.F i) y v) :=
  h.song.good.dif (open_tiles _) v

theorem good_debit : Good (tile s) c.debit :=
  (h.song.good.sub (Good.id.snd.fst.mul (h.gd dt))).sub (Good.id.snd.snd.snd.mul (h.gd dr))

variable [PlaneTheory]

theorem good_src (le : d s ≤ q) : Good (buds s q) c.src :=
  Good.id.fst.pair ((Good.id.snd.apply 0).vec4 (Good.id.snd.apply 1) (loc_pull le (h.gd dx))
    (((loc_pull le (h.base h.good_speed)).mul (Good.id.snd.apply 3)).add (loc_pull le (h.gd da))))

theorem good_tgt (le : d s ≤ q) : Good (buds s q) c.tgt :=
  (((Good.id.fst.apply 0).add (loc_pull le (h.gd dt))).vec4
    ((Good.id.fst.apply 1).add (loc_pull le h.good_debit))
    (loc_pull le (h.gd dr)) (loc_pull le (h.base h.good_θ))).pair Good.id.snd

theorem good_fromSrc (le : d s ≤ q) : Good (buds s q) c.fromSrc :=
  let g := h.goodFindR le
  Good.id.fst.pair ((Good.id.snd.apply 0).vec4 (Good.id.snd.apply 1) g.snd.snd.snd
    (((Good.id.snd.apply 3).sub ((h.gd da).comp g
      (fun _ n => ⟨n.y 3,fun _ => h.findR_mem le⟩))).div
        (loc_pull le (h.base h.good_speed)) (fun i _ => ⟨0,fun _ _ => h.speed_exact i _⟩)))

theorem good_fromTgt (le : d s ≤ q) : Good (branches s q) c.fromTgt := by
  have g := h.goodFindX le
  have k {U : reduced s} (u : Good (tile s) U) :=
    u.comp g (fun _ n => ⟨n.y 3,fun _ => h.findX_mem le⟩)
  exact (((Good.id.fst.apply 0).sub (k (h.gd dt))).vec4
    ((Good.id.fst.apply 1).sub (k h.good_debit)) g.snd.snd.fst g.fst).pair Good.id.snd
end

end Concert

/-! ## Symmetries -/

def adjust (z : X4) (a : K) (b : Bag) : Bag :=
  (b.1+z, ![b.2 0,a*b.2 1,b.2 2,b.2 3])

omit [Request] [Design] [Forecast] in
theorem loc_adjust {z : X4} (hz : z 2 = 0) (a b) :
    loc (adjust z a b) = clock (loc b) (z 3) := by simp [adjust,loc,hz,clock]

theorem adjust_mem (hb : b ∈ buds s q i n)
    {z : X4} (hz : z 2 = 0) {a : K} (ha : 0 < a) (ea : ExactPrice 0 a) :
    ∃ n', adjust z a b ∈ buds s q i n' := by
  have ep : ExactPrice 0 (a*n.N) := by simpa using ea.mul n.exact
  refine ⟨⟨n.y+z,a*n.N, by simp [hz,n.axis],mul_pos ha n.pos,ep⟩,?_⟩
  rw [buds_mem,disc_ax] at hb ⊢
  simp only [adjust,Plane.getFour,← mul_sub]
  exact ⟨mem_disc.mpr (by simpa using mem_disc.mp hb.1),
    hb.2.1,by simpa using ea.price.mul_high hb.2.2.1,hb.2.2.2⟩

namespace Concert

variable {c : Chord s} (h : Concert s c) [ArcTheory]
include h

theorem periodic_dif (u : Loc) :
    Period (oscillator s) (fun i y => difZ (c.F i) y u) :=
  h.song.periodic.dif h.song.good _

theorem periodic_debit : Period (oscillator s) c.debit := by
  intro i y hy v hv
  simp only [Chord.debit,h.song.periodic i y hy v hv,h.periodic_dif dt i y hy v hv,
    h.periodic_dif dr i y hy v hv]
  rfl

theorem src_adjust [PlaneTheory] (hb : inTile s (loc b))
    {z : X4} (hz : z 2 = 0) (hv : Turn (z 3)) (a) :
    c.src i (adjust z a b) = adjust z a (c.src i b) := by
  simp only [Chord.src,loc_adjust hz,h.periodic_dif dx i _ hb _ hv,
    h.periodic_dif da i _ hb _ hv]
  simp [adjust,h.speed_turn i _ hv]

theorem tgt_adjust [PlaneTheory] (hb : inTile s (loc b))
    {z : X4} (hz : z 2 = 0) (hv : Turn (z 3)) (a) :
    c.tgt i (adjust z a b) = adjust z a (c.tgt i b) := by
  simp only [Chord.tgt,loc_adjust hz,h.periodic_dif dt i _ hb _ hv,
    h.periodic_dif dr i _ hb _ hv,h.periodic_debit i _ hb _ hv]
  refine Prod.ext (funext ?_) rfl
  apply Plane.byFour <;> simp only [adjust,Pi.add_apply,Plane.getFour,hz,add_zero,h.θ_turn i _ hv] <;> abel

end Concert
end

/-!
# New: Target rendering

This file changes coordinates between the core target bag and the
actual new coordinates of the normal form problem. This is a linear
transformation together with momentum normalization. We do the
algebra, including the expression of the oscillator action and
Hamiltonian, and some basic estimates and regularity.
-/

section

open ZoomCalc

open T.Glide Osc Rotor

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

/-! ## Allowances and frame data -/

abbrev loss := 1000 * s.cost3
abbrev limit := 1000 * loss s
/-- Through this radius we can couple both sides and the mixed equation. -/
abbrev route := s.gy 0.01

abbrev ct (i) := (s.frame i).ct
abbrev cu (i) := (s.frame i).cu
abbrev cz (i) := (s.frame i).cz
abbrev τ (i) := (s.frame i).τ
abbrev dz (i) := (s.frame i).dz

def κ (i) := K.sqrt (cu s i)

structure Sound (c : Chord s) : Prop extends Concert s c where
  margin : limit s ≤ d s
  sound_drift (i) : (s.frame i).toDrift.Valid s.geo
  positiveCu (i) : 0 < cu s i
  Lct : Lifts (ct s)
  Lcu : Lifts (cu s)
  Lcz : Lifts (cz s)
  Lτ : Lifts (τ s)
  Ldz : Lifts (dz s)

/-! ## Frame change -/

variable (i : s.index)

def ort (y : X4) : X4 :=
  ![ct s i * y 0 + τ s i * y 3,
    cz s i * y 0 + cu s i * y 1 + dz s i * y 3,
    κ s i * y 2,
    y 3]

def straight (Q : X4) : X4 :=
  let Y := (Q 0 - τ s i * Q 3) / ct s i
  ![Y,
    (Q 1 - dz s i * Q 3 - cz s i * Y) / cu s i,
    Q 2 / κ s i,
    Q 3]

def nval (P : X4) := cu s i * P 1
def charge (P : X4) := ct s i * P 0 + cz s i * P 1
def transit (P : X4) := τ s i * P 0 + dz s i * P 1
def due (P : X4) := P 3 + transit s i P

def pack (P : X4) : X4 :=
  ![charge s i P / nval s i P, P 1, κ s i * P 2 / nval s i P,
    due s i P / nval s i P]

def tim (v : X4) := (nval s i v * v 0 - cz s i * v 1) / ct s i

def unpack (v : X4) : X4 :=
  ![tim s i v, v 1, nval s i v * v 2 / κ s i,
    nval s i v * v 3 - (τ s i * tim s i v + dz s i * v 1)]

def newPort (b : Bag) : Orbit := (ort s i b.1,unpack s i b.2)
def loadNew (z : Orbit) : Bag := (straight s i z.1,pack s i z.2)

/-- Physical shift of position and rescaling of momentum. -/
def jump (v : X4) (a : K) (z : Orbit) : Orbit := (z.1+v,a • z.2)

theorem ort_add (y z) : ort s i (y+z) = ort s i y + ort s i z := by
  ext j
  revert j
  apply Plane.byFour <;> simp only [ort,Plane.getFour,Pi.add_apply,mul_add] <;> abel

theorem straight_sub (Q R) :
    straight s i (Q-R) = straight s i Q - straight s i R := by
  ext j
  revert j
  apply Plane.byFour <;> simp only [straight,Plane.getFour,Pi.sub_apply] <;> ring

theorem new_adjust (v a b) :
    newPort s i (adjust v a b) = jump (ort s i v) a (newPort s i b) := by
  refine Prod.ext (ort_add ..) (funext ?_)
  apply Plane.byFour <;>
    simp only [newPort,jump,unpack,tim,nval,adjust,Pi.smul_apply,smul_eq_mul,Plane.getFour] <;> ring

theorem scale_fee : ExactPrice s.unit s.scale := ExactPrice.mon _

namespace Sound

variable {s} {c : Chord s} (h : Sound s c)
include h

theorem d_route : d s ≤ route s := by zprice [h.pos]

theorem pct : Price (-s.geo) (ct s i) := (h.sound_drift i).ct_price
theorem pcu : Price (-s.geo) (cu s i) := (h.sound_drift i).cu_price
theorem pcz : Price (-s.geo) (cz s i) := (h.sound_drift i).cz_price
theorem pτ : Price (-s.geo) (τ s i) := (h.sound_drift i).τ_price
theorem pdz : Price (-s.geo) (dz s i) := (h.sound_drift i).dz_price

theorem ct0 : ct s i ≠ 0 := (h.sound_drift i).ct_ne

theorem lct : Low s.geo (ct s i) := by
  have p : Price (-s.geo) (ct s i)⁻¹ := (h.sound_drift i).ct_inv_price
  zprice [p,h.ct0 i]

theorem cu0 : cu s i ≠ 0 := (h.sound_drift i).cu_ne

theorem lcu : Low s.geo (cu s i) := by
  have p : Price (-s.geo) (cu s i)⁻¹ := (h.sound_drift i).cu_inv_price
  zprice [p,h.cu0 i]

theorem κ0 : κ s i ≠ 0 := (K.sqrt_pos.mpr (h.positiveCu i)).ne'

theorem κsq : κ s i ^ 2 = cu s i := K.sq_sqrt (h.positiveCu i).le

theorem pκ : Price (-s.geo) (κ s i) := by zprice [h.κsq i,h.pcu i,h.geo_pos]

theorem lκ : Low s.geo (κ s i) := by zprice [h.κsq i,h.lcu i,h.geo_pos]

theorem Lκ : Lifts (κ s) := h.Lcu.sqrt

theorem n_ne {P : X4} (hP : P 1 ≠ 0) : nval s i P ≠ 0 :=
  mul_ne_zero (h.cu0 i) hP

/-! ### Inverses -/

theorem ort_straight (Q) : ort s i (straight s i Q) = Q := by
  apply funext
  apply Plane.byFour <;> simp [ort,straight,mul_div_cancel₀ _ (h.ct0 i),
    mul_div_cancel₀ _ (h.cu0 i),mul_div_cancel₀ _ (h.κ0 i)]

theorem straight_ort (y) : straight s i (ort s i y) = y := by
  apply funext
  apply Plane.byFour <;> simp [ort,straight,mul_div_cancel_left₀ _ (h.ct0 i),
    mul_div_cancel_left₀ _ (h.cu0 i),mul_div_cancel_left₀ _ (h.κ0 i)]

theorem charge_unpack (v) : charge s i (unpack s i v) = nval s i v * v 0 := by
  simp [charge,unpack,tim,mul_div_cancel₀ _ (h.ct0 i)]

omit h in
theorem due_unpack (v) : due s i (unpack s i v) = nval s i v * v 3 := by
  simp [due,transit,unpack]

theorem pack_unpack {v : X4} (hv : v 1 ≠ 0) : pack s i (unpack s i v) = v := by
  rw [pack,h.charge_unpack,due_unpack]
  rw [show nval s i (unpack s i v) = nval s i v from rfl]
  apply funext
  apply Plane.byFour <;> simp [unpack,mul_div_cancel₀ _ (h.κ0 i),
    mul_div_cancel_left₀ _ (h.n_ne i hv)]

theorem unpack_pack {P : X4} (hP : P 1 ≠ 0) : unpack s i (pack s i P) = P := by
  unfold unpack tim
  rw [show nval s i (pack s i P) = nval s i P from rfl]
  apply funext
  apply Plane.byFour <;> simp [pack,due,transit,charge,mul_div_cancel₀ _ (h.n_ne i hP),
    mul_div_cancel_left₀ _ (h.ct0 i),mul_div_cancel_left₀ _ (h.κ0 i)]

theorem loadPort {b : Bag} (hb : b.2 1 ≠ 0) : loadNew s i (newPort s i b) = b :=
  Prod.ext (h.straight_ort ..) (h.pack_unpack _ hb)

theorem portLoad {z : Orbit} (hz : z.2 1 ≠ 0) : newPort s i (loadNew s i z) = z :=
  Prod.ext (h.ort_straight ..) (h.unpack_pack _ hz)

/-! ### Action -/

theorem target_yy {b : Bag} (hb : b.2 1 ≠ 0) :
    yy (newPort s i b) = κ s i * b.2 2 := by
  change nval s i b.2 * b.2 2 / κ s i / b.2 1 = _
  rw [div_eq_iff hb, div_eq_iff (h.κ0 i),nval, ← h.κsq]
  ring

theorem target_osc {b : Bag} (hb : b.2 1 ≠ 0) :
    osc (newPort s i b) = nval s i b.2 * area (b.1 2,b.2 2) := by
  rw [osc,h.target_yy _ hb]
  change b.2 1 * ((κ s i * b.1 2)^2 + _) / 2 = _
  rw [nval, ← h.κsq]
  unfold area
  ring

omit h in
theorem target_q (b : Bag) :
    (s.lab i (action (newPort s i b))).q = s.scale^2 * nval s i b.2 :=
  mul_assoc _ (cu s i) (b.2 1)

omit h in
theorem due_action (x : Orbit) :
    action x 2 + (s.lab i (action x)).ell = due s i x.2 := rfl

omit h in
theorem charge_action (x : Orbit) :
    (s.lab i (action x)).b = s.scale * charge s i x.2 := rfl

omit h in
theorem target_due (b : Bag) :
    action (newPort s i b) 2 + (s.lab i (action (newPort s i b))).ell =
      nval s i b.2 * b.2 3 :=
  (due_action i _).trans (due_unpack i _)

theorem target_pitch {b : Bag} (hb : b.2 1 ≠ 0) :
    (s.lab i (action (newPort s i b))).pitch = b.2 0 / s.scale := by
  rw [Label.pitch,target_q,charge_action]
  change s.scale * charge s i (unpack s i b.2) / _ = _
  rw [h.charge_unpack]
  field_simp [(scale_fee s).ne_zero,h.n_ne i hb]

theorem target_ratio {b : Bag} (hb : b.2 1 ≠ 0) :
    action (newPort s i b) 3 / (s.lab i (action (newPort s i b))).q =
      area (b.1 2,b.2 2) / s.scale^2 := by
  rw [target_q]
  change osc (newPort s i b) / _ = _
  rw [h.target_osc _ hb]
  field_simp [(scale_fee s).ne_zero,h.n_ne i hb]

theorem target_pair {b : Bag} (hb : b.2 1 ≠ 0) :
    s.pair i (action (newPort s i b)) =
      (b.2 0 / s.scale, area (b.1 2,b.2 2) / s.scale) := by
  rw [Tour.pair,h.target_ratio _ hb,h.target_pitch _ hb]
  congr 1
  field_simp [(scale_fee s).ne_zero]

theorem target_R {b : Bag} (hb : b.2 1 ≠ 0) :
    c.p.R i (newPort s i b) =
      let I := area (b.1 2,b.2 2)
      nval s i b.2 * (b.2 3 + ((s.frame i).Φ * I +
        s.scale^2 * c.p.W i (b.2 0/s.scale,I/s.scale))) := by
  have eo : action (newPort s i b) 3 = _ := h.target_osc i hb
  rw [Tour.Pilot.R,Tour.Pilot.ham,target_due,target_q,h.target_pair _ hb,eo]
  ring

/-! ### Estimates -/

variable {q : ℝ}

theorem ort_price {y} (hy : Price q y) : Price (q - s.geo) (ort s i y) := by
  rw [ort,price_pi_iff]
  apply Plane.byFour <;> simp only [Plane.getFour] <;>
    zprice [hy 0,hy 1,hy 2,hy 3,h.pct i,h.pcz i,h.pcu i,h.pτ i,h.pdz i,h.pκ i,h.geo_pos]

theorem straight_close {Q R} (hy : Q ∈ disc q R) :
    straight s i Q ∈ disc (q - s.cost1) (straight s i R) := by
  have k := mem_disc.mp hy
  rw [mem_disc,← straight_sub,straight,high_pi_iff]
  apply Plane.byFour <;> simp only [Plane.getFour] <;>
    zprice [k.apply 0,k.apply 1,k.apply 2,k.apply 3,h.lct i,h.pτ i,
      h.lcu i,h.pcz i,h.pdz i,h.lκ i,h.geo_pos]

theorem unpack_price {v} (hv : Price 0 v) :
    Price (-s.cost1) (unpack s i v) := by
  unfold unpack tim nval
  rw [price_pi_iff]
  apply Plane.byFour <;> simp only [Plane.getFour] <;>
    zprice [hv 0,hv 1,hv 2,hv 3,h.lct i,h.pcz i,h.pcu i,h.lκ i,h.pτ i,h.pdz i,h.geo_pos]

theorem n_low {v : X4} (hv : Low 0 (v 1)) : Low s.geo (nval s i v) := by
  unfold nval
  zprice [hv,h.lcu i]

theorem pack_price {P : X4} (hP : Price (-s.cost1) P) (lP : Low 0 (P 1)) :
    Price (-2*s.cost1) (pack s i P) := by
  unfold pack charge due transit
  rw [price_pi_iff]
  apply Plane.byFour <;> simp only [Plane.getFour] <;>
    zprice [hP 0,hP 1,hP 2,hP 3,h.pct i,h.pcz i,h.pτ i,h.pdz i,h.pκ i,h.geo_pos,h.n_low i lP]

end Sound

section

variable {s} {X RX : Type} [Reps X RX] [Arcs X]
variable {α : s.index → Type} {U : Tiles α X}

theorem Good.div_val {f : s.index → X → K} {k : s.index → K}
    (g : Good U f) (l : Lifts k) (nz : ∀ i, k i ≠ 0) :
    Good U (fun i x => f i x / k i) := by
  simp only [div_eq_mul_inv]
  exact g.mul (.val (l.inv fun i _ => nz i))

namespace Sound

/-! ### Regularity -/

variable {c : Chord s} (h : Sound s c) {f : s.index → X → X4}
include h

theorem good_ort (g : Good U f) :
    Good U (fun i x => ort s i (f i x)) :=
  .vec4 (((Good.val h.Lct).mul (g.apply 0)).add ((Good.val h.Lτ).mul (g.apply 3)))
    ((((Good.val h.Lcz).mul (g.apply 0)).add ((Good.val h.Lcu).mul (g.apply 1))).add
      ((Good.val h.Ldz).mul (g.apply 3)))
    ((Good.val h.Lκ).mul (g.apply 2)) (g.apply 3)

theorem good_straight (g : Good U f) :
    Good U (fun i x => straight s i (f i x)) :=
  let y := ((g.apply 0).sub ((Good.val h.Lτ).mul (g.apply 3))).div_val h.Lct h.ct0
  y.vec4
    ((((g.apply 1).sub ((Good.val h.Ldz).mul (g.apply 3))).sub
      ((Good.val h.Lcz).mul y)).div_val h.Lcu h.cu0)
    ((g.apply 2).div_val h.Lκ h.κ0)
    (g.apply 3)

theorem good_n (g : Good U f) : Good U (fun i x => nval s i (f i x)) :=
  (Good.val h.Lcu).mul (g.apply 1)

theorem good_charge (g : Good U f) : Good U (fun i x => charge s i (f i x)) :=
  ((Good.val h.Lct).mul (g.apply 0)).add ((Good.val h.Lcz).mul (g.apply 1))

theorem good_due (g : Good U f) : Good U (fun i x => due s i (f i x)) :=
  (g.apply 3).add (((Good.val h.Lτ).mul (g.apply 0)).add ((Good.val h.Ldz).mul (g.apply 1)))

theorem good_unpack (g : Good U f) :
    Good U (fun i x => unpack s i (f i x)) :=
  let n := h.good_n g
  let t := ((n.mul (g.apply 0)).sub ((Good.val h.Lcz).mul (g.apply 1))).div_val h.Lct h.ct0
  t.vec4 (g.apply 1) ((n.mul (g.apply 2)).div_val h.Lκ h.κ0)
    ((n.mul (g.apply 3)).sub
      (((Good.val h.Lτ).mul t).add ((Good.val h.Ldz).mul (g.apply 1))))

theorem good_newPort {U : Tiles α Bag} : Good U (newPort s) :=
  (h.good_ort Good.id.fst).pair (h.good_unpack Good.id.snd)

variable [ArcTheory]

theorem good_div_n (g : Good U f)
    (axial : ∀ i a x, x ∈ U i a → ExactPrice 0 (f i x 1))
    {k : s.index → X → K} (p : Good U k) :
    Good U (fun i x => k i x / nval s i (f i x)) := by
  simp only [nval,← div_div]
  exact (p.div_val h.Lcu h.cu0).div (g.apply 1) (fun i a => ⟨0,axial i a⟩)

theorem good_pack (g : Good U f)
    (axial : ∀ i a x, x ∈ U i a → ExactPrice 0 (f i x 1)) :
    Good U (fun i x => pack s i (f i x)) :=
  .vec4 (h.good_div_n g axial (h.good_charge g))
    (g.apply 1)
    (h.good_div_n g axial ((Good.val h.Lκ).mul (g.apply 2)))
    (h.good_div_n g axial (h.good_due g))

theorem good_loadNew {z : s.index → X → Orbit} (g : Good U z)
    (axial : ∀ i a x, x ∈ U i a → ExactPrice 0 ((z i x).2 1)) :
    Good U (fun i x => loadNew s i (z i x)) :=
  (h.good_straight g.fst).pair (h.good_pack g.snd axial)

end Sound

end

/-! ### Axial neighborhood -/

section
omit [Request] [Design] [Forecast]

variable {p q : ℝ}

omit [Zoom] in
theorem disc_price {X} [AddCommGroup X] [Prices X] [PriceGroup X]
    {x y : X} (hx : Price p x) (hy : y ∈ disc q x) (le : p ≤ q) : Price p y := by
  simpa only [sub_add_cancel] using ((mem_disc.mp hy).mono le).price.add hx

structure Rich (x : K) : Prop where
  pos : 0 < x
  exact : ExactPrice 0 x

theorem Rich.more {x y} (hx : Rich x) (hy : High 0 (y-x)) : Rich y where
  exact := by simpa using hx.exact.add hy
  pos := by
    have h := (abs_lt.mp (hy.abs_lt hx.exact.low)).1
    rwa [abs_of_pos hx.pos, lt_sub_iff_add_lt, neg_add_cancel] at h

theorem Stem.rich (n : Stem) : Rich n.N := ⟨n.pos,n.exact⟩

structure Loaded (v : X4) : Prop extends Rich (v 1) where
  price : Price 0 v

theorem loaded_ax {v} {n : Stem} (le : 0 ≤ q) (hv : v ∈ disc q (ax n.N)) : Loaded v where
  toRich := n.rich.more ((disc_ax.mp hv).2.1.mono le)
  price := by
    refine disc_price ?_ hv le
    simp [price_pi_iff,ax]
    exact Plane.byFour .zero n.exact.price .zero .zero

end

variable {s i} {n : Stem} {b : Bag} {q : ℝ}

theorem buds_load (le : 0 ≤ q) (hb : b ∈ buds s q i n) : Loaded b.2 :=
  loaded_ax le (buds_mem.mp hb).2

theorem branches_load (le : 0 ≤ q) (hb : b ∈ branches s q i n) : Loaded b.2 :=
  loaded_ax le (branches_mem.mp hb).2

abbrev fertile (s : Tour) : Tiles (fun _ : s.index => Unit) X4 :=
  fun _ _ => {v | Rich (v 1)}

namespace Sound

variable {c : Chord s} (h : Sound s c) [ArcTheory]
include h

theorem fertile_pack : Good (fertile s) (pack s) :=
  h.good_pack Good.id fun _ _ _ hv => Rich.exact hv

theorem pack_close {P P' : X4}
    (axial : Rich (P 1)) (hP : Price (-s.cost1) P)
    (le : 0 ≤ q) (k : P' ∈ disc q P) :
    pack s i P' ∈ disc (q - s.cost2) (pack s i P) := by
  have r {v} (hv : v ∈ disc 0 P) : Rich (v 1) := axial.more ((mem_disc.mp hv).apply 1)
  have p v (hv : v ∈ disc 0 P) :=
    h.pack_price i (disc_price hP hv (by zprice [h.geo_pos])) (r hv).exact.low
  have hol : Hol (pack s i) (disc 0 P) := (h.fertile_pack.hol i ()).mono (fun _ => r)
  have d := hol.high_sub_disc p (disc_anti le k) mem_disc_self (mem_disc.mp k)
  exact mem_disc.mpr (d.mono (by zprice [h.geo_pos]))

theorem loadNew_close (hb : Loaded b.2) {z : Orbit}
    (le : 0 ≤ q) (k : z ∈ disc q (newPort s i b)) :
    loadNew s i z ∈ disc (q - s.cost2) b := by
  rw [disc_prod,Set.mem_prod] at k
  rw [← h.loadPort i hb.exact.ne_zero,disc_prod,Set.mem_prod]
  exact ⟨disc_anti (by zprice [h.geo_pos]) (h.straight_close i k.1),
    h.pack_close hb.toRich (h.unpack_price i hb.price) le k.2⟩

end Sound
end

/-!
# Old: Source rendering

To render the source bag in the old variables we use the moving
change of chart, with the corresponding momentum transformation.
-/

open ZoomCalc

open T.Glide Osc Rotor

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

open scoped Matrix

variable (i : s.index)

/-- Moving to physical position and back. -/
abbrev walk := s.b.moveChart (s.p i)
abbrev retrace := s.b.unmoveChart (s.p i)

abbrev jacWalk := T.Glide.jac (walk s i)
abbrev jacBack := T.Glide.jac (retrace s i)

/-- Reconstitute a moving momentum from the bag version. -/
def bill (v : X4) : X4 := nval s i v • ![v 0,1,v 2,v 3]

/-- Decode from old variables (here `m` is obtained by
momentum pullback, `p` is the original momentum). -/
def unbill (p m : X4) : X4 :=
  ![m 0 / nval s i p,p 1,m 2 / nval s i p,m 3 / nval s i p]

def oldPort (b : Bag) : Orbit :=
  (walk s i b.1, ((jacWalk s i b.1)⁻¹)ᵀ *ᵥ bill s i b.2)

def loadOld (z : Orbit) : Bag :=
  let y := retrace s i z.1
  (y,unbill s i z.2 ((jacWalk s i y)ᵀ *ᵥ z.2))

def foot (n : Stem) := walk s i n.y
def root (n : Stem) := oldPort s i (bud s i n)

abbrev floor := cover (fun (_ : s.index) n => n.y)
abbrev streets := cover (foot s)
abbrev roots := cover (root s)

variable {s i} {c : Chord s} {n : Stem} {y z : X4} {b : Bag} {q : ℝ}

theorem buds_floor (hb : b ∈ buds s q i n) : b.1 ∈ floor s q i n :=
  (buds_mem.mp hb).1

theorem roots_street {x : Orbit} (hx : x ∈ roots s q i n) :
    x.1 ∈ streets s q i n :=
  mem_disc.mpr (mem_disc.mp hx).fst

omit [Request] [Design] [Forecast] in
theorem Stem.sleeve (n : Stem) : n.y ∈ sleeve q := by
  change High _ _
  rw [n.axis]
  exact High.zero

theorem floor_sleeve (le : s.geo ≤ q) (hy : y ∈ floor s q i n) : y ∈ sleeve s.geo :=
  Trainer.sleeve_disc n.sleeve (disc_anti le hy)

namespace Sound

variable (h : Sound s c)
include h

theorem way (i) : s.b.Glideway (s.p i) s.geo :=
  ⟨h.scene.regular,h.scene.flown,h.p_near i⟩

theorem foot_two (i) (n) : foot s i n 2 = s.p i := by
  have a := h.scene.regular.gauss_n ((h.way i).in_gdom
    (Spine.Glideway.moving_mem (b := s.b) (p := s.p i) n.sleeve))
  simpa [s.b.moving_two,n.axis,sub_eq_zero] using! a

theorem foot_strip (i n) : foot s i n ∈ Spine.strip (s.p i) s.geo :=
  (h.way i).into n.sleeve

theorem street_high (hz : z ∈ streets s q i n) : High q (z 2 - s.p i) := by
  rw [← h.foot_two i n]
  exact (mem_disc.mp hz).apply 2

theorem street_strip (le : s.geo ≤ q) (hz : z ∈ streets s q i n) :
    z ∈ Spine.strip (s.p i) s.geo :=
  (h.street_high hz).mono le

theorem retrace_foot (i n) : retrace s i (foot s i n) = n.y :=
  (h.way i).back_into n.sleeve

theorem walk_price (i) (hy : y ∈ sleeve s.geo) :
    Price (-s.geo) (walk s i y - ort s i y) := by
  have a : Price (-s.geo) (walk s i y - s.b.moving (s.p i) y) :=
    h.scene.regular.gauss_shift ((h.way i).in_gdom (Spine.Glideway.moving_mem hy))
  apply a.sub_trans
  rw [s.b.moving_eq]
  change High _ _ at hy
  have p (x : K) : Price (-s.geo) (x-x) := by simp
  apply Plane.byFour
  · exact p _
  · exact p _
  · change Price _ (y 2 - κ s i * y 2)
    zprice [hy,h.pκ i,h.geo_pos]
  · exact p _

theorem walk_add (i) (hy : y ∈ sleeve s.geo) (h₂ : z 2 = 0) (h₃ : Turn (z 3)) :
    walk s i (y+z) = walk s i y + ort s i z := by
  unfold walk
  rw [(h.way i).shift_eq hy h₂ h₃,s.b.moving_eq]
  simp only [ort,h₂,mul_zero]
  rfl

omit h in
theorem straight_two (i : s.index) (hz : z 2 = 0) : straight s i z 2 = 0 := by simp [straight,hz]

theorem retrace_add {v : X4} (hz : z ∈ Spine.strip (s.p i) s.geo)
    (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    retrace s i (z+v) = retrace s i z + straight s i v := by
  have hy : retrace s i z ∈ sleeve s.geo := (h.way i).back hz
  have k := h.walk_add i hy (straight_two i h₂) h₃
  rw [h.ort_straight,show walk s i (retrace s i z) = z from (h.way i).into_back hz] at k
  rw [← k]
  apply (h.way i).back_into
  change High _ (retrace s i z 2 + straight s i v 2)
  simpa only [straight_two i h₂,add_zero] using! hy

variable [ArcTheory]

theorem walk_mem (le : 2*s.geo ≤ q) (hy : y ∈ floor s q i n) :
    walk s i y ∈ streets s (q-2*s.geo) i n :=
  mem_disc.mpr ((h.way i).rate.high_diff n.sleeve (mem_disc.mp hy) le)

theorem retrace_mem (le : 5*s.geo ≤ q) (hz : z ∈ streets s q i n) :
    retrace s i z ∈ floor s (q-5*s.geo) i n := by
  change retrace s i z ∈ disc _ n.y
  rw [← h.retrace_foot i n]
  exact mem_disc.mpr ((h.way i).back_rate.high_diff (h.foot_strip i n) (mem_disc.mp hz) le)

/-! ### Regularity of the position maps -/

theorem good_walk (le : 2*s.geo ≤ q) : Good (floor s q) (walk s) where
  hol i n := ((h.way i).rate.hol _ n.sleeve).mono (disc_anti le)
  lifts := by
    have o : Good (floor s q) (ort s) := h.good_ort Good.id
    have mov : Good (floor s q) (fun i => s.b.moving (s.p i)) := by
      simp_rw [show s.b.moving = _ from funext fun p => funext (s.b.moving_eq p)]
      exact (o.apply 0).vec4 (o.apply 1) (Good.id.apply 2) (Good.id.apply 3)
    refine h.scene.regular.gauss_reg.lifts.comp
      (f := fun x : s.index × X4 => (s.p x.1,s.b.moving (s.p x.1) x.2))
      (((Good.val h.lifts).pair mov).lifts) ?_
    rintro x ⟨_,hx⟩
    exact (h.way _).in_gdom (Spine.Glideway.moving_mem
      (floor_sleeve (by zprice [le,h.geo_pos]) hx))

omit [ArcTheory] in
theorem good_retrace (le : s.geo ≤ q) : Good (streets s q) (retrace s) := by
  have u : Good (streets s q) (fun i => s.b.ungauss (s.p i)) := by
    have k := h.scene.regular.ungauss_reg
    constructor
    · refine k.lifts.comp (f := fun x : s.index × X4 => (s.p x.1,x.2))
        (((Good.val h.lifts).pair Good.id).lifts) ?_
      rintro x ⟨_,hx⟩
      exact (h.way _).in_udom (h.street_strip le hx)
    · intro i n
      exact ((k.slice (s.p i) (fun _ => (h.way i).in_udom)).hol _ (h.foot_strip i n)).mono
        (disc_anti le)
  have g := h.good_straight u
  exact (g.apply 0).vec4 (g.apply 1) (u.apply 2) (u.apply 3)

end Sound

omit [Request] [Design] [Forecast] in
theorem cover_open {I X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
    {x : I → Stem → X} : (cover x q).Open :=
  ⟨q, fun _ _ _ hx => disc_subset hx⟩

theorem Good.jac [ArcTheory] [TransferTheory] [FilterTheory]
    {α : s.index → Type} {U : Tiles α X4} {f : s.index → X4 → X4}
    (g : Good U f) (o : U.Open) :
    Good U (fun i => T.Glide.jac (f i)) :=
  ⟨.matrix (fun i _ => ((g.apply i).dif o _).lifts), fun _ _ =>
    hol_matrix_iffZ.mpr fun i _ => ((g.apply i).dif o _).hol _ _⟩

namespace Sound

variable (h : Sound s c)
include h
variable [ArcTheory]

/-! ### Momentum transformation -/

omit h [ArcTheory] in
theorem ort_smul (a : K) (v) : ort s i (a • v) = a • ort s i v := by
  apply funext
  apply Plane.byFour <;> simp only [ort,Pi.smul_apply,smul_eq_mul,Plane.getFour] <;> ring

theorem walk_holAt (i) (hy : y ∈ sleeve s.geo) : HolAt (walk s i) y :=
  (h.way i).rate.atZ hy

theorem slide_col (i) (hy : y ∈ sleeve s.geo) {v : X4} (v₂ : v 2 = 0) (v₃ : v 3 = 0) :
    jacWalk s i y *ᵥ v = ort s i v := by
  rw [jac_mulVec (h.walk_holAt i hy)]
  apply HasDifZ.difZ
  refine fun _ => ⟨0,fun t _ ht => ?_⟩
  have tz : Turn ((t • v) 3) := by
    simp only [Turn, Pi.smul_apply,v₃,smul_zero,zero_div]
    exact IntK.zero
  rw [h.walk_add i hy (by simp [v₂]) tz,ort_smul,add_sub_cancel_left,
    inv_smul_smul₀ ht,sub_self]
  exact Price.zero

theorem pull_charge (i) (hy : y ∈ sleeve s.geo) (p) :
    ((jacWalk s i y)ᵀ *ᵥ p) 0 = charge s i p := by
  have e := h.slide_col i hy (v := Pi.single 0 1) (by simp) (by simp)
  rw [← one_mul (((jacWalk s i y)ᵀ *ᵥ p) 0),← single_dotProduct,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,e]
  simp [ort,dotProduct,Fin.sum_univ_four,charge]

theorem pull_n (i) (hy : y ∈ sleeve s.geo) (p) :
    ((jacWalk s i y)ᵀ *ᵥ p) 1 = nval s i p := by
  have e := h.slide_col i hy (v := Pi.single 1 1) (by simp) (by simp)
  rw [← one_mul (((jacWalk s i y)ᵀ *ᵥ p) 1),← single_dotProduct,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,e]
  simp [ort,dotProduct,Fin.sum_univ_four,nval]

theorem nonsing (i) (hy : y ∈ sleeve s.geo) : IsUnit (jacWalk s i y).det :=
  isUnit_iff_ne_zero.mpr ((h.way i).jac_info hy).1

theorem pull_old (i) (hy : b.1 ∈ sleeve s.geo) :
    (jacWalk s i b.1)ᵀ *ᵥ (oldPort s i b).2 = bill s i b.2 := by
  simp only [oldPort,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (h.nonsing i hy),Matrix.transpose_one,Matrix.one_mulVec]

theorem old_n (i) (hy : b.1 ∈ sleeve s.geo) :
    nval s i (oldPort s i b).2 = nval s i b.2 := by
  rw [← h.pull_n i hy,h.pull_old i hy]
  exact mul_one _

theorem old_ax (i) (hy : b.1 ∈ sleeve s.geo) :
    (oldPort s i b).2 1 = b.2 1 :=
  mul_left_cancel₀ (h.cu0 i) (h.old_n i hy)

theorem old_tim (i) (hy : b.1 ∈ sleeve s.geo) :
    (oldPort s i b).2 0 = tim s i b.2 := by
  unfold tim
  rw [eq_div_iff (h.ct0 i),eq_sub_iff_add_eq,mul_comm,← h.old_ax i hy]
  rw [← charge,← h.pull_charge i hy,h.pull_old i hy]
  rfl

theorem old_return (i) (hy : b.1 ∈ sleeve s.geo) (hb : b.2 1 ≠ 0) :
    loadOld s i (oldPort s i b) = b := by
  have e : retrace s i (oldPort s i b).1 = b.1 := (h.way i).back_into hy
  rw [loadOld,e,h.pull_old i hy,unbill,h.old_n i hy,h.old_ax i hy]
  refine Prod.ext rfl (funext ?_)
  apply Plane.byFour <;> simp [bill,mul_div_cancel_left₀ _ (h.n_ne i hb)]

theorem old_restore {x : Orbit} (hz : x.1 ∈ Spine.strip (s.p i) s.geo) (hx : x.2 1 ≠ 0) :
    oldPort s i (loadOld s i x) = x := by
  have hy := (h.way i).back hz
  have e : bill s i (loadOld s i x).2 = (jacWalk s i (retrace s i x.1))ᵀ *ᵥ x.2 := by
    rw [bill,show nval s i (loadOld s i x).2 = nval s i x.2 from rfl]
    apply funext
    apply Plane.byFour <;> simp [loadOld,unbill,mul_div_cancel₀ _ (h.n_ne i hx)]
    exact (h.pull_n i hy _).symm
  refine Prod.ext ((h.way i).into_back hz) ?_
  change ((jacWalk s i (retrace s i x.1))⁻¹)ᵀ *ᵥ bill s i _ = _
  rw [e,Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (h.nonsing i hy), Matrix.transpose_one,Matrix.one_mulVec]

theorem jac_add (i) (hy : y ∈ sleeve s.geo) (h₂ : z 2 = 0) (h₃ : Turn (z 3)) :
    jacWalk s i (y+z) = jacWalk s i y := by
  have g := h.walk_holAt i (y := y+z) (by
    change High _ (y 2 + z 2)
    rw [h₂,add_zero]
    exact hy)
  symm
  apply jac_eq_of_hasDifZ
  intro v
  rw [jac_mulVec g]
  have k := (((HasDifZ.id (v := v)).add (.const z)).comp g).sub (.const (ort s i z))
  rw [add_zero,sub_zero] at k
  apply k.congr
  exact (Trainer.sleeve_eventually hy).mono (fun w hw => by
    simp only [h.walk_add i hw h₂ h₃,add_sub_cancel_right])

theorem old_adjust (i) (hy : b.1 ∈ sleeve s.geo) (h₂ : z 2 = 0) (h₃ : Turn (z 3)) (a) :
    oldPort s i (adjust z a b) = jump (ort s i z) a (oldPort s i b) := by
  have e : bill s i (adjust z a b).2 = a • bill s i b.2 := by
    simp only [bill,nval,adjust,Plane.getFour,smul_smul,mul_left_comm]
  rw [oldPort,e]
  simp only [adjust,h.walk_add i hy h₂ h₃,h.jac_add i hy h₂ h₃,Matrix.mulVec_smul]
  rfl

/-! ### Estimates -/

theorem old_price (le : s.geo ≤ q) (hb : b ∈ buds s q i n) :
    Price (-s.cost1) (oldPort s i b).2 := by
  have k := (buds_load (h.geo_pos.le.trans le) hb).price
  have p : Price (-s.geo) (bill s i b.2) := by
    have v : Price 0 ![b.2 0,(1:K),b.2 2,b.2 3] :=
      Plane.byFour (k 0) Price.one (k 2) (k 3)
    unfold bill nval
    zprice [v,h.pcu i,k 1]
  have j := (h.way i).price_inv (floor_sleeve le (buds_floor hb))
  exact (j.transposeZ.mulVec p).mono (by zprice [h.geo_pos])

theorem root_ax (i n) : (root s i n).2 1 = n.N :=
  h.old_ax i (b := bud s i n) n.sleeve

theorem roots_price {x : Orbit} (le : 0 ≤ q) (hx : x ∈ roots s q i n) :
    Price (-s.cost1) x.2 :=
  disc_price (h.old_price le_rfl mem_disc_self)
    (mem_disc.mpr (mem_disc.mp hx).snd) (by zprice [le,h.geo_pos])

theorem roots_rich {x : Orbit} (le : 0 ≤ q) (hx : x ∈ roots s q i n) : Rich (x.2 1) := by
  apply n.rich.more
  rw [← h.root_ax i n]
  exact ((mem_disc.mp hx).snd.apply 1).mono le

theorem load_price {x : Orbit} (le : s.geo ≤ q) (hx : x ∈ roots s q i n) :
    Price (-2*s.cost1) (loadOld s i x).2 := by
  let y := retrace s i x.1
  let m := (jacWalk s i y)ᵀ *ᵥ x.2
  have xy := h.street_strip le (roots_street hx)
  have ax := (h.roots_rich (h.geo_pos.le.trans le) hx).exact
  have p : Price (-(2*s.geo) + -s.cost1) m :=
    ((h.way i).rate.price_jac ((h.way i).back xy)).transposeZ.mulVec
      (h.roots_price (h.geo_pos.le.trans le) hx)
  change Price _ (unbill s i x.2 m)
  apply Plane.byFour <;> simp only [unbill,Plane.getFour] <;>
    zprice [p 0,p 2,p 3,ax,h.n_low i ax.low,h.geo_pos]

/-! ### Regularity and tile transfer -/

variable [TransferTheory] [FilterTheory]

theorem good_oldPort (le : s.cost1 ≤ q) : Good (buds s q) (oldPort s) := by
  have base : 2*s.geo ≤ q := by zprice [le,h.geo_pos]
  have g := (h.good_walk base).bind Good.id.fst (fun _ _ _ => buds_floor)
  have back := h.good_retrace (show s.geo ≤ q-2*s.geo by zprice [le,h.geo_pos])
  have j : Good (buds s q) (fun i b => (jacWalk s i b.1)⁻¹) :=
    ((back.jac cover_open).bind g
      (fun _ _ _ hb => h.walk_mem base (buds_floor hb))).congr
      (fun _ _ _ hb => ((h.way _).jac_info
        (floor_sleeve (by zprice [le,h.geo_pos]) (buds_floor hb))).2.symm)
  have m : Good (buds s q) (fun i b => bill s i b.2) :=
    (h.good_n Good.id.snd).smul
      ((Good.id.snd.apply 0).vec4 (.const 1) (Good.id.snd.apply 2) (Good.id.snd.apply 3))
  exact g.pair (j.transpose.mulVec m)

theorem good_loadOld (le : s.cost1 ≤ q) : Good (roots s q) (loadOld s) := by
  have base : 5*s.geo ≤ q := by zprice [le,h.geo_pos]
  have g := (h.good_retrace (show s.geo ≤ q by zprice [base,h.geo_pos])).bind
    Good.id.fst (fun _ _ _ => roots_street)
  have f := h.good_walk (show 2*s.geo ≤ q - 5*s.geo by zprice [le,h.geo_pos])
  have j := (f.jac cover_open).bind g (fun _ _ _ hx => h.retrace_mem base (roots_street hx))
  have m := j.transpose.mulVec Good.id.snd
  have p (j) := h.good_div_n Good.id.snd (fun _ _ _ hx =>
    (h.roots_rich (by zprice [le,h.geo_pos]) hx).exact) (m.apply j)
  exact g.pair ((p 0).vec4 (Good.id.snd.apply 1) (p 2) (p 3))

theorem old_mem (le : s.cost1 ≤ q) (hb : b ∈ buds s q i n) :
    oldPort s i b ∈ roots s (q-s.cost2) i n := by
  have d := h.walk_mem (by zprice [le,h.geo_pos]) (buds_floor hb)
  have e := ((h.good_oldPort le_rfl).snd.hol i n).high_sub_disc
    (fun _ => h.old_price (by zprice [h.geo_pos]))
    (disc_anti le hb) mem_disc_self (mem_disc.mp hb)
  exact mem_disc.mpr (((mem_disc.mp d).mono (by zprice [h.geo_pos])).pair
    (e.mono (by zprice [h.geo_pos])))

theorem load_mem (le : s.cost1 ≤ q) {x : Orbit} (hx : x ∈ roots s q i n) :
    loadOld s i x ∈ buds s (q-s.cost2) i n := by
  have d := h.retrace_mem (by zprice [le,h.geo_pos]) (roots_street hx)
  have e := ((h.good_loadOld le_rfl).snd.hol i n).high_sub_disc
    (fun _ => h.load_price (by zprice [h.geo_pos]))
    (disc_anti le hx) mem_disc_self (mem_disc.mp hx)
  have r : loadOld s i (root s i n) = bud s i n :=
    h.old_return _ n.sleeve n.exact.ne_zero
  rw [r] at e
  exact mem_disc.mpr (((mem_disc.mp d).mono (by zprice [h.geo_pos])).pair
    (e.mono (by zprice [h.geo_pos])))

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens
