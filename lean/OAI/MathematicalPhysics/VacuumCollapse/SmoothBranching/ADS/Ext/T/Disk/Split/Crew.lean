module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split.Boat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Flotilla

/-!
# Assembling the disk split in a fleet of warm pencils

* Translation to the actuator coverage problem.
* General assembly including possible extra regularity.
* Coverage for ordinary years (`Commission`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Disk split in ordinary years: coverage

Here only joint width is needed. One spectator; trivially promoted to
our standard three.

For an actuator coverage problem, we want both a small-width partition
and a splitter handling possibly larger widths. It suffices to have:

* setup for every width above a threshold, respecting the lattice;
* data for the truncation to actual pens. The demand must be within
  the plateau, and outside waste we want zero truncation-gradient.

-/

section

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

namespace Era

open Pass.Cover

/-- One spectator; use the third slot. -/
def keep (z : Here) : Z := (z.1 2, z.2)

def dial (z : Z) : Here := (fun _ => z.1, z.2)

variable [RawTheory]

/-- Ordinary joint width. -/
def broad (a : Credit.Lattice) {w : ℝ} (hw : 0 ≤ w) : Climate where
  w := w
  nonneg := hw
  clear := UniformZ w
  const := UniformZ.of_const
  add := UniformZ.add
  mul h k := {
    lifts := h.lifts.mul k.lifts
    hol := fun z => (h.hol z).mul (k.hol z) }
  diff h := h.dx
  uniform h := h
  jump v v' i := ∃ t θ, a.Jump (v 2) (v' 2) t θ ∧ i = .az t θ

variable {I : Type}

/-- Sufficient criterion. -/
structure Covers (P : Problem I) (m : Map) (bin : Net.Pen → I) (χ : Fn) : Prop where
  nonneg : 0 ≤ P.b
  setup {w : ℝ} (hw : 0 ≤ w) : 1e9 * P.b ≤ w → Setup (broad P.lattice hw) m
  cut {w : ℝ} (hw : 0 ≤ w) : 1e9 * P.b ≤ w → Seal (broad P.lattice hw) m χ
  gamma : m.Γ = connection (fun z => P.nom (keep z))
  plateau {z} : z ∈ P.demand → χ (dial z) = 1
  still {z} : z ∉ P.waste → grad χ (dial z) = 0
  through {z a} : χ (dial z) ≠ 0 → Ready m.l a (m.mer (dial z)) → z ∈ P.thru (bin a)

omit [RawTheory] in
theorem uniform_dial {f : Fn} {w} (h : UniformZ w f) :
    UniformZ w (fun z => f (dial z)) where
  lifts := h.lifts.comp (.pair (.pi (fun _ => LiftsOn.id.fst)) LiftsOn.id.snd) (fun _ _ => trivial)
  hol z := (h.hol (dial z)).comp
    (.pair (hol_pi_iff.mpr fun _ => Hol.id.fst) Hol.id.snd)
    (fun y (hy : High w (y-z)) =>
      High.pair (high_pi_iff.mpr (fun _ => hy.fst)) hy.snd)

omit [RawTheory] in
theorem uniform_keep {f : Z → K} {w} (h : UniformZ w f) :
    UniformZ w (fun z => f (keep z)) where
  lifts := h.lifts.comp (.pair (LiftsOn.id.fst.apply 2) LiftsOn.id.snd) (fun _ _ => trivial)
  hol z := (h.hol (keep z)).comp (.pair (Hol.id.fst.apply 2) Hol.id.snd)
    (fun _ (hy : High w _) => High.pair (hy.fst.apply 2) hy.snd)

variable {P : Problem I} {m bin χ} (h : Covers P m bin χ)

theorem tensor {S r p} (hr : 0 ≤ r) (hs : P.Fit S r p P.demand) :
    Tensor (broad P.lattice hr) p (fun z => S (keep z)) where
  entry i j := ⟨uniform_keep ((uniform_matrix.mp hs.uniform) i j),
    fun z => (hs.price.apply _).entry i j⟩
  symm z := hs.symm _
  jump e x := by
    obtain ⟨_, _, e, rfl⟩ := e
    exact hs.per e _

include h

theorem Covers.div {S : Mat} (s : ∀ z, (S z).IsSymm) (z) :
    divergence m.Γ S (dial z) = Pass.Cover.div P.nom (fun z => S (dial z)) z := by
  rw [h.gamma, divergence_eq _ _ s]
  rfl

variable [Fintype I] [ArcTheory]

theorem Covers.coverage : P.Coverage where
  cover := by
    have h0 : 0 ≤ 1e9 * P.b := mul_nonneg (by norm_num) h.nonneg
    obtain ⟨f, _, r⟩ := (h.setup h0 le_rfl).split bin (h.cut h0 le_rfl) (Tensor.zero (p := 0))
    refine ⟨fun i z => f i (dial z), fun i => uniform_dial (r.scalar i).clear, ?_,
      fun i _ => r.range i _, fun z hz => (r.sum_mask _).trans (h.plateau hz), ?_⟩
    · intro i v v' t θ e x
      exact (r.scalar i).jump ⟨_, _, e, rfl⟩ x
    · intro i z nz
      obtain ⟨live, a, rfl, ready⟩ := r.support i (dial z) (.inl nz)
      exact h.through live ready

  split {S w w' p} hw lt hs := by
    have pos : 0 ≤ w := by linarith only [hw, h.nonneg]
    have wide : 1e9 * P.b ≤ w := by linarith only [hw, h.nonneg]
    have s := tensor pos hs
    obtain ⟨f, T, r⟩ := (h.setup pos wide).split bin (h.cut pos wide) s
    refine ⟨fun i z => T i (dial z), ?_, ?_, ?_⟩
    · intro i
      have u := (r.tensor i).mono (show p-1e9*w ≤ p-66*w by linarith only [pos])
      refine ⟨fun _ => u.symm _, uniform_matrix.mpr (fun j k =>
          (uniform_dial (u.entry j k).clear).mono lt.le),
        price_pi_iff.mpr (fun _ => price_matrix_iff.mpr (fun j k => (u.entry j k).price _)),
        ?_, ?_⟩
      · intro v v' t θ e x
        exact u.jump ⟨_, _, e, rfl⟩ x
      · intro z nz
        obtain ⟨live, a, rfl, ready⟩ := r.support i (dial z) (.inr nz)
        exact h.through live ready
    · funext z
      rw [Finset.sum_apply, r.sum_tensor]
      change χ (dial z) • S z = S z
      by_cases e : S z = 0
      · rw [e, smul_zero]
      rw [h.plateau (hs.support z e), one_smul]
    · intro i z nz q hq
      rw [← h.div (r.tensor i).symm, r.div i _ (h.still nz), h.div s.symm]
      exact (((r.scalar i).price _).smul hq).mono (by linarith only [pos])

end Era
end

/-!
## Crew: disk-split assembly for flotillas

Here we coordinate the family of disk pens using the seat placement.
The map used in the splitting construction can depend on the chosen
crew but it cannot depend on the width of the source.
-/

open scoped KBnd KArith

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

open Bow

namespace Boat

def slot : Fin 2 → Fin 4 := ![2, 3]

def mark (i : Fin 2) : Fn := fun u => (ticket u).2 (slot i)

def readout (b : Boat) (z : Here) : Vec := fun i => b.radio (mark i) z

theorem mark_add (i v v' U t z) :
    mark i (v', U+shift t z) = mark i (v, U) := by
  unfold mark ticket
  change K.smoothTransition (5-r2 (U + shift t z)) * (U (slot i)+shift t z (slot i)) = _
  have : shift t z (slot i) = 0 := by fin_cases i <;> rfl
  rw [this, add_zero, r2, ← mer_sq, mer_add, mer_sq]
  rfl

variable (b : Boat) [ElemTheory]

theorem mark_signal (i) : b.Signal b.w (mark i) where
  support {v U} n := by
    by_contra! e
    have r : 5-r2 U ≤ 0 := by rw [r2, ← mer_sq]; karith [e, sq_nonneg (mer U-2.5)]
    apply n
    simp [mark, ticket, K.smoothTransition.zero_of_nonpos r]
  deck _ _ _ _ := mark_add ..
  lifts := ticket_lifts.snd.apply _
  hol := by
    intro u r g a d
    have g5 t (ht : t ∈ delta) := mer_near (U := u.2) (by kbnd [r])
      (disc_anti (sub_nonneg.mpr b.le) (d ht).2)
    have k : Arc (fun t => 5-r2 (g t).2) := (Arc.const _).sub
      (((a.snd.apply 2).pow _).add ((a.snd.apply 3).pow _))
    have p t (ht : t ∈ delta) : Price 0 (5-r2 (g t).2) :=
      (Price.ofNat 5).sub (r2_price (by kbnd [r, g5 t ht]))
    exact ((k.smoothTransition (fun t ht => (p t ht).sub (p _ zero_mem_delta))).smul a.snd).apply _

theorem readout_send (v) {U} (r : mer U ≤ 2) :
    b.readout (v, b.send U) = bot2 U := by
  funext i
  rw [readout, (b.mark_signal i).broadcast.play _ (by kbnd [r]), mark, ticket_self r]
  fin_cases i <;> rfl

theorem readout_price (z i) : Price 0 (b.readout z i) := by
  obtain ⟨v, x⟩ := z
  by_cases e : b.readout (v, x) i = 0
  · rw [e]
    exact .zero
  obtain ⟨U, r, rfl⟩ := (b.mark_signal i).broadcast.support e
  rw [readout, (b.mark_signal i).broadcast.play _ (by kbnd [r]), mark]
  have p := ticket_mer (v, U)
  refine (Price.ofNat 3).of_abs_le (le_trans ?_ (p.trans (le_abs_self _)))
  fin_cases i
  · exact (sides _).1
  · exact (sides _).2

theorem Wind.readout {b v v' i t z} (h : Wind b v v' i t z) (x) :
    b.readout (v', i.pos x) = b.readout (v, x) := by
  funext j
  exact h.scalar (b.mark_signal j).broadcast (fun _ _ => mark_add ..) x

theorem readout_width [ArcTheory] : UniformZ b.w b.readout where
  lifts := .pi (fun i => (b.mark_signal i).radio_lifts)
  hol z _ a d := arc_pi_iff.mpr (fun i => ((b.mark_signal i).radio_width le_rfl).hol z a d)

theorem post_width [ArcTheory] {f : Vec → K} (h : Sharp b.l f)
    {w : ℝ} (fee : 3*b.w ≤ w) : UniformZ w (fun z => f (b.readout z)) where
  lifts := h.lifts.comp b.readout_width.lifts (fun _ _ => trivial)
  hol z g a d := by
    have d' t (ht : t ∈ delta) :=
      disc_anti (show b.w ≤ w by linarith only [b.nonneg, fee]) (d ht)
    have hol := b.readout_width.hol z
    refine h.arc (p := b.w) ⟨b.nonneg, hol a (fun {t} => d' t), ?_, ?_⟩
    · intro i
      simpa only [zero_sub] using (b.readout_price (g 0) i).div b.low
    · intro i t ht
      have high : g t ∈ disc w (g 0) := by rw [disc_eq (d zero_mem_delta)]; exact d ht
      exact (((hol.apply i).high_sub_disc (fun y _ => b.readout_price y i)
        (d' t ht) (d' _ zero_mem_delta) high).div b.low).mono (by linarith only [fee])

end Boat

variable [Request] [Design] [Forecast] [Block] [Ridge] [Glide.Loop] [Net]

/-- A flotilla with the conditions witnessed. -/
structure Crew where
  f : Flotilla
  sails : f.Sails

namespace Crew
variable (s : Crew)

def d := s.sails.belt.choose

theorem belt : s.f.belt.Regular s.d :=
  s.sails.belt.choose_spec.2

abbrev seat (p) := s.f.seat (Net.cell p)
theorem rig (p) : s.f.Rigged (Net.cell p) false :=
  s.sails.ships _ (Net.mem_cells.mpr ⟨p, rfl⟩) false

theorem regular (p) : (s.seat p).belt.Regular s.d := s.belt

variable [Keel]

def boat (p : Net.Pen) : Boat where
  w := s.f.w
  ε := s.f.ε
  d := s.d
  cfg := s.f.cfg (Net.cell p) false
  load := s.f.load (Net.cell p) false
  D := (s.rig p).port.choose
  d_nonneg := s.belt.w_nonneg
  le := s.sails.belt.choose_spec.1
  len := by rw [(s.rig p).len]; exact s.belt.len_price
  warm := (s.rig p).warm
  port := (s.rig p).port.choose_spec
  tiny := s.sails.tiny
  cut := s.sails.small.trans (K.real_strictMono.monotone cutoff_good.2.1)
  law := cutoff_good.2.2 (s.rig p).warm s.sails.small

def map : Map where
  l := (s.boat none).l
  mer := (s.boat none).readout
  spot z := ∃ t y u, Porch u ∧ s.f.belt.send t y u = z.2
  check z := s.f.Pool z.2
  Γ := connection (fun z => s.f.g z.1 z.2)

theorem mount (p) : (s.boat p).m = (s.seat p).mount s.f.odd := (s.rig p).mount

theorem size : Size s.map.l := ⟨(s.boat none).pos, (s.boat none).ready.radius⟩
theorem l_eq (p) : s.map.l = (s.boat p).l := by
  change (s.boat none).m.ℓ = (s.boat p).m.ℓ
  rw [s.mount, s.mount]
  rfl

theorem inner (p) : (s.boat p).m.inner = Net.innerOf p := by
  rw [s.mount]
  change Net.innerOf (Net.pen (Net.cell p)) = _
  rw [Net.pen_cell]

omit [Keel] in
section

theorem axis (p) : (s.seat p).axis = (Net.axisOf p).k := by
  change (Net.axisOf (Net.pen (Net.cell p))).k = _
  rw [Net.pen_cell]

theorem xy (p U) : X p ((s.seat p).mer U) = U 2 ∧ Y p ((s.seat p).mer U) = U 3 := by
  have e : (s.seat p).axis.matᵀ *ᵥ (s.seat p).mer U = bot2 U := by
    rw [Seat.mer, Matrix.mulVec_mulVec, Net.Axis.transpose_mul, Matrix.one_mulVec]
  rw [s.axis] at e
  constructor
  · have t := congrFun e 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at t
    exact t
  · have t := congrFun e 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at t
    exact t

theorem none_bot (U) : bot2 U = (s.seat none).mer U := by
  rw [Seat.mer, s.axis]
  have e : (Net.axisOf none).k.mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Net.axisOf, Net.Axis.mat, Net.Axis.k, Net.Axis.east]
  rw [e, Matrix.one_mulVec]

omit [Request] [Design] [Forecast] [Block] [Ridge] [Glide.Loop] [Net] in
theorem radius (u) : r u = Glide.length2 u := by
  rw [r, r2, Glide.length2, dotProduct, Fin.sum_univ_two, pow_two, pow_two]

theorem r_mer (p U) : r ((s.seat p).mer U) = mer U :=
  (radius _).trans ((s.seat p).mer_length U)

theorem entered (p t y u) : mer ((s.seat p).enter t y u) = r u :=
  ((s.seat p).radius_enter ..).trans (radius u).symm

end

variable {U : K4} {u : Vec} {z : Here} {p : Net.Pen}

theorem send_eq (p) (h : mer U ≤ 5) : (s.boat p).send U = (s.seat p).map U :=
  (s.rig p).map h

theorem field (p) : (s.boat p).g = fun z => s.f.g z.1 z.2 := by
  funext z
  exact congrFun ((s.rig p).field z.1) z.2

theorem send_enter (p t y) (h : r u ≤ 2) :
    (s.boat p).send ((s.seat p).enter t y u) = s.f.belt.send t y u :=
  (s.send_eq p (by rw [s.entered]; kbnd [h])).trans (Seat.map_enter (s.regular p) ..)

theorem check_spot (k : s.map.check z) : s.map.spot z := by
  obtain ⟨t, y, u, h, e⟩ := k
  exact ⟨t, y, u, lt_of_le_of_lt ((radius u).trans_le h) (by kbnd []), e⟩

theorem spot (k : s.map.spot z) (p) : ∃ U, mer U ≤ 2 ∧ (s.boat p).send U = z.2 := by
  obtain ⟨t, y, u, h, e⟩ := k
  have r2 : r u ≤ 2 := h.le.trans (by kbnd [])
  exact ⟨_, (s.entered ..).trans_le r2, (s.send_enter p t y r2).trans e⟩

section Mer
variable [ElemTheory]

theorem read {t y} (e : s.f.belt.send t y u = z.2) (h : r u ≤ 2) : s.map.mer z = u := by
  change (s.boat none).readout (z.1, z.2) = u
  rw [← e, ← s.send_enter none t y h, (s.boat none).readout_send _ ((s.entered ..).trans_le h),
    s.none_bot, Seat.mer_enter]

theorem porch (k : s.map.spot z) : Porch (s.map.mer z) := by
  obtain ⟨t, y, u, h, e⟩ := k
  rw [s.read e (h.le.trans (by kbnd []))]
  exact h

theorem target (k : s.map.live p z) : ∃ U, (s.boat p).Target U ∧ (s.boat p).send U = z.2 := by
  obtain ⟨⟨t, y, u, h, e⟩, b⟩ := k
  rw [← radius] at h
  have r2 : r u ≤ 2 := by kbnd [h]
  refine ⟨_, ⟨(s.entered ..).trans_le h, ?_⟩, (s.send_enter p t y r2).trans e⟩
  rw [s.read e r2, s.l_eq p, Ready] at b
  rw [← (s.xy p ((s.seat p).enter t y u)).2, Seat.mer_enter, Mount.Band, s.inner]
  cases eq : Net.innerOf p <;> rw [eq] at b
  · exact b
  · exact b

omit [Request] [Design] [Forecast] [Block] [Ridge] [Glide.Loop] [Net] [Keel] [ElemTheory] in
theorem into (b : Boat) (a) :
    b.cfg.into (b.cfg.out a) = a := by
  funext i
  fin_cases i <;> exact inv_mul_cancel_left₀ b.length _

omit [ElemTheory] in
theorem posX (p v a) :
    (s.f.shot (Net.cell p) false v).chart.pos ((s.boat p).cfg.out a) = (s.boat p).posX v a := by
  change (s.boat p).posX v ((s.boat p).cfg.into _) = _
  rw [into]

theorem hits [GenericAPI.SizeTheory] (k : s.map.live p z) :
    s.f.Hits (Net.cell p) false z.1 z.2 := by
  obtain ⟨U, t, e⟩ := s.target k
  have c := t.zone.core z.1
  exact ⟨_, ⟨c.band, c.time⟩, (s.posX ..).trans (((s.boat p).sent ..).trans e)⟩

end Mer

section Travel
variable [GenericAPI.SizeTheory]

theorem find_send (p) (h : mer U ≤ 3) :
    s.f.belt.find ((s.boat p).send U) = (s.seat p).mer U := by
  rw [s.send_eq p (by kbnd [h])]
  exact Seat.find_map (s.regular p) (by kbnd [h])

theorem trace {a} (l : (s.boat p).Line a) (v) :
    Trace s.map.l p (s.f.belt.find ((s.boat p).posX v a))
      ((s.boat p).m.flat a 2) (a 2) := by
  let b := s.boat p
  rw [s.l_eq p, Boat.posX, s.find_send _ (b.bound v l)]
  have close i := (Boat.atom (b.ray v l).near i).trans (b.tiny_pow (by decide))
  constructor
  · rw [(s.xy p _).1]
    exact close 2
  · rw [(s.xy p _).2]
    refine (abs_sub_le _ (b.m.flat a 3) _).trans ?_
    rw [add_comm (0.003 * _)]
    refine add_le_add (close 3) ?_
    change |a 2 + a 3 * (b.m.speed * a 2 / Bow.radius (a 2)) - a 2| ≤ _
    have k : 1000 ≤ Bow.radius (a 2) := by
      unfold Bow.radius
      kbnd []
    rw [add_sub_cancel_left, mul_div_right_comm, ← mul_assoc, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← mul_div_assoc, abs_div, abs_of_pos (show 0 < Bow.radius _ by kbnd [k]), div_le_iff₀ (by kbnd [k])]
    have n : |a 3*b.m.speed| ≤ 2.1 := by kbnd [(abs_le.mp l.2).1, (abs_le.mp l.2).2, b.speed.1, b.speed.2]
    karith [k, n]

theorem travel {x y} (h : (s.boat p).Reach x y) :
    Travel s.map.l p (s.f.belt.find x.2) (s.f.belt.find y.2) := by
  obtain ⟨v, a, t, l, dt, rfl, rfl⟩ := h
  refine Trace.travel s.size dt (s.trace l v) ?_
  have x : (s.boat p).m.flat (Boat.tick t a) 2 = t * (s.boat p).m.flat a 2 := by
    change 0 + (t*a 3)*((s.boat p).m.vel a 2) = t * (0 + a 3 * _)
    rw [zero_add, zero_add, mul_assoc]
  rw [← x]
  exact s.trace (Boat.tick_line l dt) v

theorem find [ElemTheory] (k : s.map.spot z) :
    s.map.mer z = s.f.belt.find z.2 := by
  obtain ⟨U, h, e⟩ := s.spot k none
  change (s.boat none).readout (z.1, z.2) = _
  rw [← e, s.find_send _ (by kbnd [h]), (s.boat none).readout_send _ h, s.none_bot]

theorem precursor (u : (s.boat p).Zone U) (v) (h : (s.boat p).Reach z (v, (s.boat p).send U)) :
    s.map.spot z := by
  have t := (s.travel h).radius
  change _ ≤ r (s.f.belt.find ((s.boat p).send U)) at t
  rw [s.find_send _ (by kbnd [u.radius]), s.r_mer] at t
  have porch : Porch (s.f.belt.find z.2) := by
    unfold Porch
    karith [u.radius, t, s.size.small]
  obtain ⟨w, a, i, l, d, rfl, _⟩ := h
  let V := (s.boat p).trail w (Boat.tick i a)
  have k : mer V ≤ 3 := (s.boat p).bound w (Boat.tick_line l d)
  change Porch (s.f.belt.find ((s.boat p).send V)) at porch
  rw [s.find_send _ k] at porch
  exact ⟨_, _, _, porch, (s.send_eq p (by kbnd [k])).symm⟩

theorem placed [ElemTheory] (p) : (s.boat p).Placed s.map p where
  connection := by rw [s.field]; rfl
  check_spot := s.check_spot
  target := s.target
  spot h := s.spot h p
  travel x y t := by rw [s.find x, s.find y]; exact s.travel t
  precursor u v _ h := s.precursor u v h

end Travel

variable {c : Climate}

/-- Payment and supplementary regularity for running the split. -/
structure Admission (c : Climate) : Prop where
  fee : 1e100*s.f.w ≤ c.w
  symmetry {v v' i} : c.jump v v' i →
    (∃ t θ, i = Iso.az t θ) ∧ ∀ x, s.f.g v' (i.pos x) = i.m * s.f.g v x * i.mᵀ
  post {f} : Sharp s.map.l f →
    let y := fun z => f (s.map.mer z)
    UniformZ c.w y → c.clear y
  note (p n) : let y := (s.boat p).play ((s.boat p).note n)
               UniformZ c.w y → c.clear y
  string (p : Net.Pen) {q f} : Scalar c q f →
    let y := (s.boat p).play ((s.boat p).string f)
    UniformZ c.w y → c.clear y

variable [AxK.Theory] {s} (h : s.Admission c)
include h

namespace Admission

theorem band (p) : (s.boat p).Band c where
  note := h.note p
  string := h.string p
  room := by
    refine ⟨?_⟩
    have fee : 1e100*(s.boat p).w ≤ c.w := h.fee
    linarith only [fee, (s.boat p).le, (s.boat p).nonneg]
  wind {v v' i} j := by
    obtain ⟨⟨t, θ, rfl⟩, g⟩ := h.symmetry j
    let ℓ := (s.seat p).belt.len
    refine ⟨t / (ℓ * K.real (√3)), θ / (ℓ / 3), ?_, ?_, ?_⟩
    · intro U r
      rw [s.send_eq p (by rw [Boat.mer_add]; kbnd [r]), s.send_eq p (by kbnd [r])]
      refine (Seat.map_translate (s.regular p) U t θ).trans ?_
      rw [Iso.pos_az]
      funext k
      fin_cases k <;> rfl
    · have eq : (Iso.az t θ).m = AxK.rotM θ := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [eq, AxK.det_rotM]
    · intro x
      rw [s.field]
      exact g x

variable [ArcTheory] [ElemTheory]

theorem stock : Stock c s.map where
  size := s.size
  porch := s.porch
  jump j :=
    let ⟨_, _, w⟩ := (h.band none).wind j
    w.readout
  post sharp := h.post sharp ((s.boat none).post_width sharp (by
    change 3*s.f.w ≤ c.w
    linarith only [h.fee, s.sails.nonneg]))

theorem setup [RawTheory] [IntegrationTheory] [GenericTheory]
    [EE.Theory] [Cal.ZoomTheory] : Split.Setup c s.map :=
  h.stock.film.setup (fun p => ⟨_, (h.band p).harps (s.placed p)⟩)

end Admission
end Crew

omit [Request] [Design] [Forecast] [Block] [Ridge] [Glide.Loop] [Net] in
section

/-- Fermat. -/
theorem dif_min {f : K4 → K} {x v d} (h : HasDifZ f x v d) (m : ∀ y, f x ≤ f y) : d = 0 := by
  refine zero_of_price (fun p => ?_)
  obtain ⟨q, a⟩ := h p
  have dd y : 0 ≤ f y - f x := sub_nonneg.mpr (m _)
  rcases le_total 0 d with e|e
  · have k := a (-mon q) (Price.mon _).neg (neg_ne_zero.mpr (mon_pos _).ne')
    apply k.neg.of_le e
    rw [neg_sub]
    rw [le_sub_iff_add_le, add_le_iff_nonpos_right]
    exact (mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr (mon_pos _).le)) (dd _))
  · have k := a (mon q) (.mon _) (mon_pos _).ne'
    rw [← neg_neg d]
    refine (k.of_le (neg_nonneg.mpr e) ?_).neg
    rw [le_sub_iff_add_le, neg_add_cancel]
    exact mul_nonneg (inv_nonneg.mpr (mon_pos _).le) (dd _)

theorem still [ArcTheory] {f : K4 → K} {x} (h : HolAt f x)
    (m : ∀ y, f y ∈ Set.Icc 0 1) (e : f x = 0 ∨ f x = 1) (v) : difZ f x v = 0 := by
  rcases e with e|e
  · exact dif_min (h.hasDifZ v) (fun y => e.trans_le (m y).1)
  · exact neg_eq_zero.mp (dif_min (h.hasDifZ v).neg
      (fun y => neg_le_neg ((m y).2.trans_eq e.symm)))

end

/-! ## Ordinary years -/

namespace Era
open Pass.Cover

variable [Keel] [ArcTheory] [ElemTheory] [RawTheory] [IntegrationTheory] [GenericTheory]
    [EE.Theory] [Cal.ZoomTheory] [AxK.Theory]

theorem covered {I : Type} [Fintype I] {p : Problem I} {f : Flotilla} {χ bid}
    (l : f.License p χ bid) : p.Coverage := by
  have fee := l.fee
  have p0 := le_trans (mul_nonneg (by norm_num) l.nonneg) fee
  let s : Crew := ⟨f, l.toSails⟩
  refine Covers.coverage (m := s.map) (bin := bid) (χ := fun z => χ z.2)
    ⟨p0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw k
    refine Crew.Admission.setup ⟨?_, ?_, fun _ => id, fun _ _ => id, fun _ {_ _} _ => id⟩
    · change 1e100*f.w ≤ w
      linarith only [fee, k, l.nonneg]
    · rintro v v' i ⟨t, θ, j, rfl⟩
      refine ⟨⟨_, _, rfl⟩, fun x => ?_⟩
      simp only [s, l.nom]
      exact l.periodic j x
  · intro w hw k
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun z => l.range z.2, fun n =>
      ⟨s.check_spot (l.pool n), l.pool n⟩⟩
    · have u := l.uniform.mono (show p.b ≤ w by linarith only [p0, k])
      exact ⟨u.lifts.comp LiftsOn.id.snd (fun _ _ => trivial),
        fun z _ a d => u.hol z.2 a.snd (fun _ ht => (mem_disc.mp (d ht)).snd)⟩
    · exact fun z => Price.one.of_le (l.range z.2).1 (l.range z.2).2
    · rintro v v' i ⟨_, _, j, rfl⟩ x
      exact l.invariant j x
  · exact congrArg connection (funext (fun z => l.nom z.1 z.2))
  · exact fun {z} => l.plateau z
  · intro z h
    funext i
    exact still ⟨_, l.uniform.hol _⟩ l.range (l.level h) _
  · intro z a e r
    exact l.thru (v := (dial z).1) e (s.hits ⟨l.pool e, r⟩)

omit [Zoom] in
theorem commission : Commission where
  coverage := covered

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Split.Era.commission

end Era

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split
