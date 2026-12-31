module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Propagate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.GateRoot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.GateAtlas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps

/-!
# Motion policy at a gate

Geometric part of verification for the gate twist rule (`Mixer`).

* A lane is the prescribed width-label shift, through precision
  cost 0.4. The aperture is an activation and a width condition.
* On a gate leg, just require the lane on the leg where lit.
* On the interaction, the policy is imposed in Minkowski
  coordinates: where lit require the projected shift, and also
  the time shift at central times; a localized variant has
  a second condition at far times. For the time bridging
  requirement on a lit tube only one component (time)
  needs testing: other lit slots are possible only at the
  center where we already get the shift on all components.
* Input/output trace test via a convention change `Turn`,
  through the leg with `Receipt`. Reading caps from the low plots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

-- Uniform Kit and gate interface assumptions within the respective APIs.

set_option linter.unusedSectionVars false

open scoped Price

open scoped Accelerate
open Fifth Scale Cell Twist

local macro "fair" : tactic => `(tactic| (have : Ladder := inferInstance; price))

namespace Twist

/-! ### Geometry -/

/-- Two leaps travel in parallel through precision cost 0.4,
and are based within cost R. -/
structure Lock {E : Type} [NormedAddCommGroup E] (R : ℝ) (h k : ℋ (Leap E)) : Prop where
  base : K.Bd (-R) (k.x - h.x)
  delta (t : ℋ ℝ) : dom t → K.Fine 0.4 (k.delta t - h.delta t)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} {h k : ℋ (Leap E)} {w : ℋ E}

/-- Target velocity, accurate through precision cost 0.4. -/
abbrev Aims (h : ℋ (Leap E)) (w : ℋ E) := Heads 0.4 h w

theorem Aims.transport (ha : Aims h w) (he : Ev (h = k)) {w' : ℋ E} (hw : Ev (w = w')) : Aims k w' :=
  (ha.congr (.of_eq he)).velocity (.via_eq (hw.mono Eq.symm))

namespace Lock

theorem aims (he : Lock R h k) (ha : Aims h w) : Aims k w := ha.nearby he.delta

omit [NormedSpace ℝ E]

theorem symm (he : Lock R h k) : Lock R k h :=
  ⟨he.base.back, fun t ht => (he.delta t ht).back⟩

theorem bd (he : Lock R h k) (hm : K.Bd (-R) h.x) : K.Bd (-R) k.x := he.base.land hm

theorem mono {y : ℝ} (he : Lock R h k) (hy : y ≤ R) : Lock y h k :=
  ⟨he.base.mono (by price), he.delta⟩

theorem of_same (hs : Same h k) : Lock R h k :=
  ⟨.via_eq hs.symm.x, fun _ ht => .via_eq (hs.symm.delta ht)⟩

theorem near (hx : K.Fine 0.4 (k.x - h.x))
    (hp : ∀ t : ℋ ℝ, dom t → K.Fine 0.4 (k.path t - h.path t)) : Lock 0.4 h k :=
  ⟨hx.bd, fun t ht => ((hp t ht).sub hx).congr (Ev.all (sub_sub_sub_comm ..))⟩

end Lock

/-- Subpower linear map. -/
structure Lens (P : ℋ (E → F)) : Prop where
  sub : Ev (∀ x y, P (x - y) = P x - P y)
  smul : Ev (∀ t : ℝ, ∀ x, P (t • x) = t • P x)
  bd {b : ℝ} {x : ℋ E} : K.Bd b x → K.Bd b (P x)

namespace Lens
variable {P : ℋ (E → F)} (hp : Lens P)
include hp

theorem fine {d : ℝ} (hw : K.Fine d w) : K.Fine d (P w) :=
  let ⟨_, hb, hm⟩ := hw.exists_bd
  (hp.bd hm).fine (by price)

theorem lock (he : Lock R h k) : Lock R (h.map P) (k.map P) :=
  ⟨(hp.bd he.base).congr (hp.sub.mono fun e => e ..),
    fun t ht => (hp.fine (he.delta t ht)).congr (by evt [hp.sub] with e; simp [Leap.delta, e])⟩

theorem delta (h : ℋ (Leap E)) (t : ℋ ℝ) (w : ℋ E) :
    Ev (P (h.delta t - t • w) = (h.map P).delta t - t • P w) := by
  evt [hp.sub, hp.smul] with hs hm
  simp [Leap.delta, hs, hm]

theorem aims (ha : Aims h w) : Aims (h.map P) (P w) :=
  fun t ht => (hp.fine (ha t ht)).congr (hp.delta h t w)

theorem zero : Ev (P 0 = 0) := by
  evt [hp.sub] with e
  simpa using e 0 0

end Lens

end

end Twist

variable [Epoch] [Kit]
variable {c : ℋ Cell} {g : ℋ Gate}
  {p p' : ℋ Port} {i j : ℋ Addr} {x x' v : ℋ (X 4)} {b d y : ℝ}
  {h k : ℋ (Leap (X 4))} {L : ℋ (Leap (X 3))}

namespace Twist

abbrev Slot (g : ℋ Gate) (i : ℋ Addr) := Ev (i ∈ g.ports)

abbrev post [Cur] (g : Gate) (c : Cell) := sillAt g.addr c.ep

/-- Width coordinates on chart. -/
abbrev wide [Cur] (g : Gate) (c : Cell) := minkWidth g c.ep

/-- Width coordinates on labels, from spacetime. -/
def band [Cur] (c : Cell) (p : Port) (x : X 4) : X 3 :=
  toLocal p c.vertex ((c.tube p).labels x)

/-- Width units for duct time. -/
def stamp [Cur] (c : Cell) (s : ℝ) := H.val * (s - c.center)

/-- Ideal projection. -/
abbrev pin (g : Gate) (i : Addr) := (g.label i).proj.mv

/-- Clock from width coordinates. -/
abbrev dial [Cur] (g : Gate) (c : Cell) (v : X 4) :=
  (post g c).coframe.inv.mv v 0

end Twist

local notation "U" => (wide g c)
local notation "S" => (post g c)
local notation "τ" => (dial g c)
local notation "π" => (pin g)
local notation "σ" => (Twist.stamp c)
local notation "J" => (c.slot p)

namespace GateRoot

variable (hc : GateRoot c g)
include hc

theorem name (hi : Slot g i) : Ev (c.slot (c.port i) = i) :=
  Twist.name hc.ok (hc.slot hi)

theorem in_ports (hi : Ev (i ∈ c.slots)) : Slot g i := by
  evt [hi, hc.slots] with hi he; rwa [← he]

theorem slot_of (hp : Twist.Has c p) : Slot g J :=
  hc.in_ports hp.slot

theorem floor (hy : a ≤ y) (hle : y ≤ 0.051) : Floor c y :=
  ⟨hy, hle, .inr (.inl (hc.leg.and (hc.vertex.mono fun e => ⟨_, e⟩)))⟩

theorem two (hi : Slot g i) (hj : Slot g j) (hne : Ev (i ≠ j))
    (hpi : K.Bd b (π i x)) (hpj : K.Bd b (π j x)) : K.Bd b x :=
  (hc.step hi hj hne).bd_of_proj hpi hpj

theorem pins (hi : Slot g i) : Lens (π i) :=
  ⟨.all fun _ _ => Mat.mv_sub .., .all fun _ _ => Mat.mv_smul .., (hc.reg hi).proj.mv₀⟩

theorem time (hp : Twist.Has c p) (hx : Here c x) :
    Ev (τ (U x) = σ ((c.tube p).time x)) := by
  evt [hc.clock (hc.slot_of hp) hx, hc.center, hp.port] with he hcent hport
  rw [hport, ← hcent] at he
  exact he

variable [GatePatches]

theorem atlas : Atlas c a (S).inv (S).coords :=
  let A := Atlas.sill hc.board c.ep
  let he := hc.eq_gate
  ⟨A.lower, A.upper, fun hx => A.left (hx.cell_congr he),
    fun hx => A.right (hx.cell_congr he), fun hx => A.back (hx.cell_congr he),
    fun hx => A.drift (hx.cell_congr he), fun hx => A.det (hx.cell_congr he)⟩

theorem ticks : Lens τ :=
  ⟨by evt []; intro _ _; simp [dial, Mat.mv_sub],
    by evt []; intro _ _; simp [dial, Mat.mv_smul],
    fun hx => (hc.coframe.mv₀ hx).coord 0⟩

theorem lift_aims (hi : Slot g i)
    (ht : Aims (h.map τ) (τ v)) (hs : Aims (h.map (π i)) (π i v)) : Aims h v := by
  intro t hd
  obtain ⟨u, hu, ht⟩ := (ht t hd).exists_bd
  obtain ⟨w, hw, hs⟩ := (hs t hd).exists_bd
  have hm : 0.4 < min u w := lt_min hu hw
  refine (hc.inverse hi (b := -min u w) ?_ ?_).fine (by price)
  · exact (ht.mono (neg_le_neg (min_le_left _ _))).congr
      ((hc.ticks.delta ..).mono Eq.symm)
  · exact (hs.mono (neg_le_neg (min_le_right _ _))).congr
      (((hc.pins hi).delta ..).mono Eq.symm)

theorem wide_near (hx : Here c x) (hy : a ≤ y) (he : K.Fine y (x' - x)) :
    K.Fine (y - a) (U x' - U x) :=
  (upFine (hc.atlas.backFine hx hy he)).congr (Ev.all (smul_sub ..))

theorem of_wide_near (hx : Here c x) (hx' : Here c x') (hy : a ≤ y)
    (he : K.Fine (y - a) (U x' - U x)) : K.Fine y (x' - x) :=
  (hc.atlas.fine hx hy ((downFine he).congr (by
    evt []; simp [wide, minkWidth, smul_sub, H.pos.ne']))).congr
    ((hc.atlas.left hx').mono fun e => congrArg (· - x) e)

theorem wiggle (hy : a ≤ y) (hh : Cruise c y h) :
    Wiggle (y - a) (h.map U) :=
  (hc.atlas.wiggle hh.base hy hh.euler).smul magH.bd

theorem wide_lock (hx : Here c h.x) (hy : a ≤ y) (hd : d ≤ y - a)
    (he : K.Fine y (k.x - h.x)) (hp : Parallel (h.map (S).coords) (k.map (S).coords)) :
    Lock d (h.map U) (k.map U) :=
  ⟨((hc.wide_near hx hy he).mono hd).bd,
    fun t ht => .via_eq (by
      evt [hp.symm t ht] with he
      simp only [Leap.delta, Leap.map_path, Leap.map_x] at he
      simp only [Leap.delta, Leap.map_path, Leap.map_x, wide, minkWidth, ← smul_sub, he])⟩

variable [GateInterfaces]

theorem band_close (hp : Twist.Has c p) (hx : Here c x) :
    K.Bd (-0.99) (band c p x - π J (U x)) :=
  (hc.label (hc.slot_of hp) hx).congr (by evt [hp.port] with he; rw [he]; rfl)

theorem band_lock (hp : Twist.Has c p) (hy : a ≤ y) (hh : Cruise c y h) :
    Lock 0.4 ((h.map U).map (π J)) (h.map (band c p)) :=
  Lock.near ((hc.band_close hp hh.base).fine (by price))
    (fun _ ht => (hc.band_close hp (hh.path hy ht)).fine (by price))

theorem band_width (hp : Twist.Has c p) (hx : Here c x) (hb : -0.99 ≤ b) :
    K.Bd b (band c p x) ↔ K.Bd b (π J (U x)) :=
  let e := (hc.band_close hp hx).mono hb
  ⟨e.back.land, e.land⟩

end GateRoot

namespace Twist

/-! ### Mixer -/

/-- Parameters for twist propagation through the gate.
`y`: cap in physical units. In width units: `R` aperture radius cost,
`d` shift velocity; `ω` frequencies on local labels.
`localize`: impose extra constraints to handle faster low input. -/
structure Mixer (g : ℋ Gate) where
  y : ℝ
  R : ℝ
  d : ℋ (X 4)
  ω : ℋ (Addr → X 3 → ℝ)
  active : ℋ (Set Addr)
  localize : Prop

namespace Mixer

variable (M : Mixer g)

structure Ok : Prop where
  le : a ≤ M.y
  top : M.y ≤ 0.051
  nonneg : 0 ≤ M.R
  width : M.R ≤ M.y - a
  fine : K.Fine (M.y - a) M.d
  exact_R : M.localize → M.R = 0.89 * q

abbrev On (i : ℋ Addr) := Ev (i ∈ M.active)

/-- Lighting in width coordinates. -/
def Mark (i : ℋ Addr) (w : ℋ (X 3)) :=
  M.On i ∧ K.Bd (-M.R) w

def lit (c : ℋ Cell) : Aperture :=
  fun p w => VertexHas c.vertex p ∧ M.Mark (c.slot p) (toLocal p c.vertex w)

/-- Common rule in interaction and leg, as `c` enters via vertex only. -/
def rule (c : ℋ Cell) : Rule where
  y := M.y
  lit := M.lit c
  freq := fun p w => M.ω (c.slot p) (toLocal p c.vertex w)
  lane p L := Aims (L.map (toLocal p c.vertex)) (pin g (c.slot p) M.d)

/-- Leg policy: label displacement on lit slot. -/
def leg (c : ℋ Cell) : Policy :=
  fun h => ∀ p : ℋ Port, Has c p → Glows c (M.lit c) p h.x →
    Aims (h.map (band c p)) (pin g (c.slot p) M.d)

/-- Ideal slot lit at width point. -/
structure Glow (i : ℋ Addr) (x : ℋ (X 4)) : Prop where
  slot : Slot g i
  on : M.On i
  bd : K.Bd (-M.R) (π i x)

/-- Condition on width clock over lit slot. -/
structure Tick (a₀ : ℋ ℝ) (t : ℋ (Leap ℝ)) : Prop where
  center : K.Bd (-M.R) t.x → Aims t a₀
  far : M.localize → ¬ K.Bd (-0.884 * q) t.x → Aims t 0

variable (c) in
structure Shift (h : ℋ (Leap (X 4))) : Prop where
  lane {i : ℋ Addr} : M.Glow i h.x → Aims (h.map (π i)) (π i M.d)
  tick {i : ℋ Addr} : M.Glow i h.x → M.Tick (τ M.d) (h.map τ)
  exists_glow : M.localize → ∃ i : ℋ Addr, M.Glow i h.x

/-- Interaction policy. -/
def gate (c : ℋ Cell) : Policy :=
  fun h => M.Shift c (h.map (wide g c))

abbrev Good (c : ℋ Cell) (p : ℋ Port) (L : ℋ (Leap (X 3))) := (M.rule c).Good p L

abbrev Move (c : ℋ Cell) (h : ℋ (Leap (X 4))) := (M.rule c).Move (M.gate c) c h

variable {M}

theorem On.congr (hi : M.On i) (he : Ev (i = j)) : M.On j := by
  evt [hi, he]; rwa [← he]

theorem Good.aims (hl : M.Good c p L) : Aims (L.map (toLocal p c.vertex)) (π J M.d) :=
  hl.lane

namespace Ok

variable (hm : M.Ok)
include hm

theorem span : M.R ≤ 0.4 := by
  have : Ladder := inferInstance
  price only [hm.width, hm.top, this]

theorem tick_bd (hl : M.localize) : -M.R ≤ -0.884 * q := by
  rw [hm.exact_R hl]; fair

theorem stable : Stable (M.lit c) M.y := by
  rintro p p' x z ⟨hv, hi, hb⟩ he hf
  exact ⟨hv.cong he, hi.congr (he.mono (congrArg _)),
    (((hv.up_fine hf).mono hm.width).bd.land hb).congr (by evt [he]; rw [he])⟩

theorem course {s : ℋ (Leap ℝ)} (hs : (M.rule c).Course c p L s) :
    Glows c (M.lit c) p (ray c p s L).x ∧
    Aims ((ray c p s L).map (band c p)) (π J M.d) :=
  let he := (hs.label hm.le).symm
  let hl : M.Good c p L := hs.good
  ⟨Stable.congr hm.stable hl.lit (Ev.all rfl) he.x, hl.aims.congr (he.map _)⟩

theorem speed (hc : OnBoard g) (hi : Slot g i) : K.Fine (M.y - a) (π i M.d) :=
  ((GateRoot.cell hc 0).pins hi).fine hm.fine

end Ok

/-! ### Leg rule -/

theorem leg_of_slot (one : Ev (c.leg ≠ none)) (hp : Has c p)
    (ha : Aims (h.map (band c p)) (π J M.d)) : M.leg c h := by
  intro p' h' _
  have he := hp.leg h' one
  exact ha.transport (by evt [he]; rw [he]) (by evt [he]; rw [he])

theorem leg_lock (hh : M.leg c h)
    (he : ∀ p : ℋ Port, Has c p →
      Lock M.R (h.map (band c p)) (k.map (band c p))) : M.leg c k :=
  fun p hp hg => (he p hp).aims <|
    hh p hp ⟨hg.1, hg.2.1, (he p hp).symm.bd hg.2.2⟩

theorem Ok.leg_works (hm : M.Ok) (one : Ev (c.leg ≠ none)) (hc : Ev c.Ok) (hy : Floor c M.y) :
    (M.rule c).Works (M.leg c) c where
  ok := hc
  floor := hy
  stable := hm.stable
  saturated := (Closed.leg one).saturated
  lane hh p hp _ := hh.ok p hp
  perturb hh _ he hp := by
    refine leg_lock hh.ok (fun p hm' => Lock.mono (Lock.near (Fine.via_eq ?_) ?_) hm.span)
    · evt [he]; simp [he]
    · intro t ht
      exact (hm'.vertex.up_fine ((hh.toCruise.path hm.le ht).label hm' (by fair) (hp t ht))).mono
        (by fair)
  bridge hp hl := Rule.bridge_all hp hl fun _ hs => leg_of_slot one hp (hm.course hs).2
  merger _ _ _ _ hs := (Closed.leg one hs).elim

omit [Kit] in
theorem local_affine [Cur] (p : Port) (u : Vertex) (x v : X 3) (t : ℝ) :
    toLocal p u (x + t • v) =
      toLocal p u x + t • (toLocal p u v - toLocal p u 0) := by
  cases u <;> simp only [toLocal] <;> split <;>
    simp [smul_add, smul_comm H.val t, Tx.go, Mat.mv_add, Mat.mv_smul, add_right_comm]

theorem band_parallel (he : Parallel (h.map (c.tube p).back) (k.map (c.tube p).back)) :
    Parallel (h.map (band c p)) (k.map (band c p)) := by
  intro t ht
  evt [he t ht] with h
  have eq (x y : X 3) :
      toLocal p c.vertex x - toLocal p c.vertex y =
        toLocal p c.vertex (x - y) - toLocal p c.vertex 0 := by
    simpa using sub_eq_iff_eq_add'.mpr (local_affine p c.vertex y (x - y) 1)
  unfold Leap.delta
  simp only [Leap.map_path, Leap.map_x, band, Duct.labels]
  conv_lhs => rw [eq, ← X.tail_sub]
  conv_rhs => rw [eq, ← X.tail_sub]
  simp only [Leap.delta, Leap.map_path, Leap.map_x] at h
  rw [h]

theorem leg_pels (one : Ev (c.leg ≠ none)) (hp : Has c p) (hr : M.R = 0)
    (hy : Floor c M.y) (hz : 1.1 * z ≤ M.y) : (M.rule c).Pels (M.leg c) c := by
  refine Rule.Kernel.pels ?_ (Atlas.duct hp) hy hz
  intro h k hh _ hx he
  refine leg_lock hh.ok fun p' hp' => ⟨?_, ?_⟩
  · exact ((hp'.vertex.up_fine (hh.base.label hp' (by fair) hx)).mono (by fair)).bd
  · have he' := hp.leg hp' one
    intro t ht
    apply Fine.via_eq
    evt [(band_parallel (c := c) he).symm t ht, he'] with hm h
    rwa [← h]

/-! ### Shift on gate -/

namespace Tick
variable {s t : ℋ (Leap ℝ)} {v : ℋ ℝ}

theorem lock (hs : M.Tick v s) (hm : M.Ok) (he : Lock M.R s t) : M.Tick v t where
  center hc := he.aims (hs.center (he.symm.bd hc))
  far hl hf := he.aims (hs.far hl fun h => hf ((he.base.mono (hm.tick_bd hl)).land h))

theorem congr (hs : M.Tick v s) (hm : M.Ok) (he : Same s t) : M.Tick v t :=
  hs.lock hm (.of_same he)

end Tick

variable [GatePatches] [GateInterfaces]
variable (hc : GateRoot c g)

namespace Glow

include hc

theorem lock (hi : M.Glow i h.x) (he : Lock M.R h k) : M.Glow i k.x :=
  ⟨hi.slot, hi.on, ((hc.pins hi.slot).lock he).bd hi.bd⟩

theorem two (hi : M.Glow i x) (hj : M.Glow j x) (hne : Ev (i ≠ j)) : K.Bd (-M.R) x :=
  hc.two hi.slot hj.slot hne hi.bd hj.bd

theorem of_center (hi : Slot g i) (ha : M.On i) (hb : K.Bd (-M.R) x) : M.Glow i x :=
  ⟨hi, ha, (hc.pins hi).bd hb⟩

end Glow

namespace Shift

include hc

theorem lock (hh : M.Shift c h) (hm : M.Ok) (he : Lock M.R h k) : M.Shift c k where
  lane hg := ((hc.pins hg.slot).lock he).aims (hh.lane (hg.lock hc he.symm))
  tick hg := (hh.tick (hg.lock hc he.symm)).lock hm (hc.ticks.lock he)
  exists_glow hl :=
    let ⟨i, hi⟩ := hh.exists_glow hl
    ⟨i, hi.lock hc he⟩

theorem center (hh : M.Shift c h) (hi : M.Glow i h.x) (hb : K.Bd (-M.R) h.x) :
    Aims h M.d :=
  hc.lift_aims hi.slot ((hh.tick hi).center (hc.ticks.bd hb)) (hh.lane hi)

/-- Check policy on a single lit tube: time constraint plus its lane enough. -/
theorem of_one (hi : M.Glow i h.x)
    (ha : Aims (h.map (π i)) (π i M.d)) (ht : M.Tick (τ M.d) (h.map τ)) :
    M.Shift c h := by
  refine ⟨?_, fun _ => ht, fun _ => ⟨i, hi⟩⟩
  intro j hj
  by_cases he : Ev (i = j)
  · exact ha.transport (by evt [he]; rw [he]) (by evt [he]; rw [he])
  · have hb := hi.two hc hj (Ev.not_iff.mpr he)
    exact (hc.pins hj.slot).aims <| hc.lift_aims hi.slot (ht.center (hc.ticks.bd hb)) ha

theorem of_aims (hl : ¬ M.localize) (ha : Aims h M.d) : M.Shift c h where
  lane hg := (hc.pins hg.slot).aims ha
  tick _ := ⟨fun _ => hc.ticks.aims ha, fun h => (hl h).elim⟩
  exists_glow h := (hl h).elim

theorem extra (hl : ¬ M.localize) (hb : ¬ K.Bd (-M.R) h.x) (ha : Aims h v)
    (hp : ∀ i : ℋ Addr, M.Glow i h.x → Ev (π i v = π i M.d)) : M.Shift c h where
  lane hg := ((hc.pins hg.slot).aims ha).transport (Ev.all rfl) (hp _ hg)
  tick hg := ⟨fun ht => (hb (hc.inverse hg.slot ht hg.bd)).elim, fun h => (hl h).elim⟩
  exists_glow h := (hl h).elim

end Shift

namespace Ok
variable (hm : M.Ok)
include hc hm

theorem floor : Floor c M.y := hc.floor hm.le hm.top

/-- Ideal and actual lighting agree. -/
theorem glow_iff (hp : Has c p) (hx : Here c x) :
    M.Glow J (U x) ↔ Glows c (M.lit c) p x :=
  have h := hc.band_width hp hx (show -0.99 ≤ -M.R by price only [hm.span])
  ⟨fun hi => ⟨hp.vertex, hi.on, h.mpr hi.bd⟩, fun hi => ⟨hc.slot_of hp, hi.2.1, h.mp hi.2.2⟩⟩

theorem lit_center (hp : Has c p) (ha : M.On J) (hx : Here c x) (hb : K.Bd (-M.R) (U x)) :
    Glows c (M.lit c) p x :=
  (hm.glow_iff hc hp hx).mp (.of_center hc (hc.slot_of hp) ha hb)

theorem spill {q₁ q₂ q₃ : ℋ Far.Charge} (hs : Spill c (M.lit c) x q₁ q₂ q₃) :
    K.Bd (-M.R) (U x) ∧ ∃ i : ℋ Addr, M.Glow i (U x) := by
  obtain ⟨p, p', hp, hp', hg, hg', hn⟩ := hs.two
  have hi := (hm.glow_iff hc hp hs.here).mpr hg
  refine ⟨hi.two hc ((hm.glow_iff hc hp' hs.here).mpr hg') ?_, _, hi⟩
  evt [hn, hp.port, hp'.port] with hn h h'
  intro e; apply hn; rw [← h, e, h']

theorem lane (hh : M.Move c h) (hp : Has c p) (hl : Glows c (M.lit c) p h.x) :
    Aims (h.map (band c p)) (π J M.d) :=
  (hc.band_lock hp hm.le hh.toCruise).aims <|
    hh.ok.lane ((hm.glow_iff hc hp hh.base).mpr hl)

theorem perturb (hh : M.Move c h) (he : Ev (h.x = k.x))
    (hp : ∀ t : ℋ ℝ, dom t → K.Fine 1 (k.path t - h.path t)) : M.gate c k := by
  refine hh.ok.lock hc hm (Lock.mono (Lock.near (Fine.via_eq ?_) ?_) hm.span)
  · evt [he]; simp [he]
  · intro t ht
    exact (hc.wide_near (hh.toCruise.path hm.le ht) (by fair) (hp t ht)).mono (by fair)

theorem gate_pels (hr : M.R = 0) (hz : 1.1 * z ≤ M.y) : (M.rule c).Pels (M.gate c) c := by
  refine Rule.Kernel.pels ?_ hc.atlas (hm.floor hc) hz
  intro h k hh _ hx he
  exact hh.ok.lock hc hm (hc.wide_lock hh.base (by fair) (by fair) hx he)

end Ok

/-! ### Time bridge -/

variable {s t : ℋ (Leap ℝ)}

variable (c M) in
structure Time (s : ℋ (Leap ℝ)) : Prop where
  window : Window c s.x
  wiggle : Wiggle M.y s
  tick : M.Tick (τ M.d) (s.map σ)

namespace Ok
variable (hm : M.Ok)
include hc hm

/-- Along the lit lane, gate policy reduces to the clock. -/
theorem course_iff (hs : (M.rule c).Course c p L s) :
    M.gate c (ray c p s L) ↔ M.Tick (τ M.d) (s.map σ) := by
  have hh := hs.cruise (hm.floor hc)
  obtain ⟨hg, ha⟩ := hm.course hs
  have hi := (hm.glow_iff hc hs.has hh.base).mpr hg
  have he : Same (((ray c p s L).map U).map τ) (s.map σ) :=
    Same.trans (k := ((ray c p s L).map (c.tube p).time).map σ)
      ⟨hc.time hs.has hh.base, fun ht => hc.time hs.has (hh.path hm.le ht)⟩
      ((hs.time hm.le).map σ)
  exact ⟨fun h => (h.tick hi).congr hm he,
    fun ht => Shift.of_one hc hi ((hc.band_lock hs.has hm.le hh).symm.aims ha)
      (ht.congr hm he.symm)⟩

theorem can (hp : Has c p) (hl : M.Good c p L) :
    (M.rule c).Can (M.gate c) c p L s ↔ M.Time c s := by
  refine ⟨fun hs => ⟨hs.window, hs.wiggle, (hm.course_iff hc hs.toCourse).mp hs.ok⟩, ?_⟩
  intro hs
  have hr : (M.rule c).Course c p L s :=
    ⟨hp, hl, hs.window, by rw [time_interaction hc.leg]; exact hs.wiggle⟩
  exact ⟨hr, (hm.course_iff hc hr).mpr hs.tick⟩

end Ok

theorem Tick.mix {w : ℋ ℝ}
    (hs : M.Tick w s) (ht : M.Tick w t) (he : Ev (s.x = t.x)) {u : ℋ ℝ} (hu : dom u) :
    M.Tick w (s.mix t u) := by
  have hl : Ev ((s.mix t u).x = s.x) := by evt [he]; simp [he]
  have hr : Ev ((s.mix t u).x = t.x) := by evt [he]; simp [he]
  exact ⟨fun hc => (hs.center (hc.congr hl)).mix_same (ht.center (hc.congr hr)) hu,
    fun h hf =>
      (hs.far h fun hb => hf (hb.congr (hl.mono Eq.symm))).mix_same
        (ht.far h fun hb => hf (hb.congr (hr.mono Eq.symm))) hu⟩

namespace Time

theorem mix (hs : M.Time c s) (ht : M.Time c t) (hm : M.Ok)
    (he : Ev (s.x = t.x)) {u : ℋ ℝ} (hu : dom u) : M.Time c (s.mix t u) where
  window := hs.window.congr (by evt [he]; simp [he])
  wiggle := hs.wiggle.mix ht.wiggle hu
  tick := (hs.tick.mix ht.tick (he.mono (congrArg σ)) hu).congr hm (.of_eq (by
    evt []
    have affine (x y : ℝ) :
        σ x + u * (σ y - σ x) = σ (x + u * (y - x)) := by unfold stamp; ring
    exact Leap.ext (affine ..) (funext (fun _ => affine ..))))

theorem still {u : ℋ ℝ} (hw : Window c u) (hb : ¬ K.Bd (-M.R) (σ u)) : M.Time c (.still u) :=
  ⟨hw, .still _, fun h => (hb h).elim, fun _ _ =>
    Heads.zero (Wiggle.still (σ u))⟩

end Time

namespace Ok
open scoped VDom

variable (hm : M.Ok) {u : ℋ ℝ}
include hm

theorem cut (hw : Window c u) (hu : K.Lo (-0.998 * a) (u - c.center)) :
    M.Time c (.still u) := by
  apply Time.still hw
  intro h
  have := (magH.lo.mul hu).le h
  have := hm.nonneg
  fair

include hc

local notation "β" => (H.val⁻¹ • τ M.d)

theorem line (hw : Window c u)
    (hb : M.localize → K.Bd (-0.884 * q) (σ u)) : M.Time c (.line u β) := by
  refine ⟨hw, .line _ (downFine (hc.ticks.fine hm.fine)),
    fun _ => ?_, fun h hf => (hf (hb h)).elim⟩
  refine (Heads.line (σ u) (τ M.d)).congr (.of_eq ?_)
  evt []
  apply Leap.ext
  · rfl
  funext t
  change σ u + t * τ M.d = H.val * ((u + t * (H.val⁻¹ * _)) - _)
  rw [add_sub_right_comm, mul_add, mul_left_comm H.val t, mul_inv_cancel_left₀ H.pos.ne']
  rfl

/-- Time bridge. At the cuts, far from center, can stay still;
vertical condition is by convexity at fixed base time.
Horizontally can use `β` throughout, except in the localized
case where we switch to zero away from center. -/
theorem time : Bridge c (M.Time c) where
  lo := hm.cut (window_start hc.ok)
    (cut_mag.lo.neg.congr (by evt [hc.leg] with he; simp [Cell.lo, he]))
  hi := hm.cut (window_end hc.ok)
    (cut_mag.lo.congr (by evt [hc.leg] with he; simp [Cell.hi, he]))
  vertical hs ht he _ hu := hs.mix ht hm he (dom_Icc hu)
  horizontal := by
    by_cases hl : M.localize
    · let δ : ℋ ℝ := K.val ^ (-a - 0.886 * q)
      have hp : Ev (0 < δ) := .all (Real.rpow_pos_of_pos K.pos _)
      have hd : K.Mag (-a - 0.886 * q) δ := K.pow_mag _
      have : Ladder := inferInstance
      refine .inr ⟨δ, β, fun t hw => ⟨fun hn => hm.line hc hw (fun _ => ?_),
        fun hn => Time.still hw ?_⟩⟩
      · unfold stamp
        vdom [hn, hd]
      · intro hb
        unfold stamp at hb
        vdom [hb, hm.exact_R hl, hn, hp, hd]
    · exact .inl ⟨β, fun _ hw => hm.line hc hw fun h => (hl h).elim⟩

theorem bridge (hp : Has c p) (hl : M.Good c p L) :
    Bridge c ((M.rule c).Can (M.gate c) c p L) := by
  rw [show (M.rule c).Can (M.gate c) c p L = M.Time c from
    funext fun _ => propext (hm.can hc hp hl)]
  exact hm.time hc

end Ok

end Mixer
end Twist

/-! ### The pair of cells -/

namespace Twist

abbrev In (g : ℋ Gate) (i : ℋ Addr) := Ev (i ∈ g.ins)
abbrev Out (g : ℋ Gate) (i : ℋ Addr) := Ev (i ∈ g.outs)
abbrev Wire (g : ℋ Gate) (i : ℋ Addr) := Ev (i ∈ g.links)

theorem Wire.out (hi : Wire g i) : Out g i := hi.mono fun h => (Finset.mem_filter.mp h).1

theorem In.slot (hi : In g i) : Slot g i := hi.mono fun h => Finset.mem_union_left _ h

theorem Out.slot (hi : Out g i) : Slot g i := hi.mono fun h => Finset.mem_union_right _ h

/-- Cell on a leg attached to the gate, at slot `i`. -/
structure GateLeg (c : ℋ Cell) (g : ℋ Gate) (i : ℋ Addr) : Prop where
  root : GateRoot c.root g
  ok : Ev c.Ok
  leg : Ev (c.leg ≠ none)
  input : Ev (i ∈ c.inputs)

/-- Output convention vertex. -/
abbrev farEnd [Cur] (c : Cell) (i : Addr) := (c.outCut (c.port i)).vertex

end Twist

local notation "P" => (c.port i)

namespace GateRoot
variable (hc : GateRoot c g)
include hc

theorem inputs : Ev (c.inputs = g.ins) := by
  evt [hc.eq_gate, hc.board, cellNet] with he hg net
  rw [he]; exact Cell.inputs_gate hg _

theorem input : Ev (i ∈ c.inputs) ↔ In g i := by
  constructor <;> intro hi <;> evt [hi, hc.inputs] with hi he
  · rwa [← he]
  · rwa [he]

theorem over : OverGate c g := ⟨hc.ok, hc.board, hc.vertex⟩

theorem outPort (hi : Out g i) : Ev (P = g.port i) := by
  evt [hc.eq_gate, hc.board, cellNet, hi] with he hg net hi
  rw [he]; exact Cell.port_gate_out hg hi _

theorem end_eq (i : ℋ Addr) : Ev (farEnd c i = c.vertex) := out_vertex hc.leg _

theorem sail (hi : Slot g i) : GateLeg (c.sail i) g i := by
  have hr : GateRoot c.root g := ⟨hc.board, hc.vertex, .all rfl⟩
  have he : Ev (c.root.Edge i (c.sail i) i) := by
    evt [hc.ok, hr.slot hi, cellNet] with hc hi net; exact edge_sail hc hi
  exact ⟨hr, he.mono Edge.dst, .all (Option.some_ne_none _), he.mono Edge.input⟩

end GateRoot

namespace Twist.GateLeg

theorem flight (hg : OnBoard g) (hi : Out g i) (n : ℋ ℤ) : GateLeg (.flight (g.port i) n) g i := by
  have he : Ev ((Cell.gate g n).Edge i (.flight (g.port i) n) i) := by
    evt [hg, hi, cellNet] with hg hi net
    exact edge_gate_out hg hi n
  exact ⟨GateRoot.cell hg n, he.mono Edge.dst, .all (Option.some_ne_none _), he.mono Edge.input⟩

variable (hc : GateLeg c g i)
include hc

theorem board : OnBoard g := hc.root.board

theorem vertex : Ev (c.vertex = .gate g.addr) := hc.root.vertex

theorem over : OverGate c g := ⟨hc.ok, hc.board, hc.vertex⟩

theorem slots : Ev (i ∈ c.slots) := input_slot hc.input

theorem has : Has c P := Twist.has hc.ok hc.slots

theorem name : Ev (c.slot P = i) := Twist.name hc.ok hc.slots

theorem legPort : Ev (c.leg = some P) := by
  evt [hc.has, hc.leg, cellNet] with hp hl net
  exact hp.leg hl

theorem slot : Slot g i := by
  apply hc.root.in_ports
  evt [hc.ok, hc.slots, cellNet] with hc hi net
  exact hc.slots_sub hi

theorem outPort (hi : Out g i) : Ev (P = g.port i) := hc.root.outPort hi

theorem only (hp : Has c p) : Ev (p = P) := hp.leg hc.has hc.leg

theorem end_at (hi : Out g i) {W : ℋ Vertex} (hw : Ev (Ep.board.arrival P = some W)) :
    Ev (farEnd c i = W) := by
  evt [hc.outPort hi, hc.vertex, hc.legPort, hw] with hp hv hl hw
  have he : c.vertex = (P).birth := by rw [hv, hp]; rfl
  have hn : ¬c.Exits := by simp [Exits, Board.exits, hl, hw, he]
  rw [farEnd, outCut, ite_eq_right hn]
  simp [Cell.next, hl, hw, Cell.int]

end Twist.GateLeg

/-! ### Receipt endpoint change -/

variable {T B : ℋ (X 3 → X 3)} {y₀ : ℝ} {W : ℋ Vertex}

namespace Twist

/-- Change of trace coordinates: forward velocity map T,
backward label map B. -/
structure Turn (T B : ℋ (X 3 → X 3)) : Prop extends Lens T where
  lift {y : ℝ} {w : ℋ (X 3)} : K.Fine y w → ∃ v : ℋ (X 3), K.Fine y v ∧ Ev (T v = w)
  line : Ev (∀ (w v : X 3) (t : ℝ), B (w + t • T v) = B w + t • v)

theorem Turn.refl : Turn id id :=
  ⟨⟨.all fun _ _ => rfl, .all fun _ _ => rfl, fun h => h⟩,
    fun h => ⟨_, h, .all rfl⟩, .all fun _ _ _ => rfl⟩

theorem Lens.mv {n : ℕ} {A : ℋ (Mat n)} (ha : K.Bd 0 A) : Lens A.mv :=
  ⟨.all fun _ _ => Mat.mv_sub .., .all fun _ _ => Mat.mv_smul .., ha.mv₀⟩

theorem Turn.wire {m : ℋ Tx} (hm : TxValid m) : Turn m.A.mv m.back :=
  ⟨Lens.mv hm.linear,
    fun {y} {w} h => ⟨_, (Lens.mv hm.inverse).fine h,
      hm.ok.mono fun h => Mat.mv_inv_mv h.2.1.ne' _⟩,
    hm.ok.mono fun h w v t => by
      simp [Tx.back, add_sub_right_comm, Mat.mv_add, Mat.mv_smul, Mat.inv_mv_mv h.2.1.ne']⟩

def Convert (c : ℋ Cell) (p : ℋ Port) (W : ℋ Vertex) (B : ℋ (X 3 → X 3)) :=
  Ev (∀ w, B (toLocal p W w) = toLocal p c.vertex w)

theorem Convert.refl : Convert c p c.vertex id := Ev.all fun _ => rfl

theorem Convert.back (hc : Convert c p W B) (hp : VertexHas W p) :
    Ev (∀ w, toLocal p c.vertex (fromLocal p W w) = B w) := by
  refine Ev.forall_iff.mpr fun w => ?_
  evt [hc, hp.up_down w] with hc he; rw [← hc, he]

theorem wire (hg : OnBoard g) (hi : Wire g i) : Ev (board.IsWire (g.port i)) := by
  evt [hg, hi, design_ok.wired] with hg hi w
  exact (w.wire hg).mpr hi

namespace GateLeg
variable (hc : GateLeg c g i)
include hc

theorem isWire (hi : Wire g i) : Ev (Ep.board.IsWire P) := by
  evt [wire hc.board hi, hc.outPort hi.out] with hw he
  rwa [he]

theorem floor_wire (hi : Wire g i) (hy : a ≤ y) (ht : y ≤ 0.051) : Floor c y := by
  refine ⟨hy, ht, .inr (.inr ?_)⟩
  evt [hc.legPort, hc.isWire hi] with hl hw
  exact ⟨_, hl, hw.regular⟩

theorem convert_wire (hi : Wire g i) : Convert c P (farEnd c i) (g.tx i).back := by
  have hw := hc.isWire hi
  have hf := hc.end_at hi.out (hw.mono Board.IsWire.arrival)
  evt [hf, hc.vertex, hc.outPort hi.out, hc.board, cellNet, hw, (hc.board.valid.tx _ hi).ok]
    with hf hv hp hg net hw ok
  have h : c.vertex = (P).birth := by rw [hv, hp]; rfl
  have hn : Vertex.gate (Ep.board.dst P).gate ≠ (P).birth :=
    fun he => CellNet.noloop _ hw (Vertex.gate.inj he)
  have tx : optic.tx P = g.tx i := by rw [hp]; exact CellNet.wired.tx hg
  intro w
  simp [hf, toLocal, h, hn, tx, ok.back_go]

theorem convert_print {k : ℋ Bool} (hi : Ev (g.Prints i k)) :
    Convert c P (farEnd c i) id := by
  have ho : Out g i := hi.mono And.left
  have hf : Ev (farEnd c i = .print k) := by
    apply hc.end_at ho
    evt [hc.outPort ho, hi, hc.board, cellNet] with hp hi hg net
    have hr : Ep.board.dest (g.port i) = .print k := ((CellNet.wired.prints hg).mpr hi).2
    rw [hp, Board.arrival, hr]
  evt [hf, hc.vertex, hc.outPort ho] with hf hv hp
  have h : c.vertex = (P).birth := by rw [hv, hp]; rfl
  intro w
  simp [hf, toLocal, h]

end GateLeg
end Twist

namespace Receipt
variable (hr : @Receipt _ @g @i y₀ @T @B)
include hr

theorem out : Out g i := by
  cases hr with
  | link hi => exact Wire.out hi
  | printing hi => exact hi.mono fun ⟨_, h⟩ => h.1

theorem lo : a ≤ y₀ := by cases hr <;> fair

theorem floor (hc : GateLeg c g i) (hy : y₀ ≤ y) (ht : y ≤ 0.051) : Floor c y := by
  cases hr with
  | link hi => exact hc.floor_wire hi hy ht
  | printing => exact .high hy ht

theorem range (hg : OnBoard g) (hy : TwistRange g y) : y₀ ≤ y := by
  cases hr with
  | link => exact hy.1
  | printing hi =>
    rcases hy.2 with h | h
    · fair
    · exfalso
      suffices hf : Ev False by simp at hf
      evt [hi, hg.valid.discipline, h] with hi hd h
      obtain ⟨k, hi⟩ := hi
      simp [hd.prints i k hi, Zone.Supply] at h

theorem turn (hg : OnBoard g) : Twist.Turn T B := by
  cases hr with
  | link hi => exact .wire (hg.valid.tx _ hi)
  | printing => exact .refl

theorem convert (hc : GateLeg c g i) : Convert c P (farEnd c i) B := by
  cases hr with
  | link hi => exact hc.convert_wire hi
  | printing hi =>
    obtain ⟨k, hk⟩ := Ev.exists_iff.mp hi
    exact hc.convert_print hk

end Receipt

/-! ### Input/output of the rule -/

namespace Twist.Mixer

variable {M : Mixer g}
  {f : ℋ (ℝ → HTrace)} {w : ℋ (X 3)}

theorem Mark.transport (hm : M.Mark i w) (he : Ev (i = j)) : M.Mark j w :=
  ⟨hm.1.congr he, hm.2⟩

namespace Ok

variable (hm : M.Ok)
include hm

/-- Test input traces. -/
theorem read (hg : OnBoard g) (hp : Has c p) (he : Ev (J = i)) (hi : Slot g i)
    (hu : ∀ t : ℋ ℝ, dom t → Safe (0.051 - a) b (f t))
    (hs : K.StableFreq (M.ω i))
    (ht : K.TrTwists (π i M.d) (M.ω i) f)
    (hl : ∀ t : ℋ ℝ, dom t → ∀ (n : ℋ ℤ) (w : ℋ (X 3)),
      ¬ K.Negl (f t n w) → M.Mark i w) :
    (M.rule c).Trace p c.vertex f := by
  refine Rule.of_twists hp.vertex (fun t h => (hu t h).mono (by fair) le_rfl)
    ?_ ?_ hs (hm.speed hg hi).bd.modt ht ?_
  · intro t h n _ w _ hw
    exact ⟨hp.vertex, (hl t h n _ hw).transport (he.mono Eq.symm)⟩
  · change Ev (∀ w, M.ω J _ = _)
    evt [he]; rw [he]; exact fun _ => rfl
  · intro L hl
    have aims := Good.aims hl
    exact (aims.transport (Ev.all rfl) (by evt [he]; rw [he])).mono (by price)

/-- Outgoing twist test, taking account of convention change. -/
theorem twists (hg : OnBoard g) (hi : Slot g i) (he : Ev (J = i))
    (ht : Turn T B) (hc : Convert c p W B)
    (hf : (M.rule c).Output p W f) :
    K.TrTwists (T (π i M.d)) (fun w => M.ω i (B w)) f := by
  apply hf.twists (ht.fine (hm.speed hg hi))
  · intro x
    exact (show Aims (Leap.line (B x) (π i M.d)) _ from Heads.line _ _).transport
      (by
        evt [hc.back hf.has, ht.line] with hb hl
        apply Leap.ext
        · simp [hb]
        · funext; simp [hb, hl])
      (by evt [he]; rw [he])
  · change Ev (∀ w, M.ω J _ = _)
    evt [hc, he]
    intro w; rw [he, hc]

variable {u : ℋ (ℝ → Entry)}

theorem local_twists (hc : GateRoot c g) (hi : Slot g i)
    (hu : (M.rule c).Complete (M.gate c) c u) :
    K.TrTwists (π i M.d) (M.ω i) (fun t => c.give (u t) i) := by
  have he := hc.name hi
  have ho := hu.read (hc.has hi) (hc.end_eq i) he
  have ht := hm.twists hc.board hi he .refl .refl ho
  exact ht

theorem far_twists (hc : GateLeg c g i) (hr : Receipt g i y₀ T B)
    (hu : (M.rule c).Complete (M.leg c) c u) :
    K.TrTwists (T (π i M.d)) (fun w => M.ω i (B w)) (fun t => c.give (u t) i) :=
  hm.twists hc.board hc.slot hc.name (hr.turn hc.board) (hr.convert hc)
    (hu.read hc.has (Ev.all rfl) hc.name)

end Ok
end Twist.Mixer

/-! ### Recover plots and caps -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (ℝ → X 4 → E)} {F : ℋ (X 4 → E)}

namespace Twist.Mixer.Ok

variable [GatePatches] [GateInterfaces] {M : Mixer g} (hm : M.Ok)
include hm

/-- Read the leap in width coordinates. -/
theorem plot (hc : GateRoot c g) (hf : (M.rule c).Slow (M.gate c) c f)
    (hx : Here c x) (hv : K.Fine (M.y - a) v) (hs : M.Shift c (.line (U x) v)) :
    K.Plot .arc (fun t => f t (minkMove g c.ep x (t • v))) := by
  let k : ℋ (Leap (X 4)) := .line ((S).coords x) (H.val⁻¹ • v)
  have hk : Wiggle M.y k := .line _ (downFine hv)
  let h : ℋ (Leap (X 4)) := k.map (S).inv
  have hh : Cruise c M.y h :=
    .interaction (hm.floor hc) hc.leg (hc.atlas.here hx hm.le .stay)
      (hc.atlas.forward hx hm.le hk .stay)
  have he : Same (h.map U) (.line (U x) v) := by
    refine ((hc.atlas.undo hx hm.le hk .stay).map (H.val • ·)).trans (.of_eq ?_)
    evt []
    apply Leap.ext
    · rfl
    · funext t
      simp [k, smul_add, smul_comm H.val t, H.pos.ne', wide, minkWidth, post]
  exact (hf h ⟨hh, hs.lock hc hm (.of_same he.symm)⟩).congr fun t _ => by
    evt []; simp [h, k, minkMove, smul_comm _ t, post]

theorem gate_plot (hc : GateRoot c g) (hl : ¬ M.localize)
    (hf : (M.rule c).Slow (M.gate c) c f) (hx : Here c x) :
    K.Plot .arc (fun t => f t (minkMove g c.ep x (t • M.d))) :=
  hm.plot hc hf hx hm.fine (.of_aims hc hl (Heads.line _ _))

theorem extra (hc : GateRoot c g) (hl : ¬ M.localize)
    (hf : (M.rule c).Slow (M.gate c) c f) (hx : Here c x)
    (hout : ¬ K.Bd 0 (U x)) (hv : K.Fine (M.y - a) v)
    (hp : ∀ i : ℋ Addr, Slot g i → K.Bd 0 (π i (U x)) → Ev (π i v = π i M.d)) :
    K.Plot .arc (fun t => f t (minkMove g c.ep x (t • v))) :=
  let hb := neg_nonpos.mpr hm.nonneg
  hm.plot hc hf hx hv (.extra hc hl (fun h => hout (h.mono hb))
    (Heads.line _ _) (fun i hi => hp i hi.slot (hi.bd.mono hb)))

local notation "D" => (c.tube P)

theorem leg_plot (hc : GateLeg c g i) (hy : z ≤ M.y)
    (hf : (M.rule c).Slow (M.leg c) c f) (hx : Here c x) {v : ℋ ℝ} (hv : K.Fine M.y v) :
    K.Plot .arc (fun t => f t (legMove c i x (t * v) (t • π i M.d))) := by
  let l : ℋ (Leap (X 3)) := .line (band c P x) (π i M.d)
  let k : ℋ (Leap (X 4)) := (Leap.line ((D).time x) v).cons (l.map (fromLocal P c.vertex))
  have hp := hc.has.vertex
  have hk : Wiggle M.y k := (Wiggle.line _ hv).cons
    (hp.wiggle_down (.line _ (hm.speed hc.board hc.slot)))
  have he : K.Fine M.y (k.x - (D).back x) := .via_eq (by
    evt [hp.down_up ((D).labels x)] with h
    simp only [Leap.cons_x, Leap.line_x, Leap.map_x, k, l, band, h]
    exact X.cons_tail _)
  let A := Atlas.duct hc.has
  let h : ℋ (Leap (X 4)) := k.map (D).emb
  have hh : Cruise c M.y h :=
    .iso (.high hy hm.top) (by fair) (A.here hx hy he) (A.forward hx hy hk he)
  refine hf h ⟨hh, Mixer.leg_of_slot hc.leg hc.has ?_⟩
  have eq : Same (h.map (band c P)) l := by
    refine ((A.undo hx hm.le hk he).map (fun x => toLocal P c.vertex (X.tail x))).trans (.of_eq ?_)
    evt [hp.up_down_leap l] with hl
    refine Eq.trans ?_ hl
    apply Leap.ext
    · simp [k]
    · funext; simp [k]
  have hl : Aims l (π i M.d) := Heads.line _ _
  exact (hl.transport (.all rfl) (by evt [hc.name] with e; rw [e])).congr eq.symm

end Twist.Mixer.Ok

theorem GateRoot.cap [GatePatches] (hc : GateRoot c g) (hf : Coarse c F) (hy : a ≤ y)
    (hp : ∀ x : ℋ (X 4), Here c x → ¬ K.Bd 0 (U x) →
      ∀ v : ℋ (X 4), K.Fine (y - a) v → K.Plot .arc (fun t => F (minkMove g c.ep x (t • v)))) :
    ((view c).restrict (fun x => ¬ K.Bd 0 (U x))).Cap y F := by
  refine hf.localChart hc.atlas hy ((view c).restrict (fun x => ¬ K.Bd 0 (U x))) (fun _ h => h.1) ?_
  intro x hx x' hx' he v hv
  have hn : ¬ K.Bd 0 (U x') := fun h =>
    hx.2 (((hc.wide_near hx.1 hy he).back.bd.mono (by price)).land h)
  exact (hp x' hx' hn _ (upFine hv)).congr fun t _ => by
    evt []; simp [minkMove, post, smul_comm t H.val, H.pos.ne']

theorem Twist.GateLeg.cap (hc : GateLeg c g i) (hf : Coarse c F) (hy : z ≤ y)
    (hp : ∀ x : ℋ (X 4), Here c x → ∀ (v : ℋ (X 3)) (b : ℋ ℝ), K.Fine (y - a) v → K.Fine y b →
      K.Plot .arc (fun t => F (legMove c i x (t * b) (t • v)))) :
    (view c).Cap y F := by
  refine hf.chart (.duct hc.has) hy ?_
  intro x hx v hv
  have hv' : K.FineBox (split y y) v := hv.box.mono (by simp [split])
  obtain ⟨hb, ht⟩ := split_box.mp hv'
  exact (hp x hx _ (v 0)
    (hc.has.vertex.up_fine (w := 0) (w' := X.tail v) (by simpa using ht)) hb).congr fun t _ => by
      evt [hc.has.vertex.down_up ((c.tube P).labels x + t • X.tail v)] with e
      simp only [legMove, ← Mixer.local_affine, e]
      apply congrArg (fun x => F ((c.tube P).emb x))
      simpa [Duct.time, Duct.labels] using X.cons_tail ((c.tube P).back x + t • v)

/-! ### Localized low field -/

namespace Twist.Mixer.Ok

variable [GatePatches] [GateInterfaces] {M : Mixer g}

/-- On the localized policy we can handle a fast low input if:
it vanishes around the center and on all lit tubes except one,
and the width velocity is along that exceptional slot's ray. -/
theorem localized (hm : M.Ok) (hc : GateRoot c g) (hl : M.localize)
    (hd : Ev (π i M.d = 0)) (hf : lfView.Band 0 0.051 b F)
    (hz : ∀ x : ℋ (X 4), Here c x → K.Bd (-0.884 * q) (U x) → Ev (F x = 0))
    (hoff : ∀ x : ℋ (X 4), Here c x → ∀ j : ℋ Addr, M.Glow j (U x) → Ev (i ≠ j) → Ev (F x = 0)) :
    (M.rule c).Slow (M.gate c) c (fun _ => F) := by
  intro h hh
  have hs : M.Shift c (h.map U) := hh.ok
  obtain ⟨j, hj⟩ := hs.exists_glow hl
  have hx {t : ℋ ℝ} (ht : dom t) := hh.toCruise.path hm.le ht
  have hb {t : ℋ ℝ} (ht : dom t) : K.Bd (-M.R) (U (h.path t) - U h.x) :=
    (((hc.wiggle hm.le hh.toCruise).fine ht).mono hm.width).bd
  by_cases hn : K.Bd (-0.884 * q) (τ (U h.x))
  · -- Near time: in central hole
    have hu := hc.inverse hj.slot hn (hj.bd.mono (hm.tick_bd hl))
    exact Plot.zero.congr fun _ ht =>
      (hz _ (hx ht) (((hb ht).mono (hm.tick_bd hl)).land hu)).mono Eq.symm
  by_cases he : Ev (i ≠ j)
  · -- Different slot lit
    refine Plot.zero.congr fun t ht =>
      (hoff _ (hx ht) j ⟨hj.slot, hj.on, ?_⟩ he).mono Eq.symm
    have hnear := (hc.pins hj.slot).bd (hb ht)
    simp only [pin, Mat.mv_sub] at hnear
    exact hnear.land hj.bd
  -- Far time on exceptional tube: no motion through precision cost 0.4
  have ha : Aims (h.map U) 0 := by
    have hje : Ev (i = j) := not_not.mp (mt Ev.not_iff.mpr he)
    refine hc.lift_aims hj.slot (((hs.tick hj).far hl hn).transport (Ev.all rfl)
      (hc.ticks.zero.mono Eq.symm)) ((hs.lane hj).transport (Ev.all rfl) ?_)
    evt [hd, hje, (hc.pins hj.slot).zero] with hd he h0
    rwa [h0, ← he]
  have hw : Wiggle 0.051 h :=
    ⟨hh.euler.plot, fun ht => hc.of_wide_near hh.base (hx ht) (by fair)
      ((Heads.tiny.mp ha _ ht).mono (by fair))⟩
  exact hw.fixed (fun _ ht => low_pin (by fair) hf (hh.base.nudge (by fair) ht).low)

end Twist.Mixer.Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
