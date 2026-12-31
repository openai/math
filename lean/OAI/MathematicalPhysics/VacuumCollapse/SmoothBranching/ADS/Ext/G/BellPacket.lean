module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day.BellTilted
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Packets, and their symbol tests
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false

-- Proof module; keep standard contract arguments.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KArith RealArith

/-!
# Nearly characteristic packets

The hard angular tilt has its diffraction compensated by a phase
built from a lens matrix. This file implements that calculation
for a generic phase. It uses the scaled variables so that the symbol
estimates, analyticity etc. will also apply through vanishing inverse
frequency.
-/

section

open ZoomCalc Bell Set AxK Mono
open scoped FastAdd FastOrder Matrix

variable [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {live : Set I}

namespace Bell

abbrev τ : K := 2*K.pi

theorem exact_pos {x : K} (h : Price 0 x) (k : 1 ≤ x) : ExactPrice 0 x :=
  ⟨h, ExactPrice.one.low.of_abs_le (by simpa only [abs_one] using k.trans (le_abs_self x))⟩

theorem exact_τ : ExactPrice 0 τ := by
  unfold τ
  apply exact_pos ((Price.ofNat 8).of_le (by karith [piHalf_mem.1]) (by change 2*K.pi ≤ 8; karith [piHalf_mem.2]))
  karith [piHalf_mem.1]

theorem price_dot {a b} {u v : KV 4} (h : Price a u) (k : Price b v) :
    Price (a+b) (u ⬝ᵥ v) :=
  Price.sum fun i _ => (h.apply i).mul (k.apply i)

/-- Inverse-metric pairing. -/
def duo (g : KMat 4 4) : KV 4 →ₗ[K] KV 4 →ₗ[K] K :=
  LinearMap.mk₂ K (fun v w => v ⬝ᵥ g *ᵥ w)
    (by intros; rw [add_dotProduct])
    (by intros; rw [smul_dotProduct])
    (by intros; rw [Matrix.mulVec_add, dotProduct_add])
    (by intros; rw [Matrix.mulVec_smul, dotProduct_smul])

theorem duo_apply (g v w) : duo g v w = v ⬝ᵥ g *ᵥ w := rfl

theorem duo_symm {g : KMat 4 4} (h : g.IsSymm) (v w) :
    duo g v w = duo g w v := by
  rw [duo_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]
  rfl

/-- Inverse frequency, scaled tilt, and lower-order phase. -/
structure Packet where
  t : K
  v : KV 3
  R : Script

namespace Packet

variable (p : Packet)

abbrev L := p.t⁻¹

def μ := p.t / τ

def paper := partit p.L (p.L • p.v) + p.R

/-- The condition required through the active frequencies. -/
structure Focused : Prop where
  nonzero : p.t ≠ 0
  lens (i j) : p.t * p.R.2.2 i j = p.v i * p.v j

variable {p} (k : p.Focused)
include k

theorem Focused.μ_ne : p.μ ≠ 0 := div_ne_zero k.nonzero exact_τ.ne_zero

theorem Focused.scale :
    p.t • p.paper = partit 1 0 + (partit 0 p.v + p.t • p.R) := by
  rw [paper, smul_add, ← add_assoc]
  congr 1
  simp [partit, L, Prod.smul_mk, mul_inv_cancel₀ k.nonzero, smul_smul]

end Packet

end Bell

namespace Day
variable (d : Day) (a : Tilt) (s : Bool)

/-- Inverse metric pairing. -/
abbrev couple (x) := duo (d.soloG x)

def play (p : Packet) (x) := latch p.paper (d.socket a s x)

/-- Socket derivative, as an operator on scripts. -/
def pin (x : KV 4) : Script →ₗ[K] KV 4 where
  toFun R i := latch R (difZ (d.socket a s) x (Pi.single i 1))
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

/-- Within an aperture where the full geometry applies. -/
def Call (s' : Bool) (x) := ∃ j, IntK j ∧ d.listening s' j x

abbrev noteD (x) := (d.fleet.pen a).dq s x

def tiltRow (x) (v) := d.pin a s x (partit 0 v)

/-- Scaled wave covector. -/
def θ (p : Packet) (x) := d.noteD a s x +
  (d.tiltRow a s x p.v + p.t • d.pin a s x p.R)

/-- Remainder in the quadratic form. -/
def err (p : Packet) (x) :=
  let r := d.pin a s x p.R
  2 * d.couple x (d.tiltRow a s x p.v) r + p.t * d.couple x r r

/-- Scaled square symbol. -/
def δ (p : Packet) (x) := τ * d.err a s p x

end Day

namespace Bell

/-- A regular family of packets; gain in the error estimates. -/
structure Shine (P : Pad I) (p : I → Packet) (m gain : ℝ) : Prop where
  money : 0 ≤ m
  gain_le : 0.03 ≤ gain
  spread : 0.09 ≤ 2*m+gain
  t : Fringe P (2*m+gain) (fun i => (p i).t)
  v : Fringe P (m+gain) (fun i => (p i).v)
  R : Fringe P (-m) (fun i => (p i).R)

structure Voice (P : Pad I) (live : Set I) (p : I → Packet) : Prop where
  shine : ∃ m gain, Shine P p m gain
  focused {i} : i ∈ P.s → i ∈ live → (p i).Focused

end Bell

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h

theorem couple_comm (x) (u v) : d.couple x u v = d.couple x v u :=
  duo_symm (h.ground.symm x).inv u v

theorem play_meet (p a) {x} (hx : z x = 0) (s s') :
    d.play a s p x = d.play a s' p x := by
  simp only [play, socket, through, h.qwall _ _ hx,
    (h.makePlump.cushion _ _).y_wall hx, (h.makePlump.cushion _ _).lens_wall hx]

theorem call_close {s x} (k : d.Call s x) (a) :
    d.booth.Close d.ret ((d.fleet.pen a).q s x) :=
  let ⟨_, hi, w⟩ := k
  (h.makePlump.cushion a s).listen hi w

variable {x : KV 4} (hx : x ∈ d.parlor)
include hx

theorem call_ray {s} (k : d.Call s x) (a) :
    Porch.Ray d.booth d.g (d.fleet.pen a) s x :=
  h.ground.report.ray (h.parlor_dom hx) (h.call_close k a)

theorem call_cross (k : d.Call true x) (l : d.Call false x) (a b) :
    Porch.Cross d.g (d.fleet.pen a) (d.fleet.pen b) x :=
  h.ground.report.cross (h.parlor_dom hx) (h.call_close k a) (h.call_close l b)

variable (a : Tilt) (s : Bool)

theorem hol_soc : HolAt (d.socket a s) x :=
  (h.socket_star a s).fringe.holAt lounge_cozy hx

theorem hol_play (p) : HolAt (d.play a s p) x :=
  (h.hol_soc hx a s).linear (latch p.paper)

theorem pin_row (R) :
    d.pin a s x R = row (fun x => latch R (d.socket a s x)) x :=
  funext fun _ => ((h.hol_soc hx a s).difZ_linear (latch R) _).symm

theorem row_play (p) : row (d.play a s p) x = d.pin a s x p.paper :=
  (h.pin_row hx a s p.paper).symm

/-! ### The diffraction calculation -/

theorem tiltRow_eq (v) :
    d.tiltRow a s x v = row (fun x => v ⬝ᵥ (d.fleet.pen a).y s x) x := by
  simp only [tiltRow, h.pin_row hx, latch_partit, zero_mul, zero_add, socket]

theorem tiltRow_sum (v) :
    d.tiltRow a s x v = ∑ i, v i • row (fun x => (d.fleet.pen a).y s x i) x := by
  let f := h.hol_soc hx a s
  funext j
  change latch (partit 0 v) _ = _
  rw [latch_partit, zero_mul, zero_add, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = v i * difZ (fun x => (d.socket a s x).2.1 i) x _
  rw [f.snd.fst.difZ_apply, f.snd.difZ_fst, f.difZ_snd]

theorem tilt_square (v) :
    d.couple x (d.tiltRow a s x v) (d.tiltRow a s x v) =
      ∑ i, ∑ j, (v i * v j) * transverse d.g (d.fleet.pen a) s x i j := by
  rw [h.tiltRow_sum hx]
  rw [map_sum (d.couple x), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul (d.couple x), LinearMap.smul_apply, map_smul, smul_smul]
  rfl

variable {a s} (k : d.booth.Close d.ret ((d.fleet.pen a).q s x))
include k

theorem pin_lead :
    d.pin a s x (partit 1 0) = d.noteD a s x := by
  simp only [h.pin_row hx, latch_partit, one_mul, zero_dotProduct, add_zero]
  exact h.dU a s k

theorem ray_pin (R) :
    d.couple x (d.noteD a s x) (d.pin a s x R) =
      ∑ i, ∑ j, R.2.2 i j * (-1/2 * transverse d.g (d.fleet.pen a) s x i j) := by
  have f := h.hol_soc hx a s
  have g := h.ground.report.ray (h.parlor_dom hx) k
  let v := (d.fleet.pen a).ray d.g s x
  have e : difZ (d.socket a s) x v =
      (0, 0, (-1/2 : K) • transverse d.g (d.fleet.pen a) s x) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← f.difZ_fst, ← row_dot f.fst]
      change row (d.through _ s) _ ⬝ᵥ v = 0
      rw [h.dU a s k]
      exact g.null
    · rw [← f.difZ_snd, ← f.snd.difZ_fst]; exact g.y
    · rw [← f.difZ_snd, ← f.snd.difZ_snd]; exact h.ruling a s hx k
  rw [h.couple_comm, h.pin_row hx, couple, duo_apply,
    row_dot (f.linear _), f.difZ_linear]
  change latch R (difZ _ _ v) = _
  rw [e, latch_apply, mul_zero, dotProduct_zero, zero_add, zero_add]
  rfl

theorem null_note : d.couple x (d.noteD a s x) (d.noteD a s x) = 0 :=
  (h.ground.report.ray (h.parlor_dom hx) k).null

theorem ray_tilt (v) : d.couple x (d.noteD a s x) (d.tiltRow a s x v) = 0 := by
  rw [tiltRow, h.ray_pin hx k]
  simp [partit]

variable {p : Packet} (f : p.Focused)
include f

theorem ray_tail :
    p.t * d.couple x (d.noteD a s x) (d.pin a s x p.R) =
      -1/2 * d.couple x (d.tiltRow a s x p.v) (d.tiltRow a s x p.v) := by
  simp only [h.ray_pin hx k, h.tilt_square hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [← mul_assoc, f.lens, mul_left_comm _ (-1/2)]

omit k f hx h in
private theorem quad {g u w v t}
    (s : ∀ x y, duo g x y = duo g y x)
    (e : duo g u u = 0)
    (f : duo g u v = 0)
    (k : t * duo g u w = -1/2 * duo g v v) :
    let x := u + (v + t • w)
    duo g x x = t * (2 * duo g v w + t * duo g w w) := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    s w v, s w u, s v u, e, f]
  karith [k]

theorem square_θ :
    d.couple x (d.θ a s p x) (d.θ a s p x) = p.t * d.err a s p x :=
  quad (h.couple_comm x) (h.null_note hx k) (h.ray_tilt hx k p.v) (h.ray_tail hx k f)

theorem θ_row : d.θ a s p x = p.t • row (d.play a s p) x := by
  rw [h.row_play hx, ← map_smul, f.scale, map_add, h.pin_lead hx k, map_add, map_smul]
  rfl

theorem square_row :
    p.t * d.couple x (row (d.play a s p) x) (row (d.play a s p) x) = d.err a s p x := by
  have e := h.square_θ hx k f
  simp only [h.θ_row hx k f, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  exact mul_left_cancel₀ f.nonzero e

/-! The result in radians. -/

theorem θ_covector : d.θ a s p x = p.μ • waveK (d.play a s p) x := by
  change _ = p.μ • τ • row _ x
  rw [smul_smul, Packet.μ, div_mul_cancel₀ _ exact_τ.ne_zero]
  exact h.θ_row hx k f

theorem δ_covector :
    d.δ a s p x =
      p.μ * d.couple x (waveK (d.play a s p) x) (waveK (d.play a s p) x) := by
  change _ = p.μ * d.couple x (τ • row _ x) (τ • row _ x)
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, δ,
    ← h.square_row hx k f, Packet.μ]
  field_simp [exact_τ.ne_zero]

end Day.Sound

/-! ## Prices of the symbol extensions -/

namespace Day.Sound

variable {d : Day} (h : d.Sound) (a : Tilt) (s : Bool)
include h

theorem pin_fringe {R : I → Script} {r} (f : Fringe P r R) :
    Fringe (P.prod d.lounge.pad) r (fun z => d.pin a s z.2 (R z.1)) := by
  have v := velvet (Subset.refl _) (h.socket_star a s) lounge_cozy
  exact .pi fun i =>
    (fringe_latch f.left (v.slope _ (oneKV i)).right).mono (add_zero _).ge

theorem tilt_fringe {v : I → KV 3} {r} (f : Fringe P r v) :
    Fringe (P.prod d.lounge.pad) r (fun z => d.tiltRow a s z.2 (v z.1)) :=
  h.pin_fringe a s (.pair .zero (.pair f .zero))

theorem note_fringe : Fringe d.lounge.pad 0 (d.noteD a s) :=
  (h.dqStar a s).fringe

variable {p : I → Packet} {m gain} (k : Shine P p m gain)
include k

theorem θ_near :
    Fringe (P.prod d.lounge.pad) gain (fun z => d.θ a s (p z.1) z.2 - d.noteD a s z.2) := by
  simp only [θ, add_sub_cancel_left]
  exact .add ((h.tilt_fringe a s k.v).mono (by rarith [k.money]))
    ((k.t.left.smul (h.pin_fringe a s k.R)).mono (by rarith [k.money]))

theorem err_fringe : Fringe (P.prod d.lounge.pad) gain (fun z => d.err a s (p z.1) z.2) := by
  have r := h.pin_fringe a s k.R
  have ri := h.invStar.fringe.right.mulVec r
  exact .add (((Fringe.const (.ofNat 2)).mul ((h.tilt_fringe a s k.v).dot ri)).mono (by rarith))
    ((k.t.left.mul (r.dot ri)).mono (by rarith))

end Day.Sound

namespace Bell.Voice

variable {p : I → Packet} (k : Voice P live p)
include k

theorem μ : Fringe P 0.09 (fun i => (p i).μ) := by
  simp only [Packet.μ, div_eq_mul_inv]
  obtain ⟨_, _, g⟩ := k.shine
  exact (g.t.mul (.const exact_τ.inv.price)).mono (by rarith [g.spread])

variable {d : Day} (h : d.Sound) (a : Tilt) (s : Bool)
include h

theorem δ : Fringe (P.prod d.lounge.pad) 0.010 (fun z => d.δ a s (p z.1) z.2) :=
  let ⟨_, _, g⟩ := k.shine
  ((Fringe.const exact_τ.price).mul (h.err_fringe a s g)).mono
    (by rw [zero_add]; exact le_trans (by norm_num) g.gain_le)

theorem near : Fringe (P.prod d.lounge.pad) 0.03 (fun z => d.θ a s (p z.1) z.2 - d.noteD a s z.2) :=
  let ⟨_, _, g⟩ := k.shine
  (h.θ_near a s g).mono g.gain_le

theorem θ : Fringe (P.prod d.lounge.pad) 0 (fun z => d.θ a s (p z.1) z.2) := by
  simpa only [sub_add_cancel] using
    ((k.near h a s).mono (by norm_num : (0:ℝ) ≤ 0.03)).add (h.note_fringe a s).right

end Bell.Voice

namespace Day.Sound

theorem note_center {d : Day} (h : d.Sound) (a s) {x} (hx : x ∈ d.parlor) :
    Price 0.03 (d.noteD a s x - d.noteD .flat s x) := by
  let q (a) := (d.fleet.pen a).q s
  have k : Fringe d.lounge.pad 1.8 (fun x => q a x - q .flat x) :=
    (((h.QLight a s).apply 0).sub ((h.QLight .flat s).apply 0)).fringe
      fun x _ => ((h.fleet.near a).Q s x).apply 0
  have f (t) : HolAt (q t) x := (h.QHol t s x).apply 0
  intro i
  have p := (k.diff lounge_cozy (oneKV i)).price hx
  rw [(f a).difZ_sub (f .flat)] at p
  exact p.mono (by change 0.03 ≤ 1.8 - σG; norm_num)

end Day.Sound

end

/-!
# Pure and mixed packet tests

Transport for a single packet, nonresonance between the two legs,
and choice of a gauge transverse to the wave phase.
-/

section

open ZoomCalc Bell Set AxK Mono
open scoped FastAdd FastOrder Matrix

variable [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {live : Set I}

namespace Bell

variable {X X₀ : Type} [Arcs X] [Reps X X₀]

abbrev sector (D : Desk I X) := (D.P.prod D.M.pad).cut D.W

variable {D : Desk I X}

theorem sector_fst : (sector D).Map D.P Prod.fst := (Pad.Map.of_le Pad.cut_le).fst

theorem sector_snd : (sector D).Map D.M.pad Prod.snd := (Pad.Map.of_le Pad.cut_le).snd

theorem reciprocate [ArcTheory] {p q} {f : I → X → K} (hq : q ≤ 0)
    (k : Fringe (sector D) p (fun z => f z.1 z.2))
    (e : ∀ z ∈ (sector D).s, ExactPrice 0 (f z.1 z.2)) :
    Reciprocal D q f :=
  ⟨fun i hi x hx w => (e (i, x) ⟨⟨hi, hx⟩, w⟩).ne_zero,
    ((k.reprice (fun z hz => (e z hz).price)).inv
      (fun z hz => (e z hz).low)).mono (by rwa [neg_zero])⟩

theorem exact_near {u v : K} {r} (h : ExactPrice 0 u) (k : Price r (v-u)) (hr : 0 < r) :
    ExactPrice 0 v := by simpa only [add_sub_cancel] using (h.add (k.high hr))

theorem exact_near_dot {u v w : KV 4} {r} (h : ExactPrice 0 (u ⬝ᵥ v))
    (k : Price r (w-u)) (g : Price 0 v) (hr : 0 < r) :
    ExactPrice 0 (w ⬝ᵥ v) :=
  exact_near h (by rw [← sub_dotProduct]; exact price_dot k g) (by rwa [add_zero])

end Bell

namespace Day

structure Venue (P : Pad I) (live : Set I)
    {X X₀ : Type} [Reps X X₀] [Arcs X] (D : Desk I X) : Prop where
  map : (sector D).Map P Prod.fst
  reg : D.Reg ⊆ live

theorem Venue.of_le {X X₀ : Type} [Reps X X₀] [Arcs X] {D : Desk I X}
    (m : D.P ≤ P) (k : D.Reg ⊆ live) : Venue P live D :=
  ⟨(Pad.Map.of_le m).comp sector_fst, k⟩

structure Session (d : Day) (P : Pad I) (live : Set I)
    (D : Desk I (KV 4)) : Prop extends Venue P live D where
  sound : d.Sound
  le : D.M ≤ d.soloIce

def Audition (d : Day) (D : Desk I (KV 4)) (s : Bool) :=
  ∀ z ∈ (sector D).s, d.Call s z.2

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

namespace Session

variable {D : Desk I (KV 4)} {d : Day} (e : d.Session P live D)
include e

theorem right : (sector D).Map d.lounge.pad Prod.snd :=
  (Pad.Map.of_le (Mesh.pad_mono (e.le.trans (Mesh.disc_mono le_rfl e.sound.parlor_ice)))).comp
    sector_snd

theorem inv : Fringe (sector D) 0 (fun z => d.soloG z.2) :=
  e.sound.parlor_skin.inv.comp e.right

theorem pair : (sector D).Map (P.prod d.lounge.pad) (fun z => z) :=
  e.map.pair e.right

variable {p : I → Packet} (v : Voice P live p)
include v

theorem μ_fringe : Fringe (sector D) 0.09 (fun z => (p z.1).μ) :=
  v.μ.comp e.map

variable (a : Tilt) (s : Bool)

theorem theta : Fringe (sector D) 0 (fun z => d.θ a s (p z.1) z.2) :=
  (v.θ e.sound a s).comp e.pair

theorem delta : Fringe (sector D) 0.010 (fun z => d.δ a s (p z.1) z.2) :=
  (v.δ e.sound a s).comp e.pair

theorem leading :
    D.On (fun i x => Price 0.010 (d.θ a s (p i) x - (d.fleet.pen a).dq s x)) :=
  fun i hi x hx w =>
    ((v.near e.sound a s).price (e.pair.maps (x := (i, x)) ⟨⟨hi, hx⟩, w⟩)).mono (by norm_num)

theorem near {z} (hz : z ∈ (sector D).s) :
    Price 0.03 (d.θ a s (p z.1) z.2 - d.noteD .flat s z.2) := by
  simpa only [sub_add_sub_cancel] using
    ((v.near e.sound a s).price (e.pair.maps hz)).add
      (e.sound.note_center a s (e.right.maps hz))

theorem slope {z} (hz : z ∈ (sector D).s) (j) :
    Price (-3*σG) (difZ (d.θ a s (p z.1)) z.2 (Pi.single j 1)) :=
  ((((v.θ e.sound a s).fixLeft (e.map.maps hz)).diff Sound.lounge_cozy
    (oneKV j)).price (e.right.maps hz)).mono (by change _ ≤ 0 - σG; rarith)

variable {s} (k : d.Audition D s)
include k

theorem single :
    Mono.Pure D (fun _ => d.soloG) (fun i => d.play a s (p i)) (fun i => (p i).μ)
      (fun i => d.θ a s (p i)) (fun i => d.δ a s (p i)) where
  scale := e.μ_fringe v
  valid i hi x hx w :=
    have z : (i, x) ∈ (sector D).s := ⟨⟨hi.1, hx⟩, w⟩
    ⟨(v.focused (e.map.maps z) (e.reg hi)).μ_ne,
      e.sound.hol_play (e.right.maps z) a s _⟩
  theta := (e.theta v a s).mono (by norm_num)
  covector i hi x hx w :=
    have z : (i, x) ∈ (sector D).s := ⟨⟨hi.1, hx⟩, w⟩
    e.sound.θ_covector (e.right.maps z) (e.sound.call_close (k _ z) a)
      (v.focused (e.map.maps z) (e.reg hi))
  delta := e.delta v a s
  square := by
    intro i hi x hx w
    have z : (i, x) ∈ (sector D).s := ⟨⟨hi.1, hx⟩, w⟩
    rw [mul_one]
    exact e.sound.δ_covector (e.right.maps z) (e.sound.call_close (k _ z) a)
      (v.focused (e.map.maps z) (e.reg hi))

theorem transverse {z} (hz : z ∈ (sector D).s) :
    ExactPrice 0 (d.θ a s (p z.1) z.2 ⬝ᵥ d.booth.T z.2) :=
  exact_near_dot (e.sound.call_ray (e.right.maps hz) (k z hz) .flat).T
    (e.near v a s hz) (e.sound.parlor_skin.T.price (e.right.maps hz)) (by norm_num)

theorem slice :
    Slice D (fun i => d.θ a s (p i)) (fun _ => d.booth.T) :=
  let t := e.sound.parlor_skin.T.comp e.right
  ⟨t.mono (by rarith), reciprocate (by norm_num) ((e.theta v a s).dot t)
    (fun _ hz => e.transverse v a k hz)⟩

theorem cross :
    Reciprocal D 0 (fun i x => dr x ⬝ᵥ d.soloG x *ᵥ d.θ a s (p i) x) := by
  have b := e.sound.drStar.fringe.comp e.right
  apply reciprocate le_rfl (b.dot (e.inv.mulVec (e.theta v a s)))
  intro z hz
  have u := price_dot (b.price hz) ((e.inv.price hz).mulVec (e.near v a s hz))
  rw [Matrix.mulVec_sub, dotProduct_sub] at u
  exact exact_near (e.sound.call_ray (e.right.maps hz) (k z hz) .flat).speed u (by norm_num)

omit k in
theorem bounce (g : ∀ s, d.Audition D s) :
    Bounce D (fun _ => d.soloG) (fun s i => d.play a s (p i)) (fun i => (p i).μ)
      (fun s i => d.θ a s (p i)) (fun s i => d.δ a s (p i)) where
  pure s := e.single v a (g s)
  size s i hi x hx w := (e.theta v a s).price (x := (i, x)) ⟨⟨hi, hx⟩, w⟩
  slope s j i hi x hx w := e.slope v a s (z := (i, x)) ⟨⟨hi, hx⟩, w⟩ j
  cross s := e.cross v a (g s)
  meet i _ _ _ _ k := e.sound.play_meet (p i) a k true false
  gap := by
    have b := e.sound.drStar.fringe.comp e.right
    apply reciprocate le_rfl (b.dot ((e.theta v a true).sub (e.theta v a false)))
    intro z hz
    have u := price_dot (b.price hz) ((e.near v a true hz).sub (e.near v a false hz))
    rw [sub_sub_sub_comm, dotProduct_sub] at u
    exact exact_near (e.sound.call_cross (e.right.maps hz)
      (g true z hz) (g false z hz) .flat .flat).jump u (by norm_num)

end Session

/-! ## Mixed modes -/

def pairθ (d : Day) (a : Tilt) (s : Bool) (p q : Packet) (r : K) (x) :=
  d.θ a s p x + r • d.θ a (!s) q x

def pairΔ (d : Day) (a : Tilt) (s : Bool) (p q : Packet) (x) :=
  2 * d.couple x (d.θ a s p x) (d.θ a (!s) q x) +
  (q.μ * d.δ a s p x + p.μ * d.δ a (!s) q x)

end Day

namespace Bell

/-- Relative frequency, also through vanishing inverse frequency. -/
structure Ratio (P : Pad I) (live : Set I) (p q : I → Packet) (r : I → K) : Prop where
  fringe : Fringe P (-0.005) r
  mul {i} : i ∈ P.s → i ∈ live → r i * (q i).t = (p i).t

theorem waveK_add [ArcTheory] {f g : KV 4 → K} {x} (h : HolAt f x) (k : HolAt g x) :
    waveK (fun x => f x + g x) x = waveK f x + waveK g x := by
  funext i
  simp only [waveK, h.difZ_add k, Pi.smul_apply, Pi.add_apply, smul_add]

theorem couple_exact (g : KMat 4 4) (p : Price 0 g)
    {u v w z} (e : ExactPrice 0 (duo g u v)) (a : Price 0 v) (b : Price 0 w)
    (c : Price 0.03 (w-u)) (d : Price 0.03 (z-v)) :
    ExactPrice 0 (duo g w z) := by
  have k := exact_near_dot e c ((p.mulVec a).mono (by norm_num)) (by norm_num)
  have t := price_dot b (p.mulVec d)
  rw [Matrix.mulVec_sub, dotProduct_sub] at t
  exact exact_near k t (by norm_num)

theorem exact_two : ExactPrice 0 (2 : K) := exact_pos (.ofNat 2) (by norm_num)

/-- Algebraic part of the mixed square test. -/
theorem square_add {g : KMat 4 4} (s : ∀ u v, duo g u v = duo g v u) (μ ρ u v) :
    2 * duo g (μ • u) (ρ • v) +
      (ρ * (μ * duo g u u) + μ * (ρ * duo g v v)) =
    μ * ρ * duo g (u+v) (u+v) := by
  simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, s v u]
  ring

end Bell

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

namespace Day.Session

variable {D : Desk I (KV 4)} {d : Day} (e : d.Session P live D)
include e

theorem crossing {s} (k : d.Audition D s) (l : d.Audition D (!s)) {z}
    (hz : z ∈ (sector D).s) :
    ExactPrice 0 (d.couple z.2 (d.noteD .flat s z.2) (d.noteD .flat (!s) z.2)) := by
  cases s with
  | true => exact (e.sound.call_cross (e.right.maps hz) (k z hz) (l z hz) .flat .flat).inner
  | false =>
    rw [e.sound.couple_comm]
    exact (e.sound.call_cross (e.right.maps hz) (l z hz) (k z hz) .flat .flat).inner

variable {p q : I → Packet} (v : Voice P live p) (w : Voice P live q)
  (a : Tilt)
include v w

theorem Δ_exact {s} (k : d.Audition D s) (l : d.Audition D (!s)) {z}
    (hz : z ∈ (sector D).s) : ExactPrice 0 (d.pairΔ a s (p z.1) (q z.1) z.2) := by
  have u := couple_exact _ (e.inv.price hz) (e.crossing k l hz)
    ((e.sound.note_fringe _ _).price (e.right.maps hz))
    ((e.theta v a s).price hz) (e.near v a s hz) (e.near w a _ hz)
  have f := exact_two.mul u
  rw [zero_add] at f
  exact f.add
    ((((e.μ_fringe w).price hz).mul ((e.delta v a s).price hz) |>.add
      (((e.μ_fringe v).price hz).mul ((e.delta w a _).price hz))).high (by norm_num))

theorem Δ_fringe (s) :
    Fringe (sector D) (-0.005) (fun z => d.pairΔ a s (p z.1) (q z.1) z.2) :=
  .add (((Fringe.const (.ofNat 2)).mul
    ((e.theta v a s).dot (e.inv.mulVec (e.theta w a _)))).mono (by norm_num))
    ((((e.μ_fringe w).mul (e.delta v a s)).add
      ((e.μ_fringe v).mul (e.delta w a _))).mono (by norm_num))

variable {r : I → K} (R : Ratio P live p q r)
include R

theorem pair_fringe (s) :
    Fringe (sector D) (-0.005) (fun z => d.pairθ a s (p z.1) (q z.1) (r z.1) z.2) :=
  .add ((e.theta v a s).mono (by norm_num))
    (((R.fringe.comp e.map).smul (e.theta w a _)).mono (by norm_num))

theorem mixed {s} (k : d.Audition D s) (l : d.Audition D (!s)) :
    Mixed D (fun _ => d.soloG)
      (fun i x => d.play a s (p i) x + d.play a (!s) (q i) x)
      (fun i => (p i).μ)
      (fun i => d.pairθ a s (p i) (q i) (r i))
      (fun i => (q i).μ)
      (fun i => d.pairΔ a s (p i) (q i)) := by
  let f := e.single v a k
  let g := e.single w a l
  refine {
    scale := f.scale
    valid := fun i hi x hx b => ⟨(f.valid i hi x hx b).1,
      (f.valid i hi x hx b).2.add (g.valid i hi x hx b).2⟩
    theta := e.pair_fringe v w a R s
    covector := ?_
    spacing := g.scale
    delta := e.Δ_fringe v w a s
    inverse := reciprocate (by norm_num) (e.Δ_fringe v w a s)
      (fun _ hz => e.Δ_exact v w a k l hz)
    valid_spacing := fun i hi x hx b => (g.valid i hi x hx b).1
    square := ?_
  }
  · intro i hi x hx b
    have hz : (i, x) ∈ (sector D).s := ⟨⟨hi.1, hx⟩, b⟩
    have mul : r i * (q i).μ = (p i).μ := by
      rw [Packet.μ, ← mul_div_assoc, R.mul (i := i) (e.map.maps hz) (e.reg hi)]
      rfl
    rw [pairθ, f.covector i hi x hx b, g.covector i hi x hx b, smul_smul, mul,
      waveK_add (f.valid i hi x hx b).2 (g.valid i hi x hx b).2, smul_add]
  · intro i hi x hx b
    have m := f.square i hi x hx b
    have n := g.square i hi x hx b
    dsimp only at m n ⊢
    rw [pairΔ, f.covector i hi x hx b, g.covector i hi x hx b,
      m, n, mul_one, mul_one,
      waveK_add (f.valid i hi x hx b).2 (g.valid i hi x hx b).2]
    exact square_add (e.sound.couple_comm x) _ _ _ _

theorem slice_lower {s} (k : d.Audition D s)
    (l : ∀ i ∈ P.s, High 0 (r i)) :
    Slice D (fun i => d.pairθ a s (p i) (q i) (r i)) (fun _ => d.booth.T) := by
  let t := e.sound.parlor_skin.T.comp e.right
  refine ⟨t.mono (by rarith), reciprocate (by norm_num)
    ((e.pair_fringe v w a R s).dot t) ?_⟩
  intro z hz
  obtain ⟨_, u, j⟩ := l _ (e.map.maps hz)
  rw [pairθ, add_dotProduct]
  exact (e.transverse v a k hz).add
    ((price_dot (j.smul ((e.theta w a _).price hz)) (t.price hz)).high (by simpa))

/-- On a tie, we privilege the plus leg and use a different gauge,
a ray of the minus pencil. -/
theorem slice_ray (k : ∀ s, d.Audition D s) :
    Slice D (fun i => d.pairθ a true (p i) (q i) (r i))
      (fun _ => d.pencil.ray d.g false) := by
  let t : Fringe (sector D) 0 (fun z => d.pencil.ray d.g false z.2) :=
    (e.sound.parlor_skin.texture .flat false).k.comp e.right
  refine ⟨t.mono (by rarith), reciprocate (by norm_num)
    ((e.pair_fringe v w a R true).dot t) ?_⟩
  intro z hz
  rw [pairθ, add_dotProduct, smul_dotProduct]
  have f : ExactPrice 0 (d.noteD .flat true z.2 ⬝ᵥ d.pencil.ray d.g false z.2) :=
    e.crossing (k true) (k _) hz
  have g : d.noteD .flat false z.2 ⬝ᵥ d.pencil.ray d.g false z.2 = 0 :=
    (e.sound.call_ray (e.right.maps hz) (k false z hz) .flat).null
  have h := price_dot (e.near w a false hz) (t.price hz)
  rw [sub_dotProduct, g, sub_zero] at h
  exact (exact_near_dot f (e.near v a true hz) (t.price hz) (by norm_num)).add
    (((R.fringe.price (e.map.maps hz)).smul h).high (by norm_num))

end Day.Session

end

/-!
# Packet test for optical transport

Along optical trajectories on the band, the two carrier coordinates
both have velocity near `m`. Thus to combine two packets we ask that
the carrier frequencies have a sum separated from zero.
-/

section

open ZoomCalc Bell Set AxK Mono
open scoped FastAdd FastOrder Matrix

variable [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {live : Set I}

namespace Day

/-- Background kinematics for the day. -/
structure Broadcast (d : Day) : Prop where
  sound : d.Sound
  velocity : Fringe d.soloReel.pad 0 d.soloV
  flight {x} : x ∈ d.booth.Reel d.ret →
    Porch.Flight x (d.g (d.booth.seat x)) (gradTS d.seed.a x) (d.soloV x)
  safe {x} : x ∈ d.booth.Reel d.ret →
    Porch.Safe d.booth.toTicks x (d.g (d.booth.seat x)) (gradTS d.seed.a x)

def tangent (d : Day) (x) := difZ d.booth.seat x (d.soloV x)

/-- Scale out m from tangent velocity. -/
def dial (d : Day) (a : Tilt) (s : Bool) (p : Packet) (x) :=
  d.θ a s p (d.booth.seat x) ⬝ᵥ (d.booth.m⁻¹ • d.tangent x)

end Day

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h

theorem cozy_reel : d.soloReel.Cozy :=
  h.bell_plain.cozy (abs_le.mpr h.mem_parlor_ret) (by positivity)

theorem light_seat : Tor.Light d.soloReel.pad σG d.booth.seat :=
  h.bell_plain.seat_light (abs_le.mpr h.mem_parlor_ret) (by positivity)

theorem seat_parlor : d.soloReel.pad.Map d.lounge.pad d.booth.seat :=
  h.light_seat.map (fun _ hx => h.parlor_ice (Booth.reel_ice hx))

theorem seat_hol {x} (hx : x ∈ d.soloReel.s) : Hol d.booth.seat (disc σG x) :=
  fun _ a m => h.light_seat.arc (h.cozy_reel.path hx a m)

theorem seat_HolAt {x} (hx : x ∈ d.soloReel.s) : HolAt d.booth.seat x := ⟨_, h.seat_hol hx⟩

theorem bell_m : ExactPrice 0 d.booth.m := by
  refine ⟨h.bell_plain.price_m, ?_⟩
  simpa using h.ground.frugal.m.inv (inv_ne_zero h.ground.ticks.m_pos.ne')

theorem bell_slack : ExactPrice 0 d.booth.slack := by
  refine ⟨Price.one.of_le h.ground.ticks.slack_pos.le (h.ground.ticks.slack_le.trans (by norm_num)), ?_⟩
  simpa using h.ground.frugal.slack.inv (inv_ne_zero h.ground.ticks.slack_pos.ne')

end Day.Sound

namespace Day.Broadcast

variable {d : Day} (h : d.Broadcast)
include h

theorem tangent_fringe : Fringe d.soloReel.pad 0 d.tangent := by
  let f := h.sound.light_seat
  have k := Fringe.diff_of_mesh (p := σG)
    (f := fun x y => d.booth.seat y - d.booth.seat x)
    h.sound.cozy_reel .id h.velocity
    (fun _ hx => (h.sound.seat_hol hx).sub (.const _))
    (fun _ m a => {
      lift := (f.comp m).lift.sub f.lift
      arc := fun hg => ((f.comp m).arc hg).sub (f.arc hg)
      price := fun hx => (mem_disc.mp
        (hood_of_map h.sound.cozy_reel h.sound.seat_parlor _ hx (a _ hx))).price
    })
  refine (k.mono (by change 0 ≤ σG + 0 - σG; simp)).congr (fun x hx => ?_)
  dsimp only [tangent]
  rw [(h.sound.seat_HolAt hx).difZ_sub (.const _), difZ_const, sub_zero]

variable {p : I → Packet} (v : Voice P live p) (a : Tilt) (s : Bool)
include v

theorem dial_fringe :
    Fringe (P.prod d.soloReel.pad) 0 (fun z => d.dial a s (p z.1) z.2) :=
  (((v.θ h.sound a s).comp (Pad.Map.id.fst.pair (h.sound.seat_parlor.comp Pad.Map.id.snd))).dot
    (((Fringe.const h.sound.ground.frugal.m).smul h.tangent_fringe).right)).mono (by norm_num)

theorem dial_near {i} (hi : i ∈ P.s) {x} (hx : x ∈ d.soloReel.s)
    (k : d.Call s (d.booth.seat x)) :
    |d.dial a s (p i) x - 1| ≤ 2*d.booth.slack^4 := by
  have hp := h.sound.seat_parlor.maps hx
  have j := (h.safe hx).kick (h.flight hx) (h.sound.call_ray hp k a).near
  have f := price_dot
    ((v.near h.sound a s).price (x := (i, d.booth.seat x)) ⟨hi, hp⟩)
    ((h.safe hx).seat (h.flight hx))
  rw [sub_dotProduct] at f
  have b := abs_le.mp j
  have c := (f.high (by norm_num)).abs_lt (h.sound.bell_slack.pow 4).low
  rw [abs_of_pos (pow_pos h.sound.ground.ticks.slack_pos _), abs_lt] at c
  unfold dial tangent
  simp only [noteD] at c
  exact abs_le.mpr ⟨by karith [c.1, b.1], by karith [c.2, b.2]⟩

end Day.Broadcast

namespace Bell

theorem near_exact {u : K} (f : Price 0 u) (h : |u - 1| ≤ 1/2) : ExactPrice 0 u := by
  have j : Low 0 (1/2 : K) := by simpa using exact_two.inv.low
  exact ⟨f, j.of_abs_le (by
    rw [abs_of_pos (by norm_num : (0:K) < 1/2)]
    karith [(abs_le.mp h).1, le_abs_self u])⟩

theorem mix_near {s a b x y : K} (ps : 0 < s)
    (h : a + b = 1) (k : s * (|a| + |b|) ≤ 1)
    (f : |x-1| ≤ 2*s^4) (g : |y-1| ≤ 2*s^4) :
    |a*x + b*y - 1| ≤ 2*s^3 := by
  rw [show a*x + b*y - 1 = a*(x-1) + b*(y-1) by karith [h]]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  karith [abs_nonneg a * f, abs_nonneg b * g, k * pow_pos ps 3]

end Bell

namespace Day

variable (d : Day)

/-- Optical symbol/m, near one. -/
structure Tuned (D : Desk I (TS K)) (φ : I → TS K → K)
    (μ : I → K) (f : I → TS K → K) (r : K) : Prop extends Tone D φ μ where
  symbol : D.Has 0 f
  near : D.On (fun i x => |f i x - 1| ≤ r)
  equation : D.Live (fun i x =>
    d.booth.m * f i x = μ i * τ * difZ (φ i) x (d.soloV x))

structure SetUp (P : Pad I) (live : Set I) (D : Desk I (TS K)) : Prop
    extends Venue P live D where
  ok : d.Broadcast
  le : D.M ≤ d.soloReel

def Hears (D : Desk I (TS K)) (s : Bool) :=
  ∀ z ∈ (sector D).s, d.Call s (d.booth.seat z.2)

namespace SetUp

variable {d} {D : Desk I (TS K)} (e : d.SetUp P live D)
include e

theorem right : (sector D).Map d.soloReel.pad Prod.snd :=
  (Pad.Map.of_le (Mesh.pad_mono e.le)).comp sector_snd

theorem optical {φ μ f r} (k : d.Tuned D φ μ f r) (g : r ≤ 1/2) :
    ∃ δ, Optical D (fun _ => d.soloV) φ μ δ := by
  have h := e.ok.sound.bell_m
  have t := (Fringe.const h.price).mul k.symbol
  refine ⟨_, {
    toTone := k.toTone
    velocity := (e.ok.velocity.comp e.right).mono (by rarith)
    exact_symbol := k.equation
    symbol := t.mono (by norm_num)
    inverse := reciprocate (by norm_num) t ?_
  }⟩
  intro z hz
  simpa only [zero_add, Function.uncurry] using h.mul (near_exact (k.symbol.price hz)
    ((k.near z.1 hz.1.1 z.2 hz.1.2 hz.2).trans g))

theorem tune {p : I → Packet} (v : Voice P live p) (a : Tilt) {s}
    (k : d.Hears D s) :
    d.Tuned D (fun i x => d.play a s (p i) (d.booth.seat x)) (fun i => (p i).μ)
      (fun i => d.dial a s (p i)) (2*d.booth.slack^4) where
  scale := v.μ.comp e.map
  valid i hi x hx g :=
    have z : (i, x) ∈ (sector D).s := ⟨⟨hi.1, hx⟩, g⟩
    have m := e.right.maps z
    have h := e.ok.sound
    ⟨(v.focused (e.map.maps z) (e.reg hi)).μ_ne,
      (h.hol_play (h.seat_parlor.maps m) a s (p i)).comp (h.seat_HolAt m)⟩
  symbol := (e.ok.dial_fringe v a s).comp (e.map.pair e.right)
  near i hi x hx g :=
    have z : (i, x) ∈ (sector D).s := ⟨⟨hi, hx⟩, g⟩
    e.ok.dial_near v a s (i := i) (x := x) (e.map.maps z) (e.right.maps z) (k (i, x) z)
  equation i hi x hx g := by
    have z : (i, x) ∈ (sector D).s := ⟨⟨hi.1, hx⟩, g⟩
    have m : x ∈ d.soloReel.s := e.right.maps z
    have h := e.ok.sound
    have c := h.seat_parlor.maps m
    have t := h.hol_play c a s (p i)
    have l := h.call_close (k (i, x) z) a
    have f := v.focused (i := i) (e.map.maps z) (e.reg hi)
    dsimp only
    rw [dial, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ h.bell_m.ne_zero,
      h.θ_row c l f, smul_dotProduct, smul_eq_mul, row_dot t, t.difZ_comp (h.seat_HolAt m),
      Packet.μ, div_mul_cancel₀ _ exact_τ.ne_zero]
    rfl

theorem solo {p : I → Packet} (v : Voice P live p) (a : Tilt) {s}
    (k : d.Hears D s) :
    ∃ δ, Optical D (fun _ => d.soloV)
      (fun i x => d.play a s (p i) (d.booth.seat x)) (fun i => (p i).μ) δ :=
  let t := e.ok.sound.ground.ticks
  e.optical (e.tune v a k)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.slack_pos.le t.slack_le 4)
      (by norm_num)).trans (by norm_num))

theorem mix {φ ψ μ ρ f g} (v : d.Tuned D φ μ f (2*d.booth.slack^4))
    (w : d.Tuned D ψ ρ g (2*d.booth.slack^4))
    {a b : I → K} (ha : Fringe P 0 a) (hb : Fringe P 0 b)
    (one : ∀ i ∈ P.s, a i + b i = 1)
    (bound : ∀ i ∈ P.s, d.booth.slack * (|a i| + |b i|) ≤ 1)
    (nonzero : ∀ i ∈ P.s, a i ≠ 0)
    (same : ∀ i ∈ P.s, a i * μ i = b i * ρ i) :
    ∃ ν δ, Optical D (fun _ => d.soloV) (fun i x => φ i x + ψ i x) ν δ := by
  let t := e.ok.sound.ground.ticks
  have small : 2*d.booth.slack^3 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.slack_pos.le t.slack_le 3)
      (by norm_num)).trans (by norm_num)
  have c := ha.comp e.map
  refine ⟨fun i => a i * μ i, e.optical (f := fun i x => a i * f i x + b i * g i x) {
    scale := (c.mul v.scale).mono (by norm_num)
    valid := fun i hi x hx k =>
      ⟨mul_ne_zero (nonzero i (e.map.maps (x := (i, x)) ⟨⟨hi.1, hx⟩, k⟩))
        (v.valid i hi x hx k).1,
        (v.valid i hi x hx k).2.add (w.valid i hi x hx k).2⟩
    symbol := ((c.mul v.symbol).add ((hb.comp e.map).mul w.symbol)).mono (by norm_num)
    near := ?_
    equation := ?_
  } small⟩
  · intro i hi x hx k
    have hj := e.map.maps (x := (i, x)) ⟨⟨hi, hx⟩, k⟩
    exact mix_near t.slack_pos (one i hj) (bound i hj)
      (v.near i hi x hx k) (w.near i hi x hx k)
  · intro i hi x hx k
    have hj := e.map.maps (x := (i, x)) ⟨⟨hi.1, hx⟩, k⟩
    rw [(v.valid i hi x hx k).2.difZ_add (w.valid i hi x hx k).2,
      mul_add, mul_left_comm _ (a i), mul_left_comm _ (b i),
      v.equation i hi x hx k, w.equation i hi x hx k]
    simp only [mul_add, ← mul_assoc, same i hj]

end SetUp

theorem SetUp.two {d : Day} {D : Desk I (TS K)}
    (e : d.SetUp P univ D)
    {p q : I → Packet} (v : Voice P univ p) (w : Voice P univ q)
    (t : Tilt) (k : ∀ s, d.Hears D s)
    (x : Discrete P (fun i => (p i).L))
    (y : Discrete P (fun i => (q i).L))
    (gap : ∀ i ∈ P.s,
      d.booth.slack * (|(p i).L| + |(q i).L|) ≤ |(p i).L + (q i).L|) :
    ∃ μ δ, Optical D (fun _ => d.soloV)
      (fun i z => d.play t true (p i) (d.booth.seat z) +
        d.play t false (q i) (d.booth.seat z)) μ δ := by
  let s i := (p i).L + (q i).L
  let a i := (p i).L / s i
  let b i := (q i).L / s i
  have pos := e.ok.sound.ground.ticks.slack_pos
  have n i (h : i ∈ P.s) : (p i).L ≠ 0 := inv_ne_zero (v.focused h trivial).nonzero
  have g i (h : i ∈ P.s) : 0 < |s i| :=
    (mul_pos pos (add_pos_of_pos_of_nonneg (abs_pos.mpr (n i h)) (abs_nonneg _))).trans_le
      (gap i h)
  have nz i (h : i ∈ P.s) : s i ≠ 0 := abs_pos.mp (g i h)
  have bound i (h : i ∈ P.s) : d.booth.slack * (|a i| + |b i|) ≤ 1 := by
    rw [abs_div, abs_div, ← add_div, ← mul_div_assoc, div_le_one (g i h)]
    exact gap i h
  have price i (h : i ∈ P.s) (u : K) (hu : |u| ≤ |a i| + |b i|) : Price 0 u := by
    apply e.ok.sound.ground.frugal.slack.of_abs_le
    rw [abs_of_pos (inv_pos.mpr pos), ← one_div, le_div_iff₀ pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hu pos.le).trans (bound i h)
  refine e.mix (e.tune v t (k true)) (e.tune w t (k false))
    (a := a) (b := b)
    ((x.div (x.add y) nz).fringe (fun i h => price i h _ (le_add_of_nonneg_right (abs_nonneg _))))
    ((y.div (x.add y) nz).fringe (fun i h => price i h _ (le_add_of_nonneg_left (abs_nonneg _))))
    (fun i h => by rw [← add_div, div_self (nz i h)])
    bound (fun i h => div_ne_zero (n i h) (nz i h)) ?_
  intro i h
  unfold a b Packet.μ Packet.L
  rw [div_mul_div_comm, div_mul_div_comm,
    inv_mul_cancel₀ (v.focused h trivial).nonzero,
    inv_mul_cancel₀ (w.focused h trivial).nonzero]

end Day

/-! ## Wrappers on a spike -/

namespace Day.Broadcast

variable {d : Day} (h : d.Broadcast) {j : I → K} (k : ∀ i ∈ P.s, IntK (j i))
  {p q : I → Packet} (v : Voice P live p) (w : Voice P live q) (a : Tilt)

include k

theorem audition {D : Desk I (KV 4)} (b : D.P ≤ P) {s}
    (y : D.On fun i => d.listening s (j i)) : d.Audition D s :=
  fun z hz => ⟨_, k z.1 (Pad.subset b hz.1.1), y z.1 hz.1.1 z.2 hz.1.2 hz.2⟩

include h v

theorem carol :
    d.Carol P live j a (fun s i => d.play a s (p i)) (fun i => (p i).μ) where
  solo {D} s b r m y :=
    let e : d.Session P live D := ⟨.of_le b r, h.sound, m⟩
    let t := audition k b y
    ⟨_, _, e.single v a t, e.slice v a t, e.leading v a s⟩
  bounce {D} b r m y :=
    let e : d.Session P live D := ⟨.of_le b r, h.sound, m⟩
    ⟨_, _, e.bounce v a (fun s => audition k b (y s))⟩
  optical {D} s b r m y :=
    let e : d.SetUp P live D := ⟨.of_le b r, h, m⟩
    e.solo v a (s := s) fun z hz => ⟨_, k z.1 (e.map.maps hz), y z.1 hz.1.1 z.2 hz.1.2 hz.2⟩

include w

theorem duet {r} (R : Ratio P live p q r) :
    d.Duet P live j (fun i x => d.play a true (p i) x + d.play a false (q i) x)
      (fun i => (p i).μ) (fun i => (q i).μ) :=
  fun {D} b t m y =>
    let e : d.Session P live D := ⟨.of_le b t, h.sound, m⟩
    let f (s) := audition k b (y s)
    ⟨_, _, e.mixed v w a R (f true) (f false), e.slice_ray v w a R f⟩

end Day.Broadcast

end

/-!
# The phases at individual labels

For current and pending labels we have global phases. They give
packets through the chord window.
-/

section

open ZoomCalc Bell Set AxK Mono
open scoped FastAdd FastOrder Matrix

variable [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {live : Set I}

namespace Bell

/-- Has no coefficient against the diffraction lens. -/
def Level (s : Script) := s.2.2 = 0

namespace Level

variable {s t : Script}

theorem zero : Level 0 := rfl

theorem partit (L b) : Level (Bell.partit L b) := rfl

theorem add (f : Level s) (g : Level t) : Level (s+t) :=
  show s.2.2 + t.2.2 = 0 from by rw [f, g, add_zero]

theorem smul (f : Level s) (c : K) : Level (c • s) :=
  show c • s.2.2 = 0 from by rw [f, smul_zero]

theorem bare (r m L b) : Level (Bell.bare r m L b) :=
  .add (.partit _ _) (.partit _ _)

theorem side (r m i) : Level (Bell.side r m i) := by
  unfold Bell.side
  split
  · exact (bare ..).smul _
  exact .zero

end Level

namespace Packet

variable (p : Packet) (x : K)

/-- Multiply all the frequencies by x. -/
def multiple : Packet :=
  ⟨x⁻¹ * p.t, p.v, x • p.R⟩

theorem multiple_L : (p.multiple x).L = x * p.L := by
  simp [L, multiple, mul_comm]

theorem multiple_paper : (p.multiple x).paper = x • p.paper := by
  rw [paper, multiple_L, paper, smul_add]
  simp [partit, multiple, Prod.smul_mk, smul_smul]

def both (o : Bool) := p.multiple (signed o 1)

theorem both_μ (o) : (p.both o).μ = signed o p.μ := by
  cases o <;> simp [μ, both, multiple, signed, neg_div]

def coda (s : Script) : Packet := ⟨p.t, p.v, p.R + s⟩

theorem coda_paper (s) : (p.coda s).paper = p.paper + s :=
  (add_assoc ..).symm

variable {p x}

theorem Focused.multiple (h : p.Focused) (n : x ≠ 0) : (p.multiple x).Focused where
  nonzero := mul_ne_zero (inv_ne_zero n) h.nonzero
  lens i j := by
    change x⁻¹ * p.t * (x * p.R.2.2 i j) = p.v i * p.v j
    rw [mul_mul_mul_comm, inv_mul_cancel₀ n, one_mul, h.lens]

theorem Focused.coda (h : p.Focused) {s} (k : Level s) : (p.coda s).Focused where
  nonzero := h.nonzero
  lens i j := by
    change p.t * (p.R.2.2 + s.2.2) i j = _
    rw [k, add_zero, h.lens]; rfl

/-- Packet at nonzero L, with additional lower order script z. -/
def launch (L : K) (b : KV 3) (z : Script) : Packet :=
  ⟨L⁻¹, L⁻¹ • b, z + curl L b⟩

theorem launch_L (L b z) : (launch L b z).L = L := inv_inv _

theorem launch_paper {L : K} (h : L ≠ 0) (b z) :
    (launch L b z).paper = partit L b + (z + curl L b) := by
  rw [paper, launch_L]
  simp [launch, smul_smul, mul_inv_cancel₀ h]

theorem launch_focused {L : K} (h : L ≠ 0) (b) {z} (k : Level z) :
    (launch L b z).Focused where
  nonzero := inv_ne_zero h
  lens i j := by
    unfold Level at k
    simp [launch, k, curl, div_eq_mul_inv]
    ring

end Packet

theorem sing_exact (o : Bool) : ExactPrice 0 (signed o 1) := by
  cases o
  · exact ExactPrice.one.neg
  exact .one

variable {p q : I → Packet} {m g} (h : Shine P p m g)
include h

theorem Shine.coda {z : I → Script} (f : Fringe P (-m) z) :
    Shine P (fun i => (p i).coda (z i)) m g :=
  ⟨h.money, h.gain_le, h.spread, h.t, h.v, h.R.add f⟩

theorem Shine.multiple [ArcTheory] {x} (f : Fringe P 0 x) (l : ∀ i ∈ P.s, Low 0 (x i)) :
    Shine P (fun i => (p i).multiple (x i)) m g :=
  ⟨h.money, h.gain_le, h.spread, ((f.inv l).mul h.t).mono (by simp),
    h.v, (f.smul h.R).mono (by simp)⟩

omit h

theorem Voice.both [ArcTheory] (v : Voice P live p) (o : Bool) :
    Voice P live (fun i => (p i).both o) where
  shine :=
    let ⟨_, _, k⟩ := v.shine
    ⟨_, _, k.multiple (.const (sing_exact o).price) (fun _ _ => (sing_exact o).low)⟩
  focused i l := (v.focused i l).multiple (sing_exact o).ne_zero

theorem Ratio.same : Ratio P live p p (fun _ => 1) :=
  ⟨(.const (Price.one.mono (by norm_num))), fun _ _ => one_mul _⟩

theorem Ratio.both {r} (R : Ratio P live p q r) (o n : Bool) :
    ∃ s, Ratio P live (fun i => (p i).both o) (fun i => (q i).both n) s := by
  refine ⟨fun i => ((signed o 1)⁻¹ * signed n 1) * r i,
    (((Fringe.const ((sing_exact o).inv.mul (sing_exact n)).price).mul R.fringe).mono (by simp)),
    ?_⟩
  intro i hi g
  dsimp only [Packet.both, Packet.multiple]
  rw [mul_mul_mul_comm, R.mul hi g, mul_assoc (signed o 1)⁻¹ (signed n 1),
    mul_inv_cancel₀ (sing_exact n).ne_zero, mul_one]

end Bell

namespace Day

theorem play_both (d : Day) (a s p o x) :
    d.play a s (p.both o) x = signed o (d.play a s p x) := by
  simp only [play, Packet.both, Packet.multiple_paper, map_smul, LinearMap.smul_apply, smul_eq_mul]
  cases o <;> simp [signed]

namespace Broadcast

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

variable {d : Day} (h : d.Broadcast) {j : I → K} (k : ∀ i ∈ P.s, IntK (j i))
  {p q : I → Packet} (v : Voice P live p) (w : Voice P live q) (a : Tilt)
include h k v

theorem carol_both (o : Bool) :
    d.Carol P live j a (fun s i x => signed o (d.play a s (p i) x))
      (fun i => signed o (p i).μ) := by
  simp only [← play_both, ← Packet.both_μ]
  exact h.carol k (v.both o) a

include w

theorem duet_both {r} (R : Ratio P live p q r) (o n : Bool) :
    d.Duet P live j
      (fun i x => signed o (d.play a true (p i) x) + signed n (d.play a false (q i) x))
      (fun i => signed o (p i).μ) (fun i => signed n (q i).μ) := by
  simp only [← play_both, ← Packet.both_μ]
  obtain ⟨_, z⟩ := R.both o n
  exact h.duet k (v.both o) (w.both n) a z

end Broadcast
end Day

/-! ## Packets for labels -/

namespace Bell

variable (c : Catalyst K) (r : ℝ)

def soloTilt (l : Label K) := incline c r l.slot l.leaf

def single (l : Label K) : Packet :=
  let t := (c.labelHz r l)⁻¹
  let v := t • soloTilt c r l
  ⟨t, v, page c r l - partit t⁻¹ (t⁻¹ • v)⟩

theorem single_L (l) : (single c r l).L = c.labelHz r l := inv_inv _

theorem single_μ (l) : (single c r l).μ = (τ * c.labelHz r l)⁻¹ := by
  simp [single, Packet.μ, div_eq_mul_inv]

theorem single_paper (l) : (single c r l).paper = page c r l :=
  add_sub_cancel ..

variable {c r} {beats : K}

theorem single_R {l} (k : c.labelHz r l ≠ 0) :
    (single c r l).R = slant r l.slot (c.labelHz r l) +
      l.clock • partit (ν r l.slot) 0 + tails c r l := by
  simp only [single, page, inv_inv, smul_smul, mul_inv_cancel₀ k, one_smul]
  rw [plain, bare, add_assoc, add_assoc]
  simp only [soloTilt, Catalyst.labelHz, add_sub_cancel_left, add_assoc]

theorem single_focused {l} (h : c.LabelFacts beats r l) : (single c r l).Focused where
  nonzero := inv_ne_zero (h.slotFacts.hz_low _).ne_zero
  lens i j := by
    have k : c.labelHz r l ≠ 0 := (h.slotFacts.hz_low _).ne_zero
    rw [single_R k]
    have z : (side r l.slot l.leaf).2.2 = 0 := Level.side ..
    simp [single, tails, early, jitter, curl, slant, partit, z, Catalyst.labelHz, soloTilt]
    ring

namespace Books

variable {l : I → Label K} (b : Books c beats r P l)
include b

variable [Catalyst.Theory]
theorem hz : Discrete P (fun i => c.labelHz r (l i)) :=
  b.leaf.select_discrete (b.roll.hz)

theorem tilt : Discrete P (fun i => soloTilt c r (l i)) :=
  b.leaf.select_discrete (b.roll.incline)

theorem hz_low {i} (hi : i ∈ P.s) : Low (-r) (c.labelHz r (l i)) :=
  (b.roll.slot hi).hz_low _

theorem t : Discrete P (fun i => (single c r (l i)).t) :=
  b.hz.inv fun _ hi => (b.hz_low hi).ne_zero

theorem R : Discrete P (fun i => (single c r (l i)).R) :=
  (((b.roll.disc.slant b.hz r).add
    (b.disc.snd.snd.smul (b.roll.clock.partit (.const _)))).add b.tails).congr
      fun _ hi => (single_R (b.hz_low hi).ne_zero).symm

theorem shine (hr : 1 ≤ r) :
    Shine P (fun i => single c r (l i)) (12/100*r) (35/100*r) where
  money := by rarith [hr]
  gain_le := by norm_num; rarith [hr]
  spread := by norm_num; rarith [hr]
  t := b.t.fringe (fun _ hi => (b.hz_low hi).inv.mono (by rarith [hr]))
  v := (b.t.smul b.tilt).fringe fun _ hi =>
    ((b.hz_low hi).inv.smul ((b.roll.slot hi).price_incline _)).mono
      (by rarith [hr, b.kit.pos * (b.roll.slot hi).pitch_hi])
  R := b.R.fringe fun i hi => by
    let z := b.roll.slot hi
    have p := b.kit.pos.le
    rw [single_R (b.hz_low hi).ne_zero]
    exact .add (.add
      ((z.price_slant (z.price_hz p _)).mono (by rarith [p]))
      (((b.label hi).price.snd.snd.smul (Catalyst.price_partit
        (Catalyst.price_clockHz p _) .zero)).mono (by rarith [p])))
      (((b.label hi).price_tails p).mono (by rarith [p, p*z.pitch_hi]))

theorem voice (hr : 1 ≤ r) :
    Voice P univ (fun i => single c r (l i)) where
  shine := ⟨_, _, b.shine hr⟩
  focused hi _ := single_focused (b.label hi)

end Books
end Bell

namespace Day

abbrev labelPhase (d : Day) (c : Catalyst K) (r : ℝ) (l : Label K) (s : Bool) :=
  mono d.g d.pencil s d.booth.toTicks c r l

theorem play_single (d : Day) (c r l s) :
    d.play .flat s (single c r l) = d.labelPhase c r l s := by
  funext x
  rw [play, single_paper]
  exact (d.mono_eq .flat ..).symm

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

namespace Sound

variable {d : Day} (h : d.Sound)
include h
variable {c : Catalyst K} {r : ℝ} {l : Label K}

theorem books_int {l : I → Label K} (b : Books c d.booth.beats r P l) :
    ∀ i ∈ P.s, IntK (l i).slot.chord :=
  fun _ hi => (h.opaline.ring.mp (b.roll.slot hi).chord).1

theorem soloist (kit : c.Kit d.booth.beats r) (hr : 1 ≤ r) :
    d.Soloist c r (d.labelPhase c r) where
  wall l s x hx := by
    rw [← play_single, play, single_paper, h.socket_wall _ hx, latch_page]
    simp [musicWall, soloDiff, diffraction]
    rfl
  period l s _ k x := by rw [← play_single, play, h.socket_shift _ _ k]; rfl
  fringe {J J₀} _ {P l} u w s := by
    have f : Books c d.booth.beats r P l := ⟨kit, u, w⟩
    have g := (h.socket_star .flat s).fringe.restrict
      (Mesh.pad_mono (Mesh.disc_mono le_rfl h.parlor_ice))
    simp only [← play_single, play, single_paper]
    exact (fringe_latch f.fringe_page.left g.right).mono (by norm_num; rarith [hr])
  phase {l} s hl x hx t := by
    have hp := h.parlor_ice hx
    let b : Books c d.booth.beats r (Pad.loose (univ : Set K)) (fun _ => l) :=
      ⟨kit, .const _, fun _ _ => hl⟩
    have k := h.call_close ⟨_, h.books_int b 0 trivial, t⟩ .flat
    have lt := kit.label hl
    have g : Price (-1001/1000*r) (c.labelHz r l) := lt.slotFacts.price_hz kit.pos.le _
    have f := single_focused lt
    have e : c.labelHz r l * (single c r l).t = 1 :=
      mul_inv_cancel₀ (lt.slotFacts.hz_low _).ne_zero
    have p := (h.θ_near .flat s (b.shine hr)).price (x := (0, x)) ⟨trivial, hp⟩
    have q := (h.err_fringe .flat s (b.shine hr)).price (x := (0, x)) ⟨trivial, hp⟩
    have u := (g.smul p).pair (g.mul q)
    rw [h.θ_row hp k f, smul_sub, smul_smul, e, one_smul,
      ← h.square_row hp k f, ← mul_assoc, e, one_mul, play_single] at u
    exact u.mono (by norm_num; rarith [hr])

end Sound

variable [Profile.Theory]

theorem soloEq (d : Day) (l s x) :
    d.currentPhase l s x - d.soloChime l s x =
      latch (tails d.now 1 l) (d.socket .flat s x) := by
  have k : (Concert.solo true).Admit l l.slot l.leaf := rfl
  rw [soloChime, WSlot.soloKey, mural_pair, d.stanza_solo k, changeDue,
    ite_eq_left (show (Concert.solo true).shelter l.slot = none from rfl),
    add_sub_cancel_right, currentPhase]
  rw [show d.pencil = d.fleet.pen .flat from rfl, mono_eq,
    page, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    latch_partit, zero_dotProduct, add_zero, smul_eq_mul]
  exact add_sub_cancel_left ..

theorem Sound.socket_fast {d : Day} (h : d.Sound) {r} (hr : σG ≤ r) (t s) :
    Tor.Star (Mesh.disc r (d.booth.Ice d.ret)).pad r (d.socket t s) :=
  h.socket_star_fast hr (.of_le (Mesh.pad_mono (Mesh.disc_mono hr h.parlor_ice))) .id t s

theorem play_current (d : Day) (s l) :
    d.currentPhase l s = d.play .flat s (single d.now 1 l) :=
  (d.play_single ..).symm

theorem μ_current (d : Day) (l) : d.currentμ l = (single d.now 1 l).μ :=
  (single_μ ..).symm

theorem Broadcast.makeSingles {d : Day} (h : d.Broadcast) : d.Singles where
  current := h.sound.soloist h.sound.bell_now le_rfl
  guest := h.sound.soloist h.sound.bell_soon (by rarith)
  carol f m o := by
    have b : Books _ _ _ _ _ := ⟨h.sound.bell_now, f, m⟩
    simp only [play_current, μ_current]
    exact h.carol_both (h.sound.books_int b) (b.voice le_rfl) .flat o
  duet f m o n := by
    have b : Books _ _ _ _ _ := ⟨h.sound.bell_now, f, m⟩
    simp only [play_current, μ_current]
    intro D m
    exact h.duet_both (h.sound.books_int b) (b.voice le_rfl) (b.voice le_rfl) .flat
      Ratio.same o n m
  solo f m s := by
    have b : Books _ _ _ _ _ := ⟨h.sound.bell_now, f, m⟩
    simp only [soloEq]
    exact play_wave (latch_light (b.tails.reindex Pad.Map.id.fst)
      (fun z hz => ((b.label hz.1).price_tails zero_le_one).mono
        (by rarith [(b.roll.slot hz.1).pitch_hi]))
      ((h.sound.socket_fast (r := 3*σG) (by rarith) _ s).comp Pad.Map.id.snd))

end Day
end

/-!
# Tilted packets

Make the change of ruling in a speaking slot. In this ruling, pack
the hard phase at meromorphic dilation parameter. The packet variables
make sense through zero.
-/

open ZoomCalc Bell Set AxK Mono
open scoped FastAdd FastOrder Matrix

variable [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {live : Set I}

namespace Bell

variable (m : WSlot K) (i : Fin 3)

/-- Tilted packet ingredients. -/
def micAxis : KV 3 := (slope i * K.sqrt (m.wavenumber 1)) • m.tilt

def beat : Script :=
  (boxTime 1 m.index)⁻¹ • partit m.bandlet.2.1 m.bandlet.2.2

def band : Script :=
  (if i = 0 then beat m else 0) + curl (lambda i) (micAxis m i)

def metronome (j : K) : Script := j • partit (clockHz 1 false) 0

def highPacket (j a : K) : Packet :=
  ⟨a^2 / lambda i, (a / lambda i) • micAxis m i, metronome j + band m i⟩

theorem high_μ (j a) : (highPacket m i j a).μ = Day.crestμ i a := by
  simp only [Packet.μ, highPacket, Day.crestμ, τ]; ring

theorem latch_beat (x : Script) :
    latch (beat m) x = m.launchPhase 1 x.1 x.2.1 := by
  rw [beat, map_smul, LinearMap.smul_apply, latch_partit, smul_eq_mul, WSlot.launchPhase,
    div_eq_inv_mul]

theorem latch_metronome (j x) :
    latch (metronome j) x = j * (clockHz 1 false * x.1) := by
  rw [metronome, map_smul, LinearMap.smul_apply, latch_partit, zero_dotProduct, add_zero, smul_eq_mul]

theorem curl_one (e x) :
    latch (curl 1 e) x = e ⬝ᵥ (x.2.2 *ᵥ e) := by rw [latch_curl, diffraction, div_one]

theorem curl_sqrt (L : K) (e : KV 3) (c u : K) (p : 0 ≤ u) (x) :
    latch (curl L ((c * K.sqrt u) • e)) x =
      c^2/L * (u * (e ⬝ᵥ (x.2.2 *ᵥ e))) := by
  rw [latch_curl, diffraction, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, smul_eq_mul, ← sq, mul_pow, K.sq_sqrt p]
  ring

variable [Catalyst.Theory]

theorem high_paper (j a) :
    (highPacket m i j a).paper =
      partit (lambda i / a^2) (a⁻¹ • micAxis m i) + (metronome j + band m i) := by
  have p := (Catalyst.Theory.triad.lambda_price i).ne_zero
  have e : lambda i / a^2 * (a / lambda i) = a⁻¹ := by
    rcases eq_or_ne a 0 with rfl|ha
    · simp
    · field_simp
  simp only [Packet.paper, Packet.L, highPacket, inv_div, smul_smul, e]

theorem high_focused (j : K) {a : K} (ha : a ≠ 0) :
    (highPacket m i j a).Focused where
  nonzero := div_ne_zero (pow_ne_zero _ ha) (Catalyst.Theory.triad.lambda_price i).ne_zero
  lens u v := by
    have n : Level (metronome j) := (Level.partit ..).smul _
    have k : Level (if i = 0 then beat m else 0) := by
      split
      · exact (Level.partit ..).smul _
      · exact .zero
    unfold Level at n k
    simp [highPacket, band, curl, n, k]
    ring

end Bell

namespace Day

variable (d : Day) (m : WSlot K) (i : Fin 3) (s : Bool)

/-- Socket for tilted ruling. -/
abbrev upstage := d.socket (Tilt.snap m.ell) s

theorem atop (x) : d.crestA m i s x =
    latch (partit (lambda i) 0) (d.upstage m s x) := by
  rw [latch_partit, zero_dotProduct, add_zero]; rfl

theorem btop (x) : d.crestB m i s x =
    latch (partit 0 (micAxis m i)) (d.upstage m s x) := by
  rw [latch_partit, zero_mul, zero_add, micAxis, smul_dotProduct, smul_eq_mul, mul_assoc]; rfl

theorem ctop (p : 0 ≤ m.wavenumber 1) (j x) : d.crestC m i j s x =
    latch (metronome j + band m i) (d.upstage m s x) := by
  rw [map_add, LinearMap.add_apply, latch_metronome, band, map_add, LinearMap.add_apply,
    micAxis, curl_sqrt _ _ _ _ p, ← add_assoc, add_comm (j * _)]
  unfold crestC
  split
  · rw [latch_beat]; rfl
  · rw [map_zero, LinearMap.zero_apply]; rfl

theorem totalTop (x) :
    d.crestTotal m s x =
      latch (beat m + m.wavenumber 1 • curl 1 m.tilt) (d.upstage m s x) := by
  rw [map_add, LinearMap.add_apply, latch_beat, map_smul, LinearMap.smul_apply, curl_one]
  rfl

variable [Catalyst.Theory]

theorem crest_eq (p : 0 ≤ m.wavenumber 1) (j a x) :
    d.crest m i j s a x = d.play (Tilt.snap m.ell) s (highPacket m i j a) x := by
  rw [crest, d.atop, d.btop, d.ctop _ _ _ p,
    play, high_paper, map_add latch (partit ..), LinearMap.add_apply]
  congr 1
  rw [latch_partit, latch_partit, latch_partit, smul_dotProduct, smul_eq_mul,
    zero_dotProduct, zero_mul, upstage]
  ring

theorem triad_crest (j : Fin 3 → K) (h : (∑ i, j i) = 0) (a x) :
    (∑ i, d.crest m i (j i) s a x) = d.crestTotal m s x := by
  let t := Catalyst.Theory.triad
  simp [crest, crestA, crestB, crestC, crestTotal, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, h, t.lambda_sum, t.slope_sum, t.variance]

end Day

variable [Catalyst.Theory] [WindowTheory]
  [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
variable [Profile.Theory]

namespace Day.Sound

variable {d : Day} (h : d.Sound)
include h

theorem W_velvet (t s) {e} (p : Price 0 e) :
    Velvet (d.booth.Ice d.ret) (d.W t s e) :=
  velvet h.parlor_ice ((Tor.Star.const p).bell_dot
    ((h.lensStar t s).bell_mv (.const p))) lounge_cozy

theorem W_zero (t s e) {x} (hx : z x = 0) : d.W t s e x = 0 := by
  simp [W, (h.makePlump.cushion t s).lens_wall hx]

theorem W_ruling (t s e) {x} (hx : x ∈ d.parlor)
    (k : d.booth.Close d.ret ((d.fleet.pen t).q s x)) :
    let u := row (fun x => e ⬝ᵥ (d.fleet.pen t).y s x) x
    difZ (d.W t s e) x ((d.fleet.pen t).ray d.g s x) = -d.couple x u u / 2 := by
  have f := (h.hol_soc hx t s).linear (latch (curl 1 e))
  have w : d.W t s e = fun y => latch (curl 1 e) (d.socket t s y) :=
    funext fun y => (curl_one e (d.socket t s y)).symm
  dsimp only
  rw [w, ← row_dot f, ← h.pin_row hx,
    ← h.tiltRow_eq hx t s, h.tilt_square hx]
  change d.couple x (d.pin t s x (curl 1 e)) (d.noteD t s x) = _
  rw [h.couple_comm, h.ray_pin hx k]
  simp only [curl, Matrix.of_apply, div_one, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Day.Sound

namespace Day

structure Speaking (d : Day) (m : WSlot K) : Prop extends d.Sound where
  mem : m ∈ d.venue
  even : color m.chord = false
  mirror : m.mirror = 0

namespace Speaking

variable {d : Day} {m : WSlot K} (h : d.Speaking m)
include h

theorem slot : d.now.SlotFacts d.booth.beats 1 m := h.toSound.bell_now.slot h.mem

theorem int : IntK m.chord := (h.toSound.opaline.ring.mp h.slot.chord).1

theorem label (i : Fin 3) {j} (k : j ∈ d.now.harmonics.set) :
    d.now.LabelFacts d.booth.beats 1 (m, i.val, j) :=
  h.toSound.bell_now.label ((Catalyst.Theory.boxes _ _).label.mpr
    ⟨h.mem, ⟨i, rfl⟩, k⟩)

theorem leaf (i : Fin 3) (j : K) : Label.leaf (m, i.val, j) = i :=
  (Catalyst.Theory.boxes d.now d.booth.beats).leaf rfl

/-! ## Prices -/

theorem pitch : σG ≤ pitchRate m.index :=
  (pitchRate_bounds h.slot.index_lt).1.le

theorem price_axis (i) : Price (-pitchRate m.index / 2) (micAxis m i) :=
  (((Catalyst.Theory.triad.slope_price i).mul h.slot.wave.sqrt).smul
    h.slot.taste_price.snd.fst).mono (by rarith)

theorem price_beat : Price (-pitchRate m.index) (beat m) :=
  let p := h.slot.price.snd.fst.snd
  ((ExactPrice.mon _).low.inv.smul (Catalyst.price_partit p.fst p.snd)).mono (by rarith)

theorem price_band (i) : Price (-pitchRate m.index) (band m i) :=
  .add (by split; exact h.price_beat; exact .zero)
    ((Catalyst.price_curl (Catalyst.Theory.triad.lambda_price i).low
      (h.price_axis i)).mono (by rarith))

theorem price_total :
    Price (-pitchRate m.index) (beat m + m.wavenumber 1 • curl 1 m.tilt) :=
  h.price_beat.add ((h.slot.wave.smul
    (Catalyst.price_curl ExactPrice.one.low h.slot.taste_price.snd.fst)).mono (by rarith))

theorem price_metronome {j} (k : j ∈ d.now.harmonics.set) :
    Price (-12/100) (metronome j) :=
  ((h.label 0 k).price.snd.snd.smul (Catalyst.price_partit
    (Catalyst.price_clockHz zero_le_one false) .zero)).mono (by rarith)

theorem price_tail (i) {j} (k : j ∈ d.now.harmonics.set) :
    Price (-12/100) (metronome j + band m i) :=
  (h.price_metronome k).add ((h.price_band i).mono (by rarith [h.slot.pitch_hi]))

theorem voice {a : I → K} (ha : Fringe P 0.30 a) (i) {j} (k : j ∈ d.now.harmonics.set) :
    Voice P {z | a z ≠ 0} (fun z => highPacket m i j (a z)) where
  focused _ hi := high_focused m i j hi
  shine := by
    let t := (Catalyst.Theory.triad.lambda_price i).inv.price
    refine ⟨12/100, 10/100, ?_⟩
    unfold highPacket
    simp only [div_eq_mul_inv]

    exact ⟨by norm_num, by norm_num, by norm_num,
      (((ha.pow 2).mul (.const t)).mono (by norm_num)),
      (((ha.mul (.const t)).smul (.const (h.price_axis i))).mono
        (by norm_num; rarith [h.slot.pitch_hi])),
      (.const ((h.price_tail i k).mono (by norm_num)))⟩

theorem ratio (a : I → K) (i i' : Fin 3) (j j') :
    Ratio P live (fun z => highPacket m i j (a z)) (fun z => highPacket m i' j' (a z))
      (fun _ => lambda i' / lambda i) where
  fringe := .const (((Catalyst.Theory.triad.lambda_price i').price.div
    (Catalyst.Theory.triad.lambda_price i).low).mono (by norm_num))
  mul _ _ := by
    have n := (Catalyst.Theory.triad.lambda_price i').ne_zero
    dsimp only [highPacket]
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ n]

theorem total (s) : Fringe d.soloIce.pad (-pitchRate m.index) (d.crestTotal m s) := by
  rw [funext (d.totalTop m s)]
  exact (fringe_latch (.const h.price_total)
    (h.toSound.socket_fast le_rfl _ _).fringe).mono (add_zero _).ge

theorem wave_total (s) : Fringe (d.crestMesh m).pad 0
    (fun x => KC.wave (d.crestTotal m s x)) := by
  simp only [totalTop]
  exact play_wave (latch_light (.const _) (fun _ _ => h.price_total)
    (h.toSound.socket_fast h.pitch _ _))

/-! ## Agreement at the sampled dilation -/

theorem actual (i) :
    d.now.hz 1 m i = lambda i / d.now.alpha 1 m^2 := by
  have t : m.z = 0 := by simp [WSlot.z, h.even, h.mirror, mirrorID]
  rw [Catalyst.hz, Catalyst.tone, Catalyst.rate, t, mul_zero, add_zero,
    Catalyst.alpha, mul_pow, sq (mon _), ← mon_add, add_halves, mon_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem incline_actual (i) :
    incline d.now 1 m i = (d.now.alpha 1 m)⁻¹ • micAxis m i := by
  rw [incline, micAxis, smul_smul, div_eq_inv_mul]

theorem snap : (Tilt.snap m.ell).ell = m.ell := by
  funext i
  have taste := h.slot.taste
  rw [Catalyst.tastes, gridBoxZ_set_prod] at taste
  obtain ⟨j, l, r⟩ : IntK (m.ell i) ∧ m.ell i ∈ Icc (-1) 1 :=
    mem_gridBoxZ_set_k.mp (mem_gridBoxZ_set_pi.mp taste.1 i)
  rcases l.eq_or_lt with e | ll
  · norm_num [Tilt.ell, Tilt.snap, ← e, legSign]
  rcases r.eq_or_lt with e | rr
  · simp [Tilt.ell, Tilt.snap, e, legSign]
  have e : m.ell i = 0 := by
    karith [j.add_one_le .one rr, IntK.one.neg.add_one_le j ll]
  simp [Tilt.ell, Tilt.snap, e]

theorem crest_wall (i : Fin 3) (j s) {x} (hx : z x = 0) (k : d.listening s m.chord x) :
    d.crest m i j s (d.now.alpha 1 m) x = d.booth.wallPhase d.now 1 (m, i.val, j) x := by
  let t := Tilt.snap m.ell
  have q := h.toSound.makePlump.q_wall s hx
  have k' := h.toSound.call_close ⟨_, h.int, k⟩ .flat
  have u := h.toSound.opaline.u_affine (by karith [h.ground.mem.1]) k'
    ((d.fleet.pen t).q s x)
    ((((h.fleet.near t).Q s x).apply 0).high (by norm_num))
  change (d.fleet.pen .flat).q s x = _ at q
  rw [q, h.toSound.qwall _ _ hx, add_sub_cancel_left] at u

  have v : d.crestU m s x = leanU 1 m.ell (d.booth.u (d.booth.qWall x)) (d.booth.yWall x) := by
    rw [crestU, crestPen, h.toSound.qwall _ _ hx, u, leanU, one_mul, Tilt.amount]
    simp only [t, h.snap]
  have y : (d.crestPen m).y s x = d.booth.yWall x :=
    (h.toSound.makePlump.cushion _ s).y_wall hx
  simp only [crest, crestA, crestB, crestC, crestLaunch, h.toSound.W_zero _ _ _ hx, mul_zero,
    add_zero, v, y, Booth.wallPhase, Catalyst.labelPhase, h.leaf, Label.slot, Label.clock,
    Catalyst.phase, h.actual, WSlot.slotClock, h.even, WSlot.tiltPhase]
  ring

end Speaking
end Day

/-! ## Comparison of phases on the whole aperture -/

namespace Bell

structure Buffer (d : Day) (m : WSlot K) (f : KV 4 → K) : Prop where
  soft : Fringe d.soloIce.pad (-pitchRate m.index) f
  light : Tor.Light (d.crestMesh m).pad 0 f

variable {d : Day} {m : WSlot K} {f g : KV 4 → K}

theorem Buffer.add (a : Buffer d m f) (b : Buffer d m g) :
    Buffer d m (fun x => f x + g x) :=
  ⟨a.soft.add b.soft, a.light.add b.light⟩

theorem Buffer.sub (a : Buffer d m f) (b : Buffer d m g) :
    Buffer d m (fun x => f x - g x) :=
  ⟨a.soft.sub b.soft, a.light.sub b.light⟩

end Bell

namespace Day.Speaking

variable {d : Day} {m : WSlot K} (h : d.Speaking m)
include h

theorem buffer {r} (k : Price (-pitchRate m.index) r) (t s) :
    Buffer d m (fun x => latch r (d.socket t s x)) where
  soft := (fringe_latch (.const k)
    (h.toSound.socket_fast le_rfl t s).fringe).mono (add_zero _).ge
  light := latch_light (.const r) (fun _ _ => k) (h.toSound.socket_fast h.pitch t s)

theorem buffer_zero {f} (k : Fringe d.soloIce.pad 0 f) : Buffer d m f where
  soft := k.mono (by rarith [h.pitch])
  light := Tor.fringe_light (k.restrict (Mesh.pad_mono (Mesh.disc_mono h.pitch (Subset.refl _))))

theorem drift {r} (k : Price (-11/10) r) (a : Level r) (s) :
    Buffer d m (fun x => latch r (d.upstage m s x) - latch r (d.socket .flat s x)) := by
  let t := Tilt.snap m.ell
  have l (u) := fringe_latch (.const k) (h.toSound.socket_fast le_rfl u s).fringe
  apply h.buffer_zero (( (l t).sub (l .flat) ).reprice ?_)
  intro x hx
  let soc := d.socket t s x - d.socket .flat s x
  rw [← map_sub]
  have eq : latch r soc = latch r (partit soc.1 soc.2.1) := by
    unfold Level at a
    simp [latch_apply, a, partit, dotProduct]
  change Price 0 (latch r soc)
  rw [eq]
  have near := ((h.fleet.near t).Q s x).high (by norm_num : (11/10:ℝ) < 1.8)
  refine (price_latch k (Catalyst.price_partit (r := 11/10) ?_ ?_)).mono (by norm_num)
  · have g := h.toSound.opaline
    have f : Fringe (Mesh.disc 0 univ).pad 0 d.booth.u :=
      .mesh g.u_lifts (fun _ _ => g.u_price _) (fun _ _ => g.u_hol _)
    exact (Tor.fringe_high f (Mesh.cozy_disc fun _ _ _ _ => trivial)
      (by norm_num : (0 : ℝ) ≤ 11/10)
      (mem_univ (d.pencil.q s x)) (y := (d.fleet.pen t).q s x) (near.apply 0)).price
  · have u := h.toSound
    have g := u.parlor_exact
      ((u.parlor_skin.texture .flat s).Q.maps (u.parlor_ice hx))
    have c : (Mesh.disc 0 {x | ExactPrice 0 (srad x)}).Cozy :=
      Mesh.cozy_disc fun x hx y hy => by
        have j := z_high_sub hy
        rw [z, z, sub_sub_sub_cancel_left] at j
        simpa only [mem_ofPred, add_sub_cancel] using (ExactPrice.add hx j.sub_symm)
    intro i
    exact (Tor.fringe_high fringe_dr c (by norm_num : (0:ℝ) ≤ 11/10)
      g near).price.apply i.succ

theorem compare (i : Fin 3) {j} (k : j ∈ d.now.harmonics.set) (s) :
    Buffer d m
      (fun x => d.crest m i j s (d.now.alpha 1 m) x - d.currentPhase (m, i.val, j) s x) := by
  let l : Label K := (m, i.val, j)
  let lead := partit (d.now.hz 1 m i) (incline d.now 1 m i) + metronome j
  let extra := slant 1 m (d.now.hz 1 m i) + tails d.now 1 l
  let t := Tilt.snap m.ell
  have c (x) : d.crest m i j s (d.now.alpha 1 m) x =
      latch lead (d.socket t s x) + latch (band m i) (d.socket t s x) := by
    rw [d.crest_eq _ _ _ h.slot.nonneg, play, high_paper,
      ← h.actual, ← h.incline_actual, ← add_assoc,
      map_add, LinearMap.add_apply]
  have p : page d.now 1 l = lead + extra := by
    rw [page, plain, h.leaf, bare]
    change (_ + _ + j • partit (clockHz 1 (color m.chord)) 0) + _ = _
    rw [h.even, add_right_comm _ (slant ..), add_assoc]
    rfl
  have e (x) : d.currentPhase (m, i.val, j) s x =
      latch lead (d.socket .flat s x) + latch extra (d.socket .flat s x) := by
    change d.currentPhase l s x = _
    rw [d.play_current, play, single_paper, p, map_add, LinearMap.add_apply]
  have z := h.slot.price_hz zero_le_one i
  have pl : Price (-11/10) lead :=
    .add (Catalyst.price_partit (z.mono (by rarith))
      ((h.slot.price_incline i).mono (by rarith [h.slot.pitch_hi])))
      ((h.price_metronome k).mono (by rarith))
  have le : Level lead := (.add (.partit _ _) ((Level.partit ..).smul _))
  have pe : Price (-pitchRate m.index) extra :=
    .add ((h.slot.price_slant z).mono (by rarith [h.pitch]))
      (by simpa only [one_mul] using (h.label i k).price_tails zero_le_one)
  simp only [c, e, add_sub_add_comm]
  exact (h.drift pl le s).add
    ((h.buffer (h.price_band i) t s).sub (h.buffer pe .flat s))

theorem verse (i) {j} (k : j ∈ d.now.harmonics.set) (s) : d.CrestVerse m i j s where
  fst := by
    rw [funext (d.atop m i s)]
    exact (fringe_latch (.const (Catalyst.price_partit
      (Catalyst.Theory.triad.lambda_price i).price .zero))
      (h.toSound.socket_fast le_rfl _ _).fringe).mono (add_zero _).ge
  snd := by
    rw [funext (d.btop m i s)]
    exact (fringe_latch (.const (Catalyst.price_partit .zero (h.price_axis i)))
      (h.toSound.socket_fast le_rfl _ _).fringe).mono (by norm_num; rarith [h.slot.pitch_hi])
  thd := by
    rw [funext (d.ctop _ _ _ h.slot.nonneg _)]
    exact (fringe_latch (.const (h.price_tail i k))
      (h.toSound.socket_fast le_rfl _ _).fringe).mono (by norm_num)
  wall := h.crest_wall i j s
  meets a s' x hx := by
    simp only [d.crest_eq _ _ _ h.slot.nonneg]
    exact h.toSound.play_meet _ _ hx s s'
  period a _ hy x := by
    simp only [d.crest_eq _ _ _ h.slot.nonneg, play, h.toSound.socket_shift _ _ hy]
  compare := (h.compare i k s).soft
  wave := play_wave (h.compare i k s).light

theorem song (b : d.Broadcast) : d.CrestSong m where
  verse i _ k s := h.verse i k s
  triad j g _ _ _ := d.triad_crest _ _ _ g _ _
  total := h.total
  wave_total := h.wave_total
  carol ha i j k o := by
    simp only [d.crest_eq _ _ _ h.slot.nonneg, ← high_μ m i j]
    exact b.carol_both (fun _ _ => h.int) (h.voice ha i k) _ o
  duet ha i j k o i' j' k' o' := by
    simp only [d.crest_eq _ _ _ h.slot.nonneg]
    intro D y
    simpa only [high_μ] using b.duet_both (fun _ _ => h.int)
      (h.voice ha i k) (h.voice ha i' k') (Tilt.snap m.ell) (h.ratio ..) o o' (D := D) y

end Day.Speaking

namespace Day

theorem Broadcast.makeCrestSet {d : Day} (h : d.Broadcast) : d.CrestSet where
  song {_} f g t := Speaking.song ⟨h.sound, f, g, t⟩ h
  W_soft t s _ p := h.sound.W_velvet t s p
  W_wall := h.sound.W_zero
  W_ruling t s e x hp k := h.sound.W_ruling t s e (x := x) (h.sound.parlor_ice hp) k

end Day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
