module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split.Strings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Smooth

/-!
# A boat (one warm pencil) and its harp

* Data, and basic regularity and globalization.
* Geometry of the labels; the scalar primitives.
* Frame data and their properties.
* Conditions for use in the disk split (`Band`, `Placed`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KBnd KArith

/-!
## Broadcasting fields from a warm pencil

Inside a private disk we can form a field on meridian-belt spacetime and
convert it to Cartesian. Assume support and deck invariance. Prove
analytic width, given width in the two groups of variables: spectators,
and position in the belt.

Here we bundle one pencil as a `Boat`. We'll use the inverse branches
that come with it, e.g., to write liftable global formulas even if a
field is defined more intrinsically, upstairs.
-/

section

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

open Bow

structure Boat where
  w : ℝ
  ε : K
  d : ℝ
  cfg : Bow.Setup K
  load : Param → Load K
  D : Set K

  d_nonneg : 0 ≤ d
  le : d ≤ w
  len : ExactPrice d cfg.len
  warm : WarmInput w ε cfg load
  port : Port w D cfg
  tiny : ε ≤ 1e-10
  cut : ε ≤ K.real tool.cut
  law : Guarantees w ε cfg load

namespace Boat
variable (b : Boat)

abbrev m := b.cfg.mount
abbrev g : Mat := fun z => (b.load z.1).g z.2
abbrev γ (v) := b.cfg.metric (b.load v)
abbrev send := b.cfg.port
abbrev path (v) := b.cfg.path (b.load v)
abbrev trail (v) := (b.path v).trail
abbrev back (v) := (b.path v).back

theorem nonneg : 0 ≤ b.w := b.d_nonneg.trans b.le
theorem scale : Price 0 b.cfg.len := b.len.price.mono b.d_nonneg
theorem length : b.cfg.len ≠ 0 := b.len.ne_zero

variable {U U' : K4}

theorem dust {x : K} (h : High 0 x) : |x| ≤ 1e-10 := by
  have k : ExactPrice 0 (1e-10 : K) := by
    have := ExactPrice.real (by norm_num : (1e-10:ℝ) ≠ 0)
    norm_num at this ⊢
    rwa [one_div, ← map_ofNat K.real 10000000000]
  by_contra! bad
  exact k.low.of_abs_le ((abs_of_pos (by kbnd [])).le.trans bad.le) h

theorem mer_sq (U : K4) : mer U ^ 2 = U 2 ^ 2 + U 3 ^ 2 :=
  K.sq_sqrt (by positivity)

theorem sides (U : K4) : |U 2| ≤ mer U ∧ |U 3| ≤ mer U :=
  ⟨abs_le_of_sq_le_sq (by karith [mer_sq U, sq_nonneg (U 3)]) (K.sqrt_nonneg _),
   abs_le_of_sq_le_sq (by karith [mer_sq U, sq_nonneg (U 2)]) (K.sqrt_nonneg _)⟩

theorem mer_near (h : mer U ≤ 10) (d : U' ∈ disc 0 U) : mer U' ≤ mer U + 0.001 := by
  have e2 : |U' 2 - U 2| ≤ 1e-10 := dust ((mem_disc.mp d).apply 2)
  have e3 : |U' 3 - U 3| ≤ 1e-10 := dust ((mem_disc.mp d).apply 3)
  have err : (mer U') ^ 2 - (mer U)^2 ≤ 1e-7 := by
    rw [mer_sq, mer_sq, add_sub_add_comm, sq_sub_sq, sq_sub_sq]
    rw [show U' 2 + U 2 = U' 2-U 2+2*U 2 by ring, show U' 3 + U 3 = U' 3-U 3+2*U 3 by ring]
    kbnd [e2, e3, (sides U).1.trans h, (sides U).2.trans h]
  have pos : 0 ≤ mer U := K.sqrt_nonneg _
  exact le_of_sq_le_sq (by karith [pos, err]) (by karith [pos])

theorem mer_add (U : K4) (t z) : mer (U + shift t z) = mer U := by
  simp [mer, shift]

variable [ArcTheory]

theorem tangent {X : K4 → K4} (h : HolAt X U) (v) :
    HasDifZ X U v (Bow.jac X U *ᵥ v) := by
  have e : Bow.jac X U *ᵥ v = difZ X U v := by
    funext i
    have arg : ∑ j, v j • (Pi.single j 1 : K4) = v := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← arg]
    simp only [Matrix.mulVec, dotProduct, Bow.jac, Matrix.of_apply, Bow.pd,
      h.difZ_dir_sum, h.difZ_dir_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ => mul_comm ..)
  rw [e]; exact h.hasDifZ _

theorem has_send (U v) :
    HasDifZ b.send U v (b.cfg.len • (b.cfg.J U *ᵥ v)) := by
  rw [Bow.Setup.J, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ b.length, one_smul]
  exact tangent ⟨_, b.warm.port.hol _⟩ v

theorem send_rate (h : mer U ≤ 5) (v) (hv : Price 0 v) :
    Price b.d (difZ b.send U v) := by
  rw [(b.has_send U v).difZ]
  simpa only [add_zero] using b.len.price.smul ((b.warm.J h).mulVec hv)

variable {r : ℝ}

theorem send_disc (h : mer U ≤ 3) (wr : b.w ≤ r) {Y} (hy : Y ∈ disc r U) :
    b.send Y ∈ disc (b.d+r) (b.send U) :=
  (b.warm.port.hol U).high_sub_of_difZ (fun V hv =>
    b.send_rate ((mer_near (by kbnd [h]) (disc_anti b.nonneg hv)).trans (by kbnd [h])))
    (disc_anti wr hy) mem_disc_self hy

/-- Invert a physical disc. -/
theorem section_of_send (h : mer U ≤ 2.9) (wr : b.w ≤ r) :
    ∃ f : K4 → K4, f (b.send U) = U ∧ Hol f (disc r (b.send U)) ∧
      ∀ x ∈ disc r (b.send U), b.send (f x) = x ∧ f x ∈ disc (r-b.d) U := by
  let X := b.send U
  obtain ⟨i, hi⟩ : ∃ i, 1/16 ≤ b.cfg.share i X := by
    by_contra! n
    have e := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => n i)
    rw [b.port.total (by kbnd [h])] at e
    norm_num [DSL.Branch] at e
  obtain ⟨z, dz, eq⟩ := b.port.recover (by kbnd [h]) (show 0 < b.cfg.share i X by kbnd [hi])

  let f := fun x => b.cfg.scan i x - shift 0 z
  have fx : f X = U := by unfold f; rw [eq, add_sub_cancel_right]

  have hs := (b.port.scan i).hol X
  have hf : Hol f (disc b.w X) := hs.sub (.const _)
  have hm y (hy : y ∈ disc b.w X) : mer (f y) ≤ 3 := by
    refine (mer_near (U := U) (by kbnd [h]) ?_).trans (by kbnd [h])
    have k := hs.high_sub_of_difZ (fun v _ => b.port.scan_rate i v) hy mem_disc_self
      (mem_disc.mp hy)
    rw [neg_add_cancel] at k
    rw [mem_disc, ← fx]
    simpa only [f, sub_sub_sub_cancel_right] using k
  have right y (hy : y ∈ disc b.w X) : b.send (f y) = y := by
    have d := ((b.port.share i).hol X).high_sub_disc
      (fun x _ => Price.one.of_le (b.port.range i x).1 (b.port.range i x).2)
      hy mem_disc_self (mem_disc.mp hy)
    rw [zero_add, sub_self] at d
    have e : f y + shift 0 z = b.cfg.scan i y := sub_add_cancel ..
    rw [send, ← b.port.deck dz, e]
    exact b.port.port_scan (by rw [← e, mer_add];exact hm y hy) (by karith [abs_le.mp (dust d), hi])

  refine ⟨f, fx, hf.mono (disc_anti wr), fun x hx => ⟨right x (disc_anti wr hx), ?_⟩⟩
  rw [mem_disc, show r-b.d = -b.d+r by abel]
  conv => rhs; rhs; rw [← fx]
  refine hf.high_sub_of_difZ ?_ (disc_anti wr hx) mem_disc_self hx
  intro y hy v pv
  have t := ((hf.at_disc hy).hasDifZ v).comp
    (show HolAt b.send (f y) from ⟨_, b.warm.port.hol _⟩)
  rw [(b.has_send _ _).difZ] at t
  have eq := (t.congr (g := fun x => x) (mem_nhdsZ.mpr ⟨_, fun v hv => right v (disc_subset hy hv)⟩)).difZ
  rw [HasDifZ.id.difZ] at eq
  have lim : mer (f y) ≤ 5 := by kbnd [hm y hy]
  have det := b.warm.det lim
  have inv : Price 0 (b.cfg.J (f y))⁻¹ := by
    simpa only [mul_zero, add_zero, neg_zero] using (b.warm.J lim).matrix_invZ det
  have p := inv.mulVec (b.len.inv.price.smul pv)
  rw [eq, smul_smul, inv_mul_cancel₀ b.length, one_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ det.ne_zero.isUnit, Matrix.one_mulVec, zero_add, add_zero] at p
  exact p

omit [ArcTheory] in
section

/-- Position disc and parameter disc, differing in width by
the price of length. -/
def window (r : ℝ) (u : Here) : Set Here :=
  disc r u.1 ×ˢ disc (r-b.d) u.2

/-- Bandlimited for broadcasting. -/
structure Signal (r : ℝ) (Y : Fn) : Prop where
  support {v U} : Y (v, U) ≠ 0 → mer U ≤ 2.5
  deck {z} : z ∈ b.D → ∀ v, ∀ {U}, mer U ≤ 3 → Y (v, U+shift 0 z) = Y (v, U)
  lifts : Lifts Y
  hol {u : Here} : mer u.2 ≤ 2.8 → Hol Y (b.window r u)

/-- Broadcast on the patch. -/
structure Broadcast (Y y : Fn) : Prop where
  play (v) {U} : mer U ≤ 3 → y (v, b.send U) = Y (v, U)
  support {v x} : y (v, x) ≠ 0 → ∃ U, mer U ≤ 2.5 ∧ b.send U = x

def radio (Y : Fn) : Fn := fun z =>
  ∑ i, b.cfg.share i z.2 * Y (z.1, b.cfg.scan i z.2)

variable {b} {Y y : Fn}

theorem Signal.broadcast (h : b.Signal r Y) : b.Broadcast Y (b.radio Y) where
  play v {U} hu := by
    refine (Finset.sum_congr rfl (g:=fun i => b.cfg.share i (b.cfg.port U) * Y (v, U)) ?_).trans ?_
    · intro i _
      rcases (b.port.range i (b.cfg.port U)).1.eq_or_lt with e|p
      · rw [← e, zero_mul, zero_mul]
      obtain ⟨z, d, eq⟩ := b.port.recover hu p
      rw [eq, h.deck d v hu]
    · rw [← Finset.sum_mul, b.port.total hu, one_mul]
  support {v x} ne := by
    contrapose! ne
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr ?_
    rcases (b.port.range i x).1.eq_or_lt with e|p
    · exact .inl e.symm
    · refine .inr (by_contra fun k => ?_)
      have hk := h.support k
      exact ne _ hk (b.port.port_scan (by kbnd [hk]) p)

theorem Signal.radio_lifts (h : b.Signal r Y) : Lifts (b.radio Y) :=
  LiftsOn.sum fun i _ =>
    ((b.port.share i).lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul
      (h.lifts.comp
        (.pair LiftsOn.id.fst
          ((b.port.scan i).lifts.comp LiftsOn.id.snd (fun _ _ => trivial)))
        (fun _ _ => trivial))

end
variable {b} {Y : Fn}

theorem Signal.radio_width (h : b.Signal r Y) (w : b.w ≤ r) :
    UniformZ r (b.radio Y) where
  lifts := h.radio_lifts
  hol z := by
    by_cases hz : Set.EqOn (b.radio Y) (fun _ => 0) (disc r z)
    · exact (Hol.const _).congr hz.symm
    obtain ⟨⟨v, x⟩, gx, ne⟩ := not_forall₂.mp hz
    obtain ⟨U, hu, rfl⟩ := h.broadcast.support ne
    rw [← disc_eq gx]
    obtain ⟨f, _, hf, k⟩ := b.section_of_send (by kbnd [hu] : mer U ≤ 2.9) w
    let g : Here → Here := fun y => (y.1, f y.2)
    have p : Set.MapsTo Prod.snd (disc r (v, b.send U)) (disc r (b.send U)) :=
      fun _ hy => (mem_disc.mp hy).snd
    have e : Set.MapsTo g (disc r (v, b.send U)) (b.window r (v, U)) :=
      fun _ hy => ⟨(mem_disc.mp hy).fst, (k _ (p hy)).2⟩
    refine ((h.hol (show mer U ≤ 2.8 from by kbnd [hu])).comp
      (.pair Hol.id.fst (hf.comp Hol.id.snd p)) e).congr ?_
    intro y hy
    have m := mer_near (by kbnd [hu]) (disc_anti
      (sub_nonneg.mpr (b.le.trans w)) (k _ (p hy)).2)
    exact (h.broadcast.play y.1 (show mer (f y.2) ≤ 3 from by kbnd [m, hu])).symm.trans
      (by rw [(k _ (p hy)).1])

theorem Broadcast.active {y} (h : b.Broadcast Y y) {v}
    (hu : mer U ≤ 2.9) (a : Active y (v, b.send U)) : Active Y (v, U) := by
  intro e
  obtain ⟨p, hp⟩ := mem_nhdsZ.mp e
  let w := max b.w (p+b.d)
  have k : b.w ≤ w := le_max_left ..
  obtain ⟨f, _, _, s⟩ := b.section_of_send hu k
  refine a (mem_nhdsZ.mpr ⟨w, fun x hx => ?_⟩)
  obtain ⟨eq, d⟩ := s x hx
  change y (v, x) = 0
  rw [← eq, h.play v]
  · exact hp (disc_anti (le_sub_iff_add_le.mpr (le_max_right ..)) d)
  · have m := mer_near (by kbnd [hu]) (disc_anti (sub_nonneg.mpr (b.le.trans k)) d)
    kbnd [m, hu]

omit [ArcTheory]

/-- Footprint for nonzero signals. -/
def Near (b : Boat) (x : K4) : Prop := ∃ U, mer U ≤ 2.5 ∧ b.send U = x

theorem Broadcast.far {y} (h : b.Broadcast Y y) {x} (far : ¬b.Near x) (v) :
    y (v, x) = 0 := by_contra fun k => far (h.support k)

/-- A physical isometry realized by a belt translation. -/
structure Wind (b : Boat) (v v' : Param) (i : Iso) (t z : K) : Prop where
  send {U : K4} : mer U ≤ 4 → b.send (U + shift t z) = i.pos (b.send U)
  det : i.m.det = 1
  field (x) : b.g (v', i.pos x) = i.m * b.g (v, x) * i.mᵀ

variable {t z : K} {v v' : Param} {i : Iso}

theorem deck (d : z ∈ b.D) (v) : b.Wind v v Iso.ident 0 z where
  send _ := by rw [send, b.port.deck d, Iso.pos_ident]
  det := Matrix.det_one
  field _ := by simp

theorem matrix_ext {A B : RM} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have k := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at k
  exact congrFun k i

namespace Wind
variable (h : b.Wind v v' i t z)
include h

theorem far {x} (far : ¬b.Near x) : ¬b.Near (i.pos x) := by
  rintro ⟨U, u, e⟩
  have mer' : mer (U-shift t z) ≤ 2.5 := by
    rwa [← mer_add _ t z, sub_add_cancel]
  apply far
  refine ⟨_, mer', ?_⟩
  apply Function.LeftInverse.injective i.pos_symm_pos
  rw [← h.send (by kbnd [mer']), sub_add_cancel, e]

theorem scalar {y} (a : b.Broadcast Y y)
    (e : ∀ U, mer U ≤ 3 → Y (v', U+shift t z) = Y (v, U)) (x) :
    y (v', i.pos x) = y (v, x) := by
  by_cases p : b.Near x
  · obtain ⟨U, u, rfl⟩ := p
    have m : mer U ≤ 3 := by kbnd [u]
    rw [← h.send (by kbnd [u]), a.play v m, a.play _ (by rwa [mer_add]), e _ m]
  · rw [a.far (h.far p), a.far p]

theorem J [ArcTheory] (u : mer U ≤ 3) :
    b.cfg.J (U+shift t z) = i.m * b.cfg.J U := by
  apply matrix_ext
  intro w
  let s := shift t z
  have k := (((HasDifZ.id (v := w)).add (HasDifZ.const s)).comp
    (show HolAt b.send (U+s) from ⟨_, b.warm.port.hol _⟩))
  rw [add_zero, (b.has_send _ _).difZ] at k
  have l := ((HasDifZ.const i.m).mulVecZ (b.has_send U w)).add (HasDifZ.const i.a)
  rw [Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at l
  apply smul_right_injective _ b.length
  refine k.difZ.symm.trans ((difZ_congr ?_ w).trans l.difZ)
  exact mem_nhdsZ.mpr ⟨0, fun X p =>
    h.send ((mer_near (by kbnd [u]) p).trans (by kbnd [u]))⟩

theorem metric [ArcTheory] (u : mer U ≤ 3) :
    b.γ v' (U+shift t z) = b.γ v U := by
  change _ * b.g (v', b.send _) * _ = _
  rw [h.J u, h.send (by kbnd [u]), h.field, Matrix.transpose_mul]
  simp only [← mul_assoc]
  rw [mul_assoc _ i.mᵀ, i.orth, mul_assoc _ i.mᵀ, i.orth, mul_one, mul_one]
  rfl

theorem path [ArcTheory] : Charting.Shift t z (b.path v) (b.path v') :=
  b.law.works.shift v b.law.warm b.cut v' t z (fun _ m => h.metric m.le)

end Wind

/-! ### Shutter -/

variable (b)
abbrev l := b.m.ℓ

def r2 (U : K4) := U 2 ^ 2 + U 3 ^ 2

def shutter (U : K4) : K :=
  K.smoothTransition (1085 + (-1000)*r2 U) *
    (if b.m.inner then
      K.smoothTransition (34 + (-100)*(U 3/b.l)) *
      K.smoothTransition (34 + 100*(U 3/b.l))
    else
      K.smoothTransition ((-240) + (-100)*(U 3/b.l)) *
      K.smoothTransition (60 + 100 * U 3))

/-- To be used inside the pencil line. -/
structure Zone (U : K4) : Prop where
  radius : mer U ≤ 1.043
  band : b.m.Band 0.35 2.39 0.601 (U 3)

/-- Where shutter is up on the whole local disc. -/
structure Target (U : K4) : Prop where
  radius : mer U ≤ 1.04
  band : b.m.Band 0.3 2.5 0.57 (U 3)

theorem ready : b.m.Ready b.w b.ε := b.warm.bounds.ready

theorem pos : 0 < b.l := b.ready.pos.trans_le b.ready.small

theorem low : Low b.w b.l :=
  b.ready.low.of_abs_le (by rw [abs_of_pos b.ready.pos, abs_of_pos b.pos]; exact b.ready.small)

theorem shutter_add (t z U) : b.shutter (U + shift t z) = b.shutter U := by
  simp [shutter, r2, shift]

theorem scaled (d : U' ∈ disc b.w U) : High 0 (U' 3/b.l - U 3/b.l) := by
  rw [← sub_div, div_eq_mul_inv]
  simpa only [add_neg_cancel, Pi.sub_apply] using ((mem_disc.mp d).apply 3).mul_price b.low.inv

private theorem below {x : K} (n : K.smoothTransition x ≠ 0) : 0 ≤ x :=
  le_of_not_gt fun h => n (K.smoothTransition.zero_of_nonpos h.le)

theorem shutter_zone (n : b.shutter U ≠ 0) (d : U' ∈ disc b.w U) :
    b.Zone U' := by
  have k := dust (b.scaled d)
  have d0 := disc_anti b.nonneg d
  obtain ⟨rad, sep⟩ := mul_ne_zero_iff.mp n
  constructor
  · have r : mer U ≤ 1.042 := by
      have e : r2 U ≤ 1.085 := by karith [below rad]
      change (r2 U).sqrt ≤ _
      kbnd [e]
    have r' := mer_near (by kbnd [r]) d0
    kbnd [r, r']
  · unfold Mount.Band
    split at sep
    next h =>
      rw [ite_eq_left h, ← div_le_iff₀ b.pos, ← abs_of_pos b.pos, ← abs_div]
      obtain ⟨a, c⟩ := mul_ne_zero_iff.mp sep
      exact abs_le.mpr ⟨by karith [abs_le.mp k, below c], by karith [abs_le.mp k, below a]⟩
    next h =>
      rw [ite_eq_right h]
      obtain ⟨a, c⟩ := mul_ne_zero_iff.mp sep
      have e : |U' 3-U 3| ≤ 1e-10 := dust ((mem_disc.mp d0).apply 3)
      exact ⟨(le_div_iff₀ b.pos).mp (by rw [neg_div]; karith [abs_le.mp k, below a]),
        by karith [abs_le.mp e, below c]⟩

theorem shutter_target (t : b.Target U) (d : U' ∈ disc b.w U) :
    b.shutter U' = 1 := by
  have d0 := disc_anti b.nonneg d
  have rad := mer_near (by kbnd [t.radius]) d0
  have r : r2 U' ≤ 1.084 := by
    rw [r2, ← mer_sq]
    have pos : 0 ≤ mer U' := K.sqrt_nonneg _
    kbnd [t.radius, rad, pos]
  unfold shutter
  rw [K.smoothTransition.one_of_one_le (by karith [r]), one_mul]
  have k := abs_le.mp (dust (b.scaled d))
  have e := t.band
  unfold Mount.Band at e
  split at e
  next h =>
    rw [← div_le_iff₀ b.pos, ← abs_of_pos b.pos, ← abs_div] at e
    rw [ite_eq_left h, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
      <;> karith [k, abs_le.mp e]
  next h =>
    have l := (le_div_iff₀ b.pos).mpr e.1
    rw [neg_div] at l
    have p : |U' 3-U 3| ≤ 1e-10 := dust ((mem_disc.mp d0).apply 3)
    rw [ite_eq_right h, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
    · karith [abs_le.mp p, e.2]
    · karith [k, l]

theorem Target.zone {b} {U} (t : Target b U) : b.Zone U :=
  b.shutter_zone (by rw [b.shutter_target t mem_disc_self]; exact one_ne_zero) mem_disc_self

theorem shutter_active {v} (a : Active (fun z => b.shutter z.2) (v, U)) : b.Zone U :=
  by_contra fun bad => a (mem_nhdsZ.mpr ⟨b.w, fun y d =>
    by_contra fun n => bad (b.shutter_zone n (by rw [disc_eq d]; exact mem_disc_self))⟩)

theorem step_price (x : K) : Price 0 (K.smoothTransition x) :=
  Price.one.of_le (K.smoothTransition.nonneg x) (K.smoothTransition.le_one x)

theorem shutter_price (U) : Price 0 (b.shutter U) := by
  unfold shutter
  rw [show (0:ℝ)=0+(0+0) by simp]
  split <;> exact (step_price _).mul ((step_price _).mul (step_price _))

theorem r2_price (h : mer U ≤ 5) : Price 0 (r2 U) := by
  rw [r2, ← mer_sq]
  have pos : 0 ≤ mer U := K.sqrt_nonneg _
  exact (show Price 0 (25:K) from Price.ofNat 25).of_le (sq_nonneg _) (by kbnd [h, pos])

theorem shutter_lifts : Lifts b.shutter := by
  have a : Lifts r2 :=
    ((LiftsOn.id.apply 2).pow _).add ((LiftsOn.id.apply 3).pow _)
  have k : Lifts (fun U : K4 => U 3 / b.l) := by
    simp_rw [div_eq_mul_inv]
    exact (LiftsOn.id.apply 3).mul (.const _)
  refine LiftsOn.mul (((LiftsOn.const _).add ((LiftsOn.const _).mul a)).smoothTransition) ?_
  by_cases i : b.m.inner
  · simp only [i, ite_true]
    exact LiftsOn.mul (.smoothTransition (.add (.const _) (.mul (.const _) k)))
      (.smoothTransition (.add (.const _) (.mul (.const _) k)))
  · simp only [i]
    exact LiftsOn.mul (.smoothTransition (.add (.const _) (.mul (.const _) k)))
      (.smoothTransition (.add (.const _) (.mul (.const _) (LiftsOn.id.apply 3))))

theorem arc_knob [ElemTheory] {x y : K} (p : Price 0 y)
    {g : K → K} (a : Arc g) (d : ∀ t ∈ delta, Price 0 (g t - g 0)) :
    Arc (fun t => K.smoothTransition (x+y*g t)) := by
  refine ((Arc.const _).add ((Arc.const _).mul a)).smoothTransition (fun t ht => ?_)
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  simpa only [add_zero] using p.mul (d t ht)

/-- Sharp in the core too: scaled transverse cost. -/
theorem shutter_arc [ElemTheory] {g : K → K4} (a : Arc g) (r : ∀ t ∈ delta, mer (g t) ≤ 5)
    (d : ∀ t ∈ delta, Price 0 (g t 3 / b.l - g 0 3 / b.l)) :
    Arc (fun t => b.shutter (g t)) := by
  have sr : Arc (fun t => g t 3 / b.l) := by
    simp_rw [div_eq_mul_inv]
    exact (a.apply 3).mul (.const _)
  have py t (ht : t ∈ delta) : Price 0 (g t 3) :=
    (Price.ofNat 5).of_abs_le ((sides _).2.trans ((r t ht).trans (le_abs_self _)))
  refine Arc.mul (arc_knob (Price.ofNat _).neg
    (((a.apply 2).pow _).add ((a.apply 3).pow _))
    (fun t ht => (r2_price (r t ht)).sub (r2_price (r _ zero_mem_delta)))) ?_
  by_cases i : b.m.inner
  · simp only [i, ite_true]
    exact Arc.mul (arc_knob (Price.ofNat _).neg sr d) (arc_knob (Price.ofNat _) sr d)
  · simp only [i]
    exact Arc.mul (arc_knob (Price.ofNat _).neg sr d)
      (arc_knob (Price.ofNat _) (a.apply 3) (fun t ht => (py t ht).sub (py _ zero_mem_delta)))

theorem shutter_hol [ElemTheory] (r : mer U ≤ 4) :
    Hol b.shutter (disc b.w U) :=
  fun _ a d => b.shutter_arc a
    (fun _ ht => (mer_near (by kbnd [r]) (disc_anti b.nonneg (d ht))).trans (by kbnd [r]))
    (fun _ ht => (b.scaled (by rw [disc_eq (d zero_mem_delta)]; exact d ht)).price)

/-- Width fitting the payload. -/
structure Room (r : ℝ) : Prop where
  fee : 10 ^ 30 * b.w ≤ r-b.d

def hush (Y : Fn) : Fn := fun z => b.shutter z.2 * Y z

def play (Y : Fn) := b.radio (b.hush Y)

/-- Requirements on the payload, before shuttering and broadcasting. -/
structure Payload (r p : ℝ) (Y : Fn) : Prop where
  lifts : Lifts (b.hush Y)
  price {U : K4} : b.Zone U → ∀ v, Price p (Y (v, U))
  hol {U : K4} : b.Zone U → ∀ v, Hol Y (b.window r (v, U))
  deck {U : K4} {z : K} : b.Zone U → z ∈ b.D → ∀ v, Y (v, U+shift 0 z) = Y (v, U)

variable {b} {p : ℝ}

theorem Room.net (rm : b.Room r) : b.w ≤ r-b.d := by linarith only [rm.fee, b.nonneg]

theorem Room.nonneg (rm : b.Room r) : 0 ≤ r-b.d := b.nonneg.trans rm.net

theorem Room.width (rm : b.Room r) : b.w ≤ r := rm.net.trans (sub_le_self _ b.d_nonneg)

namespace Payload

theorem signal [ElemTheory] (h : b.Payload r p Y) (rm : b.Room r) :
    b.Signal r (b.hush Y) where
  support n :=
    ((b.shutter_zone (mul_ne_zero_iff.mp n).1 mem_disc_self).radius).trans (by kbnd [])
  deck {_} d v {U} _ := by
    simp only [hush, b.shutter_add]
    by_cases n : b.shutter U = 0
    · rw [n, zero_mul, zero_mul]
    · rw [h.deck (b.shutter_zone n mem_disc_self) d]
  lifts := h.lifts
  hol {u} r := by
    by_cases z : b.Zone u.2
    · exact ((b.shutter_hol (by kbnd [r] : mer u.2 ≤ 4)).comp Hol.id.snd
        (fun y m => disc_anti rm.net m.2)).mul (h.hol z u.1)
    · refine (Hol.const 0).congr fun y m => (mul_eq_zero.mpr (.inl (by_contra fun n => z
        (b.shutter_zone n ?_)))).symm
      rw [disc_eq (disc_anti rm.net m.2)]
      exact mem_disc_self

theorem hush_price (h : b.Payload r p Y) (z) : Price p (b.hush Y z) := by
  unfold hush
  by_cases n : b.shutter z.2 = 0
  · rw [n, zero_mul]; exact .zero
  · simpa only [zero_add] using (b.shutter_price _).mul
      (h.price (b.shutter_zone n mem_disc_self) z.1)

end Payload

structure Reception (c : Climate) (b : Boat) (p : ℝ) (Y : Fn) : Prop where
  paid : Paid c p (b.play Y)
  broadcast : b.Broadcast (b.hush Y) (b.play Y)

theorem Payload.reception [ArcTheory] [ElemTheory] {c} (h : b.Payload c.w p Y)
    (rm : b.Room c.w) (extra : UniformZ c.w (b.play Y) → c.clear (b.play Y)) :
    Reception c b p Y where
  paid := {
    clear := extra ((h.signal rm).radio_width rm.width)
    price z := by
      obtain ⟨v, x⟩ := z
      have g := (h.signal rm).broadcast
      by_cases n : (b.play Y (v, x)) = 0
      · rw [n]; exact .zero
      obtain ⟨U, u, rfl⟩ := g.support n
      rw [play, g.play v (by kbnd [u])]
      exact h.hush_price _ }
  broadcast := (h.signal rm).broadcast

theorem Wind.scalar_hush {c} (h : b.Wind v v' i t z)
    (a : Reception c b p Y)
    (e : ∀ U, b.Zone U → Y (v', U+shift t z) = Y (v, U)) (x) :
    b.play Y (v', i.pos x) = b.play Y (v, x) :=
  h.scalar a.broadcast (fun U _ => by
    simp only [hush, b.shutter_add]
    by_cases n : b.shutter U = 0
    · rw [n, zero_mul, zero_mul]
    · rw [e _ (b.shutter_zone n mem_disc_self)]) x

def playV (b : Boat) (F : Flux) : Flux := fun z i => b.play (fun u => F u i) z

structure ReceptionV (c : Climate) (b : Boat) (p : ℝ) (F : Flux) : Prop where
  entry (i : Fin 4) : Reception c b p (fun u => F u i)

variable {c : Climate} {F : Flux}

theorem ReceptionV.eq (a : ReceptionV c b p F) (u : mer U ≤ 3) (v) :
    b.playV F (v, b.send U) = b.shutter U • F (v, U) :=
  funext fun i => (a.entry i).broadcast.play v u

theorem ReceptionV.far (a : ReceptionV c b p F) {x} (k : ¬b.Near x) (v) :
    b.playV F (v, x) = 0 :=
  funext fun i => (a.entry i).broadcast.far k v

theorem Wind.vector (h : b.Wind v v' i t z)
    (a : ReceptionV c b p F)
    (e : ∀ U, b.Zone U → F (v', U+shift t z) = i.m *ᵥ F (v, U)) (x) :
    b.playV F (v', i.pos x) = i.m *ᵥ b.playV F (v, x) := by
  by_cases p : b.Near x
  · obtain ⟨U, u, rfl⟩ := p
    have m : mer U ≤ 3 := by kbnd [u]
    rw [← h.send (by kbnd [u]), a.eq m, a.eq (by rwa [mer_add]), shutter_add, Matrix.mulVec_smul]
    by_cases n : b.shutter U = 0
    · rw [n, zero_smul, zero_smul]
    · rw [e _ (b.shutter_zone n mem_disc_self)]
  · rw [a.far (h.far p), a.far p, Matrix.mulVec_zero]

end Boat
end

/-!
## The label chart in a boat

Work in normalized labels. In particular a precursor is parametrized
by contracting last coordinate.
-/

section

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

namespace Boat

open Bow

variable (b : Boat)

variable {U a : K4} {r : ℝ} {v : Param} {t z : K}

def posX (v) (a) := b.send (b.trail v a)

/-- Normalized chart Jacobian. -/
def J (v) (a) := b.cfg.J (b.trail v a) * Bow.jac (b.trail v) a

/-- Primary labels. -/
structure Core (a : K4) : Prop where
  band : b.m.Band 0.4 2.1 0.64 (a 2)
  time : |a 3| ≤ 1.18

abbrev Line (a : K4) := b.m.Line a

abbrev slice (v) := b.law.path.slice v

theorem left (v a) : b.back v (b.trail v a) = a := (b.slice v).left a
theorem right (v U) : b.trail v (b.back v U) = U := (b.slice v).right U
theorem sent (v U) : b.posX v (b.back v U) = b.send U := by rw [posX, b.right]

theorem ray (v) (aL : b.Line a) : Ray b.ε b.m (b.γ v) (b.trail v) a :=
  (b.slice v).ray aL

theorem bound (v) (aL : b.Line a) : mer (b.trail v a) ≤ 3 :=
  (b.ray v aL).bound.trans (by kbnd [])

theorem speed : b.m.speed ∈ Set.Icc 0.99 1 := by
  unfold Mount.speed
  kbnd [b.ready.b]

theorem atom [GenericAPI.SizeTheory] {X Y : K4} {p : K} (h : Cart.size (X-Y) ≤ p) (i) :
    |X i - Y i| ≤ p :=
  by
    let j : Cart.Index K4 := ⟨i, ()⟩
    have a := Cart.abs_coord_le_size (X-Y) j
    exact a.trans h

theorem tiny_pow {n : ℕ} (hn : 2 ≤ n) : b.ε ^ n ≤ 0.00001 * b.l :=
  (pow_le_pow_of_le_one b.ready.pos.le (by kbnd [b.tiny]) hn).trans
    (by rw [pow_two]; exact mul_le_mul (by kbnd [b.tiny]) b.ready.small b.ready.pos.le (by kbnd []))

variable {b}

theorem Zone_flat (s : b.Zone U) :
    b.m.Band 0.36 2.3 0.61 (b.m.flatBack U 2) := by
  let p := 1000 / (1000 + U 2)
  have q : p ∈ Set.Icc 0.99 1.01 := by
    unfold p
    kbnd [(sides U).1.trans s.radius]
  rw [show b.m.flatBack U 2 = p * U 3 from mul_div_right_comm ..]
  have h := s.band
  unfold Mount.Band at *
  split at h
  next i =>
    rw [ite_eq_left i, abs_mul, abs_of_pos (by kbnd [q] : 0 < p)]
    exact (mul_le_mul q.2 h (abs_nonneg _) (by kbnd [])).trans (by karith [b.pos])
  next i =>
    rw [ite_eq_right i, ← mul_neg]
    constructor
    · exact (by karith [b.pos] : 2.3*b.l ≤ 0.99*(2.39*b.l)).trans
        (mul_le_mul q.1 h.1 (by karith [b.pos]) (by kbnd [q]))
    · kbnd [q, h.2, show 0 ≤ -U 3 from by karith [h.1, b.pos]]

private theorem widen {y y' i o r i' o' r'} (s : b.m.Band i o r y)
    (h : |y'-y| ≤ 0.00001*b.l) (g : i+0.01 ≤ i') (j : o'+0.01 ≤ o) (k : r+0.01 ≤ r') :
    b.m.Band i' o' r' y' := by
  unfold Mount.Band at *
  split at s
  next e =>
    rw [ite_eq_left e]
    exact abs_le.mpr ⟨by karith [abs_le.mp h, abs_le.mp s, b.pos, g*b.pos],
                       by karith [abs_le.mp h, abs_le.mp s, b.pos, g*b.pos]⟩
  next e =>
    rw [ite_eq_right e]
    exact ⟨by karith [abs_le.mp h, s.1, b.pos, j*b.pos],
           by karith [abs_le.mp h, s.2, b.ready.radius, k]⟩

private theorem flat_time (s : b.Zone U) :
    |b.m.flatBack U 3| ≤ 1.1 := by
  have h := Zone_flat s
  have y : |b.m.flatBack U 2| ≤ 1 := by
    unfold Mount.Band at h
    split at h
    · karith [h, b.ready.radius]
    · exact abs_le.mpr ⟨by karith [h.2], by karith [h.1, b.pos]⟩
  change |U 2 * radius (b.m.flatBack U 2) / (b.m.speed * 1000)| ≤ 1.1
  unfold radius
  kbnd [y, b.speed, (sides U).1.trans s.radius]

theorem Zone.scene (s : b.Zone U) : b.m.Scene U :=
  ⟨widen (Zone_flat s) (by rw [sub_self, abs_zero]; karith [b.pos])
    (by kbnd []) (by kbnd []) (by kbnd []), s.radius.trans (by kbnd [])⟩

theorem Zone.core [GenericAPI.SizeTheory] (s : b.Zone U) (v) :
    b.Core (b.back v U) := by
  have l := (b.slice v).scene s.scene
  have k i := (atom ((b.slice v).near_back l) i).trans (b.tiny_pow (by decide))
  refine ⟨widen (Zone_flat s) (k _) (by kbnd []) (by kbnd []) (by kbnd []), ?_⟩
  have y := abs_le.mp (flat_time s)
  exact abs_le.mpr ⟨by karith [abs_le.mp (k 3), y, b.ready.radius],
                     by karith [abs_le.mp (k 3), y, b.ready.radius]⟩

theorem Core.lines (h : b.Core a) {q} (d : q ∈ disc b.w a) : b.Line q := by
  have y := dust (b.scaled (U := fun i => a 2)
    (U' := fun i => q 2) (high_pi_iff.mpr fun _ => (mem_disc.mp d).apply 2))
  rw [← sub_div, abs_div, abs_of_pos b.pos] at y
  have e : |q 3 - a 3| ≤ 1e-10 := dust ((mem_disc.mp d).apply 3 |>.mono b.nonneg)
  exact ⟨widen h.band (((div_le_iff₀ b.pos).mp y).trans (by karith [b.pos]))
    (by kbnd []) (by kbnd []) (by kbnd []),
    abs_le.mpr ⟨by karith [abs_le.mp h.time, abs_le.mp e],
      by karith [abs_le.mp h.time, abs_le.mp e]⟩⟩

theorem Core.line (h : b.Core a) : b.Line a := h.lines mem_disc_self

/-- Contract last coordinate. -/
def tick (t : K) (a : K4) : K4 := setTime a (t*a 3)

abbrev dial : Set K := Set.Icc 0 1

theorem tick_line (h : b.Line a) (ht : t ∈ dial) : b.Line (tick t a) :=
  ⟨h.1, show |t*a 3| ≤ 2.1 by kbnd [h.2, show t ∈ Set.Icc 0 1 from ht]⟩

theorem tick_tick (s t a) : tick s (tick t a) = tick (s*t) a := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact (mul_assoc ..).symm

theorem tick_add (s a t z) : tick s (a + shift t z) = tick s a + shift t z := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change s * (a 3+0) = s*a 3+0
    rw [add_zero, add_zero]

variable (b)

/-- Child→parent incidence. -/
def Reach (z y : Here) : Prop :=
  ∃ v a t, b.Line a ∧ t ∈ dial ∧ z = (v, b.posX v (tick t a)) ∧ y = (v, b.posX v a)

variable {b}

/-- Physical overlap comes only from deck translations. -/
theorem overlap {V} (u : mer U ≤ 3) (w : mer V ≤ 3) (e : b.send U = b.send V) :
    ∃ z ∈ b.D, V = U + shift 0 z := by
  obtain ⟨i, p⟩ : ∃ i, 0 < b.cfg.share i (b.send U) := by
    by_contra! n
    have k := Finset.sum_nonpos (s := Finset.univ) (fun i _ => n i)
    rw [b.port.total u] at k
    exact not_le_of_gt zero_lt_one k
  obtain ⟨z, d, k⟩ := b.port.recover u p
  rw [e] at p
  obtain ⟨z', d', k'⟩ := b.port.recover w p
  refine ⟨_, b.port.sub d d', ?_⟩
  have h : shift 0 (z-z') = shift 0 z - shift 0 z' := by
    funext j
    fin_cases j <;> simp [shift]
  change b.cfg.port U = _ at e
  rw [h, ← add_sub_assoc, ← k, e, k', add_sub_cancel_right]

variable [ArcTheory]

theorem Wind.trail {v' i} (h : b.Wind v v' i t z) (a) :
    b.trail v' (a+shift t z) = b.trail v a + shift t z :=
  h.path.trail a

theorem Wind.back {v' i} (h : b.Wind v v' i t z) (U) :
    b.back v' (U+shift t z) = b.back v U + shift t z :=
  h.path.back U

theorem Wind.posX {v' i} (h : b.Wind v v' i t z) (l : b.Line a) :
    b.posX v' (a+shift t z) = i.pos (b.posX v a) := by
  change b.send ((b.path v').trail _) = _
  rw [h.path.trail]
  exact h.send ((b.bound v l).trans (by kbnd []))

theorem Reach.trans {x y z} (h : b.Reach x y) (k : b.Reach y z) : b.Reach x z := by
  obtain ⟨v, a, s, l, ds, rfl, rfl⟩ := h
  obtain ⟨v', c, t, m, dt, e, rfl⟩ := k
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  obtain ⟨z, d, q⟩ := overlap (b.bound v (tick_line m dt)) (b.bound v l) e.symm
  have h : a = tick t c + shift 0 z := by
    calc
      _ = b.back v (b.trail v a) := (b.left ..).symm
      _ = _ := by rw [q, (deck d v).back, b.left]
  have dd : s*t ∈ dial := ⟨mul_nonneg ds.1 dt.1, (mul_le_of_le_one_left dt.1 ds.2).trans dt.2⟩
  refine ⟨v, c, _, m, dd, ?_, rfl⟩
  rw [h, tick_add, tick_tick, (deck d v).posX (tick_line m dd), Iso.pos_ident]

/-! ### Width -/

variable (b)
abbrev skies : Flux := fun z => b.trail z.1 z.2
abbrev astern : Flux := fun z => b.back z.1 z.2
abbrev go : Flux := fun z => b.posX z.1 z.2

theorem trail_disc (rm : b.Room r) (u) :
    Set.MapsTo b.skies (disc (r-b.d) u) (disc (r-b.d) (b.skies u)) := by
  intro y d
  simpa only [mem_disc, zero_add] using
    (b.law.path.trail.hol u).high_sub_of_difZ (fun z _ v => b.law.path.trail_rate z)
      (disc_anti rm.fee d) mem_disc_self (mem_disc.mp d)

theorem back_disc (rm : b.Room r) (u) :
    Set.MapsTo b.astern (disc (r-b.d) u) (disc (r-b.d) (b.astern u)) := by
  intro y d
  simpa only [mem_disc, zero_add] using
    (b.law.path.back.hol u).high_sub_of_difZ (fun z _ v => b.law.path.back_rate z)
      (disc_anti rm.fee d) mem_disc_self (mem_disc.mp d)

theorem go_width (rm : b.Room r) : UniformZ (r-b.d) b.go where
  lifts := b.warm.port.lifts.comp b.law.path.trail.lifts (fun _ _ => trivial)
  hol u := ((b.warm.port.hol _).mono (disc_anti rm.net)).comp
    ((b.law.path.trail.hol u).mono (disc_anti rm.fee)) (b.trail_disc rm u)

theorem go_disc (rm : b.Room r) (l : b.Line a) (v) :
    Set.MapsTo b.go (disc (r-b.d) (v, a)) (disc r (b.posX v a)) := by
  intro z d
  have k := b.send_disc (b.bound v l) rm.net (Y := b.skies z) (b.trail_disc rm (v, a) d)
  rw [show b.d + (r-b.d) = r by abel] at k
  exact k

omit [ArcTheory] in
theorem window_disc (r u) : b.window r u ⊆ disc (r-b.d) u :=
  fun _ d => High.pair ((mem_disc.mp d.1).mono (sub_le_self _ b.d_nonneg)) d.2

theorem trail_at (v a) : HolAt (b.trail v) a :=
  HolAt.comp (f := fun y => (v, y))
    (show HolAt b.skies (v, a) from ⟨_, b.law.path.trail.hol _⟩)
    ⟨0, .pair (.const _) .id⟩

theorem pos_at (v a) : HolAt (b.posX v) a :=
  HolAt.comp (f := b.trail v) (show HolAt b.send _ from ⟨_, b.warm.port.hol _⟩) (b.trail_at v a)

theorem derivative (v a h) :
    HasDifZ (b.posX v) a h (b.cfg.len • (b.J v a *ᵥ h)) := by
  have t := (tangent (b.trail_at v a) h).comp
    (show HolAt b.send _ from ⟨_, b.warm.port.hol _⟩)
  rw [(b.has_send _ _).difZ, Matrix.mulVec_mulVec] at t
  exact t

theorem J_eq (v a) :
    b.J v a = b.cfg.len⁻¹ • Bow.jac (b.posX v) a := by
  apply matrix_ext
  intro h
  rw [Matrix.smul_mulVec, ← (tangent (b.pos_at v a) h).difZ,
    (b.derivative _ _ _).difZ, smul_smul, inv_mul_cancel₀ b.length, one_smul]

theorem J_width [RawTheory] (rm : b.Room r) :
    UniformZ (r-b.d) (fun z : Here => b.J z.1 z.2) := by
  simp_rw [b.J_eq]
  exact uniform_matrix.mpr fun i j => ((b.go_width rm).dx j).linear
    (b.cfg.len⁻¹ • LinearMap.proj i)

omit [ArcTheory] in
/-- Also applies with no line hypothesis. -/
theorem J_det {v a} (m : mer (b.trail v a) ≤ 3) : Low 0 (b.J v a).det := by
  rw [J, Matrix.det_mul]
  simpa only [add_zero] using (b.warm.det (m.trans (by kbnd []))).mul ((b.slice v).trail_low a)

theorem J_price {v a} (m : mer (b.trail v a) ≤ 3) : Price 0 (b.J v a) := by
  have d (j) : Price 0 (Bow.pd j (b.trail v) a) := by
    have k := ((HasDifZ.const v).pair (HasDifZ.id (x := a) (v := Pi.single j 1))).comp
      (show HolAt b.skies _ from ⟨_, b.law.path.trail.hol _⟩)
    change Price 0 (difZ (fun x => b.skies (v, x)) a (Pi.single j 1))
    rw [k.difZ]
    refine b.law.path.trail_rate _ (.pair .zero (price_pi_iff.mpr fun i => ?_))
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have k : Price 0 (Bow.jac (b.trail v) a) :=
    price_matrix_iff.mpr fun i j => (d j).apply i
  simpa only [J, add_zero] using (b.warm.J (m.trans (by kbnd []))).mul k

theorem Wind.frame {b v v' i t z} (h : Wind b v v' i t z) (m : mer (b.trail v a) ≤ 3) :
    b.J v' (a+shift t z) = i.m * b.J v a := by
  have eq : Bow.jac (b.trail v') (a+shift t z) = Bow.jac (b.trail v) a := by
    apply matrix_ext
    intro w
    have k := ((HasDifZ.id (x:=a) (v:=w)).add (HasDifZ.const (shift t z))).comp
      (b.trail_at v' _)
    have l := (tangent (b.trail_at v a) w).add (HasDifZ.const (shift t z))
    simp_rw [add_zero, h.trail] at k
    rw [add_zero] at l
    rw [← (tangent (b.trail_at v' _) w).difZ, ← k.difZ, l.difZ]
  rw [Boat.J, eq, h.trail, h.J m, Boat.J, mul_assoc]

/-! ### Broadcasting scalar primitives -/

/-- Descendant at contracted last label. -/
def child (z : Here) (t : K) : Here :=
  (z.1, b.posX z.1 (tick t (b.back z.1 z.2)))

def string (f : Fn) : Fn := fun z =>
  b.cfg.len * b.astern z 3 * ∫ᶻ t, f (b.child z t) ∂unitZ

omit [ArcTheory] in
theorem tick_disc (ht : t ∈ dial) (q a) :
    Set.MapsTo (tick t) (disc q a) (disc q (tick t a)) := by
  have p : Price 0 t := Price.one.of_le ht.1 ht.2
  intro c d
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (mem_disc.mp d).apply 0
  · exact (mem_disc.mp d).apply 1
  · exact (mem_disc.mp d).apply 2
  · change High q (t*c 3 - t*a 3)
    rw [← mul_sub, mul_comm]
    have h : High q (c 3 - a 3) := (mem_disc.mp d).apply 3
    simpa only [add_zero] using h.mul_price p

theorem child_lifts (rm : b.Room r) : Lifts (Function.uncurry b.child) := by
  have h : Lifts (fun z : Here × K => b.astern z.1) :=
    b.law.path.back.lifts.comp LiftsOn.id.fst (fun _ _ => trivial)
  refine LiftsOn.pair LiftsOn.id.fst.fst
    ((b.go_width rm).lifts.comp (.pair LiftsOn.id.fst.fst
      (show Lifts (fun z : Here × K => tick z.2 (b.astern z.1)) from ?_)) (fun _ _ => trivial))
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact h.apply 2
  · exact LiftsOn.id.snd.mul (h.apply 3)

theorem child_window (rm : b.Room r) (ht : t ∈ dial) (u : Here) (l : b.Line (b.astern u)) :
    Hol (fun z => b.child z t) (b.window r u) ∧
    Set.MapsTo (fun z => b.child z t) (b.window r u) (disc r (b.child u t)) := by
  let ψ (z : Here) : Here := (z.1, tick t (b.astern z))
  have reach : Set.MapsTo ψ (b.window r u) (disc (r-b.d) (ψ u)) :=
    by
      intro z d
      have e := b.window_disc r u d
      have w := tick_disc ht _ _ (b.back_disc rm u e)
      exact High.pair (mem_disc.mp e).fst (mem_disc.mp w)
  change Hol (fun z => (z.1, b.go (ψ z))) _ ∧ _
  refine ⟨Hol.id.fst.pair (((b.go_width rm).hol (ψ u)).comp ?_ reach),
    fun z d => by
      have e := b.go_disc rm (tick_line l ht) u.1 (a := tick t (b.astern u))
        (show ψ z ∈ disc _ (ψ u) from reach d)
      exact High.pair (mem_disc.mp d.1) (mem_disc.mp e)⟩
  have h := ((b.law.path.back.hol u).mono (disc_anti rm.fee)).mono (b.window_disc _ _)
  refine Hol.id.fst.pair (hol_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact h.apply 2
  · exact (Hol.const _).mul (h.apply 3)

variable {b} {f : Fn} {c : Climate} {p : ℝ}

theorem Wind.string {v' i} (h : b.Wind v v' i t z)
    (j : ∀ x, f (v', i.pos x) = f (v, x))
    (l : b.Line (b.back v U)) : b.string f (v', U+shift t z) = b.string f (v, U) := by
  unfold Boat.string astern
  rw [h.back, Pi.add_apply, show shift t z 3 = 0 from rfl, add_zero]
  congr 1
  refine integralZ_congr' (fun s ds => ?_)
  rw [unitZ_set_k] at ds
  unfold child
  change f (v', b.posX v' (tick s (b.back v' _))) = _
  rw [h.back, tick_add, h.posX (tick_line l ds), j]

theorem child_lifts_slice (rm : b.Room r) (fL : Lifts f) (z) :
    Lifts (fun t => f (b.child z t)) :=
  (fL.comp (b.child_lifts rm) (fun _ _ => trivial)).comp
    (.pair (.const z) .id) (fun _ _ => trivial)

variable [IntegrationTheory]

theorem string_lifts (rm : b.Room r) (fL : Lifts f) : Lifts (b.string f) :=
  ((LiftsOn.const _).mul (b.law.path.back.lifts.apply 3)).mul
    (liftsOn_boxZ (.const _) (.const _)
      ((fL.comp (b.child_lifts rm) (fun _ _ => trivial)).mono
        (Set.subset_univ _)))

theorem string_payload [GenericAPI.SizeTheory] [GenericAPI.BoundTheory]
    (rm : b.Room c.w) (h : Paid c p f) : b.Payload c.w p (b.string f) where
  lifts := (b.shutter_lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul
    (string_lifts rm (c.uniform h.clear).lifts)
  deck z d v := (deck d v).string (by simp) (z.core v).line
  price {U} z v := by
    have m : Price 0 (unitZ (A := K)).mass := by rw [unitZ_mass]; exact .one
    have q : Price 0 (b.astern (v, U) 3) :=
      (Price.ofNat 2).of_abs_le ((z.core v).time.trans (show (1.18 : K) ≤ |2| by kbnd []))
    have k := price_integralZ_finite m
      ((child_lifts_slice rm (c.uniform h.clear).lifts (v, U)).restrict _)
      (fun _ _ => h.price _)
    simpa only [zero_add, string] using (b.scale.mul q).mul k
  hol {U} z v := by
    have k := c.uniform h.clear
    have d := ((b.law.path.back.hol (v, U)).mono (disc_anti rm.fee)).mono (b.window_disc _ _)
    change Hol (fun y => b.cfg.len*b.astern y 3*∫ᶻ t, f (b.child y t) ∂unitZ) _
    refine ((Hol.const b.cfg.len).mul (d.apply 3)).mul (hol_integralZ
      (f := fun y t => f (b.child y t)) ?_
      (fun y _ => ((child_lifts_slice rm k.lifts y).restrict _).integrableZ))
    intro t ht
    rw [unitZ_set_k] at ht
    obtain ⟨g, re⟩ := b.child_window rm ht (v, U) (z.core v).line
    exact (k.hol _).comp g re

omit [IntegrationTheory] in
theorem tail [GenericAPI.SizeTheory] (rm : b.Room c.w) (h : Paid c p f)
    (recvd : Reception c b p (b.string f))
    (u : mer U ≤ 2) (act : Active (b.play (b.string f)) (v, b.send U)) :
    b.Zone U ∧ ∃ y, b.Reach y (v, b.send U) ∧ Active f y := by
  have k := recvd.broadcast.active (by kbnd [u]) act
  change Active (fun z => b.shutter z.2 • b.string f z) _ at k
  obtain ⟨s, a⟩ := k.smul
  have zone := b.shutter_active s
  have l := (zone.core v).line
  refine ⟨zone, ?_⟩
  by_contra! ne
  apply a
  refine mem_nhdsZ.mpr ⟨c.w-b.d, fun V d => ?_⟩
  refine mul_eq_zero.mpr (.inr ((integralZ_congr' ?_).trans (integralZ_zero unitZ)))
  intro t ht
  rw [unitZ_set_k] at ht
  have e := not_not.mp (ne (b.child (v, U) t) ⟨v, b.back v U, t, l, ht, rfl, by rw [b.sent]⟩)
  have g := (h.slice (b.child (v, U) t)).eqOn_disc_of_eventuallyEq (Hol.const _) e
  have w := (b.child_window rm ht (v, U) l).2
    (show (v, V) ∈ _ from ⟨mem_disc_self, d⟩)
  exact g (mem_disc.mpr (mem_disc.mp w).snd)

omit [IntegrationTheory] in
/-- Reception is exact as a germ near any primary incidence
with shutter plateau. -/
theorem target_germ (t : b.Target (b.trail v a)) :
    ∀ᶠ q in nhdsZ a, mer (b.trail v q) ≤ 3 ∧ b.shutter (b.trail v q) = 1 := by
  obtain ⟨r, k⟩ := (b.trail_at v a).contAtZ b.w
  refine mem_nhdsZ.mpr ⟨r, fun q d => ⟨?_, b.shutter_target t (k d)⟩⟩
  have h := mer_near (by kbnd [t.radius]) (disc_anti b.nonneg (k d))
  kbnd [t.radius, h]

private theorem prefix_der (rm : b.Room r) (h : Lifts f) (v a) :
    HasDifZ (fun q => b.string f (v, b.trail v q)) a (Pi.single 3 1)
      (b.cfg.len * f (v, b.posX v a)) := by
  let F := fun s => f (v, b.posX v (setTime a s))
  have l : Lifts (fun s => setTime a s) := by
    refine LiftsOn.pi fun i => ?_
    fin_cases i
    · exact .const (a 0)
    · exact .const (a 1)
    · exact .const (a 2)
    · exact .id
  have k := (b.go_width rm).lifts.comp (.pair (.const v) l) (fun _ _ => trivial)
  have g : Lifts F := h.comp (.pair (.const v) k) (fun _ _ => trivial)
  have e (s) : b.string f (v, b.trail v (setTime a s)) =
      b.cfg.len * integralZ (boxZ 0 s) F := by
    rw [boxZ_eq_unitZ (g.restrict _), Cart.content_k, sub_zero]
    simp only [string, astern, child, b.left]
    rw [mul_assoc]
    refine congrArg (fun x => b.cfg.len * (s*x)) (integralZ_congr' fun t _ => ?_)
    have box : Cart.boxMap 0 s t = t*s := by
      have k := Cart.coord_boxMap 0 s t ()
      change Cart.boxMap _ _ _ = 0+(s-0)*t at k
      rw [k, zero_add, sub_zero, mul_comm]
    rw [box]
    rfl
  have d := (HasDifZ.const b.cfg.len).mul
    (hasDifZ_primitive (a := 0) (b := a 3) g (Set.subset_univ _) NearZ.univ)
  have ha : F (a 3) = f (v, b.posX v a) := by
    have : setTime a (a 3) = a := by funext i; fin_cases i <;> rfl
    unfold F; rw [this]
  rw [zero_mul, zero_add, ha] at d
  refine d.congr_line (.of_forall fun t => ?_)
  have eq : a+t • (Pi.single 3 1 : K4) = setTime a (a 3 + t • (1 : K)) := by
    funext i; fin_cases i <;> simp [setTime]
  rw [eq, e]

theorem beat (rm : b.Room c.w) (h : Paid c p f)
    (recvd : Reception c b p (b.string f))
    (t : b.Target (b.trail v a)) :
    (b.J v a *ᵥ Pi.single 3 1) ⬝ᵥ Split.grad (b.play (b.string f)) (v, b.posX v a) =
      f (v, b.posX v a) := by
  have k := (prefix_der rm (c.uniform h.clear).lifts v a).congr
    (g := fun q => b.play (b.string f) (v, b.posX v q)) ((target_germ t).mono fun q w => by
      change b.string f (v, b.trail v q) = b.play _ (v, b.send _)
      rw [recvd.broadcast.play v w.1, hush, w.2, one_mul])
  have d := (b.derivative v a (Pi.single 3 1)).comp
    (recvd.paid.atSlice (v, b.posX v a))
  rw [(recvd.paid.hasDir (v, b.posX v a) _).difZ,
    dotProduct_smul, smul_eq_mul, dotProduct_comm] at d
  exact mul_left_cancel₀ b.length (d.difZ.symm.trans k.difZ)

end Boat
end

/-!
## The soundboard

The frame payloads for the C-layer divergence solver. These are
rational in the metric and position Jacobian. We check their
analytic, covariance and optical properties on the needed region,
giving broadcastable harp data on each pencil (`Boat`).

Here we also record the criterion on allowed broadcasts
(`Band`).
-/

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

namespace Boat

open Bow

variable (b : Boat)

def staff : Mat := fun z => b.J z.1 (b.astern z)
def base : Mat := fun z => b.g (z.1, b.send z.2)

def volume : Fn := fun z => (b.staff z).det
def density : Fn := fun z => (b.volume z)⁻¹
def pair : Mat := fun z => (b.staff z)ᵀ * b.base z

inductive Row where
  | velocity
  | low (i : Fin 4)
  | high (i : Fin 4)

def line : Row → Flux
  | .velocity => fun z => (b.staff z).col 3
  | .low i => fun z => b.volume z • (b.pair z).row i
  | .high i => fun z => b.density z • ((b.pair z)⁻¹).col i

inductive Note where
  | volume
  | density
  | entry (row : Row) (j : Fin 4)

def note : Note → Fn
  | .volume => b.volume
  | .density => b.density
  | .entry r j => fun z => b.line r z j

variable {U a : K4} {v v' : Param} {z : Here} {r : ℝ}

theorem base_price (z) : Price 0 (b.base z) := b.warm.price _ _
theorem base_lifts : Lifts b.base :=
  b.warm.metric.lifts.comp
    (.pair LiftsOn.id.fst (b.warm.port.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)))
    (fun _ _ => trivial)

theorem sent_trail {u} (e : mer u ≤ 3) (v) : mer (b.trail v (b.astern (v, u))) ≤ 3 := by
  rw [astern, b.right]; exact e

theorem staff_price [ArcTheory] (m : mer z.2 ≤ 3) : Price 0 (b.staff z) :=
  b.J_price (b.sent_trail m _)

theorem volume_price [ArcTheory] (m : mer z.2 ≤ 3) : ExactPrice 0 (b.volume z) :=
  ⟨by simpa only [mul_zero, volume] using (b.staff_price m).detZ,
    b.J_det (b.sent_trail m _)⟩

theorem pair_price [ArcTheory] (m : mer z.2 ≤ 3) : Price 0 (b.pair z) := by
  simpa only [pair, add_zero] using (b.staff_price m).transposeZ.mul (b.base_price z)

theorem base_low [GenericTheory] (m : mer z.2 ≤ 3) : Low 0 (b.base z).det := by
  have k := (b.warm.bounds.slice z.1).metric (m.trans (by kbnd []))
  have d := b.tiny_pow (show 2 ≤ 5500 from by decide)
  have l := (sound_of_near (k.trans (d.trans (by karith [b.ready.radius])))).det.low
  rw [Bow.Setup.metric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at l
  have p := (b.warm.J (m.trans (by kbnd []))).detZ
  rw [mul_zero] at p
  intro h
  have e := (p.mul_high h).mul_price p
  rw [add_zero, add_zero] at e
  exact l e

theorem det_pair [ArcTheory] [GenericTheory] (m : mer z.2 ≤ 3) :
    ExactPrice 0 (b.pair z).det := by
  refine ⟨by simpa only [mul_zero] using (b.pair_price m).detZ, ?_⟩
  rw [pair, Matrix.det_mul, Matrix.det_transpose]
  simpa only [volume, add_zero] using (b.volume_price m).low.mul (b.base_low m)

theorem note_price [ArcTheory] [GenericTheory] (m : mer z.2 ≤ 3) (n) :
    Price 0 (b.note n z) := by
  have p := b.pair_price m
  have d := b.volume_price m
  have de : Price 0 (b.density z) := by simpa only [neg_zero, density] using d.low.inv
  cases n with
  | volume => exact d.price
  | density => exact de
  | entry r j =>
    cases r with
    | velocity => exact (b.staff_price m).entry j 3
    | low i =>
      have a := d.price.mul (p.entry i j)
      rw [add_zero] at a; exact a
    | high i =>
      have a := de.mul ((p.matrix_invZ (b.det_pair m).low).entry j i)
      simp only [neg_zero, mul_zero, add_zero] at a
      exact a

/-- Address clipping used only to see liftability. -/
def ticket (u : Here) : Here :=
  (u.1, K.smoothTransition (5-r2 u.2) • u.2)

theorem ticket_lifts : Lifts ticket :=
  LiftsOn.id.fst.pair ((((LiftsOn.const _).sub
    (((LiftsOn.id.snd.apply 2).pow _).add ((LiftsOn.id.snd.apply 3).pow _))).smoothTransition).smul LiftsOn.id.snd)

theorem ticket_self (m : mer z.2 ≤ 2) : ticket z = z := by
  have k : 1 ≤ 5-r2 z.2 := by
    rw [r2, ← mer_sq]
    have pos : 0 ≤ mer z.2 := K.sqrt_nonneg _
    kbnd [m, pos]
  rw [ticket, K.smoothTransition.one_of_one_le k, one_smul]

theorem ticket_mer (z) : mer (ticket z).2 ≤ 3 := by
  let c := K.smoothTransition (5-r2 z.2)
  have g : c ∈ Set.Icc 0 1 := ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  refine le_of_sq_le_sq ?_ (by kbnd [])
  rw [mer_sq]
  change (c*_) ^ 2 + (c*_) ^ 2 ≤ _
  rw [mul_pow, mul_pow c, ← mul_add]
  by_cases e : 5 ≤ r2 z.2
  · rw [show c = 0 from K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e)]
    norm_num
  · exact (mul_le_mul_of_nonneg_left (not_le.mp e).le (sq_nonneg c)).trans (by kbnd [g])

variable [ArcTheory] [GenericTheory] [RawTheory]

theorem note_lifts (rm : b.Room r) (n) : Lifts (b.hush (b.note n)) := by
  let region := {u : Here | mer u.2 ≤ 3}
  suffices h : LiftsOn (b.note n) region by
    have k : Lifts (fun z => b.shutter z.2 * b.note n (ticket z)) :=
      (b.shutter_lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mul
        (h.comp ticket_lifts (fun z _ => ticket_mer z))
    refine k.congr fun z _ => ?_
    dsimp only
    unfold hush
    by_cases e : b.shutter z.2 = 0
    · rw [e, zero_mul, zero_mul]
    rw [ticket_self ((b.shutter_zone e mem_disc_self).radius.trans (by kbnd []))]
  have bt : Lifts (fun z : Here => (z.1, b.astern z)) :=
    LiftsOn.id.fst.pair b.law.path.back.lifts
  have s := (b.J_width rm).lifts.comp bt (fun _ _ => trivial)
  change Lifts b.staff at s
  have p : Lifts b.pair :=
    (LiftsOn.matrix (fun i j => s.entry j i)).mul b.base_lifts
  have d : LiftsOn b.volume region := by
    obtain ⟨F, f⟩ := s.restrict region
    exact ⟨fun x => (F x).det, fun {_} z {_} k => (f z k).det⟩
  have e : LiftsOn b.density region := d.inv (fun _ h => (b.volume_price h).ne_zero)
  cases n with
  | density => exact e
  | volume => exact d
  | entry r j =>
    cases r with
    | velocity => exact (s.restrict region).entry j 3
    | low i => exact d.mul ((p.restrict region).entry i j)
    | high i =>
      have q : LiftsOn (fun z => (b.pair z)⁻¹) region := by
        obtain ⟨F, f⟩ := p.restrict region
        exact ⟨fun x => (F x)⁻¹, fun {_} z {_} k => (f z k).inv_mat (b.det_pair z).ne_zero⟩
      exact e.mul (q.entry j i)

theorem note_hol (rm : b.Room r) (m : mer z.2 ≤ 2) (n) :
    Hol (b.note n) (b.window r z) := by
  have shift {y} (d : y ∈ b.window r z) : mer y.2 ≤ 3 :=
    (mer_near (by kbnd [m]) (disc_anti rm.nonneg d.2)).trans (by kbnd [m])
  have g : Hol b.base (b.window r z) := by
    have h : Hol (fun y => (y.1, b.send y.2)) (b.window r z) :=
      Hol.id.fst.pair ((b.warm.port.hol z.2).comp Hol.id.snd (fun _ d => disc_anti rm.net d.2))
    have k := (b.warm.metric.hol (z.1, b.send z.2)).comp h (fun _ d =>
      High.pair (disc_anti rm.width d.1)
        (disc_anti (rm.net.trans (le_add_of_nonneg_left b.d_nonneg))
          (b.send_disc (by kbnd [m]) rm.net d.2)))
    exact k
  have s : Hol b.staff (b.window r z) := by
    have h : Hol (fun y => (y.1, b.astern y)) (b.window r z) :=
      Hol.id.fst.pair (((b.law.path.back.hol z).mono (disc_anti rm.fee)).mono (b.window_disc _ _))
    have k := ((b.J_width rm).hol (z.1, b.astern z)).comp h (fun y d =>
      High.pair (mem_disc.mp (b.window_disc _ _ d)).fst (b.back_disc rm z (b.window_disc _ _ d)))
    exact k
  have p : Hol b.pair (b.window r z) := s.transposeZ.mul g
  have d : Hol b.volume (b.window r z) := s.detZ
  have e : Hol b.density (b.window r z) := d.inv (fun _ w => b.volume_price (shift w))
  cases n with
  | density => exact e
  | volume => exact d
  | entry r j =>
    cases r with
    | velocity => exact s.entryZ j 3
    | low i => exact d.mul (p.entryZ i j)
    | high i => exact e.mul ((p.matrix_invZ (fun _ w => b.det_pair (shift w))).entryZ j i)

variable {b}
namespace Wind
variable {t u : K} {i : Iso} (h : b.Wind v v' i t u)
include h

omit [GenericTheory] [RawTheory] in
section

theorem staff (m : mer U ≤ 3) :
    b.staff (v', U+shift t u) = i.m * b.staff (v, U) := by
  unfold Boat.staff astern
  rw [h.back, h.frame (by rwa [b.right])]

theorem volume (m : mer U ≤ 3) :
    b.volume (v', U+shift t u) = b.volume (v, U) := by
  rw [Boat.volume, h.staff m, Matrix.det_mul, h.det, one_mul]
  rfl

theorem density (m : mer U ≤ 3) :
    b.density (v', U+shift t u) = b.density (v, U) := by
  rw [Boat.density, h.volume m]
  rfl

theorem pair (m : mer U ≤ 3) :
    b.pair (v', U+shift t u) = b.pair (v, U) * i.mᵀ := by
  unfold Boat.pair base
  rw [h.staff m, h.send (by kbnd [m]), h.field, Matrix.transpose_mul]
  simp only [← mul_assoc]
  rw [mul_assoc _ i.mᵀ, i.orth, mul_one]

theorem line (m : mer U ≤ 3) (r) :
    b.line r (v', U+shift t u) = i.m *ᵥ b.line r (v, U) := by
  cases r with
  | velocity => simp only [Boat.line, h.staff m]; rfl
  | low j =>
    simp only [Boat.line, h.volume m, h.pair m, Matrix.mulVec_smul]
    congr 1
    exact Matrix.vecMul_transpose i.m ((b.pair (v, U)).row j)
  | high j =>
    simp only [Boat.line, h.density m, h.pair m, Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv i.orth', Matrix.mulVec_smul]
    rfl

end
end Wind

theorem note_payload (rm : b.Room r) (n) : b.Payload r 0 (b.note n) where
  lifts := b.note_lifts rm n
  price z _ := b.note_price (z.radius.trans (by kbnd [])) _
  hol z _ := b.note_hol rm (z.radius.trans (by kbnd [])) _
  deck {U t} z d v := by
    have h := deck d v
    have m : mer U ≤ 3 := by kbnd [z.radius]
    cases n with
    | volume => exact h.volume m
    | density => exact h.density m
    | entry r j =>
      simp only [note, h.line m, Iso.m_ident, Matrix.one_mulVec]

/-! ### The affine chart in physical label units -/

open Cal EE.Spot

omit [RawTheory] [GenericTheory] in
section

def unit (b : Boat) (y : K4) : K4 := b.cfg.len⁻¹ • y
def chart (b : Boat) (v : Param) (y : K4) : K4 := b.posX v (b.unit y)

omit [ArcTheory] in
theorem unit_at (b : Boat) (y) : HolAt b.unit y :=
  ⟨0, (Hol.const _).smul .id⟩

theorem chart_at (b : Boat) (v y) : HolAt (b.chart v) y :=
  (b.pos_at v _).comp (b.unit_at y)

theorem chart_der (b : Boat) (v y w) :
    HasDifZ (b.chart v) y w (b.J v (b.unit y) *ᵥ w) := by
  have k := ((HasDifZ.id (x:=y) (v:=w)).const_smul b.cfg.len⁻¹).comp (b.pos_at v _)
  rw [(b.derivative _ _ _).difZ, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ b.length, one_smul] at k
  exact k

theorem Jac_eq (b : Boat) (v y) : Jac (b.chart v) y = b.J v (b.unit y) := by
  ext i j
  simp only [Jac, Matrix.of_apply, D_zoom, ((b.chart_der _ _ _).apply i).difZ,
    Matrix.mulVec_single_one, Matrix.col_apply]

theorem jac_eq (b : Boat) (v y) : EE.Spot.jac K (b.chart v) y = b.J v (b.unit y) := by
  rw [EE.Spot.jac, b.Jac_eq]
  ext i j
  simp

variable {y : K4}

theorem isChart (l : b.Line (b.unit y)) (v) : IsChartAt (b.chart v) y where
  nice i := (b.chart_at ..).apply i
  det_ne := by rw [b.Jac_eq]; exact (b.J_det (b.bound v l)).ne_zero

def pulled (b : Boat) (v : Param) :=
  pull (b.chart v) (freeze b.g v)

theorem pull_row (l : b.Line (b.unit y)) (v i) :
    b.pulled v y 3 i = -b.m.opt (b.unit y) i := by
  have k :
      b.pulled v y = (Bow.jac (b.trail v) (b.unit y))ᵀ *
        (b.γ v (b.trail v (b.unit y)) * Bow.jac (b.trail v) (b.unit y)) := by
    simp only [pulled, pull, EE.pull, b.jac_eq, J, Matrix.transpose_mul, mul_assoc, γ, Bow.Setup.metric]
    rfl
  rw [k]
  exact (b.ray v l).dual i

omit [ArcTheory] in
private theorem opt_same (m : Mount K) (u w : K4) (j) (e : j = 2 → u 2 = w 2) :
    m.opt u j = m.opt w j := by
  have k (x y : K) (g : K → K) (eq : j = 2 → x = y) :
      ![1, -m.b, g x, 0] j = ![1, -m.b, g y, 0] j := by
    fin_cases j
    · rfl
    · rfl
    · rw [eq rfl]
    · rfl
  exact k _ _ (fun x => -(m.speed * x / radius x)) e

private theorem off (l : b.Core (b.unit y)) (v i j) (h : i ≠ 2 ∨ j ≠ 2) :
    dm (b.pulled v) y i 3 j = 0 := by
  have e : (fun q => b.pulled v q 3 j) =ᶠ[nhdsZ y] (fun q => -b.m.opt (b.unit q) j) := by
    obtain ⟨r, k⟩ := (b.unit_at y).contAtZ b.w
    exact mem_nhdsZ.mpr ⟨r, fun q g => pull_row (l.lines (k g)) v j⟩
  rw [dm, Matrix.of_apply, D_zoom, difZ_congr e]
  refine (difZ_congr_line (g := fun _ => -b.m.opt (b.unit y) j) (y := y)
      (w := Pi.single i 1) (.of_forall fun t => ?_)).trans ?_
  · apply congrArg Neg.neg
    refine opt_same _ _ _ _ (fun k => ?_)
    have d : i ≠ 2 := h.resolve_right (not_not.mpr k)
    simp only [unit, Pi.smul_apply, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm d), smul_zero, add_zero]
  · rw [difZ_const]

theorem closed (l : b.Core (b.unit y)) (v i j) :
    dm (b.pulled v) y i 3 j = dm (b.pulled v) y j 3 i := by
  by_cases h : i ≠ 2 ∨ j ≠ 2
  · rw [off l _ _ _ h, off l _ _ _ h.symm]
  · push Not at h; rw [h.1, h.2]

end

/-- Playback harp. -/
def harp (b : Boat) : Harp where
  V := b.playV (b.line .velocity)
  dual i := b.playV (b.line (.low i))
  field i := b.playV (b.line (.high i))
  density := b.play b.density
  inverse := b.play b.volume
  reach := b.Reach

/-- We have wind calibration, width, and any extra regularity needed
for the broadcasts. -/
structure Band (b : Boat) (c : Climate) : Prop where
  wind {v v' : Param} {i} : c.jump v v' i → ∃ t z, b.Wind v v' i t z
  room : b.Room c.w
  note (n) : UniformZ c.w (b.play (b.note n)) → c.clear (b.play (b.note n))
  string {p f} : Scalar c p f →
    UniformZ c.w (b.play (b.string f)) → c.clear (b.play (b.string f))

namespace Band
variable [ElemTheory] {c : Climate} (s : b.Band c)
include s

theorem plays (n) : Reception c b 0 (b.note n) :=
  (note_payload s.room n).reception s.room (s.note n)

theorem loud (r) : ReceptionV c b 0 (b.line r) :=
  ⟨fun j => s.plays (.entry r j)⟩

theorem vector (r) : Vector c 0 (b.playV (b.line r)) where
  entry j := (s.loud r).entry j |>.paid
  jump e := by
    obtain ⟨_, _, w⟩ := s.wind e
    exact w.vector (s.loud r) (fun _ h => w.line (by kbnd [h.radius]) r)

theorem density : Scalar c 0 b.harp.density where
  toPaid := (s.plays .density).paid
  jump e := by
    obtain ⟨_, _, w⟩ := s.wind e
    exact w.scalar_hush (s.plays .density) (fun U h =>
      w.density (by kbnd [h.radius] : mer U ≤ 3))

theorem inverse : Scalar c 0 b.harp.inverse where
  toPaid := (s.plays .volume).paid
  jump e := by
    obtain ⟨_, _, w⟩ := s.wind e
    exact w.scalar_hush (s.plays .volume) (fun U h =>
      w.volume (by kbnd [h.radius] : mer U ≤ 3))

variable {p : ℝ} {f : Fn}

omit [RawTheory] in
theorem plays_string [IntegrationTheory] (h : Scalar c p f) :
    Reception c b p (b.string f) :=
  (string_payload s.room h.toPaid).reception s.room (s.string h)

omit [RawTheory] in
theorem scalar [IntegrationTheory] (h : Scalar c p f) :
    Scalar c p (b.play (b.string f)) where
  toPaid := (s.plays_string h).paid
  jump e := by
    obtain ⟨_, _, w⟩ := s.wind e
    exact w.scalar_hush (s.plays_string h) (fun _ z =>
      w.string (h.jump e) (z.core _).line)

theorem resonates (m : mer U ≤ 3) (sh : b.shutter U = 1) (v) :
    Straight.Resonates b.harp b.g (b.staff (v, U)) (v, b.send U) := by
  have one (n) : b.play (b.note n) (v, b.send U) = b.note n (v, U) := by
    rw [(s.plays n).broadcast.play v m, hush, sh, one_mul]
  have eq (r) : b.playV (b.line r) (v, b.send U) = b.line r (v, U) := by
    rw [(s.loud r).eq m, sh, one_smul]
  refine ⟨(b.volume_price (z:=(v, U)) m).ne_zero,
    (b.base_low (z:=(v, U)) m).ne_zero, ?_,
    fun i j => congrFun (eq (.low i)) j,
    fun i j => congrFun (eq (.high i)) j,
    one .density, one .volume⟩
  rw [Straight.e, Matrix.mulVec_single_one]
  exact eq .velocity

variable [Cal.ZoomTheory]

theorem strings {y} (t : b.Target (b.trail v (b.unit y))) :
    Straight.String b.harp b.g v (b.chart v) y := by
  have l : b.Core (b.unit y) := by
    simpa only [b.left] using t.zone.core v
  have m : IsMetricAt (freeze b.g v) (b.chart v y) :=
    { nice := fun i j =>
        (show HolAt (freeze b.g v) (b.chart v y) from
          HolAt.comp (f := fun x => (v, x))
            (show HolAt b.g _ from ⟨_, b.warm.metric.hol _⟩)
            ⟨0, .pair (.const _) .id⟩).entryZ i j
      eventually_isSymm := .of_forall (b.warm.symm v)
      det_ne := (b.base_low (z := (v, _)) (b.bound v l.line)).ne_zero }
  have k := isChart l.line v
  refine ⟨m, k, ⟨m.pull k, closed l v, fun i => off l _ _ _ (.inr (by decide))⟩, ?_⟩
  refine ((b.unit_at y).contAtZ.tendsto.eventually (target_germ t)).mono fun q e => ?_
  rw [b.jac_eq]
  have r := s.resonates e.1 e.2 v
  rw [staff, astern, b.left] at r
  exact r

theorem rings (t : b.Target U) (v) :
    ∃ y, b.chart v y = b.send U ∧ Straight.String b.harp b.g v (b.chart v) y := by
  let y := b.cfg.len • b.back v U
  have e : b.unit y = b.back v U := by
    exact inv_smul_smul₀ b.length _
  exact ⟨_, by rw [chart, e, b.sent], s.strings (by rw [e, b.right]; exact t)⟩

omit [Cal.ZoomTheory] in
theorem tempo [IntegrationTheory] (h : Scalar c p f) (t : b.Target U) (v) :
    b.harp.V (v, b.send U) ⬝ᵥ Split.grad (b.play (b.string f)) (v, b.send U) =
      f (v, b.send U) := by
  rw [(s.resonates (by kbnd [t.radius]) (b.shutter_target t mem_disc_self) v).velocity]
  have k : b.Target (b.trail v (b.back v U)) := by rwa [b.right]
  have d := beat s.room h.toPaid (s.plays_string h) k
  rw [b.sent] at d
  exact d

end Band

/-- Positional requirements for using the harp as a divergence
restorer. -/
structure Placed (b : Boat) (m : Map) (a : Net.Pen) : Prop where
  connection : m.Γ = Split.connection b.g
  check_spot {x : Here} : m.check x → m.spot x
  target {x : Here} : m.live a x → ∃ U, b.Target U ∧ b.send U = x.2
  spot {x : Here} : m.spot x → ∃ U, mer U ≤ 2 ∧ b.send U = x.2
  travel {x y} : m.spot x → m.spot y → b.Reach x y → Travel m.l a (m.mer x) (m.mer y)
  precursor {U : K4} : b.Zone U → ∀ v {x}, b.Reach x (v, b.send U) → m.spot x

variable [IntegrationTheory] [ElemTheory] [Cal.ZoomTheory] [EE.Theory]

theorem Band.harps {c m a} (s : b.Band c) (p : Placed b m a) :
    Harps c m a b.harp := by
  have at_live {z} (l : m.live a z) :
      ∃ v y, z = (v, b.chart v y) ∧ Straight.String b.harp b.g v (b.chart v) y := by
    obtain ⟨U, t, e⟩ := p.target l
    obtain ⟨y, h, k⟩ := s.rings t z.1
    exact ⟨_, _, by rw [h, e], k⟩
  have vel : Vector c 0 b.harp.V := s.vector .velocity
  have hi (i) : Vector c 0 (b.harp.field i) := s.vector (.high i)
  refine ⟨p.check_spot, vel, fun i => s.vector (.low i), hi, s.density, s.inverse,
    fun l => ?_, fun l => ?_, fun l i => ?_, fun l => ?_, Reach.trans, p.travel, ?_⟩
  · obtain ⟨_, _, rfl, r⟩ := at_live l
    exact r.center.frame
  · obtain ⟨_, _, rfl, r⟩ := at_live l
    exact r.center.cancel
  · obtain ⟨_, _, rfl, r⟩ := at_live l
    rw [p.connection]
    exact r.mixed i vel (hi i)
  · obtain ⟨_, _, rfl, r⟩ := at_live l
    rw [p.connection]
    exact r.pure vel s.density
  · intro _ f h
    refine ⟨_, s.scalar h, ?_, ?_⟩
    · rintro ⟨v, x⟩ l
      obtain ⟨U, t, (e : b.send U = x)⟩ := p.target l
      subst x; exact s.tempo h t v
    · rintro ⟨v, x⟩ spt act
      obtain ⟨U, u, (e : b.send U = x)⟩ := p.spot spt
      subst x
      obtain ⟨z, y, k, ay⟩ := tail s.room h.toPaid (s.plays_string h) u act
      exact ⟨y, p.precursor z _ k, k, ay⟩

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split
