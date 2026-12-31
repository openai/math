module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.FlowEstimates

/-!
# Diagonal inversion at the carrier; trial space

Still at high Galerkin cutoff. We add the rank-one projection onto
the carrier state to make the operator invertible even along this
state. This is useful both for single-orbital inversion and to
invert the diagonal part of the coupled linearization.

* Invertibility given elevated estimate on the tangent.
* Perturbation principle at nearby chambers on the active species.
* Joint liftability and bounds.
* Domain for the coupled problem, with gauges and compact trial sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped OClear ZoomCalc.KGrow

section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {primary : Bool} {p q : Pairing} {w v : States}
  {i : Species} {ψ : K} {x y : Orbital} {r : ℝ} {δ M : K} {j : ℕ}

def block (primary : Bool) (p : Pairing) (w : States) (i : Species) (ψ : K)
    (x : Orbital) : Orbital :=
  p.diagonal primary w i ψ x + kip2 (w i ψ) x • w i ψ

section
variable (primary p w i ψ x y)

theorem diag_add : p.diagonal primary w i ψ (x+y) =
    p.diagonal primary w i ψ x + p.diagonal primary w i ψ y := by
  unfold Pairing.diagonal Pairing.op
  rw [Pairing.potential_add_u, smul_add]
  abel

theorem diag_sub : p.diagonal primary w i ψ (x-y) =
    p.diagonal primary w i ψ x - p.diagonal primary w i ψ y := by
  unfold Pairing.diagonal Pairing.op
  rw [Pairing.potential_sub_u, smul_sub]
  abel

theorem diag_smul (t : K) : p.diagonal primary w i ψ (t • x) =
    t • p.diagonal primary w i ψ x := by
  unfold Pairing.diagonal Pairing.op
  rw [Pairing.potential_smul_u, smul_sub, smul_comm t]

theorem diag_csmul (t : KC) : p.diagonal primary w i ψ (t • x) =
    t • p.diagonal primary w i ψ x := by
  unfold Pairing.diagonal Pairing.op
  rw [Pairing.potential_csmul_u, smul_sub, smul_comm t]

theorem block_add : block primary p w i ψ (x+y) =
    block primary p w i ψ x + block primary p w i ψ y := by
  unfold block
  rw [diag_add, kip2_add_right, add_smul]
  abel

theorem block_smul (t : K) : block primary p w i ψ (t • x) =
    t • block primary p w i ψ x := by
  unfold block
  rw [diag_smul, kip2_real_right, smul_add, smul_assoc]

end

structure Seat (primary : Bool) (p : Pairing) (w : States) (i : Species) (ψ : K) : Prop where
  sound : p.Sound primary
  cov : Covered primary 0 w
  mem : i ∈ present primary
  good : GoodShape i (w i ψ)
  diag : p.diagonal primary w i ψ (w i ψ) = 0

theorem Backdrop.seat [Engine] (h : Backdrop primary p w)
    (hi : i ∈ active primary) (ψ) :
    Seat primary p w i ψ :=
  ⟨h.sound, h.cov, present_of_active hi, h.good hi ψ, sub_eq_zero.mpr (h.station hi ψ)⟩

variable {α R : Type} [Reps α R] {s : Set α}

theorem clear_block [Engine] {p : α → Pairing} {w : α → States}
    {ψ : α → K} {x : α → Orbital}
    (h : Pairing.Joint p s primary) (ok : ∀ a ∈ s, (p a).Sound primary)
    (hi : i ∈ present primary)
    (hr : 0 ≤ r) (cw : CoveredOn primary r w s)
    (l : LiftsOn ψ s)
    (ci : ClearOn r (fun a => w a i (ψ a)) s)
    (cx : ClearOn r x s) :
    ClearOn r (fun a => block primary (p a) (w a) i (ψ a) (x a)) s :=
  (h.diagonal ok hi hr cw cx ci l).add (by oclear)

theorem kip_proj (hx : HighGal x) (hy : SoftZ y) [ModeTheory] :
    kip2 x (kProj ceiling y) = kip2 x y := by
  rw [kip2_kProj _ hx.soft hy, hx.proj]

theorem fee_active (hi : i ∈ active primary) (p : Pairing) (ψ) : p.fee i ψ = 1 := by
  refine ite_eq_right ?_
  rintro rfl
  cases primary <;> simp [active] at hi

theorem fee_one (h : p.Sound primary) (hi : i ∈ present primary) (ψ) :
    1 ≤ p.fee i ψ := by
  unfold Pairing.fee; split
  · subst i
    refine le_trans (one_le_pow₀ ?_) (h.sat_lo ?_ ψ)
    · simpa using (K.real_lt_logSize 1).le
    · cases primary <;> simp_all [present, active]
  · exact le_rfl

namespace Seat
variable (h : Seat primary p w i ψ)
include h

theorem fixed : block primary p w i ψ (w i ψ) = w i ψ := by
  rw [block, h.diag, h.good.unit, one_smul, zero_add]

theorem perp_diag (x : Orbital) :
    p.diagonal primary w i ψ (perp (w i ψ) x) = p.diagonal primary w i ψ x := by
  rw [perp, diag_sub, diag_csmul, h.diag, smul_zero, sub_zero]

variable [Engine]

theorem adj (hx : SoftZ x) (hy : SoftZ y) :
    kip2 x (block primary p w i ψ y) = kip2 (block primary p w i ψ x) y := by
  unfold block
  rw [kip2_add_right, kip2_add_left, kip2_smul_right, kip2_smul_left, kip2_conj_symm,
    h.sound.adj_diagonal h.mem h.cov hy hx]
  rw [mul_comm]

theorem kip (hx : SoftZ x) :
    kip2 (w i ψ) (block primary p w i ψ x) = kip2 (w i ψ) x := by
  rw [h.adj h.good.soft hx, h.fixed]

theorem soft (hx : SoftZ x) : SoftZ (block primary p w i ψ x) := by
  apply (h.sound.soft_diagonal h.mem h.cov hx ψ).add
  oclear [h.good.band]

theorem tr (hx : SoftZ x) :
    kip2 (w i ψ) (truncate (block primary p w i ψ) x) = kip2 (w i ψ) x := by
  rw [truncate, kip_proj h.good.gal (h.soft hx), h.kip hx]

theorem holds (j) : Holds j 1 (w i ψ) := ⟨h.good.soft, (h.good.sob_bound _).up⟩

theorem tr_perp (hx : SoftZ x) :
    kProj ceiling (p.diagonal primary w i ψ (perp (w i ψ) x)) =
      perp (w i ψ) (truncate (block primary p w i ψ) x) := by
  rw [h.perp_diag, truncate, ← proj_perp h.good.gal (h.soft hx), perp, h.kip hx, block,
    add_sub_cancel_right]

theorem strong_of
    (elevated : ∀ {x}, HighGal x → ∀ j,
      sob j x ≲ₖ[haze] p.fee i ψ * sob j (truncate (block primary p w i ψ) x)) :
    Strong (block primary p w i ψ) (p.fee i ψ) where
  add x y := block_add ..
  smul t x := block_smul ..
  adj hx hy := h.adj hx.soft hy.soft
  clear hr cx := clear_block h.sound.joint (fun _ _ => h.sound) h.mem hr
    (h.cov.widen hr).const (.const _) (by oclear [h.good.band]) cx
  elevated := elevated

theorem strong
    (elevated : ∀ {x}, HighGal x → kip2 (w i ψ) x = 0 → ∀ j,
      sob j x ≲ₖ[haze] p.fee i ψ * sob j (kProj ceiling (p.diagonal primary w i ψ x))) :
    Strong (block primary p w i ψ) (p.fee i ψ) := by
  apply h.strong_of
  intro x hx j
  have a := elevated (gal_perp h.good.gal hx) (kip_perp_zero h.good.unit _) j
  rw [h.tr_perp hx.soft] at a
  have y : Holds j (sob j (truncate (block primary p w i ψ) x)) (truncate (block primary p w i ψ) x) :=
    Holds.self (Gal.kProj ceiling (h.soft hx.soft)).soft j
  have z := (h.holds j).kipRight y
  rw [h.tr hx.soft] at z
  have z' := (h.holds j).csmulLeft z
  have e : perp (w i ψ) x + kip2 (w i ψ) x • w i ψ = x := sub_add_cancel _ _
  nth_rw 1 [←e]
  apply Holds.bound
  apply Holds.add
  · exact ⟨(gal_perp h.good.gal hx).soft, a.trans (.mul .rfl ((h.holds j).perp y).bound)⟩
  · apply z'.weaken
    kgrow [fee_one h.sound h.mem ψ]

end Seat

structure ReadySeat (primary : Bool) (p : Pairing) (w : States) (i : Species) (ψ : K) : Prop
    extends Seat primary p w i ψ where
  strong : Strong (block primary p w i ψ) (p.fee i ψ)

/-- Unrestricted block inverse (on the whole high Galerkin space). -/
def undo (primary : Bool) (p : Pairing) (w : States) (i : Species) (ψ : K) :=
  recover (block primary p w i ψ)

/-- Constrained diagonal inverse. -/
def solo (primary : Bool) (p : Pairing) (w : States) (i : Species) (ψ : K) (y : Orbital) :=
  undo primary p w i ψ (perp (w i ψ) y)

variable [Engine]

namespace ReadySeat
variable (h : ReadySeat primary p w i ψ)
include h

theorem high (hx : HighGal x) : HighGal (undo primary p w i ψ x) :=
  (h.strong.recovered hx).1

theorem right (hx : HighGal x) :
    truncate (block primary p w i ψ) (undo primary p w i ψ x) = x :=
  (h.strong.recovered hx).2

theorem left (hx : HighGal x) :
    undo primary p w i ψ (truncate (block primary p w i ψ) x) = x :=
  h.strong.left hx

theorem bound (hx : HighGal x) (l : Holds j M x) :
    Holds j (p.fee i ψ * M) (undo primary p w i ψ x) :=
  ⟨(h.high hx).soft, (h.strong.bound hx j).trans (.mul .rfl l.bound)⟩

theorem solve (hr : Bandwidth r) (hy : Band r y) :
    Band r (solo primary p w i ψ y) ∧
    kip2 (w i ψ) (solo primary p w i ψ y) = 0 ∧
    p.diagonal primary w i ψ (solo primary p w i ψ y) = perp (w i ψ) y := by
  obtain ⟨bx, eq⟩ := h.strong.exact_band hr
    (show Band r (perp (w i ψ) y) by oclear [h.good.band]; exact hr.1)
  have zero := h.kip bx.softZ
  rw [eq, kip_perp_zero h.good.unit] at zero
  rw [block, ←zero, zero_smul, add_zero] at eq
  exact ⟨bx, zero.symm, eq⟩

theorem unique (hx : HighGal x) (hy : HighGal y)
    (t : kip2 (w i ψ) x = 0)
    (e : p.diagonal primary w i ψ x = perp (w i ψ) y) :
    x = solo primary p w i ψ y := by
  rw [solo, ←h.left hx, truncate, block, t, zero_smul, add_zero, e,
    (gal_perp h.good.gal hy).proj]

theorem solo_bound (hy : HighGal y) (l : Holds j M y) :
    Holds j (p.fee i ψ * M) (solo primary p w i ψ y) :=
  h.bound (gal_perp h.good.gal hy) ((h.holds j).perp l)

end ReadySeat

theorem clear_undo {p : α → Pairing} {w : α → States}
    {ψ : α → K} {x : α → Orbital}
    (h : Pairing.Joint p s primary) (ok : ∀ a ∈ s, ReadySeat primary (p a) (w a) i (ψ a))
    (hi : i ∈ present primary)
    (cw : CoveredOn primary 10 w s)
    (l : LiftsOn ψ s)
    (ci : ClearOn 10 (fun a => w a i (ψ a)) s)
    (cx : ClearOn 10 x s) (hx : ∀ a ∈ s, HighGal (x a)) :
    ClearOn 10 (fun a => undo primary (p a) (w a) i (ψ a) (x a)) s := by
  apply recover_clear (fun a ha => (ok a ha).strong) _ cx hx
  · intro m
    have lf : LiftsOn Prod.fst (s ×ˢ orbBall 0 m) := by oclear
    have mf : Set.MapsTo Prod.fst (s ×ˢ orbBall 0 m) s := fun _ ha => ha.1
    exact clear_block (h.comp lf mf) (fun _ ha => (ok _ ha.1).sound) hi (by norm_num)
      (cw.comp lf mf) (by oclear) (by oclear) (by oclear [clear_orb 0 m])
  · unfold Pairing.fee
    oclear [h.freq i hi]

/-! ## Perturbation -/

theorem rank_diff {u v : Orbital} (hu : Holds j 1 u) (hv : Holds j 1 v)
    (d : Holds j δ (u-v)) (hx : Holds j M x) :
    Holds j (δ*M) (kip2 u x • u - kip2 v x • v) := by
  refine Holds.trans (v := kip2 v x • u) ?_ ?_
  · rw [←sub_smul, ←kip2_sub_left]
    exact hu.csmulLeft (d.kip hx)
  · rw [←smul_sub, mul_comm]
    exact d.csmul (hv.kipRight hx)

theorem perp_diff {u v : Orbital} (hu : Holds j 1 u) (hv : Holds j 1 v)
    (d : Holds j δ (u-v)) (hx : Holds j M x) :
    Holds j (δ*M) (perp u x - perp v x) := by
  unfold perp
  rw [sub_sub_sub_cancel_left]
  exact (rank_diff hu hv d hx).symm

theorem Nearby.block (h : Nearby primary p q w v δ)
    (hi : i ∈ active primary) (hx : Holds j M x) (ψ) :
    Holds j (δ*M) (block primary p w i ψ x - block primary q v i ψ x) := by
  unfold Flow.block
  rw [add_sub_add_comm]
  exact (h.diagonal hx hi ψ).add (rank_diff (h.left.holds j hi ψ) (h.right.holds j hi ψ)
    (h.diff j hi ψ) hx)

theorem Holds.proj_sub {u v : Orbital} (d : Holds j M (u-v)) :
    Holds j M (kProj ceiling u - kProj ceiling v) := by
  simpa only [Hart.proj_sub] using d.proj

theorem Nearby.tr (h : Nearby primary p q w v δ)
    (hi : i ∈ active primary) (hx : Holds j M x) (ψ) :
    Holds j (δ*M)
      (truncate (Flow.block primary p w i ψ) x - truncate (Flow.block primary q v i ψ) x) :=
  (h.block hi hx ψ).proj_sub

/-- Active background with invertible diagonal blocks. -/
structure Firm (primary : Bool) (p : Pairing) (w : States) : Prop
    extends Backdrop primary p w where
  ready {i : Species} : i ∈ active primary → ∀ ψ, ReadySeat primary p w i ψ

namespace Firm

theorem unmod (h : Unmod primary p w) : Firm primary p w := by
  have b := Backdrop.unmod h
  refine ⟨b, fun {i} hi ψ => ⟨b.seat hi ψ, (b.seat hi ψ).strong ?_⟩⟩
  intro x hx t j
  rw [fee_active hi, one_mul]
  exact Static.API.elevated h j hi hx t

variable (h : Firm primary p w)
include h

omit [Engine] in
theorem strong (hi : i ∈ active primary) (ψ) :
    Strong (block primary p w i ψ) 1 := by
  simpa only [fee_active hi] using (h.ready hi ψ).strong

theorem bound (hi : i ∈ active primary)
    (hx : HighGal x) (l : Holds j M x) (ψ) :
    Holds j M (undo primary p w i ψ x) := by
  simpa only [fee_active hi, one_mul] using (h.ready hi ψ).bound hx l

theorem inverse (hi : i ∈ active primary) (hx : HighGal x)
    (l : Holds j M (truncate (block primary p w i ψ) x)) :
    Holds j M x := by
  rw [← (h.ready hi ψ).left hx]
  exact h.bound hi ((h.strong hi ψ).high hx) l ψ

theorem near (d : Nearby primary p q w v δ) (tiny : δ ≺ₖ[haze] 1) :
    Firm primary q v := by
  refine ⟨d.right, fun {i} hi ψ => ⟨d.right.seat hi ψ, (d.right.seat hi ψ).strong_of ?_⟩⟩
  intro x hx j
  rw [fee_active hi, one_mul]
  let y := truncate (block primary p w i ψ) x
  let z := truncate (block primary q v i ψ) x
  have sy : SoftZ y := ((h.strong hi ψ).high hx).soft
  have sz : SoftZ z := (Gal.kProj _ ((d.right.seat hi ψ).soft hx.soft)).soft
  have g : sob j x ≲ₖ[haze] sob j y :=
    (h.inverse hi hx (.self sy j)).bound
  have d' : sob j (y-z) ≲ₖ[haze] δ * sob j x := (d.tr hi (.self hx.soft j) ψ).bound
  have l := sob_add_le (u := y-z) (sy.sub sz) sz j
  rw [sub_add_cancel] at l
  change sob j x ≲ₖ[haze] sob j z
  kgrow [d', g, tiny, l, sob_nonneg j y]

end Firm

namespace Mobile
variable {φ L N : K} (m : Mobile primary p w L)
include m

theorem tr (hi : i ∈ active primary) (hx : Holds 0 M x) (ψ φ) :
    Holds 0 (L*(ψ-φ)*M)
      (truncate (block primary p w i ψ) x - truncate (block primary p w i φ) x) := by
  apply Holds.proj_sub
  unfold block
  rw [add_sub_add_comm]
  exact (m.diagonal hi hx ψ φ).add (rank_diff (m.holds 0 hi ψ) (m.holds 0 hi φ)
    (m.move 0 hi ψ φ) hx)

theorem undo_diff (h : Firm primary p w)
    (hi : i ∈ active primary)
    (hx : HighGal x) (hy : HighGal y) (by' : Holds 0 M y)
    (d : Holds 0 N (x-y)) (l : L*(ψ-φ)*M ≲ₖ[haze] N) :
    Holds 0 N (undo primary p w i ψ x - undo primary p w i φ y) := by
  apply h.inverse (ψ := ψ) hi (((h.ready hi ψ).high hx).sub ((h.ready hi φ).high hy))
  rw [(h.strong hi ψ).tr_sub, (h.ready hi ψ).right hx]
  have e := (m.tr hi (h.bound hi hy by' φ) ψ φ).weaken l
  rw [(h.ready hi φ).right hy] at e
  exact d.trans e.symm

end Mobile

/-! ## Covariance -/

section
omit [Engine]
theorem Spun.block {t : K} (h : Spun primary t p q)
    (u : Turned primary t w v) (hi : i ∈ active primary) (ψ) :
    block primary q v i ψ = block primary p w i (ψ+t) := by
  funext x
  unfold Flow.block
  rw [h.diagonal u hi, u.eq hi]

theorem Spun.period (h : p.Sound primary) {k} (hk : IntK k) :
    Spun primary (2*K.pi*k) p p :=
  ⟨rfl, fun hi ψ => ((h.mass hi).periodic ψ hk).symm,
    fun hi ψ => ((h.freq (present_of_active hi)).periodic ψ hk).symm⟩

theorem Turned.period (h : Cyclic primary w) {k} (hk : IntK k) :
    Turned primary (2*K.pi*k) w w := ⟨fun hi ψ => (h.val hi ψ hk).symm⟩

theorem Spun.half (h : p.Sound primary) : Spun primary K.pi p p :=
  ⟨rfl, fun hi ψ => ((h.mass hi).half ψ).symm,
    fun hi ψ => ((h.freq (present_of_active hi)).half ψ).symm⟩

theorem Turned.half (h : Backdrop primary p w) :
    Turned primary K.pi w w := ⟨fun hi ψ => (h.half hi ψ).symm⟩

theorem Backdrop.block_periodic (h : Backdrop primary p w) (hi : i ∈ active primary) :
    PeriodicAngle (block primary p w i) := fun ψ _ hk =>
  ((Spun.period h.sound hk).block (.period h.cyclic hk) hi ψ).symm

theorem Backdrop.block_half (h : Backdrop primary p w) (hi : i ∈ active primary) (ψ) :
    block primary p w i (ψ+K.pi) = block primary p w i ψ :=
  ((Spun.half h.sound).block (.half h) hi ψ).symm

def reflect (i : Species) (k : Fin 2) (x : Orbital) : Orbital :=
  i.axisParity k • mirror k x

variable (i) (k : Fin 2) (x y)

theorem reflect_add : reflect i k (x+y) = reflect i k x + reflect i k y := by
  simp only [reflect, mirror_add, smul_add]

theorem reflect_sub : reflect i k (x-y) = reflect i k x - reflect i k y := by
  simp only [reflect, mirror_sub, smul_sub]

theorem reflect_zero : reflect i k 0 = 0 := by
  rw [reflect, mirror_zero, smul_zero]

theorem reflect_smul (t : K) : reflect i k (t • x) = t • reflect i k x := by
  unfold reflect; rw [mirror_smul, smul_comm]

theorem reflect_csmul (t : KC) : reflect i k (t • x) = t • reflect i k x := by
  unfold reflect; rw [mirror_csmul, smul_comm]

theorem reflect_reflect : reflect i k (reflect i k x) = x := by
  rw [reflect, reflect, mirror_smul, mirror_mirror, smul_smul, Species.axisParity_mul, one_smul]

theorem reflect_comm (l) : reflect i k (reflect i l x) = reflect i l (reflect i k x) := by
  unfold reflect
  rw [mirror_smul, mirror_smul, smul_comm, mirror_comm]

theorem reflect_center {i x} (h : Centered i x) :
    reflect i k x = x := by
  rw [reflect, h.mirror_eq, smul_smul, Species.axisParity_mul, one_smul]

theorem mirror_reflect : mirror k x = i.axisParity k • reflect i k x := by
  rw [reflect, smul_smul, Species.axisParity_mul, one_smul]

theorem reflect_half (z : Y) :
    reflect i 1 x z = i.parity • x (arr2 (z 0) (-z 1)) := by
  rw [reflect, axisParity1, Pi.smul_apply, mirror_apply, axis1]
theorem centered_reflect {i x} (h : ∀ k, reflect i k x = x) : Centered i x := by
  refine centered_iff.mpr fun k => ?_
  exact (mirror_reflect ..).trans (congrArg _ (h k))
end

section
variable (i) (k : Fin 2)

omit [Engine] in
@[oclear] theorem clear_reflect {x : α → Orbital} (h : ClearOn r x s) :
    ClearOn r (fun a => reflect i k (x a)) s := by unfold reflect; oclear

theorem proj_reflect (hx : SoftZ x) :
    kProj ceiling (reflect i k x) = reflect i k (kProj ceiling x) := by
  unfold reflect
  rw [proj_smul, proj_mirror _ hx]

theorem gal_reflect (hx : HighGal x) : HighGal (reflect i k x) :=
  (gal_mirror _ hx).smulK _

theorem kip_reflect (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (reflect i k x) (reflect i k y) = kip2 x y := by
  unfold reflect
  rw [kip2_real_left, kip2_real_right, kip2_mirror _ hx hy, smul_smul,
    Species.axisParity_mul, one_smul]

theorem perp_reflect (hx : SoftZ x) (hy : SoftZ y) :
    perp (reflect i k x) (reflect i k y) = reflect i k (perp x y) := by
  rw [perp, perp, kip_reflect _ _ hx hy, reflect_sub, reflect_csmul]

theorem sob_reflect (hx : SoftZ x) (j) : sob j (reflect i k x) = sob j x := by
  have ab : |i.axisParity k| = 1 := by
    have h := i.axisParity_mul k
    rw [←sq] at h
    nlinarith [sq_abs (i.axisParity k), abs_nonneg (i.axisParity k)]
  rw [reflect, sob_smulK, ab, one_mul, sob_mirror _ hx]

end

namespace Backdrop
variable (h : Backdrop primary p w)
include h

omit [Engine] in
theorem reflect_fixed (hi : i ∈ active primary) (ψ k) :
    reflect i k (w i ψ) = w i ψ := reflect_center k (h.good hi ψ).centered

theorem block_reflect (hi : i ∈ active primary) (hx : SoftZ x) (ψ k) :
    block primary p w i ψ (reflect i k x) = reflect i k (block primary p w i ψ x) := by
  have kip := kip_reflect i k (h.good hi ψ).soft hx
  rw [h.reflect_fixed hi] at kip
  unfold block Pairing.diagonal Pairing.op
  rw [kip, reflect_add, reflect_csmul, h.reflect_fixed hi, reflect_sub, reflect_smul]
  unfold reflect
  have c := fun i hi ψ => (h.good (i := i) hi ψ).centered
  rw [h.sound.mirror_potential h.cov h.cov hx (Wide.width h.sound hi ψ).nz c c,
    Pairing.potential_smul_u]

theorem tr_reflect (hi : i ∈ active primary) (hx : SoftZ x) (ψ k) :
    truncate (block primary p w i ψ) (reflect i k x) =
      reflect i k (truncate (block primary p w i ψ) x) := by
  unfold truncate
  rw [h.block_reflect hi hx, proj_reflect _ _ ((h.seat hi ψ).soft hx)]

end Backdrop

theorem Firm.undo_reflect (h : Firm primary p w)
    (hi : i ∈ active primary) (hx : HighGal x) (ψ k) :
    undo primary p w i ψ (reflect i k x) =
      reflect i k (undo primary p w i ψ x) := by
  have m := h.ready hi ψ
  nth_rw 1 [← m.right hx]
  rw [←h.tr_reflect hi (m.high hx).soft, m.left (gal_reflect _ _ (m.high hx))]

end

open scoped OEst
open Pack ZoomCalc

variable [Zoom]

/-! ## Active trial space

For the full coupled problem. Unknowns are high-Galerkin
orbitals varying liftably with longitude and meeting
periodicity and reversal, plus pins. Complete by zeros on
inactive species. -/

abbrev FieldPin := States × Pin

structure TrimmedField (primary : Bool) (u : States) : Prop where
  off {i : Species} : i ∉ active primary → u i = 0

structure Reversal (primary : Bool) (u : States) : Prop where
  half {i : Species} : i ∈ active primary → ∀ ψ, u i (ψ+K.pi) = reflect i 1 (u i ψ)

structure Fiber (primary : Bool) (u : States) : Prop
    extends TrimmedField primary u, Reversal primary u where
  cov : Covered primary 10 u
  cyclic : Cyclic primary u
  high {i : Species} : i ∈ active primary → ∀ ψ, HighGal (u i ψ)

structure Domain (primary : Bool) (x : FieldPin) : Prop extends Fiber primary x.1

def trimField (primary : Bool) (u : States) : States :=
  fun i => if i ∈ active primary then u i else 0

variable {primary : Bool} {u v : States} {i : Species} {x y : FieldPin}

theorem trim_field (primary : Bool) (u) : TrimmedField primary (trimField primary u) :=
  ⟨fun hi => ite_eq_right hi⟩

theorem trim_at (hi : i ∈ active primary) (u) :
    trimField primary u i = u i := ite_eq_left hi

theorem TrimmedField.ext (hu : TrimmedField primary u) (hv : TrimmedField primary v)
    (h : ∀ i ∈ active primary, ∀ ψ, u i ψ = v i ψ) : u = v := by
  funext i
  by_cases hi : i ∈ active primary
  · exact funext (h i hi)
  · rw [hu.off hi, hv.off hi]

theorem Domain.ext (hx : Domain primary x) (hy : Domain primary y)
    (h : ∀ i ∈ active primary, ∀ ψ, x.1 i ψ = y.1 i ψ) (e : x.2 = y.2) :
    x = y := Prod.ext (hx.toTrimmedField.ext hy.toTrimmedField h) e

namespace Fiber

theorem of_trim (u : States)
    (cov : Covered primary 10 u)
    (cyc : ∀ i ∈ active primary, PeriodicAngle (u i))
    (half : ∀ i ∈ active primary, ∀ ψ, u i (ψ+K.pi) = reflect i 1 (u i ψ))
    (high : ∀ i ∈ active primary, ∀ ψ, HighGal (u i ψ)) :
    Fiber primary (trimField primary u) where
  toTrimmedField := trim_field ..
  cov i hi := trim_at hi _ ▸ cov i hi
  cyclic := ⟨fun hi => trim_at hi _ ▸ cyc _ hi⟩
  half hi := trim_at hi _ ▸ half _ hi
  high hi := trim_at hi _ ▸ high _ hi

theorem wave (h : Fiber primary u) : ActiveWave primary 10 u where
  lifts i hi := by simpa using (h.cov i hi).lifts
  band _ hi := h.cov.band hi
  periodic _ hi := h.cyclic.val hi
  half _ hi ψ y := by rw [h.half hi, reflect_half]

theorem zero : Fiber primary 0 where
  off _ := rfl
  cov := .zero
  cyclic := ⟨fun _ _ _ _ => rfl⟩
  half _ _ := (reflect_zero ..).symm
  high _ _ := Gal.zero _

theorem add (h : Fiber primary u) (l : Fiber primary v) : Fiber primary (u+v) where
  off hi := by rw [Pi.add_apply, h.off hi, l.off hi, add_zero]
  cov := h.cov.add l.cov
  cyclic := h.cyclic.add l.cyclic
  half hi ψ := by simp only [Pi.add_apply, h.half hi, l.half hi, reflect_add]
  high hi ψ := (h.high hi ψ).add (l.high hi ψ)

theorem smul (h : Fiber primary u) (c : K) : Fiber primary (c • u) where
  off hi := by rw [Pi.smul_apply, h.off hi, smul_zero]
  cov := h.cov.smul c
  cyclic := ⟨fun hi ψ _ hk => by simp only [Pi.smul_apply, h.cyclic.val hi ψ hk]⟩
  half hi ψ := by simp only [Pi.smul_apply, h.half hi, reflect_smul]
  high hi ψ := (h.high hi ψ).smulK c

theorem neg (h : Fiber primary u) : Fiber primary (-u) := by simpa using h.smul (-1)
theorem sub (h : Fiber primary u) (l : Fiber primary v) : Fiber primary (u-v) :=
  sub_eq_add_neg u v ▸ h.add l.neg

theorem domain (h : Fiber primary u) (g : Pin) : Domain primary (u,g) := ⟨h⟩

theorem soft (h : Fiber primary u) (hi : i ∈ active primary) (ψ) :
    SoftZ (u i ψ) := h.cov.soft hi ψ

end Fiber

namespace Domain

theorem zero : Domain primary 0 := ⟨.zero⟩

theorem add (h : Domain primary x) (l : Domain primary y) : Domain primary (x+y) :=
  ⟨h.toFiber.add l.toFiber⟩

theorem sub (h : Domain primary x) (l : Domain primary y) : Domain primary (x-y) :=
  ⟨h.toFiber.sub l.toFiber⟩

theorem neg (h : Domain primary x) : Domain primary (-x) := ⟨h.toFiber.neg⟩

theorem smul (h : Domain primary x) (c : K) : Domain primary (c • x) := ⟨h.toFiber.smul c⟩

end Domain

def ambient (primary : Bool) : Submodule K FieldPin where
  carrier := {x | Domain primary x}
  zero_mem' := Domain.zero
  add_mem' := Domain.add
  smul_mem' c _ h := Domain.smul h c

theorem dom (x : ambient primary) : Domain primary x := x.property

variable {α R : Type} [Reps α R] {s : Set α}

structure DomainOn (primary : Bool) (x : α → FieldPin) (s : Set α) : Prop where
  dom : ∀ a ∈ s, Domain primary (x a)
  cov : CoveredOn primary 10 (fun a => (x a).1) s
  lifts : LiftsOn (fun a => (x a).2) s

theorem Domain.const (h : Domain primary x) : DomainOn primary (fun _ => x) s :=
  ⟨fun _ _ => h, h.cov.const, .const _⟩

theorem trim_cov {u : α → States} (h : CoveredOn primary 10 u s) :
    CoveredOn primary 10 (fun a => trimField primary (u a)) s := by
  intro i hi
  simpa only [trim_at hi] using h i hi

namespace DomainOn
variable {x y : α → FieldPin}

theorem add (hx : DomainOn primary x s) (hy : DomainOn primary y s) :
    DomainOn primary (fun a => x a + y a) s :=
  ⟨fun a ha => (hx.dom a ha).add (hy.dom a ha),
    fun i hi => (hx.cov i hi).add (hy.cov i hi), hx.lifts.add hy.lifts⟩

theorem sub (hx : DomainOn primary x s) (hy : DomainOn primary y s) :
    DomainOn primary (fun a => x a - y a) s :=
  ⟨fun a ha => (hx.dom a ha).sub (hy.dom a ha),
    fun i hi => (hx.cov i hi).sub (hy.cov i hi), hx.lifts.sub hy.lifts⟩

theorem comp {β B : Type} [Reps β B] {t : Set β} {f : β → α}
    (hx : DomainOn primary x s) (l : LiftsOn f t) (m : Set.MapsTo f t s) :
    DomainOn primary (fun b => x (f b)) t :=
  ⟨fun _ hb => hx.dom _ (m hb), hx.cov.comp l m, hx.lifts.comp l m⟩

theorem fst {β B : Type} [Reps β B] {t : Set β} (hx : DomainOn primary x s) :
    DomainOn primary (fun z => x z.1) (s ×ˢ t) :=
  hx.comp (by oclear) (fun _ hz => hz.1)

end DomainOn

/-! ## Compact trial sets

A simultaneous sup and Lipschitz ball at order j. We use compactness
without reversal and enforce reversal by averaging. -/

variable {j : ℕ} {M L t : K}

structure Ball (primary : Bool) (j : ℕ) (M L : K) (x : FieldPin) : Prop
    extends Domain primary x where
  pin (k) : |x.2 k| ≤ M
  bound {i : Species} : i ∈ active primary → ∀ ψ, sob j (x.1 i ψ) ≤ M
  lip {i : Species} : i ∈ active primary → ∀ ψ φ,
    sob j (x.1 i ψ - x.1 i φ) ≤ L * |ψ-φ|

variable [Engine]

theorem sob_null (j) : sob j 0 = 0 := (sob_eq_zero SoftZ.zero j).mpr rfl

theorem sob_convex {u v : Orbital}
    (hu : SoftZ u) (hv : SoftZ v) (bu : sob j u ≤ M) (bv : sob j v ≤ M)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    sob j ((1-t) • u + t • v) ≤ M := by
  refine (sob_add_le ?_ ?_ j).trans ?_
  · exact o_smul _ hu
  · exact o_smul _ hv
  rw [sob_smulK, sob_smulK, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.mpr t1)]
  nlinarith

namespace Ball

theorem zero (m : 0 ≤ M) (l : 0 ≤ L) : Ball primary j M L 0 where
  toDomain := .zero
  pin _ := by simpa
  bound _ _ := (sob_null j).le.trans m
  lip _ _ _ := by simpa [sob_null] using mul_nonneg l (abs_nonneg _)

theorem convex (hx : Ball primary j M L x) (hy : Ball primary j M L y)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : Ball primary j M L ((1-t) • x + t • y) where
  toDomain := (hx.toDomain.smul _).add (hy.toDomain.smul _)
  pin k := by
    change |(1-t)*x.2 k + t*y.2 k| ≤ M
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.mpr t1)]
    nlinarith [hx.pin k, hy.pin k]
  bound hi ψ := sob_convex (hx.soft hi ψ) (hy.soft hi ψ) (hx.bound hi ψ) (hy.bound hi ψ) t0 t1
  lip hi ψ φ := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    rw [add_sub_add_comm, ←smul_sub, ←smul_sub]
    exact sob_convex ((hx.soft hi _).sub (hx.soft hi _)) ((hy.soft hi _).sub (hy.soft hi _))
      (hx.lip hi ψ φ) (hy.lip hi ψ φ) t0 t1

end Ball

abbrev Curve := MapZ (K × Y) KC
def curve (c : Curve) (ψ : K) : Orbital := fun y => c (ψ,y)
abbrev Trial := (Species → Curve) × Pin

structure CurveBall (j : ℕ) (M L : K) (c : Curve) : Prop where
  cyclic : PeriodicAngle (curve c)
  high (ψ) : HighGal (curve c ψ)
  bound (ψ) : sob j (curve c ψ) ≤ M
  lip (ψ φ) : sob j (curve c ψ - curve c φ) ≤ L * |ψ-φ|

def trialSet (j : ℕ) (M L : K) : Set Trial :=
  {f | ∀ i, CurveBall j M L (f i)} ×ˢ {g | ∀ k, g k ∈ Set.Icc (-M) M}

theorem compact_curveBall : CompactZ {c | CurveBall j M L c} := by
  convert compact_curve ceiling M L j using 1
  ext
  exact ⟨fun h => ⟨h.cyclic,h.high,h.bound,h.lip⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

omit [Engine] in
theorem compact_interval (a b : K) : CompactZ (Set.Icc a b) :=
  let ⟨_, h, g⟩ := rep_Icc a b
  ⟨_, fun {_} => h _, fun {x} hx => (g x hx).imp fun _ H => H.symm⟩

theorem compact_trial (j M L) : CompactZ (trialSet j M L) :=
  .prod (.pi fun _ => compact_curveBall) (.pi fun _ => compact_interval ..)

def reversed (i : Species) (c : Curve) (ψ : K) :=
  (1/2 : K) • curve c ψ + (1/2 : K) • reflect i 1 (curve c (ψ+K.pi))

def trial (primary : Bool) (z : Trial) : FieldPin :=
  (trimField primary (fun i => reversed i (z.1 i)), z.2)

theorem rev_clear {c : α → Curve} (lc : LiftsOn c s) (h : ∀ a ∈ s, CurveBall j M L (c a)) (i) :
    ClearOn 10 (fun z : α × K => reversed i (c z.1) z.2) (s ×ˢ Set.univ) := by
  have l : ClearOn 10 (fun z : α × K => curve (c z.1) z.2) (s ×ˢ Set.univ) :=
    ⟨by unfold curve; oclear, fun z hz => band_ceiling ((h _ hz.1).high _)⟩
  unfold reversed; oclear

namespace CurveBall
variable {c : Curve} (h : CurveBall j M L c) (i : Species)
include h

theorem rev_clear : Clear 10 (reversed i c) := by
  have l := Flow.rev_clear (s := (Set.univ : Set K)) (.const c) (fun _ _ => h) i
  exact l.comp (f := fun ψ => (ψ,ψ)) (by oclear) (fun _ _ => ⟨trivial,trivial⟩)

omit [Engine] in
theorem rev_periodic : PeriodicAngle (reversed i c) := by
  intro ψ k hk
  unfold reversed
  rw [h.cyclic ψ hk, add_right_comm ψ, h.cyclic _ hk]

omit [Engine] in
theorem rev_half (ψ) : reversed i c (ψ+K.pi) = reflect i 1 (reversed i c ψ) := by
  unfold reversed
  rw [show ψ+K.pi+K.pi = ψ+2*K.pi*1 by ring, h.cyclic ψ .one,
    reflect_add, reflect_smul, reflect_smul, reflect_reflect, add_comm]

theorem rev_high (ψ) : HighGal (reversed i c ψ) :=
  ((h.high ψ).smulK _).add ((gal_reflect _ _ (h.high _)).smulK _)

theorem rev_bound (ψ) : sob j (reversed i c ψ) ≤ M := by
  unfold reversed
  nth_rw 1 [show (1:K)/2 = 1-1/2 by norm_num]
  apply sob_convex (h.high ψ).soft (gal_reflect _ _ (h.high _)).soft (h.bound ψ) _ (by norm_num)
    (by norm_num)
  rw [sob_reflect _ _ (h.high _).soft]
  exact h.bound _

theorem rev_lip (ψ φ) : sob j (reversed i c ψ - reversed i c φ) ≤ L * |ψ-φ| := by
  unfold reversed
  rw [add_sub_add_comm, ←smul_sub, ←smul_sub, ←reflect_sub]
  nth_rw 1 [show (1:K)/2 = 1-1/2 by norm_num]
  have g (x y) := (h.high x).sub (h.high y)
  apply sob_convex (g _ _).soft (gal_reflect _ _ (g _ _)).soft (h.lip ψ φ) _ (by norm_num)
    (by norm_num)
  rw [sob_reflect _ _ (g _ _).soft]
  simpa using h.lip (ψ+K.pi) (φ+K.pi)

end CurveBall

omit [Engine] in
theorem trial_angle (hi : i ∈ active primary) (z : Trial) :
    (trial primary z).1 i = reversed i (z.1 i) := trim_at hi (fun i => reversed i (z.1 i))

theorem trial_ball {z : Trial} (hz : z ∈ trialSet j M L) :
    Ball primary j M L (trial primary z) where
  toDomain := (Fiber.of_trim _ (fun i _ => (hz.1 i).rev_clear i)
    (fun i _ => (hz.1 i).rev_periodic i)
    (fun i _ => (hz.1 i).rev_half i) (fun i _ => (hz.1 i).rev_high i)).domain _
  pin k := abs_le.mpr (hz.2 k)
  bound hi := by rw [trial_angle hi]; exact (hz.1 _).rev_bound _
  lip hi := by rw [trial_angle hi]; exact (hz.1 _).rev_lip _

theorem trial_dom (primary j M L) : DomainOn primary (trial primary) (trialSet j M L) where
  dom _ hz := (trial_ball hz).toDomain
  cov := by
    change CoveredOn _ _ (fun z : Trial => trimField primary (fun i => reversed i (z.1 i))) _
    apply trim_cov
    intro i _
    exact rev_clear (s := trialSet j M L) (c := fun z => z.1 i) (by oclear)
      (fun _ hz => hz.1 i) _
  lifts := by unfold trial; oclear

theorem Ball.from_trial (hx : Ball primary j M L x) :
    ∃ z ∈ trialSet j M L, trial primary z = x := by
  have build (i) (hi : i ∈ active primary) :
      ∃ c, CurveBall j M L c ∧ reversed i c = x.1 i := by
    let c : Curve := ⟨_, hx.wave.lifts i hi⟩
    refine ⟨c, ⟨hx.cyclic.val hi, hx.high hi, hx.bound hi, hx.lip hi⟩, ?_⟩
    funext ψ
    unfold reversed
    rw [show curve c = x.1 i from rfl, hx.half hi, reflect_reflect, ←add_smul]
    norm_num
  have all (i) : ∃ c, CurveBall j M L c ∧ (i ∈ active primary → reversed i c = x.1 i) := by
    by_cases hi : i ∈ active primary
    · obtain ⟨c,hc,e⟩ := build i hi
      exact ⟨c,hc,fun _ => e⟩
    · obtain ⟨c,hc,_⟩ := build .narrow (by cases primary <;> simp [active])
      exact ⟨c,hc,fun h => (hi h).elim⟩
  choose c hc eq using all
  have mem : (c,x.2) ∈ trialSet j M L := ⟨hc, fun k => abs_le.mp (hx.pin k)⟩
  exact ⟨_,mem,(trial_ball mem).toDomain.ext hx.toDomain
    (fun i hi ψ => by rw [trial_angle hi]; exact congrFun (eq i hi) _) rfl⟩

theorem ball_min (primary j) (m : 0 ≤ M) (l : 0 ≤ L)
    (f : FieldPin → K)
    (hf : LiftsOn (fun z => f (trial primary z)) (trialSet j M L)) :
    ∃ x, Ball primary j M L x ∧ ∀ y, Ball primary j M L y → f x ≤ f y := by
  obtain ⟨z,mz,_⟩ := (Ball.zero (primary := primary) (j := j) m l).from_trial
  obtain ⟨x,hx,min⟩ := (compact_trial _ _ _).exists_isMinOn ⟨z,mz⟩ hf
  refine ⟨_, trial_ball hx, fun y hy => ?_⟩
  obtain ⟨t,ht,rfl⟩ := hy.from_trial
  exact min ht

/-! ## A sup gauge -/

def span : Set K := Set.Icc 0 (2*K.pi)

def peak (f : K → K) : K :=
  Classical.epsilon (IsGreatest (f '' span))

theorem peak_spec {f : K → K} (lf : Lifts f) : IsGreatest (f '' span) (peak f) := by
  have ne : span.Nonempty := Set.nonempty_Icc.mpr (mul_nonneg (by norm_num) K.pi_pos.le)
  obtain ⟨a,ha,p⟩ := (compact_interval ..).exists_isMaxOn ne (lf.mono (Set.subset_univ _))
  exact Classical.epsilon_spec ⟨_, ⟨a,ha,rfl⟩, by rintro _ ⟨x,hx,rfl⟩; exact p hx⟩

theorem le_peak {f : K → K} (lf : Lifts f) (p : PeriodicAngle f) (ψ : K) : f ψ ≤ peak f := by
  apply (peak_spec lf).2
  let x := ψ/(2*K.pi)
  refine ⟨_, ?_, p.sub_period ψ (.floor x)⟩
  have pos : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  have a := (le_div_iff₀ pos).mp (K.floor_le x)
  have b := (div_lt_iff₀ pos).mp (K.lt_floor_add_one x)
  constructor <;> linarith

theorem lifts_peak {f : α → K → K} (lf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    LiftsOn (fun a => peak (f a)) s :=
  GenericAPI.CompactTheory.maxOn (f := f) (by oclear) (compact_interval ..)
    fun _ ha => peak_spec (by oclear)

def gauge (primary : Bool) (j : ℕ) (u : States) : K :=
  ∑ i ∈ active primary, peak (fun ψ => sob j (u i ψ))

section
variable {r : ℝ}

theorem lifts_gauge {u : α → States} (h : CoveredOn primary r u s) (j) :
    LiftsOn (fun a => gauge primary j (u a)) s := by
  apply LiftsOn.sum
  intro i hi
  apply lifts_peak
  oclear (width := r) [h i hi]

variable (h : Covered primary r u)
include h

theorem peak_nn (hi : i ∈ active primary) (j) :
    0 ≤ peak (fun ψ => sob j (u i ψ)) := by
  obtain ⟨ψ,_,e⟩ := (peak_spec ((h i hi).lifts_sob j)).1
  rw [←e]; exact sob_nonneg ..

theorem gauge_nn (j) : 0 ≤ gauge primary j u :=
  Finset.sum_nonneg fun _ hi => peak_nn h hi _

theorem le_gauge (p : Cyclic primary u) (hi : i ∈ active primary) (ψ j) :
    sob j (u i ψ) ≤ gauge primary j u :=
  (le_peak ((h i hi).lifts_sob j) ((p.val hi).post _) ψ).trans
    (Finset.single_le_sum (fun _ h' => peak_nn h h' _) hi)
end

theorem gauge_caps (h : Covered primary 10 u) (p : Cyclic primary u) (j) :
    Caps primary j (gauge primary j u) u :=
  .of h fun _ hi ψ => .of_le (sob_nonneg ..) (le_gauge h p hi ψ j)

theorem Caps.gauge (h : Caps primary j M u) : gauge primary j u ≲ₖ[haze] M := by
  apply KBound.sum
  intro i hi
  obtain ⟨ψ,_,e⟩ := (peak_spec ((h.cov i hi).lifts_sob j)).1
  rw [←e]
  exact (h.at_angle hi ψ).bound

structure TopBound (primary : Bool) (j : ℕ) (M : K) (x : FieldPin) : Prop
    extends Domain primary x where
  caps : Caps primary j M x.1
  pin : SmallPin M x.2

structure MeanBound (primary : Bool) (j : ℕ) (M : K) (x : FieldPin) : Prop
    extends Domain primary x where
  rest : Rest primary j M x.1
  pin : SmallPin M x.2

def size (primary : Bool) (j : ℕ) (x : FieldPin) : K :=
  gauge primary j x.1 + ∑ k, |x.2 k|

theorem Domain.top (h : Domain primary x) (j) :
    TopBound primary j (size primary j x) x := by
  refine ⟨h,(gauge_caps h.cov h.cyclic j).weaken ?_,⟨fun k => ?_⟩⟩
  · exact .of_le (gauge_nn h.cov _) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · apply KBound.of_abs_le
    refine le_trans ?_ (le_abs_self _)
    exact (Finset.single_le_sum (fun i _ => abs_nonneg (x.2 i)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (gauge_nn h.cov _))

theorem DomainOn.size {x : α → FieldPin} (h : DomainOn primary x s) (j) :
    LiftsOn (fun a => size primary j (x a)) s :=
  (lifts_gauge h.cov j).add (by oclear [h.lifts])

theorem TopBound.size (h : TopBound primary j M x) : size primary j x ≲ₖ[haze] M :=
  h.caps.gauge.add (.sum fun k _ => (h.pin.at_index k).abs)

theorem TopBound.mean (h : TopBound primary j M x) : MeanBound primary j M x :=
  ⟨h.toDomain,h.caps.rest h.cyclic,h.pin⟩

namespace TopBound

theorem zero : TopBound primary j M 0 := ⟨.zero,.zero,.zero⟩

theorem down {k} (h : TopBound primary j M x) (l : k ≤ j) : TopBound primary k M x :=
  ⟨h.toDomain,h.caps.down l,h.pin⟩

omit [Engine] in
theorem weaken (h : TopBound primary j M x) (l : M ≲ₖ[haze] L) :
    TopBound primary j L x :=
  ⟨h.toDomain,h.caps.weaken l,h.pin.weaken l⟩

theorem add (hx : TopBound primary j M x) (hy : TopBound primary j M y) :
    TopBound primary j M (x+y) :=
  ⟨hx.toDomain.add hy.toDomain,hx.caps.add hy.caps,hx.pin.add hy.pin⟩

theorem sub (hx : TopBound primary j M x) (hy : TopBound primary j M y) :
    TopBound primary j M (x-y) :=
  ⟨hx.toDomain.sub hy.toDomain,hx.caps.sub hy.caps,hx.pin.sub hy.pin⟩

theorem neg (h : TopBound primary j M x) : TopBound primary j M (-x) := by
  simpa using zero.sub h

end TopBound

namespace MeanBound

theorem zero : MeanBound primary j M 0 := ⟨.zero,.zero,.zero⟩

theorem down {k} (h : MeanBound primary j M x) (l : k ≤ j) : MeanBound primary k M x :=
  ⟨h.toDomain,h.rest.down l,h.pin⟩

omit [Engine] in
theorem weaken (h : MeanBound primary j M x) (l : M ≲ₖ[haze] L) :
    MeanBound primary j L x :=
  ⟨h.toDomain,h.rest.weaken l,h.pin.weaken l⟩

theorem add (hx : MeanBound primary j M x) (hy : MeanBound primary j M y) :
    MeanBound primary j M (x+y) :=
  ⟨hx.toDomain.add hy.toDomain,hx.rest.add hy.rest,hx.pin.add hy.pin⟩

theorem sub (hx : MeanBound primary j M x) (hy : MeanBound primary j M y) :
    MeanBound primary j M (x-y) :=
  ⟨hx.toDomain.sub hy.toDomain,hx.rest.sub hy.rest,hx.pin.sub hy.pin⟩

theorem neg (h : MeanBound primary j M x) : MeanBound primary j M (-x) := by
  simpa using zero.sub h

end MeanBound

structure LipBound (primary : Bool) (j : ℕ) (M L : K) (x : FieldPin) : Prop
    extends TopBound primary j M x where
  lip {i : Species} : i ∈ active primary → ∀ ψ φ, Holds j (L*(ψ-φ)) (x.1 i ψ - x.1 i φ)

omit [Engine] in
theorem LipBound.weaken {N R : K} (h : LipBound primary j M L x)
    (m : M ≲ₖ[haze] N) (l : L ≲ₖ[haze] R) : LipBound primary j N R x :=
  ⟨h.toTopBound.weaken m, fun hi ψ φ => (h.lip hi ψ φ).weaken (l.mul .rfl)⟩

omit [Engine] in
theorem Ball.lipBound (h : Ball primary j M L x) : LipBound primary j M L x where
  toDomain := h.toDomain
  caps := .of h.cov (fun _ hi ψ => .of_le (sob_nonneg ..) (h.bound hi ψ))
  pin := ⟨fun k => .of_abs_le ((h.pin k).trans (le_abs_self M))⟩
  lip hi ψ φ := by
    refine ⟨(h.soft hi ψ).sub (h.soft hi φ), ?_⟩
    oest [show sob j (x.1 _ ψ - x.1 _ φ) ≲ₖ L * |ψ-φ|
      from .of_le (sob_nonneg ..) (h.lip hi ψ φ)]

omit [Engine] in
theorem haze_le {x y z : K} (h : x ≲ₖ[haze] y) (l : y ≺ₖ[haze] z) (n : 0 ≤ z) :
    x ≤ z := by
  exact (le_abs_self _).trans ((Trans.trans h l).lt.le.trans (abs_of_nonneg n).le)

theorem LipBound.ball {N R : K} (h : LipBound primary j M L x)
    (m : M ≺ₖ[haze] N) (l : L ≺ₖ[haze] R)
    (n : 0 ≤ N) (r : 0 ≤ R) : Ball primary j N R x where
  toDomain := h.toDomain
  pin k := haze_le (h.pin.at_index k).abs m n
  bound hi ψ := haze_le (h.caps.at_angle hi ψ).bound m n
  lip hi ψ φ := by
    by_cases e : ψ = φ
    · simp [e, sob_null]
    apply haze_le (h.lip hi ψ φ).bound _ (mul_nonneg r (abs_nonneg _))
    kgrow [l, sub_ne_zero.mpr e]

theorem LipBound.smul (h : LipBound primary j M L x) (c : K) :
    LipBound primary j (c*M) (c*L) (c • x) where
  toDomain := h.toDomain.smul c
  caps := ⟨(h.toDomain.smul c).cov, fun hi ψ => (h.caps.at_angle hi ψ).smul .rfl⟩
  pin := ⟨fun k => .mul .rfl (h.pin.at_index k)⟩
  lip hi ψ φ := by
    simp only [Prod.smul_fst, Pi.smul_apply, ←smul_sub, mul_assoc]
    exact (h.lip hi ψ φ).smul .rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
