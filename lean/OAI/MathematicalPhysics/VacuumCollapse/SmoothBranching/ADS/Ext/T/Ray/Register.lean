module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Shiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Deposit and recall

Resonant optics (end of ADS ttorus).

This file builds and mounts a stamp describing the island prescription
and then reduces the goal at birth to the cylinder problems.
First we prepare the sockets (the geometry using the Belt).

## Phase spaces in the belt and Cartesian coordinates

In belt phase space we use true cotangent momentum without dividing out
the unit of length of the belt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false -- work in fixed context per section; helpers internal

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZRead RealArith
section
namespace Paper
open ZoomCalc ZoomCalc.Cart Ultra Glide
open scoped Matrix
variable [Request] [Design] [Block] [Ridge] [Loop]

section
variable {F : Type} [Field F]

def inflate (l : F) (p : Triple F) :=
  basept 0 (p 0/3) (p 1/l) (p 2/l)

def shrink (l : F) (p : Fin 4 → F) :=
  triple (3*p 1) (l*p 2) (l*p 3)

def spatial (p : Fin 4 → F) : Triple F := fun i => p i.succ

def bare (p : Triple F) := basept 0 (p 0) (p 1) (p 2)

theorem spatial_bare (p : Triple F) : spatial (bare p) = p := by
  funext i; fin_cases i <;> rfl

theorem bare_spatial {p : Fin 4 → F} (h : p 0 = 0) : bare (spatial p) = p := by
  funext i; fin_cases i
  · exact h.symm
  all_goals rfl

def toCart (l : F) (A : Matrix (Fin 4) (Fin 4) F) (p) :=
  spatial ((Aᵀ)⁻¹ *ᵥ inflate l p)

def fromCart (l : F) (A : Matrix (Fin 4) (Fin 4) F) (p) :=
  shrink l (Aᵀ *ᵥ bare p)

def station (t θ : F) (v : Fin 2 → F) := basept t θ (v 0) (v 1)

end

variable [Zoom]

section
variable (b : Belt)

def printPt (y : E) : E :=
  (b.send4 y.1,toCart b.len (b.frame4 y.1) y.2)

structure Active (z y : E) : Prop where
  patch : y.1 ∈ Belt.patch
  pos : b.send4 y.1 = z.1
  mom : (b.frame4 y.1)ᵀ *ᵥ bare z.2 = inflate b.len y.2

def atCoord (z : E) (u : KV 4) : E :=
  (u,fromCart b.len (b.frame4 u) z.2)

def stationAt (z : E) (θ : K) := station (z.1 0) θ (b.find z.1)

def locate (z : E) (θ : K) := atCoord b z (stationAt b z θ)

end

namespace Active
variable {b : Belt} {w : ℝ} {z y : E} {u : KV 4}

theorem zoom (a : Active b z y) (l : K) :
    Active b (Plate.zoom l z) (Plate.zoom l y) := by
  refine ⟨a.patch,a.pos,?_⟩
  change (b.frame4 y.1)ᵀ *ᵥ bare (l • z.2) = inflate _ (l • y.2)
  rw [show bare (l • z.2) = l • bare z.2 by
    ext i; fin_cases i <;> simp [bare],Matrix.mulVec_smul,a.mom]
  ext i; fin_cases i <;> simp [inflate,mul_div_assoc]

variable (h : b.Regular w)
include h

theorem undo (p) : shrink b.len (inflate b.len p) = p := by
  ext i; fin_cases i <;> simp [shrink,inflate,mul_div_cancel₀ _ h.len_pos.ne']
  ring

theorem redo {p} (e : p 0 = 0) : inflate b.len (shrink b.len p) = p := by
  ext i; fin_cases i <;> simp [inflate,shrink,e,h.len_pos.ne']

theorem unit (m : u ∈ Belt.patch) : IsUnit (b.frame4 u)ᵀ.det := by
  rw [Matrix.det_transpose]
  exact (h.frame_det _ _ m).low.ne_zero.isUnit

theorem timeCol (u p) :
    ((b.frame4 u)ᵀ *ᵥ p) 0 = K.real (√3) * p 0 := by
  simp [Matrix.mulVec,dotProduct,Belt.frame4,h.frame_zero,AxK.dt,Fin.sum_univ_four]

theorem printed (m : y.1 ∈ Belt.patch) : Active b (printPt b y) y := by
  let p := ((b.frame4 y.1)ᵀ)⁻¹ *ᵥ inflate b.len y.2
  have q : (b.frame4 y.1)ᵀ *ᵥ p = inflate b.len y.2 := by
    rw [show p = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (unit h m),
      Matrix.one_mulVec]
  have t := timeCol h y.1 p
  rw [q] at t
  have zero : p 0 = 0 := (mul_eq_zero.mp t.symm).resolve_left ((map_ne_zero _).mpr (by positivity))
  exact ⟨m,rfl,show _ *ᵥ bare (spatial p) = _ from (bare_spatial zero).symm ▸ q⟩

theorem at_coord (m : u ∈ Belt.patch) (e : b.send4 u = z.1) :
    Active b z (atCoord b z u) :=
  ⟨m,e,(redo h ((timeCol h _ (bare z.2)).trans (mul_zero _))).symm⟩

theorem print_eq (a : Active b z y) : printPt b y = z := by
  refine Prod.ext a.pos ?_
  change spatial (_ *ᵥ inflate _ _) = _
  rw [← a.mom, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (unit h a.patch),
    Matrix.one_mulVec,spatial_bare]

theorem coord_eq (a : Active b z y) : atCoord b z y.1 = y :=
  Prod.ext rfl ((congrArg (shrink b.len) a.mom).trans (undo h _))

def jac (b : Belt) (u : KV 4) := b.jac (u 0) (u 1) (bot2 u)

theorem axial (a : Active b z y) : y.2 0 = Plate.pPhi z := by
  have t := congrFun a.mom 1
  simp [Matrix.mulVec,dotProduct,Belt.frame4,h.frame_one,inflate,bare,
    AxK.axis,Fin.sum_univ_four] at t
  unfold Plate.pPhi Hall.pPhi
  rw [← a.pos,Belt.send4]
  linear_combination -3 * t

theorem momentum (a : Active b z y) : (jac b y.1)ᵀ *ᵥ bare z.2 = bare y.2 := by
  have mer j (m : 2 ≤ j) :
      ((jac b y.1)ᵀ *ᵥ bare z.2) j = b.len * inflate b.len y.2 j := by
    rw [← a.mom]
    simp [Matrix.mulVec,dotProduct,jac,Belt.frame4,
      fun t θ x i => h.jac_mer t θ x i j m,Finset.mul_sum,mul_assoc]
  ext j
  fin_cases j
  · simp [Matrix.mulVec,dotProduct,jac,h.jac_zero,AxK.dt,Fin.sum_univ_four,bare]
  · change ((_ *ᵥ _) 1) = y.2 0
    rw [a.axial h,Plate.pPhi,Hall.pPhi,← a.pos]
    simp [Belt.send4,jac,Matrix.mulVec,dotProduct,h.jac_one,AxK.axis,Fin.sum_univ_four,bare]
    ring
  · exact (mer 2 (by decide)).trans (mul_div_cancel₀ _ h.len_pos.ne')
  · exact (mer 3 (by decide)).trans (mul_div_cancel₀ _ h.len_pos.ne')

variable [AxK.Theory]

omit h in
theorem time (a : Active b z y) : y.1 0 = z.1 0 := by
  rw [← a.pos,Belt.send4,Belt.send,AxK.polar_zero]
  rfl

omit h in
theorem pair (p : Triple K) (v : E) : p ⬝ᵥ space v = bare p ⬝ᵥ v.1 := by
  simp [dotProduct,bare,space,Fin.sum_univ_three,Fin.sum_univ_four]

theorem contact [ArcTheory] {φ} {v τ} (d : HasDifZ φ z v τ)
    (a : Active b z (φ z)) (j : ∀ᶠ x in nhdsZ z, Active b x (φ x)) :
    τ.1 0 = v.1 0 ∧ (φ z).2 ⬝ᵥ space τ = z.2 ⬝ᵥ space v := by
  have i := (HasDifZ.id (x := z) (v := v)).fst
  refine ⟨((d.fst.apply 0).congr (j.mono fun _ m => m.time)).uniq (i.apply 0),?_⟩
  have t : HolAt b.send4 (φ z).1 := ⟨_,h.send_rate.hol _ a.patch⟩
  have l : jac b (φ z).1 *ᵥ τ.1 = v.1 :=
    ((h.send_hasDifZ a.patch τ.1).uniq (t.hasDifZ _)).trans
      (((d.fst.comp t).congr (j.mono fun _ m => m.pos)).uniq i)
  rw [pair,pair,← l,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,a.momentum h]

omit h in
theorem botFly (t θ) (y : E) : bot2 (fly t θ y).1 = bot2 y.1 := by
  simp [bot2,fly,move]

omit h in
theorem rigid_fst (t θ) (z : E) :
    (Plate.rigid t θ z).1 = AxK.rot θ (AxK.shiftT t z.1) := by
  rw [AxK.rot_shiftT]
  let x := AxK.rot θ z.1
  change x + Pi.single 0 t = AxK.shiftT t x
  ext i; fin_cases i <;> simp [AxK.shiftT] <;> rfl

omit h in
theorem rigid_snd (t θ) (z : E) :
    bare (Plate.rigid t θ z).2 = AxK.rotM θ *ᵥ bare z.2 := by
  rw [AxK.rotM_mulVec]
  ext i; fin_cases i <;> rfl

theorem fly_shift (a : Active b z y) (t θ) :
    Active b (Plate.rigid t θ z) (fly t θ y) := by
  constructor
  · show size (bot2 _) ≤ 20
    rw [botFly]
    exact a.patch
  · rw [rigid_fst,← a.pos,Belt.send4,botFly]
    exact h.send_shift ..
  · have e : b.frame4 (fly t θ y).1 = AxK.rotM θ * b.frame4 y.1 := by
      rw [Belt.frame4,botFly]
      exact h.frame_shift ..
    rw [e,Matrix.transpose_mul,rigid_snd,Matrix.mulVec_mulVec,Matrix.mul_assoc,
      AxK.transpose_rotM,← AxK.rotM_add,neg_add_cancel,AxK.rotM_zero,mul_one]
    exact a.mom

omit h in
theorem rigid_period {k} (d : IntK k) (z : E) : Plate.rigid 0 (k*circle) z = z := by
  obtain ⟨n,r⟩ := d
  have p := r.mul (show Reads circle (2*Real.pi) by unfold circle; zread)
  have s (j : ℤ) : Real.sin (j*(2*Real.pi)) = 0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 j
  have rot (x) : AxK.rot (k*circle) x = x := by
    unfold AxK.rot
    rw [p.cos.eq .one (.of_forall (Real.cos_int_mul_two_pi _)),p.sin.eq .zero (.of_forall (s _))]
    ext i; fin_cases i <;> simp
  have m := rigid_snd 0 (k*circle) z
  rw [AxK.rotM_mulVec,rot] at m
  exact Prod.ext (by rw [rigid_fst,rot,AxK.shiftT_zero])
    (by simpa only [spatial_bare] using congrArg spatial m)

theorem room (a : Active b z y) : z.1 ∈ Belt.room := by
  rw [← a.pos]
  exact h.send_mem _ _ a.patch

theorem finds (a : Active b z y) : b.find z.1 = bot2 y.1 := by
  rw [← a.pos]
  exact h.find_send _ _ a.patch

theorem bears (a : Active b z y) : Rose.Bears z.1 (y.1 1) := by
  rw [← a.pos]
  exact Rose.polar_bears (h.polar_mem _ _ a.patch)

theorem station_eq (a : Active b z y) : stationAt b z (y.1 1) = y.1 := by
  rw [stationAt,a.finds h,← a.time]
  ext i; fin_cases i <;> rfl

theorem locate_eq (a : Active b z y) : locate b z (y.1 1) = y := by
  rw [locate,a.station_eq h,a.coord_eq h]

omit h in
theorem radius {x} (m : x ∈ Belt.room) : 0 < AxK.cylrad x :=
  (by norm_num : (0:K)<2).trans_le m.2

theorem sheet (a : Active b z y) {y'} (c : Active b z y') :
    ∃ k, IntK k ∧ y' = fly 0 (k*circle) y := by
  obtain ⟨k,d,t⟩ := (a.bears h).sheet (c.bears h) (radius (a.room h))
  have v := a.fly_shift h 0 (k*circle)
  rw [rigid_period d] at v
  exact ⟨k,d,(c.locate_eq h).symm.trans ((congrArg (locate b z) t).trans (v.locate_eq h))⟩

omit h in
theorem botStation (z θ) : bot2 (stationAt b z θ) = b.find z.1 := by
  ext i; fin_cases i <;> rfl

omit h in
theorem patchStation (m : size (b.find z.1) ≤ 20) (θ) : stationAt b z θ ∈ Belt.patch := by
  show size (bot2 _) ≤ 20
  rwa [botStation]

theorem located (m : z.1 ∈ Belt.room) (f : size (b.find z.1) ≤ 20)
    {θ} (d : Rose.Bears z.1 θ) : Active b z (locate b z θ) := by
  apply at_coord h (patchStation f θ)
  rw [Belt.send4,botStation,Belt.send,Belt.polar,Belt.find,
    h.toPolar_ofPolar (p := vec2 (AxK.srad z.1) _) m.1]
  refine Eq.trans (congrArg AxK.polar ?_) (d.form (radius m)).2
  ext i; fin_cases i <;> rfl

omit h in
theorem lowRadius {x} (m : x ∈ Belt.room) : Low 0 (AxK.cylrad x) := by
  have l : Low 0 (1 : K) := by simpa using Price.one.inv (one_ne_zero (α := K))
  apply l.of_abs_le
  rw [abs_one]
  exact (le_trans (by norm_num) m.2).trans (le_abs_self _)

/-! ### Regular local charts -/

variable [GenericTheory] [ArcTheory]

omit h in
theorem bounds {n} {x : KV n} {c} :
    size x ≤ c ↔ 0 ≤ c ∧ ∀ i, |x i| ≤ c :=
  size_le_iff.trans (and_congr_right (fun _ => ⟨fun l i => l ⟨i,()⟩,fun l i => l i.1⟩))

omit h in
theorem patch_of_near {u v : KV 4} (c : size (bot2 u) ≤ 4) (d : v ∈ disc 0 u) :
    v ∈ Belt.patch := by
  apply bounds.mpr
  refine ⟨by norm_num,fun i => ?_⟩
  have t : High 0 (bot2 v i - bot2 u i) := by
    fin_cases i
    · exact (mem_disc.mp d).apply 2
    · exact (mem_disc.mp d).apply 3
  have l : Low 0 (1 : K) := by simpa using Price.one.inv (one_ne_zero (α := K))
  have n := t.abs_lt l
  rw [abs_one] at n
  have k := abs_add_le (bot2 v i - bot2 u i) (bot2 u i)
  rw [sub_add_cancel] at k
  exact k.trans (by linarith [(bounds.mp c).2 i])

def nearest (b : Belt) (θ : K) (z : E) := locate b z (AxK.longitude θ z.1)

theorem here (a : Active b z y) : nearest b (y.1 1) z = y := by
  rw [nearest,(a.bears h).center (radius (a.room h)),a.locate_eq h]

theorem near (a : Active b z y) (c : size (bot2 y.1) ≤ 4) {x} (d : x ∈ disc w z) :
    Active b x (nearest b (y.1 1) x) := by
  have p : x.1 ∈ disc w z.1 := (mem_disc.mp d).fst
  obtain ⟨v,t,e⟩ := h.send_disc a.patch (a.pos.symm ▸ p)
  have u := at_coord h (z := x) (patch_of_near c t) e
  exact located h (u.room h) (by rw [u.finds h]; exact u.patch)
    ((a.bears h).branch (lowRadius (a.room h)) (disc_anti h.w_nonneg p))

theorem frame (m : u ∈ Belt.patch) : FairZ 0 u b.frame4 :=
  ⟨le_rfl,h.frame_rate.hol _ m,h.frame_rate.val _ m⟩

theorem invFrame (m : u ∈ Belt.patch) : FairZ 0 u (fun v => ((b.frame4 v)ᵀ)⁻¹) :=
  ((frame h m).transpose.matrix_inv
    (show Low 0 _ by rw [Matrix.det_transpose]; exact (h.frame_det _ _ m).low)).mono (by simp)

theorem station_moves (a : Active b z y) :
    Moves w z (fun x : E => stationAt b x (AxK.longitude (y.1 1) x.1)) := by
  have m := a.room h
  have f : FairZ w z.1 b.find :=
    ⟨h.w_nonneg,h.find_rate.hol _ m,h.find_rate.val _ m⟩
  have p := (Moves.id (x := z) le_rfl).fst
  apply Moves.pi h.w_nonneg
  intro i; fin_cases i
  · exact (p.eval 0).mono h.w_nonneg
  · exact (p.thenZ ((a.bears h).moves (lowRadius m))).mono (by simpa using h.w_nonneg)
  · exact ((p.thenZ f.moves).eval 0).mono (by simp)
  · exact ((p.thenZ f.moves).eval 1).mono (by simp)

theorem nearest_fee (a : Active b z y) {q} (t : w ≤ q) (m : Price (-q) z.2) :
    Moves (4*q) z (nearest b (y.1 1)) ∧ Price (-(4*q)) y.2 := by
  have nq := h.w_nonneg.trans t
  have d := a.station_moves h
  have d0 : stationAt b z (AxK.longitude (y.1 1) z.1) ∈ Belt.patch := by
    rw [(a.bears h).center (radius (a.room h)),a.station_eq h]
    exact a.patch
  have p := (Moves.id (x := z) nq).snd.fair m
  have pb : FairZ q z (fun x : E => bare x.2) := by
    apply FairZ.pi nq
    intro i; fin_cases i
    · exact .const nq Price.zero
    · exact p.apply 0
    · exact p.apply 1
    · exact p.apply 2
  have r := (d.thenFair (frame h d0)).transpose.mulVec pb
  have l : Price 0 b.len := h.len_price.price.mono h.w_nonneg
  have u : FairZ (4*q) z (fun x => (nearest b (y.1 1) x).2) := by
    apply FairZ.pi (by positivity)
    intro i; fin_cases i
    · exact ((FairZ.const₀ (Price.ofNat 3)).mul (r.apply 1)).mono (by rarith [t,nq])
    · exact ((FairZ.const₀ l).mul (r.apply 2)).mono (by rarith [t,nq])
    · exact ((FairZ.const₀ l).mul (r.apply 3)).mono (by rarith [t,nq])
  exact ⟨(d.mono (by rarith [t,nq])).pair u.moves,
    (congrArg Prod.snd (a.here h)) ▸ u.price⟩

theorem slitBack (a : Active b z y) (s : z ∈ Plate.slit) : y ∈ Plate.slit := by
  intro e
  apply s
  rw [← a.print_eq h]
  show spatial (_ *ᵥ inflate b.len y.2) = 0
  rw [show inflate b.len y.2 = 0 by
        rw [e]; ext i; fin_cases i <;> simp [inflate],Matrix.mulVec_zero]
  rfl

omit h in
theorem low_three : Low 0 (3 : K) :=
  (show Low 0 (1 : K) by simpa using Price.one.inv (one_ne_zero (α := K))).of_abs_le (by norm_num)

theorem load (a : Active b z y) {q} (t : w ≤ q) (m : Loaded q z) :
    Loaded (4*q) y := by
  have nq := h.w_nonneg.trans t
  refine ⟨(a.nearest_fee h t m.1).2,fun d => m.2 ?_⟩
  have v : High q (inflate b.len y.2) := by
    apply high_pi_iff.mpr
    intro i; fin_cases i
    · exact High.zero
    · exact ((d.apply 0).div low_three).mono (by rarith [nq])
    · exact ((d.apply 1).div h.len_price.low).mono (by rarith [t,nq])
    · exact ((d.apply 2).div h.len_price.low).mono (by rarith [t,nq])
  obtain ⟨r,l,p⟩ := v
  have k := (invFrame h a.patch).price.mulVec p
  rw [← a.print_eq h]
  exact ⟨r,l,fun i => (k.mono (by simp)).apply i.succ⟩

theorem send_moves (m : u ∈ Belt.patch) : Moves 0 u b.send4 :=
  ⟨le_rfl,(h.send_rate.hol _ m).sub (.const _),
    fun v d => by simpa using (h.send_rate.diff _ m v d).price⟩

end Active

/-! ### Reading the belt -/

def locateRaw (r : BeltR) (z : DeckPt ℝ) : DeckPt ℝ :=
  let u := station (z.1 0) (Rose.arg z.1) (r.find z.1)
  (u,fromCart r.len (r.frame4 u) z.2)

def Check (r : BeltR) (x : Fin 4 → ℝ) :=
  |Ax.srad x - 3| < 1/2 ∧ 2 < Ax.cylrad x ∧ ∀ i, |r.find x i| < 10

namespace Active
variable {b : Belt} {w : ℝ} (h : b.Regular w) {r : Hy BeltR} (l : b.Link r)
variable {z y : E} {s : Hy (DeckPt ℝ)}

include l

theorem len_read : Reads b.len r.len := by
  have k : Reads (K.real (Loop.L b.lane)) (Loop.L b.lane) := by zread
  exact (l.pow _).mul (k.congr (l.lane.mono fun e => congrArg _ e.symm))

include h

variable [AxK.Theory] [GenericTheory] [ArcTheory]

theorem check_in (f : Reads z s) (c : Ev (Check r s.1)) :
    ∃ y, Active b z y ∧ Reads y (locateRaw r s) := by
  have m : z.1 ∈ Belt.room := by
    refine ⟨?_,Reads.le (.ofNat 2) (AxK.model_cylrad (Set.mem_univ _) f.fst)
      (c.mono fun p => p.2.1.le)⟩
    norm_num
    exact (((AxK.model_srad (Set.mem_univ _) f.fst).sub (.ofNat 3)).abs.le
      (show Reads (1/2) (1/2) by zread; norm_num) (c.mono fun p => p.1.le))
  have t := h.transfer l
  have j := t.find m f.fst
  have d : size (b.find z.1) ≤ 20 :=
    bounds.mpr ⟨by norm_num,fun i =>
      ((j i).abs.le (.ofNat 10) (c.mono fun p => (p.2.2 i).le)).trans (by norm_num)⟩
  obtain ⟨θ,k,e⟩ := Rose.read f.fst
  have u : Reads (stationAt b z θ) (station (s.1 0) (Rose.arg s.1) (r.find s.1)) := by
    unfold stationAt station basept
    zread [f,j,k]
  have v := t.frame (patchStation d θ) u
  refine ⟨_,located h m d e,u.pair ?_⟩
  unfold fromCart shrink bare triple basept
  zread [len_read l,f,v]

theorem check_out [TransferTheory] (f : Reads z s) (a : Active b z y)
    (c : size (bot2 y.1) ≤ 4) : Ev (Check r s.1) := by
  have j := (h.transfer l).find (a.room h) f.fst
  rw [a.finds h] at j
  refine ev_and.mpr ⟨(((AxK.model_srad (Set.mem_univ _) f.fst).sub (.ofNat 3)).abs.ev_lt
    (show Reads (1/2) (1/2) by zread; norm_num) ?_),ev_and.mpr ⟨Reads.ev_lt (.ofNat 2)
      (AxK.model_cylrad (Set.mem_univ _) f.fst) ?_,Glyph.allEv fun i =>
        (j i).abs.ev_lt (.ofNat 10) (((bounds.mp c).2 i).trans_lt (by norm_num))⟩⟩
  · rw [← a.pos]
    exact (h.send_near _ _ a.patch).1.trans_lt (by norm_num)
  · rw [← a.pos,Belt.send4]
    linarith only [(abs_le.mp (h.send_near (y.1 0) (y.1 1) a.patch).2.1).1]

end Active

end Paper
end

/-!
### Hub arithmetic and storage

The cylinder phase frequencies need to respect deck shifts. This is an
exact condition we can keep through renewals, since we can just specify them
in terms of integer winding numbers.
-/

section
open ZoomCalc Ultra

namespace Hub

section
variable {F : Type} [Field F]

structure Winding (g : Hub F) (p : F → Prop) (m : F) : Prop where
  L : p g.s.L
  v : p (g.s.v * g.s.L)
  axial : p (g.m/m)
  r : p (g.s.r * (g.m/m))
  V : p (-(g.m*g.V))
  u : p (g.s.u*g.m + g.s.r*(-(g.m*g.V)))

def seed (t q edge mid rad L v n r V u m : F) : Hub F :=
  let k := n * m
  let slope := r/n
  ⟨⟨t,q,L,(u - slope*V)/k,slope,v/L,edge⟩,mid,rad,k,-V/k⟩

theorem seed_winding {t q e x d L v n r V u m : F} {p : F → Prop}
    (h : p L) (j : p v) (k : p n) (l : p r) (a : p V) (b : p u)
    (neM : m ≠ 0) (neL : L ≠ 0) (nn : n ≠ 0) :
    (seed t q e x d L v n r V u m).Winding p m := by
  constructor <;> simp [seed,neM,neL,nn,mul_div_cancel₀,h,j,k,l,a,b]

theorem seed_eq (g : Hub F) {m} (nm : m ≠ 0) (nl : g.s.L ≠ 0) (ng : g.m ≠ 0) :
    seed g.s.t g.s.q g.s.edge g.mid g.rad g.s.L (g.s.v*g.s.L)
      (g.m/m) (g.s.r * (g.m/m)) (-(g.m*g.V)) (g.s.u*g.m + g.s.r*(-(g.m*g.V))) m = g := by
  simp [seed,nm,nl,ng]

variable [LinearOrder F]

/-- Strict checks. Includes a bound on each field to simplify retrieval. -/
def Test (cmp : F → F → Prop) (g : Hub F) (q b : F) : Prop :=
  cmp |g.s.t| q ∧ cmp |g.s.q| q ∧ cmp |g.s.L| q ∧ cmp |g.s.u| q ∧
  cmp |g.s.r| q ∧ cmp |g.s.v| q ∧ cmp |g.s.edge| q ∧
  cmp |g.mid| q ∧ cmp |g.rad| q ∧ cmp |g.m| q ∧ cmp |g.V| q ∧
  cmp (1 / q) g.s.t ∧ cmp g.s.t (1/1000) ∧
  cmp g.s.t g.s.q ∧ cmp g.s.q (g.s.t⁻¹) ∧
  cmp ((g.s.t^299)⁻¹) |g.s.L| ∧ cmp |g.s.L| ((g.s.t^301)⁻¹) ∧
  cmp g.s.t g.s.u ∧ cmp g.s.u (g.s.t⁻¹) ∧
  cmp |g.s.r| (g.s.t⁻¹) ∧ cmp |g.s.v| (g.s.t⁻¹) ∧
  cmp (g.s.t⁻¹) g.s.edge ∧
  cmp (9/10) g.mid ∧ cmp g.mid (11/10) ∧
  cmp (1/q) g.rad ∧ cmp g.rad (1/100) ∧
  cmp (1/q) g.m ∧ cmp b (g.s.t ^ 4002)

def Snug (g : Hub F) := g.Test (· < ·)
end

def integer (x : ℝ) : Prop := ∃ m : ℤ, x = m

def Written (g : Hub ℝ) (m q b : ℝ) : Prop :=
  g.Snug q b ∧ g.Winding integer m

variable [Zoom]

theorem link_seed {t q e x d L v n r V u m : K}
    {T Q E X D l w N R W U M : Hy ℝ}
    (a : Reads t T) (b : Reads q Q) (c : Reads e E) (f : Reads x X) (h : Reads d D)
    (j : Reads L l) (k : Reads v w) (s : Reads n N) (z : Reads r R)
    (i : Reads V W) (o : Reads u U) (y : Reads m M)
    (nm : m ≠ 0) (nn : n ≠ 0) (nl : L ≠ 0) :
    (seed t q e x d L v n r V u m).Link (seed T Q E X D l w N R W U M) :=
  ⟨⟨a,b,j,(o.sub ((z.div s nn).mul i)).div (s.mul y) (mul_ne_zero nn nm),
    z.div s nn,k.div j nl,c⟩,f,h,s.mul y,i.neg.div (s.mul y) (mul_ne_zero nn nm)⟩

variable {g : Hub K} {r : Hy (Hub ℝ)} {q b m : K} {Q B M : Hy ℝ}

theorem lift_winding (w : g.Winding IntK m) (l : Reads m M) (nm : m ≠ 0)
    (nl : g.s.L ≠ 0) (ng : g.m ≠ 0) :
    ∃ r : Hy (Hub ℝ), g.Link r ∧ Ev (r.Winding integer M) := by
  obtain ⟨L,a⟩ := w.L
  obtain ⟨v,c⟩ := w.v
  obtain ⟨n,d⟩ := w.axial
  obtain ⟨j,e⟩ := w.r
  obtain ⟨p,h⟩ := w.V
  obtain ⟨u,k⟩ := w.u
  have s := link_seed (.rep g.s.t) (.rep g.s.q) (.rep g.s.edge)
    (.rep g.mid) (.rep g.rad) a c d e h k l nm (div_ne_zero ng nm) nl
  rw [seed_eq _ nm nl ng] at s
  have nz {x : K} {y : Hy ℝ} (r : Reads x y) (n : x ≠ 0) : Ev (y ≠ 0) :=
    ev_not.mpr fun e => n (r.eq .zero e)
  exact ⟨_,s,
    (((nz l nm).and (nz a nl)).and (nz d (div_ne_zero ng nm))).mono
      (fun z => seed_winding ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ z.1.1 z.1.2 z.2)⟩

structure Carries (x y : Prop) (z : Hy Prop) : Prop where
  emit : x → Ev z
  read : Ev z → y

omit [Zoom] in
theorem Carries.pair {x x' y y' : Prop} {z z' : Hy Prop}
    (h : Carries x y z) (j : Carries x' y' z') :
    Carries (x ∧ x') (y ∧ y') (z ∧ z') :=
  ⟨fun b => ev_and.mpr ⟨h.emit b.1,j.emit b.2⟩,
   fun d => ⟨h.read (d.mono And.left),j.read (d.mono And.right)⟩⟩

theorem Carries.le {x y : K} {u v : Hy ℝ}
    (h : Reads x u) (j : Reads y v) : Carries (x < y) (x ≤ y) (u < v) :=
  ⟨h.ev_lt j,fun d => h.le j (d.mono le_of_lt)⟩

theorem carries (j : g.Link r) (Q' : Reads q Q) (B' : Reads b B)
    (nq : q ≠ 0) (nt : g.s.t ≠ 0) :
    Carries (g.Snug q b) (g.Test (· ≤ ·) q b) (r.Snug Q B) := by
  unfold Snug Test
  repeat' apply Carries.pair
  all_goals apply Carries.le
  all_goals zread [j.s.t,j.s.q,j.s.L,j.s.u,j.s.v,j.s.slope,j.s.edge,j.mid,j.rad,j.m,j.V,Q',B']
  all_goals positivity

theorem Snug.weak (h : g.Snug q b) : g.Test (· ≤ ·) q b := by
  unfold Snug Test at h
  unfold Test
  revert h
  repeat' apply And.imp
  all_goals exact le_of_lt

structure Strong (g : Hub K) (m b : K) (w : ℝ) : Prop where
  nice : g.Nice w
  winding : g.Winding IntK m
  low : b ≤ g.s.t^4002

theorem strong {w} (j : g.Test (· ≤ ·) q b) (f : g.Winding IntK m)
    (n : 0 ≤ w) (k : 0 < q) (p : Price (-w) q) :
    g.Strong m b w := by
  obtain ⟨bt,bq,bL,bu,br,bv,be,bx,bd,bm,bV,
      lt,ut,lq,uq,lL,uL,lu,uu,ur,uv,le,lx,ux,ld,ud,lm,lb⟩ := j
  have k' := one_div_pos.mpr k
  have low {x} (l : 1/q ≤ x) : Low w x := by
    have a : Low w (1/q) := by simpa using p.inv k.ne'
    exact a.of_abs_le (by rw [abs_of_pos k']; exact l.trans (le_abs_self _))
  have cl : g.s.Clean w :=
    ⟨⟨k'.trans_le lt,ut,⟨lq,uq⟩,⟨lL,uL⟩,⟨lu,uu⟩,ur,uv,le⟩,n,low lt,
      p.of_abs_le (be.trans (le_abs_self _))⟩
  exact ⟨⟨cl,⟨lx,ux⟩,⟨k'.trans_le ld,ud⟩,low ld,low lm,
    p.of_abs_le (bm.trans (le_abs_self _)),p.of_abs_le (bV.trans (le_abs_self _))⟩,f,lb⟩

theorem Snug.write (j : g.Snug q b) {w} (f : g.Strong m b w)
    (M' : Reads m M) (Q' : Reads q Q) (B' : Reads b B)
    (nm : m ≠ 0) (nq : q ≠ 0) :
    ∃ r : Hy (Hub ℝ), g.Link r ∧ Ev (r.Written M Q B) := by
  obtain ⟨r,l,e⟩ := lift_winding f.winding M' nm f.nice.clean.bd.L_ne f.nice.lowM.ne_zero
  exact ⟨r,l,((carries l Q' B' nq f.nice.clean.bd.t_pos.ne').emit j).and e⟩

theorem read_winding (l : g.Link r) (x : Reads m M) (nm : m ≠ 0)
    (j : Ev (r.Winding integer M)) : g.Winding IntK m := by
  have t {c : K} {v : Hy ℝ} (n : Reads c v) (e : Ev (integer v)) : IntK c := by
    obtain ⟨_,h⟩ := ev_exists.mp e
    exact ⟨_,n.congr h⟩
  have a := l.m.div x nm
  have p := (l.m.mul l.V).neg
  exact ⟨t l.s.L (j.mono fun u => u.L),
    t (l.s.v.mul l.s.L) (j.mono fun u => u.v),
    t a (j.mono fun u => u.axial),
    t (l.s.slope.mul a) (j.mono fun u => u.r),
    t p (j.mono fun u => u.V),
    t ((l.s.u.mul l.m).add (l.s.slope.mul p)) (j.mono fun u => u.u)⟩

theorem recall (M' : Reads m M) (Q' : Reads q Q) (B' : Reads b B)
    (nm : m ≠ 0) (k : 0 < q) {w} (n : 0 ≤ w) (p : Price (-w) q)
    (j : Ev (r.Written M Q B)) :
    ∃ g : Hub K, g.Link r ∧ g.Strong m b w := by
  have rd {x : Hy ℝ} (e : Ev (|x| < Q)) : Reads (K.of x) x :=
    (Q'.moderate.of_bound (.of_abs_le (e.mono fun h => h.le.trans (le_abs_self _)))).reads
  have s := j.mono fun u => u.1
  have e := s
  simp only [Snug,Test,ev_and] at e
  obtain ⟨bt,bq,bL,bu,br,bv,be,bx,bd,bm,bV,lt,_⟩ := e
  have hz : ∃ g : Hub K, g.Link r :=
    ⟨⟨⟨_,_,_,_,_,_,_⟩,_,_,_,_⟩,⟨rd bt,rd bq,rd bL,rd bu,rd br,rd bv,rd be⟩,
      rd bx,rd bd,rd bm,rd bV⟩
  obtain ⟨g,l⟩ := hz
  have kp := (one_div_pos.mpr k).trans_le ((Reads.one.div Q' k.ne').le l.s.t (lt.mono le_of_lt))
  exact ⟨g,l,strong ((carries l Q' B' k.ne' kp.ne').read s)
    (read_winding l M' nm (j.mono fun u => u.2)) n k p⟩

theorem deck {w} (h : g.Strong m b w) (nm : m ≠ 0)
    {t θ α} (time : Plate.Turn 1 t) (long : Plate.Turn m θ) (ang : Plate.Turn 1 α) (i) :
    ∃ n, CartInt n ∧ move (g.m*t) (g.m*(sign i * θ - g.V*t)) (g.s.L*α) = g.s.act n := by
  let t0 := 1*t/circle
  let θ0 := sign i * (m*θ/circle)
  let α0 := 1*α/circle
  have long' : IntK θ0 := by
    have d : IntK (m*θ/circle) := long
    unfold θ0 sign
    split
    · simpa using d
    · simpa using d.neg
  let Z := g.m/m * θ0 + -(g.m*g.V)*t0
  refine ⟨triple (Z + g.s.L * α0) α0
    (g.s.r * (g.m/m) * θ0 + (g.s.u*g.m + g.s.r*(-(g.m*g.V)))*t0 + (g.s.v*g.s.L)*α0),
    ?_,?_⟩
  · have d := h.winding
    rw [cartInt_pi]
    intro j; rw [cartInt_k]
    fin_cases j
    · exact ((d.axial.mul long').add (d.V.mul time)).add (d.L.mul ang)
    · exact ang
    · exact ((d.r.mul long').add (d.u.mul time)).add (d.v.mul ang)
  · have := h.nice.clean.bd.u_pos
    have := circle_ne
    simp only [Rig.act,Rig.translate,Pi.smul_apply,smul_eq_mul,triple_0,triple_1,
      triple_2,Z,t0,θ0,α0]
    congr 1 <;> field_simp <;> ring

theorem slides {w} (h : g.Strong m b w) (nm : m ≠ 0)
    {t θ} (time : Plate.Turn 1 t) (long : Plate.Turn m θ) (i) :
    ∃ n, CartInt n ∧ g.slide i t θ = g.s.act n := by
  simpa only [slide,mul_zero] using deck h nm time long (turn_zero _) i

theorem angular {w} (h : g.Strong m b w) (nm : m ≠ 0)
    {k} (l : IntK k) :
    ∃ n, CartInt n ∧ move 0 0 (g.s.L * (k*circle)) = g.s.act n := by
  have a : Plate.Turn 1 (k*circle) := by
    change IntK (1*_ / circle)
    rwa [one_mul, mul_div_cancel_right₀ _ circle_ne]
  simpa only [mul_zero,sub_self] using deck h nm (turn_zero _) (turn_zero _) a 0

end Hub

/-! ### Socket -/

open Glide ZoomCalc.Cart Paper
variable [Request] [Design] [Block] [Ridge] [Loop]

open Classical in
def portRaw (b : BeltR) (g : Hub ℝ) (i : Fin 2) (z : DeckPt ℝ) :=
  let y := locateRaw b z
  if Check b z.1 ∧ g.Check i y then some (g.aimR i y) else none

variable [Zoom]

def Port (b : Belt) (g : Hub K) (i : Fin 2) (z x : E) :=
  ∃ y, Active b z y ∧ g.Focus i y x

/-- Room for the sockets in this frame. -/
structure Seats (f : Plate.Frame K) (a : Hall K) (b : Belt) : Prop where
  freq : f.freq = 1
  ne : f.m ≠ 0
  int : IntK f.m
  room (t θ v) : size v ≤ 1/50 →
    f.Inside (a.level (b.send t θ v)) ∧ Plate.Reef a (b.send t θ v)

variable [AxK.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]

theorem Hub.Focus.fit {g : Hub K} {w i z x}
    (p : g.Focus i z x) (h : g.Nice w) : size (bot2 z.1) ≤ 1/50 :=
  Active.bounds.mpr ⟨by norm_num, by rw [show bot2 z.1 = wings z by ext j; fin_cases j <;> rfl]; exact h.wings_bound p⟩

theorem socket {b : Belt} {v} (h : b.Regular v) {r : Hy BeltR} (l : b.Link r)
    {f a} (s : Seats f a b)
    {g : Hub K} {w c} (p : g.Strong f.m c w) {g' : Hy (Hub ℝ)} (m : g.Link g')
    (d : v ≤ w) (i) :
    Socket w f a i g (Port b g i) (portRaw r g' i) where
  m := p.nice.lowM.ne_zero
  axial := by
    rintro z x ⟨y,o,t⟩
    rw [t.axial,o.axial h]
  zoom := by
    rintro z x ⟨y,o,t⟩ k
    exact ⟨_,o.zoom k,t.zoom k⟩
  rigid := by
    rintro z x ⟨y,o,t⟩ k θ
    exact ⟨_,o.fly_shift h k θ,t.fly_eq ..⟩
  slides u k := Hub.slides p s.ne (s.freq ▸ u) k i
  sheet := by
    rintro z x x' ⟨y,o,t⟩ ⟨y',o',t'⟩
    obtain ⟨k,n,rfl⟩ := o.sheet h o'
    obtain ⟨j,e,b⟩ := Hub.sheet (t.fly_eq ..) t'
    obtain ⟨r,u,er⟩ := Hub.angular p s.ne e
    have long : Plate.Turn f.m (k*circle) := by
      change IntK (_ / circle)
      rw [← mul_assoc,mul_div_cancel_right₀ _ circle_ne]
      exact s.int.mul n
    obtain ⟨q,v,eq⟩ := Hub.slides p s.ne (turn_zero _) long i
    exact ⟨_,u.add v,by rw [Rig.act_add,b,er,eq]⟩
  region := by
    rintro z x ⟨y,o,t⟩
    rw [← o.pos]
    exact s.room _ _ _ (t.fit p.nice)
  reads := by
    intro z u t f k e
    simp only [portRaw] at e
    have ee : Ev (Check r u.1 ∧ g'.Check i (locateRaw r u) ∧
        g'.aimR i (locateRaw r u) = t) :=
      e.mono (by
        intro _
        split
        · rename_i n
          exact fun a => ⟨n.1,n.2,Option.some.inj a⟩
        · simp)
    obtain ⟨y,o,v⟩ := Active.check_in h l f (ee.mono And.left)
    obtain ⟨x,j,a,r⟩ := m.checked p.nice v (o.slitBack h k) (ee.mono fun q => q.2.1)
    exact ⟨_,r.congr (ee.mono fun q => q.2.2),⟨_,o,j⟩,a⟩
  emits := by
    rintro z x u f ⟨y,o,t⟩ k j
    have e := o.check_out h l f ((t.fit p.nice).trans (by norm_num))
    obtain ⟨y',o',v⟩ := Active.check_in h l f e
    obtain ⟨a,_,rfl⟩ := o.sheet h o'
    have c := m.emits p.nice v (t.fly_eq ..) k (by rw [Hub.slide,Rig.Table,pos_move]; exact j)
    exact (e.and c).mono (fun n => by simp [portRaw,ite_eq_left n])
  patch := by
    rintro z x q u k ⟨y,o,t⟩ pos j
    have n := p.nice.nonneg.trans u
    let ψ := Active.nearest b (y.1 1)
    have e : ψ z = y := o.here h
    obtain ⟨zone,φ,eq,F,T⟩ :=
      (p.nice.mono (show w ≤ 4*q by rarith [n,u])).localPatch t pos j (o.load h (d.trans u) k)
    rw [← e] at F T
    have J : Moves (4*q) z ψ := (o.nearest_fee h (d.trans u) k.1).1
    let G z := φ (ψ z)
    have j' : Moves (socketFee q) z ψ := J.mono (by unfold socketFee; rarith [n])
    have H : Moves (socketFee q) z G := (J.thenZ F).mono (by unfold socketFee; rarith [n])
    have both (s) (d' : s ∈ disc (socketFee q) z) :
        Active b s (ψ s) ∧ g.Focus i (ψ s) (G s) :=
      ⟨o.near h ((t.fit p.nice).trans (by norm_num))
        (disc_anti (by unfold socketFee; rarith [n,u,d]) d'),
       T _ (J.mapsTo (by rarith [n]) (disc_anti (by unfold socketFee; rarith [n]) d'))⟩
    refine ⟨zone.mono (by unfold socketFee; rarith [n]),G,by simp [G,e,eq],H,?_⟩
    intro s ds
    have ev : ∀ᶠ x in nhdsZ s, x ∈ disc (socketFee q) z := by
      rw [← disc_eq ds]
      exact disc_mem_nhdsZ _
    obtain ⟨A,B⟩ := both s ds
    refine ⟨⟨_,A,B⟩,fun v => ?_⟩
    have lp : HolAt ψ s := ⟨socketFee q,by rw [disc_eq ds]; exact j'.hol⟩
    have lg : HolAt G s := ⟨socketFee q,by rw [disc_eq ds]; exact H.hol⟩
    obtain ⟨a,b⟩ := A.contact h (lp.hasDifZ v) (ev.mono fun x d => (both x d).1)
    have c := p.nice.contact (lg.hasDifZ v) (lp.hasDifZ v) B (ev.mono fun x d => (both x d).2)
    rwa [a,b] at c

end

/-!
# Stamp criterion and proof that the stamps work

This is the part needed in the accounting at each renewal, even
in scenarios with very late zoom. We also reduce the goal at birth
(the first year) to the cylinder problems. At that point we work
early, with the block scales.
-/

section
open ZoomCalc Plate

section
variable [Zoom]

theorem rigid_zoom (t θ r) (z : E) :
    rigid t θ (zoom r z) = zoom r (rigid t θ z) := by
  simp only [rigid_eq,zoom]
  congr 1
  funext i; fin_cases i <;> simp <;> ring

theorem rigid_snd_price (t θ) {z : E} {p} (a : Price p z.2) :
    Price p (rigid t θ z).2 := by
  have c k : Price p (θ.cos * z.2 k) := by simpa using (Price.cos θ).mul (a.apply k)
  have s k : Price p (θ.sin * z.2 k) := by simpa using (Price.sin θ).mul (a.apply k)
  rw [rigid_eq]
  intro i; fin_cases i
  · exact (c _).sub (s _)
  · exact (s _).add (c _)
  · exact a.apply 2

theorem rigid_band (t θ) {z : E} (a : z ∈ band) : rigid t θ z ∈ band := by
  have p := mem_band.mp a
  refine mem_band.mpr ⟨rigid_snd_price _ _ p.price, ?_⟩
  rintro ⟨_,d,g⟩
  have k := rigid_snd_price (-t) (-θ) g
  rw [rigid_neg] at k
  exact p.low ⟨_,d,k⟩

theorem rigid_slit (t θ) {z : E} (a : z ∈ slit) : rigid t θ z ∈ slit := by
  obtain ⟨r,_,p⟩ := exists_zoom_mem_band a
  intro e
  apply ne_zero_of_mem_band (rigid_band t θ p)
  rw [rigid_zoom]
  simp [zoom,e]

def stand (a : K) (z : E) := rigid (-z.1 0) (circle*a) z

def still (T : Fn K) (z : E) := ∫ᶻ a, T (stand a z) ∂unitZ

theorem stand_sub (a) (z y : E) : stand a z - stand a y = stand a (z-y) := by
  simp only [stand,rigid_eq]
  ext i <;> fin_cases i <;> simp <;> ring

theorem stand_price (a) {p} {z : E} (k : Price p z) : Price p (stand a z) := by
  change Price p (stand a z).1 ∧ Price p (stand a z).2
  refine ⟨?_,rigid_snd_price _ _ k.snd⟩
  have c i : Price p ((circle*a).cos * z.1 i) := by simpa using (Price.cos _).mul (k.fst.apply i)
  have s i : Price p ((circle*a).sin * z.1 i) := by simpa using (Price.sin _).mul (k.fst.apply i)
  rw [stand,rigid_eq]
  intro i; fin_cases i
  · exact (k.fst.apply 0).add (k.fst.apply 0).neg
  · exact (c _).sub (s _)
  · exact (s _).add (c _)
  · exact k.fst.apply 3

theorem stand_disc (a) {p} {z y : E} (d : y ∈ disc p z) : stand a y ∈ disc p (stand a z) := by
  obtain ⟨_,l,h⟩ := d
  refine ⟨_,l,?_⟩
  rw [stand_sub]
  exact stand_price _ h

theorem stand_arc (a) {u : K → E} (h : Arc u) : Arc (fun t => stand a (u t)) := by
  have c := Arc.const (circle*a).cos
  have s := Arc.const (circle*a).sin
  have x := h.fst.apply
  have y := h.snd.apply
  simp only [stand,rigid_eq]
  apply Arc.pair <;> intro i <;> fin_cases i
  · exact (x 0).add (x 0).neg
  · exact (c.mul (x 1)).sub (s.mul (x 2))
  · exact (s.mul (x 1)).add (c.mul (x 2))
  · exact x 3
  · exact (c.mul (y 0)).sub (s.mul (y 1))
  · exact (s.mul (y 0)).add (c.mul (y 1))
  · exact y 2

theorem stand_lifts : Lifts (fun p : E × K => stand p.2 p.1) := by
  have id : LiftsOn (fun p : E × K => p) Set.univ := .id
  have g := (LiftsOn.const circle).mul id.snd
  have c := g.cos
  have s := g.sin
  have x := id.fst.fst.apply
  have y := id.fst.snd.apply
  simp only [stand,rigid_eq]
  apply LiftsOn.pair <;> apply LiftsOn.pi <;> intro i <;> fin_cases i
  · exact (x 0).add (x 0).neg
  · exact (c.mul (x 1)).sub (s.mul (x 2))
  · exact (s.mul (x 1)).add (c.mul (x 2))
  · exact x 3
  · exact (c.mul (y 0)).sub (s.mul (y 1))
  · exact (s.mul (y 0)).add (c.mul (y 1))
  · exact y 2

variable [IntegrationTheory] [ArcTheory] [GenericTheory]
variable {T : Fn K} {w} (h : Regular w T)
include h

theorem orbit_lifts {z} (m : z ∈ band) : Lifts (fun a => T (stand a z)) :=
  h.lifts.comp (stand_lifts.comp ((LiftsOn.const _).pair .id) (fun _ _ => trivial))
    (fun _ _ => rigid_band _ _ m)

theorem still_regular : Regular w (still T) where
  nonneg := h.nonneg
  conic := by
    intro z s r d
    unfold still
    rw [← integralZ_const_mul]
    apply integralZ_congr
    intro a _
    dsimp only
    rw [stand,rigid_zoom,h.conic (rigid_slit _ _ s) d]
    rfl
  hol z m u a d :=
    arc_integralZ_finite
      (fun b _ => h.hol _ (rigid_band _ _ m) (stand_arc b a)
        (fun _ k => stand_disc _ (d k)))
      (fun _ k => (orbit_lifts h (disc_subset_band m h.nonneg (d k))).mono (Set.subset_univ _))
  lifts := LiftsOn.integralZ_finite (h.lifts.comp (stand_lifts.mono (Set.subset_univ _))
    (fun _ k => rigid_band _ _ k.1))
  paid z m := by
    rw [← zero_add (-w)]
    exact price_integralZ_finite (by simp; exact Price.one)
      ((orbit_lifts h m).mono (Set.subset_univ _))
      (fun _ _ => h.paid _ (rigid_band _ _ m))

theorem still_static [Request] [Design] [Block] [Ridge] [Glide.Loop] [AxK.Theory]
    {z} (m : z ∈ slit) (t θ) : still T (rigid t θ z) = still T z := by
  refine cone_induction (p := fun z => still T (rigid t θ z) = still T z) ?_ ?_ m
  · intro z s
    have p : PeriodicZ (fun a => T (stand a z)) := by
      intro a b k
      simp only [stand,mul_add]
      rw [mul_comm circle b, ← add_zero (-z.1 0), ← rigid_add,
        Paper.Active.rigid_period (cartInt_k.mp k), add_zero]
    unfold still
    rw [← unitZ_translate (θ/circle) p (orbit_lifts h s)]
    apply integralZ_congr
    intro a _
    dsimp only [stand]
    have d : -(rigid t θ z).1 0 + t = -z.1 0 := by simp [rigid_eq]
    rw [rigid_add,mul_add,mul_div_cancel₀ _ circle_ne,d]
  · intro z s r d k
    have c : Plate.Conic (still T) := (still_regular h).conic
    rw [rigid_zoom,c (ne_zero_of_mem_band (rigid_band _ _ s)) d,c (ne_zero_of_mem_band s) d,k]

omit h in
theorem still_eq {z} (d : ∀ t θ, T (rigid t θ z) = T z) : still T z = T z := by
  simp [still,stand,d,integralZ_const]

end
end

open ZoomCalc Ultra Glide Stage

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Belt.Geometry]

structure Label where
  hub : Hub ℝ
  spool : Spool

def cabinet (r : Site) := BeltR.world r.world r.lane
def threshold (r : Site) := (cabinet r).pow 1 ^ s 350
def ceiling := Belt.Geometry.small.choose

def Label.film (b : BeltR) (sc : ℝ) (i : Fin 2) (l : Label) : Film :=
  ⟨⟨l.hub,l.spool.graph l.hub.s sc,l.spool.pull l.hub.s sc⟩,
    portRaw b l.hub i⟩

def projection (b : BeltR) (l : Fin 2 → Label) (sc : ℝ) :=
  mountRaw (fun i => (l i).film b sc i) false

structure Ticket (s : Site) (p : Plate.Stamp) (l : Fin 2 → Label) : Prop where
  disk : s.lane ≠ .main
  ceiling : (cabinet s).pow εVal ≤ ceiling
  q : 8 ≤ p.frame.q
  length : 1 / p.frame.q ≤ (cabinet s).len
  width : 10 / p.frame.q ≤ s.env.ann.wide
  lo : p.frame.lo = s.env.ann.wide
  hi : p.frame.hi = 1
  freq : p.frame.freq = 1
  hub (i) : (l i).hub.Written p.frame.m p.frame.q (threshold s)
  spool (i) : (l i).spool.Ready (l i).hub.s p.frame.q
  render : p.render = projection (cabinet s) l

@[instance_reducible] def makeRule : Rule :=
  ⟨fun s p => ∃ l, Ticket s p l⟩

class RuleForm [r : Rule] : Prop where
  eq : r = makeRule

theorem makeRuleForm : RuleForm (r := makeRule) := by
  let := makeRule
  exact ⟨rfl⟩

/-- A cylinder package coherent with the renderer for every fine resolution. -/
structure ReadCard [Zoom] (b : Belt) (i : Fin 2) (w : ℝ) (m c : K)
    (l : Hy Label) (p : Card) : Prop where
  strong : p.hub.Strong m c w
  link : p.hub.Link l.hub
  plays : Spool.Plays p.hub.s w l.hub.s l.spool p.H p.Y
  gate : p.gate = Port b p.hub i

section Construction
variable [Zoom]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
variable [TransferTheory] [FilterTheory] [RenderIntegrationTheory]
variable {b : Belt} {i : Fin 2} {w : ℝ} {m c q : K} {M C Q : Hy ℝ}

def attach (b : Belt) (i : Fin 2) (g : Hub K) (H Y : E → K) : Card :=
  ⟨⟨g,H,Y⟩,Port b g i⟩

theorem recallLabel (M' : Reads m M) (C' : Reads c C) (Q' : Reads q Q) (n : m ≠ 0)
    (k : 0 < q) (pq : Price (-w) q) (f : Wax.Fuel w Q) (l : Hy Label)
    (h : Ev (l.hub.Written M Q C)) (s : Ev (l.spool.Ready l.hub.s Q)) :
    ∃ p, ReadCard b i w m c l p := by
  obtain ⟨g,j,a⟩ := Hub.recall M' Q' C' n k f.nonneg pq h
  obtain ⟨H,Y,t⟩ := Spool.recall a.nice.clean j.s f s
  exact ⟨attach b i g H Y,a,j,t,rfl⟩

/-- Stashable solution at one hand. -/
structure Made (g : Hub K) (F : E → K) (v : ℝ) (m q c : K) : Prop where
  snug : g.Snug q c
  winding : g.Winding IntK m
  clean : g.s.Clean v
  success : ∃ h : Sheet, h.Stored g.s v ∧ h.Normal g.s ∧ h.Matches g.s F

theorem writeLabel (M' : Reads m M) (C' : Reads c C) (Q' : Reads q Q) (n : m ≠ 0)
    (k : 0 < q) (pq : Price (-w) q) (f : Wax.Fresh w Q)
    {v} (d : writeFee v < w) {g F} (s : Made g F v m q c) :
    ∃ (l : Hy Label) (p : Card), Ev (l.hub.Written M Q C) ∧ Ev (l.spool.Ready l.hub.s Q) ∧
      ReadCard b i w m c l p ∧ p.hub = g ∧
      ∀ x, 0 < P x → g.s.Table 5 x → p.H x = F x := by
  have a := Hub.strong s.snug.weak s.winding f.pos.le k pq
  obtain ⟨g',j,r⟩ := s.snug.write a M' Q' C' n k.ne'
  obtain ⟨h,l,o,y⟩ := s.success
  obtain ⟨t,H,Y,e,u,z⟩ := Spool.store s.clean j.s f d l o y
  exact ⟨⟨g',t⟩,attach b i g H Y,r,e,⟨a,j,u,rfl⟩,rfl,z⟩

end Construction

section Stamp
variable [Zoom]

structure Seal (b : Belt) (r : Hy BeltR) (a : Hall K) (f : Plate.Frame K)
    (w : ℝ) (c : K) (t : Hy Plate.Stamp) (l : Hy (Fin 2 → Label)) (p : RackPair) : Prop where
  regular : ∃ v, v ≤ w ∧ b.Regular v
  link : b.Link r
  seats : Seats f a b
  low : c ≤ 1
  card (i) : ReadCard b i w f.m c (l i) (p i)
  render : Ev (t.render = projection r l)

namespace Seal
variable [AxK.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
variable {b : Belt} {r : Hy BeltR} {a : Hall K} {f : Plate.Frame K}
variable {w : ℝ} {c : K} {t : Hy Plate.Stamp} {l : Hy (Fin 2 → Label)} {p : RackPair}
variable (h : Seal b r a f w c t l p)
include h

theorem nonneg : 0 ≤ w := (h.card 0).strong.nice.nonneg

theorem mount_all {sc : Hy ℝ} (d : Fine (writeFee w) sc) :
    Mounted p w f a (fun i => (l i).film r sc i) where
  payload i := by
    have k := h.card i
    exact ⟨k.strong.nice.clean,k.strong.nice.priceV,k.link,k.plays d⟩
  socket i := by
    obtain ⟨_,v,u⟩ := h.regular
    rw [(h.card i).gate]
    exact socket u h.link h.seats (h.card i).strong (h.card i).link v i

variable [FilterTheory] [IntegrationTheory] [RenderIntegrationTheory] [FourierTheory]

theorem mounted : ∃ raw, Mounted p w f a raw := by
  obtain ⟨_,s⟩ := Spool.fine_exists (writeFee w)
  exact ⟨_,h.mount_all s⟩

theorem ok (big) (μ) {q} (e : mountFee w ≤ q) :
    (mount p big).OK q f a μ c :=
  h.mounted.choose_spec.ok _ h.low (fun i => (h.card i).strong.low) μ e

theorem ink {q} (e : mountFee w ≤ q) : Plate.Inscribed t q (mount p false) := by
  intro u d x sc v read
  have n : writeFee w ≤ mountFee w := by unfold writeFee mountFee; linarith only [h.nonneg]
  have k : Fine (writeFee w) sc :=
    ⟨_,_,read,v,h.nonneg.trans_lt (((write_le h.nonneg).trans (n.trans e)).trans_lt d),
      n.trans (e.trans d.le)⟩
  have j := (h.mount_all k).reps false
  refine ⟨fun _ z _ m => (j.cover z m).congr ?_,fun _ z _ m => (j.H z m).congr ?_,
    fun _ z _ m => (j.Y z m).congr ?_⟩
  all_goals exact h.render.mono (fun p => by dsimp only; rw [p]; rfl)

end Seal
end Stamp

section Play
open Stage.Scenario

variable [Aperture] [Silo.Vista] [Script] [Cap] [Echo]
variable [AxK.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem windowFee (x : ℝ) (h : 0 < x) :
    0 < x * c 80 ∧ mountFee (x*c 80) ≤ x*c 84 := by
  unfold mountFee
  constructor <;> eprice [h]

theorem hall_d : hall.d = mag.pow 1 :=
  ((mag_reads_dial 1).congr (show Ev (dial ^ (1:ℝ) = dial) from
    .of_forall (Real.rpow_one _))).of_eq

theorem hall_s : hall.s = mag.s :=
  ((mag_reads_dial sVal).congr
    (show Ev (dial ^ sVal = dial ^ hVal / dial ^ εVal) from
      .of_forall (Real.rpow_sub dial_pos hVal εVal))).of_eq

abbrev camera : Hy BeltR := cabinet point.toSite
abbrev level : K := hall.d ^ s 350

theorem cabinet_link : belt.Link camera := mag_link lane

theorem threshold_read : Reads level (threshold point.toSite) := by
  rw [level,hall_d]
  exact (mag_reads 1).pow _

theorem length_bound {z : KV 2} (k : Cart.size z ≤ 1/50) :
    length2 z ≤ 0.9 := by
  have f i : z i ^ 2 ≤ (1/50 : K)^2 :=
    sq_le_sq' (abs_le.mp ((Paper.Active.bounds.mp k).2 i)).1
      (abs_le.mp ((Paper.Active.bounds.mp k).2 i)).2
  apply le_of_sq_le_sq _ (by norm_num)
  unfold length2 dotProduct
  rw [Fin.sum_univ_two,K.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  linarith only [f 0,f 1]

theorem level_le : level ≤ 1 := by
  rw [level,hall_d]
  exact pow_le_one₀ (mag_valid.pos _).le
    ((mag_valid.anti zero_lt_one).trans_eq mag_valid.zero).le

theorem disk_orient (d : lane ≠ .main) : ann.orient = 1 :=
  Echo.holds.position.orient.trans (ite_eq_right d)

theorem disk_depth (d : lane ≠ .main) : ann.a = 1 :=
  Echo.holds.position.depth.trans (ite_eq_right d)

theorem braces (d : lane ≠ .main) (t θ) {v} (k : length2 v ≤ 0.9) :
    ann.wide + ann.wide/10 ≤ hall.level (belt.send t θ v) ∧
    hall.level (belt.send t θ v) ≤ 1 - ann.wide/10 := by
  have m := Echo.holds.position.center t θ k
  have h := Echo.holds.regular
  rw [disk_orient d,one_mul] at m
  change _ ≤ ann.level _ ∧ ann.level _ ≤ _
  rw [Ann.level, Ann.x, disk_depth d,one_mul]
  obtain ⟨lo,hi⟩ := abs_le.mp h.pdag
  constructor <;> linarith only [m,lo,hi,h.wide.pos,h.wide_small,h.near_small,h.quiet_small,
    (abs_le.mp (h.pitch_range (belt.send t θ v))).2]

theorem radius_eq (x) : Hall.radius x = AxK.srad x := by
  rfl

theorem reef {w} (e : belt.Regular w) (t θ) {v} (k : Cart.size v ≤ 20) :
    Plate.Reef hall (belt.send t θ v) := by
  rw [Plate.Reef,Hall.R,hall_s,radius_eq]
  obtain ⟨m,n⟩ := abs_le.mp (e.ridge t θ k)
  constructor <;> linarith only [m,n]

variable {f : Plate.Frame K}

theorem seats {u} (e : belt.Regular u) (d : lane ≠ .main)
    (lo : f.lo = ann.wide) (hi : f.hi = 1) (width : 10 / f.q ≤ ann.wide)
    (freq : f.freq = 1) (m : f.m ≠ 0) (j : IntK f.m) :
    Seats f hall belt where
  freq := freq
  ne := m
  int := j
  room t θ v k := by
    obtain ⟨a,b⟩ := braces d t θ (length_bound k)
    refine ⟨?_,reef e t θ (k.trans (by norm_num))⟩
    rw [Plate.Frame.Inside,lo,hi]
    rw [div_eq_mul_inv] at width
    constructor <;> linarith only [width,a,b]

variable {t : Hy Plate.Stamp} {l : Hy (Fin 2 → Label)}
variable (j : Ev (Ticket point.toSite t l)) (r : f.Link t.frame)
include j

theorem regular : belt.Regular (magWt*DVal) :=
  Belt.Geometry.small.choose_spec.2 belt magWt mag_valid
    ((mag_reads εVal).le (.real _) (j.mono fun a => a.ceiling))

include r

theorem q_pos : 0 < f.q :=
  (by norm_num : (0:K)<8).trans_le ((Reads.ofNat 8).le r.q (j.mono fun a => a.q))

theorem len_fee {w} (p : Price (-w) f.q) : magWt*DVal ≤ w := by
  have e := regular j
  have n := q_pos j r
  have g : Low w (1/f.q) := by simpa using p.inv n.ne'
  by_contra! b
  have h : High w belt.len := ⟨_,b,e.len_price.price⟩
  have k := h.abs_lt g
  rw [abs_of_pos e.len_pos,abs_of_pos (one_div_pos.mpr n)] at k
  exact k.not_ge ((Reads.one.div r.q n.ne').le (Paper.Active.len_read cabinet_link)
    (j.mono fun a => a.length))

theorem seated (m : f.m ≠ 0) (k : IntK f.m) : Seats f hall belt :=
  seats (regular j) (ev_const.mp (j.mono fun a => a.disk))
    (r.lo.eq Echo.holds.link.wide (j.mono fun a => a.lo))
    (r.hi.eq .one (j.mono fun a => a.hi))
    (((Reads.ofNat 10).div r.q (q_pos j r).ne').le Echo.holds.link.wide
      (j.mono fun a => a.width))
    (r.freq.eq .one (j.mono fun a => a.freq))
    m k

variable [FilterTheory] [IntegrationTheory] [RenderIntegrationTheory] [FourierTheory]

theorem recall (m : f.m ≠ 0) (k : IntK f.m) {w} (n : 0 ≤ w) (p : Price (-w) f.q) :
    ∃ cards, Seal belt camera hall f w level t l cards := by
  have h : Wax.Fuel w t.frame.q := ⟨n,j.mono (fun a => a.q),r.q.price_iff.mp p⟩
  have step i := recallLabel (b := belt) (i := i) r.m threshold_read r.q m (q_pos j r) p h
    (l i) (j.mono fun a => a.hub _) (j.mono fun a => a.spool _)
  choose cards works using step
  exact ⟨cards,⟨_,len_fee j r p,regular j⟩,cabinet_link,seated j r m k,level_le,
    works,j.mono (fun a => a.render)⟩

end Play

open Stage.Scenario

theorem makeSound [r : Rule] [RuleForm] [Aperture] [Silo.Vista] [Script] [Cast] [Cap] [Echo]
    [AxK.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory] [RenderIntegrationTheory] [FourierTheory] :
    Sound where
  sound x hx := by
    intro t _ e f l p _ m k
    rw [RuleForm.eq] at e
    obtain ⟨labels,j⟩ := ev_exists.mp e
    obtain ⟨n,w⟩ := windowFee x hx
    obtain ⟨cards,h⟩ := recall j l m.ne' k n.le p
    exact ⟨_,h.ok false _ w,h.ink w⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Ray.makeRule
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Ray.makeRuleForm
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Ray.makeSound

/-! ## At birth

For the birth setting we also set up the actual frame, and
spell out what to deposit.
-/

namespace Morning
variable [AxK.Theory] [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
variable [Aperture] [Silo.Vista] [Script] [Cap] [Echo]
variable [Desk] [Desk.Compact] [Scenario] [Ext.Bell] [AlmanacTables]

attribute [local instance] Scenario.calendar

abbrev year := Calendar.slip 0
abbrev date : Plate.Date := ⟨point.toSite,point.hall,point.almanac⟩

def Start := lane ≠ .main ∧ year.age = 0

namespace Start
variable (st : Start)
include st

theorem head : Ev (Desk.here.i + 0 = 0) := (Calendar.run le_rfl).start st.2

theorem early : ¬ Desk.Late := (Calendar.run le_rfl).early (by rw [st.2]; decide)

theorem x : year.x = s 570 := by
  refine (Calendar.xw_start st.head).trans ?_
  change lane.startWt = _
  cases e : lane
  · exact (st.1 e).elim
  · rfl

theorem X : year.X = mon (-(s 570 : ℝ)) :=
  congrArg (fun v => mon (-v)) st.x

theorem time_raw : Ev (point.almanac.time.inherited = 1) :=
  st.head.mono fun e => ite_eq_left (show Desk.here.i ≤ 0 from (by simpa using e.le))

theorem base : belt = Belt.base lane := by
  rw [belt,mag_eq st.early]

theorem regular : belt.Regular DVal := st.base.symm ▸ Belt.Geometry.base _

theorem mz_raw : Reads Round.mzZ point.hall.mz := by
  apply Round.mz_reads.congr (.of_forall ?_)
  intro u
  change Round.mzReal = if lane = .main then 1 else (letI := world; Round.mzReal)
  rw [ite_eq_right st.1,Scenario.actual st.early]

theorem mz_hall : hall.mz = Round.mzZ := by
  change (if lane = .main then _ else K.of _) = _
  rw [ite_eq_right st.1]
  exact st.mz_raw.of_eq

end Start

/-- Size budget for the stamp at birth. -/
abbrev wage : ℝ := s 500
abbrev q : K := mon (-wage)
abbrev frame : Plate.Frame K := ⟨ann.wide,1,q,1,hall.mz⟩
abbrev paper : Hy (Plate.Frame ℝ) :=
  ⟨point.env.ann.wide,1,stepR (-wage),1,point.hall.mz⟩

theorem wage_pos : 0 < wage := by eprice []

theorem fresh : Wax.Fresh wage paper.q :=
  ⟨wage_pos,.of_forall (stepR_pos _),(Reads.mon _).exactPrice_iff.mp (.mon _)⟩

theorem q_pos : 0 < q := mon_pos _

theorem qr : Reads q paper.q := .mon _

theorem cheap {u v : ℝ} {x y : K} (p : Price u x) (l : Low v y)
    (k : 0 < y) (d : v < u) : x < y :=
  lt_of_le_of_lt (le_abs_self _) ((p.high d).abs_lt l |>.trans_eq (abs_of_pos k))

theorem eight : 8 < q :=
  cheap (Price.ofNat 8) (ExactPrice.mon _).low q_pos (neg_lt_zero.mpr wage_pos)

theorem low : Low 0 ann.wide := by
  have h := Echo.holds.regular.wide
  simpa using h.inv.inv (inv_ne_zero h.pos.ne')

theorem width : 10 / q < ann.wide :=
  cheap ((Price.ofNat 10).div (ExactPrice.mon _).low) low
    Echo.holds.regular.wide.pos (by eprice [])

theorem width_read : Reads ann.wide paper.lo := Echo.holds.link.wide

namespace Start
variable (st : Start)
include st

theorem link : frame.Link paper :=
  ⟨width_read,.one,qr,.one,show Reads hall.mz paper.m from st.mz_hall.symm ▸ st.mz_raw⟩

theorem ceiling : mag.ε < K.real Ray.ceiling := by
  have k := Belt.Geometry.small.choose_spec.1
  rw [mag_eq st.early]
  exact cheap (Price.mon _) (ExactPrice.real k.ne').low
    (by simpa [Ray.ceiling] using K.real_strictMono k) (by eprice [])

theorem length : 1/q < belt.len :=
  cheap (Price.one.div (ExactPrice.mon _).low) st.regular.len_price.low st.regular.len_pos
    (by eprice [])

theorem axial : 0 < hall.mz := by rw [st.mz_hall]; exact Round.mz_pos

theorem axial_lt : hall.mz < q := by
  rw [st.mz_hall]
  exact cheap Round.mz_exact.price (ExactPrice.mon _).low q_pos (by eprice [])

theorem X_pos : 0 < year.X := by rw [st.X]; exact mon_pos _

theorem floor : Plate.floorLevel year.X < ann.wide := by
  unfold Plate.floorLevel Plate.hem
  rw [st.X]
  exact cheap (((Price.ofNat 10).pow 9).mul ((ExactPrice.mon _).pow 10).low.inv)
    low Echo.holds.regular.wide.pos (by eprice [])

theorem dated : Ev (Plate.Dated point.hall point.almanac paper) := by
  have j : Reads year.X point.almanac.X := Scenario.link_here.X
  have a := Reads.ev_lt (.ofNat 8) qr eight
  have b := width_read.ev_pos Echo.holds.regular.wide.pos
  have c' := width_read.ev_lt .one (Echo.holds.regular.wide_small.trans_lt (by norm_num))
  have d : Ev (|paper.m| < paper.q) :=
    st.link.m.abs.ev_lt qr (show |hall.mz| < q by rw [abs_of_pos st.axial]; exact st.axial_lt)
  have e := qr.ev_lt (j.pow (c 80)) (by
    rw [st.X]
    exact cheap (Price.mon _) ((ExactPrice.mon _).pow _).low (pow_pos (mon_pos _) _) (by eprice []))
  have f : Reads (Plate.floorLevel year.X) (Plate.floorLevel point.almanac.X) :=
    ((Reads.ofNat 10).pow _).mul ((j.pow _).inv (pow_ne_zero _ st.X_pos.ne'))
  filter_upwards [a,b,c',d,e,f.ev_lt width_read st.floor,st.time_raw] with i a b c d e f r
  have k : 1 ≤ paper.q := le_trans (by norm_num) a.le
  have h : |(1:ℝ)| ≤ paper.q := (abs_one (α := ℝ)).le.trans k
  exact ⟨⟨k,(abs_of_pos b).le.trans (c.le.trans k),h,c.le,h,d.le⟩,f.le,
    fun l => (st.1 l).elim,e.le,zero_lt_one,⟨1,by rw [r, div_one,Int.cast_one]⟩,rfl⟩

theorem room : Seats frame hall belt :=
  seats st.regular st.1 rfl rfl width.le rfl st.axial.ne'
    (show IntK hall.mz by rw [st.mz_hall]; exact Round.mz_int)

theorem fee : mountFee wage ≤ year.x * c 84 := by
  rw [st.x,mountFee]
  eprice []

theorem clearance_le : clearance hall ≤ frame.lo := by
  change ann.a * ann.quiet / 10 ≤ ann.wide
  rw [disk_depth st.1]
  have h := Echo.holds.regular
  linarith only [h.quiet.pos,h.quiet_small,h.near_small]

theorem zone {x} (k : frame.Inside (hall.level x)) (m : Plate.Reef hall x) :
    Plate.Zone hall year.X x :=
  ⟨m,st.floor.le.trans ((le_add_of_nonneg_right (inv_nonneg.mpr q_pos.le)).trans k.1),
    fun l => (st.1 l).elim⟩

theorem level_exact : level = mon (s 350) := by
  rw [level,hall_d,early_mag_pow st.early]
  generalize s 350 = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ,mon_add]

end Start

variable [Rule] [RuleForm]

def ticket (l : Hy (Fin 2 → Label)) : Hy Plate.Stamp := ⟨paper,projection camera l⟩

theorem Start.eligible (st : Start) (l : Hy (Fin 2 → Label))
    (h : ∀ i, Ev ((l i).hub.Written paper.m paper.q (threshold point.toSite)))
    (k : ∀ i, Ev ((l i).spool.Ready (l i).hub.s paper.q)) :
    Ev (Rule.rule point.toSite (ticket l)) := by
  rw [RuleForm.eq]
  apply ev_exists.mpr
  refine ⟨l,?_⟩
  have a := (mag_reads εVal).ev_lt (.real _) st.ceiling
  have b := Reads.ev_lt (.ofNat 8) qr eight
  have c := (Reads.one.div qr q_pos.ne').ev_lt (Paper.Active.len_read cabinet_link) st.length
  have d := ((Reads.ofNat 10).div qr q_pos.ne').ev_lt width_read width
  filter_upwards [a,b,c,d,Glyph.allEv h, Glyph.allEv k] with _ a b c d e f
  exact ⟨st.1,a.le,b.le,c.le,d.le,rfl,rfl,rfl,e,f,rfl⟩

structure Flight (g : Fin 2 → Hub K) (F : Fin 2 → E → K)
    (p : RackPair) : Prop where
  mounted : ∃ raw, Mounted p wage frame hall raw
  hub (i) : (p i).hub = g i
  gate (i) : (p i).gate = Port belt (p i).hub i
  through (i x) : 0 < P x → (g i).s.Table 5 x → (p i).H x = F i x
  ok (big) : (mount p big).OK (year.x * c 84) frame hall (hall.aperture/2) level
  birth : ∃ t : Hy Plate.Stamp,
    Plate.Birth Rule.rule date hall year ⟨t,frame,mount p false⟩

variable [FilterTheory] [IntegrationTheory] [RenderIntegrationTheory] [FourierTheory]

theorem Start.issue (st : Start) (g : Fin 2 → Hub K) (F : Fin 2 → E → K)
    (h : ∀ i, Made (g i) (F i) hVal hall.mz q level) :
    ∃ p, Flight g F p := by
  have k : writeFee hVal < wage := by unfold writeFee; eprice []
  have m : Reads hall.mz paper.m := st.link.m
  choose l p a b j t e using fun i =>
    writeLabel (b := belt) (i := i) m threshold_read qr st.axial.ne' q_pos (Price.mon _) fresh k (h i)
  let labels : Hy (Fin 2 → Label) := fun i => l i
  have seal' : Seal belt camera hall frame wage level (ticket labels) labels p :=
    ⟨⟨_,by eprice [],st.regular⟩,cabinet_link,st.room,level_le,j,.of_forall rfl⟩
  exact ⟨p,seal'.mounted,t,fun i => (j i).gate,e,fun v => seal'.ok v _ st.fee,
    ticket labels,st.dated,st.eligible labels a b,st.link,seal'.ok _ _ st.fee,seal'.ink st.fee⟩

def Wanted (z : E) : Prop :=
  -clearance hall ≤ hall.level z.1 ∧
    (hall.Cone (hall.aperture + 3/year.X) z.1 z.2 ∨ hall.level z.1 ≤ clearance hall)

def Hot (g : Fin 2 → Hub K) (z : E) : Prop :=
  ∃ i x, Port belt (g i) i z x ∧ 0 < P x ∧ (g i).s.Table 3 x

/-- Fitting the cylinder solutions back into a reference Hamiltonian.
We use the static average off the port; we ask for agreement there
and also agreement where using cylinder solutions. -/
structure Coat (T : Plate.Fn K) (g : Fin 2 → Hub K) (F : Fin 2 → E → K) : Prop where
  regular : Plate.Regular (year.x * c 87) T
  cold : ∀ z ∈ Plate.slit, Wanted z → ¬Hot g z → ∀ t θ, T (Plate.rigid t θ z) = T z
  agrees : ∀ z ∈ Plate.slit, Wanted z → ∀ i x, Port belt (g i) i z x →
    0 < P x → (g i).s.Table 5 x →
    F i x + (g i).V * P x = T z

def paint (p : RackPair) (B : Plate.Fn K) (z : E) :=
  (mount p true).H z + (1 - (mount p true).cover z) * still B z

namespace Coat
variable {T : Plate.Fn K} {g : Fin 2 → Hub K} {F : Fin 2 → E → K} {p : RackPair}
variable (h : Coat T g F) (f : Flight g F p)
include h f

theorem smooth : Plate.Regular (year.x * c 89) (paint p T) := by
  have k := f.ok true
  have y := year.pos
  have u : year.x * c 84 ≤ year.x * c 89 := by eprice [y]
  have v : year.x * c 87 ≤ year.x * c 89 := by eprice [y]
  have r := still_regular h.regular
  constructor
  · exact r.nonneg.trans v
  · intro z s _ d
    unfold paint
    rw [k.regular_H.conic s d,k.regular_cover.conic s d,r.conic s d]
    ring
  · intro z s
    exact ((k.regular_H.mono u).hol z s).add
      (((Hol.const 1).sub ((k.regular_cover.mono u).hol z s)).mul ((r.mono v).hol z s))
  · exact k.regular_H.lifts.add (((LiftsOn.const _).sub k.regular_cover.lifts).mul r.lifts)
  · intro z s
    exact ((k.regular_H.mono u).paid z s).add
      (((((Price.one.mono (by eprice [y])).sub (k.regular_cover.paid z s))).mul
        (r.paid z s)).mono (by eprice [y]))

theorem spec : ∀ z ∈ Plate.slit, Wanted z → paint p T z = T z := by
  intro z s w
  unfold paint
  obtain ⟨_,m⟩ := f.mounted
  have c : (1 - (mount p true).cover z) * still T z = (1 - (mount p true).cover z) * T z := by
    by_cases k : ¬ Hot g z
    · rw [still_eq (h.cold z s w k)]
    obtain ⟨i,x,o,n,t⟩ := not_not.mp k
    rw [← f.hub] at o t
    rw [← f.gate] at o
    rw [(m.cover ⟨o,n⟩ _).trans ((m.payload i).clean.bd.taper_inner _ t),sub_self,
      zero_mul,zero_mul]
  rw [c]
  by_cases l : receive p true z = 0
  · simp [mount,graft,l]
  obtain ⟨i,x,d,t⟩ := m.active l
  have a := d.1
  rw [f.gate,f.hub] at a
  rw [f.hub] at t
  rw [m.lab d,Core.lab,f.through i x d.2 t,f.hub,h.agrees z s w i x a d.2 t]
  ring

theorem axial {z} (s : z ∈ Plate.slit) (d : (mount p false).cover z ≠ 1) :
    Plate.AxialAt (paint p T) z := by
  obtain ⟨_,m⟩ := f.mounted
  intro θ
  have k := (m.toric d true).2 0 θ
  rw [rigid_turn] at k
  unfold paint
  rw [k,(f.ok true).axial z s,← rigid_turn,still_static h.regular s]

theorem shiny (st : Start) : Shiny date hall year (paint p T) T where
  regular := h.smooth f
  agrees z s a b := h.spec f _ s ⟨a,b⟩
  time t n z s := by
    have k := f.ok true
    unfold paint
    rw [k.time_H _ n _ s,k.time_cover _ n _ s,← rigid_time,still_static h.regular s]
  spin θ n z s := by
    have k := f.ok true
    unfold paint
    rw [k.spin_H _ n _ s,k.axial _ s θ,← rigid_turn,still_static h.regular s]
  badge := by
    obtain ⟨_,m⟩ := f.mounted
    obtain ⟨_,b⟩ := f.birth
    refine ⟨_,b,fun _ _ => m.double _,st.clearance_le,?_⟩
    rintro z s (cold|d)
    · apply h.axial f s
      intro k
      have l : ¬ (mount p false).ZeroAt z := fun t => one_ne_zero (k.symm.trans t.1)
      obtain ⟨x,r⟩ := (f.ok false).support _ s l
      exact cold (st.zone x r)
    · exact h.axial f s d

end Coat

/-- Birth reduction. Solve sufficient paired cylinder problems and
arrange for the agreement region, including how it fits over
the rest of phase space. -/
theorem reduce [ReductionTheory] (st : Start) {T : Plate.Fn K} {g F}
    (coat : Coat T g F) (m : Fin 2 → Model)
    (s : ∀ i, (g i).Snug q level)
    (w : ∀ i, (g i).Winding IntK hall.mz)
    (clean : ∀ i, (g i).s.Clean hVal)
    (rig : ∀ i, (g i).s = (m i).rig)
    (cost : ∀ i, (m i).cost = hVal)
    (sound : ∀ i, (m i).Sound)
    (adm : ∀ i, (m i).Admits (F i)) :
    ∃ H, Shiny date hall year H T := by
  have made i : Made (g i) (F i) hVal hall.mz q level := by
    refine ⟨s i,w i,clean i,?_⟩
    rw [rig, ← cost i]
    exact ReductionTheory.reduction _ _ (sound i) (adm i)
  obtain ⟨_,p⟩ := st.issue _ _ made
  exact ⟨_,coat.shiny p st⟩

end Morning

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
