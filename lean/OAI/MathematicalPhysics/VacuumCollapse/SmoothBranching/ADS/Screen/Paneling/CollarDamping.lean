module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling.CollarGauge

/-!
# Radial completion

Suppose we already have a partial density in the bulk, vanishing
toward either end of the radial interval, in Gaussian coordinates.
Here we enforce prescribed values on gauge variations, without
changing the bulk functional on variations maintaining Gaussian
form near the screen.

* `damp` solves for the missing radial components of stress,
  by simple wind integrals, ending with some unpaid trace terms
  (`Fit.arrears`). In particular this doesn't require constructing
  a projection to Gaussian gauge at low regularity.
* There will be two potential moment obstructions to finishing
  the completion with the kinetic slot rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open Matrix

variable [Request] [Design] [Block]

/-! ## Some divergence calculus -/

section
variable [ArcTheory] {x : KV 4} {X Y : Patch}

theorem div_formula (h : HolAt X x) :
    divAll X x = ∑ i, difZ X x (Pi.single i 1) i := by
  simp only [← h.difZ_apply]; rfl

theorem div_add (h : HolAt X x) (k : HolAt Y x) :
    divAll (fun y => X y + Y y) x = divAll X x + divAll Y x := by
  simp only [div_formula (h.add k), h.difZ_add k, Pi.add_apply, Finset.sum_add_distrib,
    div_formula h, div_formula k]

theorem div_product {f : KV 4 → K} (h : HolAt f x) (k : HolAt X x) :
    divAll (fun y => f y • X y) x = difZ f x (X x) + f x * divAll X x := by
  rw [axes_diff h]
  simp only [div_formula (h.smul k), h.difZ_smul k, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm (difZ f ..), Finset.sum_add_distrib, div_formula k, Finset.mul_sum]

theorem div_scale (h : HolAt X x) (r : K) :
    divAll (fun y => r • X y) x = r * divAll X x := by
  rw [div_product (.const _) h, difZ_const, zero_add]

end

/-! ## Spherical projector -/

def planeM (x : KV 4) : KMat 4 4 := 1 - vecMulVec dt dt - vecMulVec (dr x) (dr x)

variable {x : KV 4}

theorem range_rx (hx : x ∈ cabin) : 0 < srad x :=
  lt_of_lt_of_le (by norm_num) hx.1

theorem unit_rx (hx : x ∈ cabin) : ExactPrice 0 (srad x) := by zprice +sign [hx.1, hx.2]

theorem plane_transpose (x) : (planeM x)ᵀ = planeM x := by
  simp only [planeM, transpose_sub, transpose_one, transpose_vecMulVec]

theorem plane_mv (x v) :
    planeM x *ᵥ v = v - (dt ⬝ᵥ v) • dt - (dr x ⬝ᵥ v) • dr x := by
  simp only [planeM, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

theorem dr_sq (hx : x ∈ cabin) : dr x ⬝ᵥ dr x = 1 := by
  rw [dr_eq_normal (range_rx hx).ne', normal_sq]

variable [AxK.Theory]

theorem plane_dr (hx : x ∈ cabin) : planeM x *ᵥ dr x = 0 := by
  rw [plane_mv, dt_dotProduct, dr_zero, zero_smul, sub_zero, dr_sq hx, one_smul, sub_self]

theorem plane_idem (hx : x ∈ cabin) : planeM x * planeM x = planeM x := by
  have d : planeM x *ᵥ dt = 0 := by
    rw [plane_mv, dt_dotProduct, dt_zero, dotProduct_comm, dt_dotProduct, dr_zero, one_smul,
      zero_smul, sub_zero, sub_self]
  nth_rw 2 [planeM]
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, d, zero_vecMulVec,
    sub_zero, mul_vecMulVec, plane_dr hx, zero_vecMulVec, sub_zero]

theorem plane_trace (hx : x ∈ cabin) : (planeM x).trace = 2 := by
  rw [planeM, trace_sub, trace_sub, trace_one, trace_vecMulVec, trace_vecMulVec, dt_dotProduct,
    dt_zero, dr_sq hx]
  norm_num

theorem here_rx (hx : x ∈ cabin) : HolAt srad x :=
  ⟨_, hol_srad (unit_rx hx).low⟩

theorem here_dr (hx : x ∈ cabin) : HolAt dr x :=
  ⟨_, hol_dr (unit_rx hx).low⟩

theorem dr_eq :
    dr = fun x => (srad x)⁻¹ • (x - x 0 • dt) := by
  funext x
  have e := (Rock.clock_eq 0 x).trans (shiftT_eq_add_smul ..)
  rw [zero_sub, neg_smul, ← sub_eq_add_neg] at e
  rw [← e, ← ktx_smul, mul_zero]; rfl

variable [ArcTheory]

theorem r_hd (hx : x ∈ cabin) (v) :
    HasDifZ srad x v (dr x ⬝ᵥ v) := by
  rw [← difZ_srad (range_rx hx)]
  exact (here_rx hx).hasDifZ v

theorem r_step (hx : x ∈ cabin) :
    HasDifZ srad x (dr x) 1 := by rw [← dr_sq hx]; exact r_hd hx _

theorem dr_hd (hx : x ∈ cabin) (v) :
    HasDifZ dr x v ((srad x)⁻¹ • (planeM x *ᵥ v)) := by
  have k := ((r_hd hx v).inv (range_rx hx).ne').smul
    (HasDifZ.id.sub (((HasDifZ.id (x := x) (v := v)).apply 0).smul (.const dt)))
  rw [smul_zero, add_zero, ← dr_eq, add_comm] at k
  rw [plane_mv, dt_dotProduct, smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul]
  have e (a : K) :
      (-((srad x)⁻¹*a)) • dr x = (-a / srad x ^ 2) • (x - x 0 • dt) := by
    rw [dr_eq, smul_smul]
    congr 1
    rw [sq, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [e]; exact k

theorem dr_step (hx : x ∈ cabin) : HasDifZ dr x (dr x) 0 := by
  simpa only [plane_dr hx, smul_zero] using dr_hd hx (dr x)

theorem dr_div (hx : x ∈ cabin) :
    divAll dr x = 2 * (srad x)⁻¹ := by
  have e : Cal.Jac dr x = (srad x)⁻¹ • planeM x :=
    (here_dr hx).Jac_eqR fun v => by rw [smul_mulVec]; exact dr_hd hx v
  rw [div_trace, e, trace_smul, plane_trace hx, smul_eq_mul, mul_comm]

theorem plane_step (hx : x ∈ cabin) : HasDifZ planeM x (dr x) 0 := by
  have g : HasDifZ (fun y => vecMulVec (dr y) (dr y)) x (dr x) 0 :=
    hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => by
      simpa only [Pi.zero_apply, zero_mul, mul_zero, add_zero] using!
        ((dr_step hx).apply i).mul ((dr_step hx).apply j)
  simpa only [sub_zero] using! (HasDifZ.const (1 - vecMulVec dt dt)).sub g

/-! ## Gaussian Lie calculus -/

def footfall (X : Patch) (x) := dr x ⬝ᵥ X x

theorem adj_dr (hx : x ∈ cabin) (v w) :
    difZ dr x v ⬝ᵥ w = v ⬝ᵥ difZ dr x w := by
  rw [(dr_hd hx v).difZ, (dr_hd hx w).difZ, smul_dotProduct, dotProduct_smul, dotProduct_mulVec,
    ← mulVec_transpose, plane_transpose]

theorem lie_foot (hx : x ∈ cabin) {g X} (hg : HolAt g x) (hs : (g x).IsSymm)
    (eq : ∀ᶠ y in nhdsZ x, g y *ᵥ dr y = (3:K) • dr y)
    (hX : HolAt X x) (v) :
    gm (EE.Spot.lieCov X g x) v (dr x) =
      (g x *ᵥ v) ⬝ᵥ difZ X x (dr x) - difZ dr x (g x *ᵥ v) ⬝ᵥ X x
      + 3 * difZ (footfall X) x v := by
  have k := (here_dr hx).hasDifZ (X x)
  have e := ((((hg.hasDifZ (X x)).mulVecZ k).congr eq).uniq (k.const_smul _))
  have val : g x *ᵥ dr x = (3:K) • dr x := eq.choose_spec mem_disc_self
  unfold footfall
  rw [gm_lie hg hX, gm_sym hs v, gm, gm, gm, val,
    show difZ g x (X x) *ᵥ dr x = _ from eq_sub_of_add_eq e,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose,
    hs.eq, adj_dr hx, (((here_dr hx).hasDifZ v).dotZ (hX.hasDifZ v)).difZ,
    adj_dr hx v]
  rw [dotProduct_comm, dotProduct_comm (difZ X x (dr x)), smul_eq_mul, smul_eq_mul]
  ring

theorem lie_double (hx : x ∈ cabin) {g X} (hg : HolAt g x) (hs : (g x).IsSymm)
    (eq : ∀ᶠ y in nhdsZ x, g y *ᵥ dr y = (3:K) • dr y)
    (hX : HolAt X x) :
    gm (EE.Spot.lieCov X g x) (dr x) (dr x) = 6 * difZ (footfall X) x (dr x) := by
  have val : g x *ᵥ dr x = (3:K) • dr x := eq.choose_spec mem_disc_self
  rw [lie_foot hx hg hs eq hX, val, smul_dotProduct, (here_dr hx).difZ_dir_smul, (dr_step hx).difZ]
  unfold footfall
  rw [((dr_step hx).dotZ (hX.hasDifZ _)).difZ, zero_dotProduct, smul_zero, zero_dotProduct,
    smul_eq_mul]; ring

omit [AxK.Theory] in
theorem lie_sym [KShellTheory] (hx : x ∈ cabin) {g} (hg : HolAt g x)
    (hs : SymF g) (X) : (EE.Spot.lieCov X g x).IsSymm := by
  have h := cabin_spread hx hg.transposeZ hg hs
  have e := (((hg.hasDifZ (X x)).transposeZ.congr h).difZ).symm
  rw [lie hg, Matrix.IsSymm, transpose_add, transpose_add, e, transpose_mul, transpose_mul,
    (hs _ hx).eq, transpose_transpose, add_right_comm]

end

/-! ## Radial ODE -/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open Matrix

variable [Request] [Design] [Block]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Inward moment. -/
def tow (n : ℕ) (f : KV 4 → A) (x : KV 4) :=
  (srad x ^ n)⁻¹ • wind 4 (fun y => srad y ^ n • -f y) x

theorem short_tow {C} {f : KV 4 → A} (h : ShortF C f) (n) :
    ShortF C (tow n f) := by
  intro x hx he
  rw [tow, wind, integralZ_congr' (g := fun _ => 0), integralZ_zero, smul_zero]
  rw [boxZ_set_k, uIcc_of_ge hx.2]
  intro r hr
  have e := radius_ride x ((range_rx hx).le.trans hr.1)
  have m : ride x r ∈ cabin := ⟨e.symm ▸ hx.1.trans hr.1, e.symm ▸ hr.2⟩
  rw [h _ m (e.symm ▸ he.trans hr.1), neg_zero, smul_zero]

variable {X X' : Type} [Reps X X'] {S : Tile X}
variable {p : Pilot} {W : Profile p}
variable [ArcTheory] [AxK.Theory] [KmanTheory]
variable {H : Hall X}

omit [ArcTheory] in
theorem r_power (n) :
    H.room.Cell 0 (fun z => srad z.2 ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Cell.one
  | succ n ih =>
    simp only [pow_succ]
    exact (ih.mul H.radius).mono (by price [])

theorem r_ip (n) : H.room.Cell 0 (fun z => (srad z.2 ^ n)⁻¹) := by
  refine ((r_power n).inv ?_).mono (by price [])
  intro z hz
  have e := floor_exact H.hw (H.floor_mem hz)
  simpa only [mul_zero] using (e.pow n).low

variable {A' : Type} [Reps A A'] {u : ℝ} {f : X → KV 4 → A}

omit [AddCommGroup A] [Module K A] [Cart A] [ArcTheory] in
theorem Field.here (h : Field W S u f) {i} (hi : i ∈ S.dom) {x} (hx : x ∈ cabin) :
    HolAt (f i) x :=
  ⟨_, (W.hall S).hol h.toVal (Profile.close hi hx)⟩

variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable [GenericTheory] [IntegrationTheory]

section

variable (h : H.room.Cell u (fun z => f z.1 z.2))
include h

theorem wind_hd {i x} (m : (i, x) ∈ H.room.dom) (hx : x ∈ cabin) :
    HasDifZ (wind 4 (f i)) x (dr x) (f i x) := by
  have d := dif_wind (F := f i) (H.lifts_ride h.toVal m) H.hw floor_four (H.floor_mem m)
  have hol : HolAt (wind 4 (f i)) x :=
    ⟨_, H.hol (H.cell_wind floor_four h).toVal m⟩
  have g : HolAt (wind 4 (f i)) (ride x (srad x)) := by rwa [ride_self]
  have e := ((dif_ride (range_rx hx) (srad x) 1).comp g).uniq d
  rw [ride_self, one_smul] at e
  rw [← e]
  exact hol.hasDifZ _

theorem tow_cell (n) :
    H.room.Cell u (fun z => tow n (f z.1) z.2) :=
  ((r_ip n).smul (H.cell_wind floor_four ((r_power n).smul h.neg))).mono
    (by price [])

theorem tow_step (n : ℕ) {i x} (m : (i, x) ∈ H.room.dom) (hx : x ∈ cabin) :
    HasDifZ (tow n (f i)) x (dr x) (-f i x - (n * (srad x)⁻¹) • tow n (f i) x) := by
  let g j y := srad y ^ n • -f j y
  have k : H.room.Cell (0+u) (fun z => g z.1 z.2) := (r_power n).smul h.neg
  have nr := (range_rx hx).ne'
  have p := ((r_step hx).pow n).inv (pow_ne_zero n nr)
  have e := p.smul (wind_hd (f := g) k m hx)
  have m : -(n * srad x ^ (n-1)*1)/(srad x ^ n)^2 =
      -(n * (srad x)⁻¹) * (srad x ^ n)⁻¹ := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp
      rw [pow_succ]
  rw [m, mul_smul, neg_smul, add_comm] at e
  unfold g at e
  rw [inv_smul_smul₀ (pow_ne_zero n nr), ← sub_eq_add_neg] at e
  exact e

end

namespace Field
variable (h : Field W S u f)
include h

theorem tow_field (n) :
    Field W S u (fun i => tow n (f i)) :=
  tow_cell (f := f) h n

theorem tow_hd (n : ℕ) {i} (hi : i ∈ S.dom) {x} (hx : x ∈ cabin) :
    HasDifZ (tow n (f i)) x (dr x) (-f i x - (n * (srad x)⁻¹) • tow n (f i) x) :=
  tow_step (f := f) h n (Profile.close hi hx) hx

end Field
end

/-! ## The repair formula -/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open Matrix

variable [Request] [Design] [Block]

/-- Defect left after inserting the partial bulk density
(`loosen` is `2g divDen`). -/
def shortage (g : Inn) (D : Patch) (f : Inn) :=
  D + loosen g f

/-- Covector spent on the radial bracket. This is obtained by
transport with exponent 2 on time and radial, exponent 3 on the
remaining (angular) subspace. Indeed radial extension of angular
vectors, at constant angle, scales them proportionally to radius. -/
def purse (B : Patch) (x) :=
  tow 2 B x + planeM x *ᵥ (tow 3 B x - tow 2 B x)

/-- Raised purse. -/
def handle (g : Inn) (B : Patch) (x) :=
  (g x)⁻¹ *ᵥ purse B x

/-- Scalar spent to cancel the extra term involving divergence of
the raised purse. -/
def knob (g : Inn) (B : Patch) :=
  tow 2 (divAll (handle g B))

def clasp (e Y : KV 4) (q : K) :=
  (2:K)⁻¹ • (vecMulVec Y e + vecMulVec e Y + q • vecMulVec e e)

/-- Purely radial-slot density payable toward shortage. -/
def restore (g : Inn) (B : Patch) (x) :=
  clasp (dr x) (handle g B x) (knob g B x)

/-- Completed bulk density. -/
def damp (g : Inn) (D : Patch) (f : Inn) :=
  f + restore g (shortage g D f)

theorem outer_pair (u v : KV 4) (A) :
    EE.pair (vecMulVec u v) A = gm A u v := by
  rw [EE.pair_eq_trace, transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_comm]
  rw [gm, dotProduct_mulVec]

theorem clasp_sym (e Y q) : (clasp e Y q).IsSymm := by
  rw [clasp, Matrix.IsSymm]
  simp only [transpose_add, transpose_smul, transpose_vecMulVec]
  rw [add_comm (vecMulVec e Y)]

theorem clasp_zero (e) : clasp e 0 0 = 0 := by
  rw [clasp, zero_vecMulVec, vecMulVec_zero, zero_smul, add_zero, add_zero, smul_zero]

theorem clasp_pair {A : KMat 4 4} (h : A.IsSymm) (e Y q) :
    EE.pair (clasp e Y q) A = gm A Y e + q/2 * gm A e e := by
  simp only [clasp, EE.smul_pair, EE.add_pair, outer_pair]
  rw [gm_sym h e Y]
  ring

/-- Auxiliary flux for the restoration term. -/
def profit (g : Inn) (B X : Patch) (x) :=
  (purse B x ⬝ᵥ X x) • dr x +
  (3:K) • ((footfall X x) • (handle g B x + knob g B x • dr x))

section

variable [ArcTheory] [AxK.Theory]
variable {g : Inn} {B X : Patch} {x : KV 4}
variable (hx : x ∈ cabin)
include hx

theorem div_knob (H : HolAt (handle g B) x) (Q : HolAt (knob g B) x)
    (d : difZ (knob g B) x (dr x) =
      -divAll (handle g B) x - (2 * (srad x)⁻¹) * knob g B x) :
    divAll (fun y => handle g B y + knob g B y • dr y) x = 0 := by
  rw [div_add H (Q.smul (here_dr hx)), div_product Q (here_dr hx), dr_div hx, d]; ring

theorem div_profit (P : HolAt (purse B) x) (H : HolAt (handle g B) x) (Q : HolAt (knob g B) x)
    (hX : HolAt X x)
    (dp : difZ (purse B) x (dr x) = -B x - (2 * (srad x)⁻¹) • purse B x -
      difZ dr x (purse B x))
    (dq : difZ (knob g B) x (dr x) =
      -divAll (handle g B) x - (2 * (srad x)⁻¹) * knob g B x) :
    B x ⬝ᵥ X x + divAll (profit g B X) x =
      purse B x ⬝ᵥ difZ X x (dr x) - difZ dr x (purse B x) ⬝ᵥ X x
      + 3 * (difZ (footfall X) x (handle g B x) +
        knob g B x * difZ (footfall X) x (dr x)) := by
  have E := here_dr hx
  have f : HolAt (footfall X) x := E.dotZ hX
  have c := P.dotZ hX
  have k := H.add (Q.smul E)
  have j := f.smul k
  unfold profit
  rw [div_add (c.smul E) ((HolAt.const _).smul j), div_scale j, div_product c E,
    div_product f k, div_knob hx H Q dq, dr_div hx, f.difZ_dir_add, f.difZ_dir_smul,
    ((P.hasDifZ _).dotZ (hX.hasDifZ _)).difZ, dp, sub_dotProduct, sub_dotProduct,
    neg_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem restore_local [KShellTheory] (hg : HolAt g x) (hs : SymF g)
    (hd : (g x).det ≠ 0) (hX : HolAt X x)
    (check : (∀ᶠ y in nhdsZ x, g y *ᵥ dr y = (3:K) • dr y) ∨
      purse B x = 0 ∧ knob g B x = 0) :
    EE.pair (restore g B x) (EE.Spot.lieCov X g x) =
      purse B x ⬝ᵥ difZ X x (dr x) - difZ dr x (purse B x) ⬝ᵥ X x
      + 3 * (difZ (footfall X) x (handle g B x) +
        knob g B x * difZ (footfall X) x (dr x)) := by
  rw [restore]
  rcases check with h|⟨p, q⟩
  · rw [clasp_pair (lie_sym hx hg hs X), lie_double hx hg (hs x hx) h hX,
      lie_foot hx hg (hs x hx) h hX]
    have e : g x *ᵥ handle g B x = purse B x := by
      rw [handle, mulVec_mulVec, mul_nonsing_inv _ hd.isUnit, one_mulVec]
    rw [e]; ring
  · rw [handle, p, q, mulVec_zero, clasp_zero, difZ_dir_zero, difZ_dir_zero, EE.zero_pair,
      zero_dotProduct, zero_dotProduct]; ring

end
end

/-! ## Bulk problem -/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open Matrix

variable [Request] [Design] [Block]

variable {I I' : Type} [Reps I I'] {S : Tile I} {p : Pilot} {W : Profile p}
variable [AxK.Theory]

structure Fit (W : Profile p) (S : Tile I) (v : ℝ) (C : K)
    (c : I → Pair) (D : I → Patch) (f : I → Inn) : Prop extends Bright W S c where
  range : C ∈ Ioo 3 4
  lane : Icc 3 C ⊆ Tram.lane p.width
  invert {i x} : (i, x) ∈ (W.room S).dom → Low 0 ((c i).1 x).det
  blank {i} : i ∈ S.dom → Blank p.width (c i).1
  tab : Field W S v D
  credit : Field W S v f
  symmetric {i} : i ∈ S.dom → SymF (f i)
  short_tab {i} : i ∈ S.dom → ShortF C (D i)
  short_credit {i} : i ∈ S.dom → ShortF C (f i)
  inner {i} : i ∈ S.dom → ∀ t n, f i (face t n) = 0
  settled {i} : i ∈ S.dom → Resolved p.width (c i) (D i) (f i)

variable {v : ℝ} {C : K} {c : I → Pair} {D : I → Patch} {f : I → Inn}

variable [ArcTheory] [KmanTheory]

omit [ArcTheory] in
theorem plane_cell :
    (W.room S).Cell 0 (fun z => planeM z.2) :=
  let d : (W.room S).Cell 0 (fun _ => dt) := .const price_dt
  let e := (W.hall S).radial
  ((Cell.const Price.one).sub ((d.vecMulVec d).mono (by price []))).sub
    ((e.vecMulVec e).mono (by price []))

namespace Fit

variable (F : Fit W S v C c D f)
include F

theorem gap :
    Field W S (v-p.width) (fun i => shortage (c i).1 (D i) (f i)) := by
  have k := loose_field F.bulk F.credit
  have j := (F.tab.mono (by price [W.width])).add k
  exact j

end Fit

variable [IntegrationTheory] [GenericTheory]

namespace Field

variable {B : I → Patch} (h : Field W S v B)
include h

theorem purse_field :
    Field W S v (fun i => purse (B i)) :=
  (h.tow_field 2).add ((plane_cell.mulVec ((h.tow_field 3).sub (h.tow_field 2))).mono
    (by price []))

theorem balance {i} (hi : i ∈ S.dom) {x} (hx : x ∈ cabin) :
    difZ (purse (B i)) x (dr x) = -B i x - (2 * (srad x)⁻¹) • purse (B i) x -
      difZ dr x (purse (B i) x) := by
  have a := h.tow_hd 2 hi hx
  have b := h.tow_hd 3 hi hx
  norm_num only [Nat.cast_ofNat] at a b
  rw [(dr_hd hx _).difZ]
  unfold purse
  rw [(a.add ((plane_step hx).mulVecZ (b.sub a))).difZ]
  rw [zero_mulVec, zero_add]
  rw [mulVec_add, mulVec_mulVec, plane_idem hx]
  simp only [mulVec_sub, mulVec_smul]
  module

end Field

namespace Fit

variable (F : Fit W S v C c D f)
include F
local notation "gapAt" => (fun i => shortage (Prod.fst (c i)) (D i) (f i))
local notation "put" => (fun i => restore (Prod.fst (c i)) (gapAt i))
local notation "closed" => (fun i => damp (Prod.fst (c i)) (D i) (f i))

theorem p_field : Field W S (v-p.width) (fun i => purse (gapAt i)) :=
  F.gap.purse_field

theorem raised : Field W S (v-p.width) (fun i => handle (c i).1 (gapAt i)) := by
  have e := (F.bulk.matrix_inv (fun _ h => F.invert h)).mulVec F.p_field
  exact e.mono (by price [])

theorem q_field : Field W S (v-p.width-p.width) (fun i => knob (c i).1 (gapAt i)) :=
  F.raised.div.tow_field 2

theorem load : Field W S (v-p.width-p.width) put := by
  let r := (W.hall S).radial
  let y := F.raised.mono (show v-p.width-p.width ≤ _ by price [W.width])
  let d := F.q_field.smul (r.vecMulVec r)
  let z : Price 0 (2:K)⁻¹ := by zprice []
  have e := (Cell.const z).smul
    (((y.vecMulVec r).add ((r.vecMulVec y).mono (by price []))).add (d.mono (by price [])))
  exact e.mono (by price [])

theorem bulk_field : Field W S (v-2*p.width) closed := by
  have e := (F.credit.mono (by price [W.width])).add F.load
  exact e.mono (by price [])

-- Throughout the verification at a point we use the following common background.

set_option linter.unusedSectionVars false
variable [KShellTheory] {i : I} (hi : i ∈ S.dom)
include hi

theorem bulk_sym : SymF (closed i) :=
  fun _ hx => (F.symmetric hi _ hx).add (clasp_sym ..)

theorem nonsing {x} (hx : x ∈ cabin) : ((c i).1 x).det ≠ 0 :=
  (F.invert (Profile.close hi hx)).ne_zero

theorem partial_load : Weak.Bulk cycle (c i).1 (f i) :=
  ⟨(F.plays.lit hi).wide.bulk.neat, (F.credit.plays.lit hi).wide.neat,
    F.sym hi, F.symmetric hi, fun _ => F.nonsing hi⟩

theorem gap_stop : ShortF C (gapAt i) :=
  let h := short_loosen ⟨F.range.1.le, F.range.2⟩ (fun _ => F.bulk.here hi)
    (fun _ => F.credit.here hi) (F.short_credit hi)
  fun _ hx g => by
    dsimp only [shortage]; rw [Pi.add_apply, F.short_tab hi _ hx g, h _ hx g, add_zero]

theorem p_stop : ShortF C (purse (gapAt i)) := by
  intro x hx g
  rw [purse, short_tow (F.gap_stop hi) 2 _ hx g, short_tow (F.gap_stop hi) 3 _ hx g,
    sub_zero, mulVec_zero, add_zero]

theorem raised_stop : ShortF C (handle (c i).1 (gapAt i)) := by
  intro x hx g
  rw [handle, F.p_stop hi _ hx g, mulVec_zero]

theorem q_stop : ShortF C (knob (c i).1 (gapAt i)) :=
  short_tow (short_div ⟨F.range.1.le, F.range.2⟩ (fun _ => F.raised.here hi)
    (F.raised_stop hi)) _

theorem restore_stop : ShortF C (put i) := by
  intro x hx g
  dsimp only [restore]
  rw [F.raised_stop hi _ hx g, F.q_stop hi _ hx g, clasp_zero]

theorem bulk_stop : ShortF C (closed i) := by
  intro x hx g
  change f i x + put i x = 0
  rw [F.restore_stop hi _ hx g, F.short_credit hi _ hx g, add_zero]

theorem lane_eq {x} (hx : x ∈ cabin) (hx' : srad x ≤ C) :
    ∀ᶠ y in nhdsZ x, (c i).1 y *ᵥ dr y = (3:K) • dr y :=
  shell_spread (by norm_num) F.range.1 ⟨hx.1, hx'⟩
    ((F.bulk.here hi hx).mulVecZ (here_dr hx)) ((HolAt.const _).smul (here_dr hx))
    (fun _ h => F.blank hi _ ⟨h.1, h.2.trans F.range.2.le⟩ (F.lane h))

theorem unchanged {g : Inn} (hs : SymF g) (clean : Clean p.width g) :
    spend (closed i) g = spend (f i) g := by
  refine slab_congr _ fun x hx => ?_
  have m : EE.pair (put i x) (g x) = 0 := by
    rcases le_total (srad x) C with h|h
    · dsimp only [restore]
      rw [clasp_pair (hs x hx), gm, gm, clean x hx (F.lane ⟨hx.1, h⟩), dotProduct_zero,
        dotProduct_zero, mul_zero, add_zero]
    rw [F.restore_stop hi _ hx h, EE.zero_pair]
  change EE.pair (f i x + put i x) (g x) = _
  rw [EE.add_pair, m, add_zero]

theorem profit_local {x X} (hx : x ∈ cabin) (hX : HolAt X x) :
    EE.pair (put i x) (EE.Spot.lieCov X (c i).1 x) =
      gapAt i x ⬝ᵥ X x + divAll (profit (c i).1 (gapAt i) X) x := by
  have dq := (F.raised.div.tow_hd 2 hi hx).difZ
  norm_num only [Nat.cast_ofNat, smul_eq_mul] at dq
  refine (restore_local hx (F.bulk.here hi hx) (F.sym hi) (F.nonsing hi hx) hX ?_).trans
    (div_profit hx (F.p_field.here hi hx) (F.raised.here hi hx) (F.q_field.here hi hx) hX
      (F.gap.balance hi hx) dq).symm
  rcases le_total (srad x) C with j|j
  · exact .inl (F.lane_eq hi hx j)
  exact .inr ⟨F.p_stop hi _ hx j, F.q_stop hi _ hx j⟩

variable {X : Patch} (hX : NeatF cycle X)
include hX

local notation "wire" => profit (Prod.fst (c i)) (gapAt i)
local notation "cord" => (fun y => f i y *ᵥ Prod.fst (c i) y *ᵥ X y)

theorem wire_neat : NeatF cycle (wire X) := by
  have e : NeatF cycle dr :=
    ((Field.plays (f := fun _ => dr) (W.hall S).radial).lit hi).wide.neat
  have p := (F.p_field.plays.lit hi).wide.neat
  have h := (F.raised.plays.lit hi).wide.neat
  have q := (F.q_field.plays.lit hi).wide.neat
  have k := ((p.dot hX).smul e).add ((NeatF.const 3).smul
    ((e.dot hX).smul (h.add (q.smul e))))
  exact k

theorem cord_neat : NeatF cycle cord :=
  (F.partial_load hi).neat_f.mulVec ((F.partial_load hi).neat_g.mulVec hX)

local notation "wireSum" => (fun y => wire X y + (2:K) • cord y)

omit hX in
theorem wire_outer {x} (g : srad x = 4) : wireSum x = 0 := by
  have hx : x ∈ cabin := by change srad x ∈ Icc 3 4; rw [g]; constructor <;> norm_num
  have h : C ≤ srad x := by rw [g]; exact F.range.2.le
  dsimp only [profit]
  rw [F.p_stop hi _ hx h, F.raised_stop hi _ hx h, F.q_stop hi _ hx h,
    F.short_credit hi _ hx h]
  simp

omit hX in
theorem wire_inner {α β} (ht : gaugeTrace X α β) (t n) :
    dr (face t n) ⬝ᵥ wireSum (face t n) =
      purse (gapAt i) (face t n) ⬝ᵥ X (face t n) := by
  have k : footfall X (face t n) = 0 := by
    rw [footfall, ht, dotProduct_add, dotProduct_smul, dotProduct_smul, dr_dot_axis,
      dotProduct_comm, dt_dotProduct, dr_zero, smul_zero, smul_zero, add_zero]
  dsimp only [profit]
  rw [k, zero_smul, smul_zero, add_zero, F.inner hi, zero_mulVec, smul_zero, add_zero,
    dotProduct_smul, dr_sq (face_in ..), smul_eq_mul, mul_one]

variable [KBridgeTheory] [Cal.ZoomTheory] [EE.Theory]

theorem accounting {x} (hx : x ∈ cabin) :
    EE.pair (closed i x) (EE.Spot.lieCov X (c i).1 x) =
      D i x ⬝ᵥ X x + divAll wireSum x := by
  have c' := (F.cord_neat hi hX).holAt hx
  have e : gapAt i x = D i x + Weak.lowerDiv (c i).1 (f i) x :=
    congrArg (D i x + ·) (loosen_eq (F.partial_load hi) hx)
  change EE.pair (f i x + put i x) _ = _
  rw [div_add ((F.wire_neat hi hX).holAt hx) ((HolAt.const _).smul c'),
    div_scale c', ← Weak.local_ibp (F.partial_load hi) hX hx, EE.add_pair,
    F.profit_local hi hx (hX.holAt hx), e, add_dotProduct]
  abel

theorem arrears {α β} (ht : gaugeTrace X α β) :
    spend (closed i) (EE.Spot.lieCov X (c i).1) =
      tax (D i) X - ∫ᶻ t in 0..cycle,
        3^2 * ringAvg (fun x => purse (gapAt i) x ⬝ᵥ X x) t 3 := by
  have n : NeatF cycle wireSum :=
    (F.wire_neat hi hX).add ((NeatF.const _).smul (F.cord_neat hi hX))
  rw [spend, tax, slab_congr _ (fun _ hx => F.accounting hi hX hx), slab_add, divergence n,
    sub_eq_add_neg, ← integralZ_neg]
  congr 1
  apply integralZ_congr'
  intro t _
  have g : ringAvg (fun x => dr x ⬝ᵥ wireSum x) t 4 = 0 := by
    refine (integralZ_congr' (fun n _ => ?_)).trans (integralZ_zero _)
    change dr (spoke t 4 n) ⬝ᵥ wireSum (spoke t 4 n) = _
    rw [F.wire_outer hi (spoke_rad t (by norm_num) n), dotProduct_zero]
  have e : ringAvg (fun x => dr x ⬝ᵥ wireSum x) t 3 =
      ringAvg (fun x => purse (gapAt i) x ⬝ᵥ X x) t 3 :=
    integralZ_congr' fun n _ => F.wire_inner hi ht t n
  rw [g, e, mul_zero, zero_sub]

end Fit
end

/-! ## Parity -/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

variable [AxK.Theory]

theorem tow_reflect {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (L : A →ₗ[K] A) {f}
    (h : ∀ y ∈ cabin, f (parity y) = L (f y)) {x} (hx : x ∈ cabin) (n) :
    tow n f (parity x) = L (tow n f x) := by
  rw [tow, tow, map_smul]
  unfold wind
  rw [srad_parity, map_integralZ]
  congr 1
  apply integralZ_congr'
  rw [boxZ_set_k, uIcc_of_ge hx.2]
  intro r hr
  have e : ride (parity x) r = parity (ride x r) := by
    rw [ride, parity_point hx]
    exact (parity_spoke ..).symm
  have m : ride x r ∈ cabin := by
    change srad _ ∈ Icc 3 4
    rw [radius_ride x ((range_rx hx).le.trans hr.1)]
    exact ⟨hx.1.trans hr.1, hr.2⟩
  dsimp only
  rw [e, h _ m, map_smul, map_neg, srad_parity]

theorem Opp.sub {a b c d} (h : Opp a c) (k : Opp b d) : Opp (a-b) (c-d) := by
  rw [opp_iff, opp_iff.mp h, opp_iff.mp k, Matrix.mulVec_sub]

theorem purse_even {B} (h : EvenV B) : EvenV (purse B) := by
  intro x hx
  have e n : Opp (tow n B x) (tow n B (parity x)) :=
    opp_iff.mpr (tow_reflect (Matrix.mulVecLin parityM)
      (f := B) (fun y hy => opp_iff.mp (h y hy)) hx n)
  have r : Opp (dr x) (dr (parity x)) := dr_parity x
  have d : Opp dt dt := by rw [opp_iff, ← moveM_parity, moveM_dt]
  have j : Rev (planeM x) (planeM (parity x)) := (.sub (.sub .one (d.outer d)) (r.outer r))
  exact (e 2).add (j.mv ((e 3).sub (e 2)))

variable {I I' : Type} [Reps I I'] {S : Tile I} {p : Pilot} {W : Profile p}
variable {v : ℝ} {C : K} {c : I → Pair} {D : I → Patch} {f : I → Inn}

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory]
variable [KShellTheory] [Cal.ZoomTheory] [EE.Theory]

namespace Fit

variable (F : Fit W S v C c D f)
include F
local notation "gapAt" => (fun i => shortage (Prod.fst (c i)) (D i) (f i))
local notation "put" => (fun i => restore (Prod.fst (c i)) (gapAt i))
local notation "closed" => (fun i => damp (Prod.fst (c i)) (D i) (f i))

theorem bulk_even {i} (hi : i ∈ S.dom) (g : EvenF (c i).1)
    (d : EvenV (D i)) (e : EvenF (f i)) :
    EvenF (closed i) := by
  have b := F.partial_load hi
  have a : EvenV (gapAt i) := by
    intro x hx
    dsimp only [shortage, Pi.add_apply]
    rw [loosen_eq b hx, loosen_eq b (reflected hx)]
    exact Opp.add (d x hx) (reflected_lower b g e x hx)
  have y : EvenV (handle (c i).1 (gapAt i)) :=
    fun x hx => (Rev.inv (g x hx)).mv (purse_even a x hx)
  intro x hx
  have q := tow_reflect LinearMap.id (f := divAll (handle (c i).1 (gapAt i)))
    (fun _ h => reflected_div h (F.raised.here hi h) (F.raised.here hi (reflected h)) y) hx 2
  change knob _ _ _ = knob _ _ _ at q
  change Rev (f i x + put i x) (f i (parity x) + put i (parity x))
  refine Rev.add (e x hx) ?_
  have r : Opp (dr x) (dr (parity x)) := dr_parity x
  dsimp only [restore]
  rw [q]
  exact (((Opp.outer (y x hx) r).add (r.outer (y x hx))).add ((r.outer r).smul _)).smul _

end Fit
end

/-! ## Paying off at the screen

The residual in the work identity only involves the two held
components. Its coefficients are the derivatives (up to sign)
of what we need to pay there; and thanks to `Resolved` these have
zero mean, so we have periodic primitives.
-/

section

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

/-- Arrears when one of the held knobs is kept constant. -/
def arrearsRow (c : Pair) (D : Patch) (f : Inn) (r : Row) (t : K) :=
  3^2 * ringAvg (fun x =>
    purse (shortage c.1 D f) x ⬝ᵥ baton c.2 r x) t 3

def amortize (g : K → K) (q t : K) :=
  cycle⁻¹ * q - slit g t

/-- Completion. `q` specifies the integrals of the two screen payments. -/
def completion (c : Pair) (D : Patch) (f : Inn) (q : Row) : Pair :=
  (damp c.1 D f,
   stripe fun t => (amortize (arrearsRow c D f (1, 0)) q.1 t,
    amortize (arrearsRow c D f (0, 1)) q.2 t))

theorem pay_stripe (a t b) :
    pair (stripe a t) b = (a t).1 * b.2.1 + (a t).2 * b.2.2 := by
  simp only [pair, stripe, Pi.zero_apply, zero_mul, integralZ_zero, zero_add]

theorem amortize_total (g q) :
    (∫ᶻ t in 0..cycle, amortize g q t) = q := by
  have h : ave (amortize g q) = cycle⁻¹ * q := by
    unfold amortize
    rw [ave_sub, ave_const, ave_slit, sub_zero]
  exact mul_left_cancel₀ (inv_ne_zero cycle_pos.ne') h

theorem amortize_ibp [ArcTheory] [IntegrationTheory] [KCartDiff]
    {g q} (l : Lifts g) (h : Loop cycle (amortize g q)) {u} (k : Loop cycle u) :
    (∫ᶻ t in 0..cycle, amortize g q t * difZ u t 1) = (∫ᶻ t in 0..cycle, g t * u t) := by
  have d t : difZ (amortize g q) t 1 = -g t := by
    simpa only [zero_sub] using!
      ((HasDifZ.const (cycle⁻¹ * q)).sub (slit_hd l t)).difZ
  have a := h.integral_product k
  simp only [d, neg_mul, integralZ_add, integralZ_neg] at a
  exact neg_add_eq_zero.mp a |>.symm

/-- Row components in a gauge variation. -/
theorem chordal [ArcTheory] {d : Dials} {α β} {t}
    (hl : HolAt (dialL d) t) (hv : HolAt (dialV d) t)
    (ha : HolAt α t) (hb : HolAt β t) :
    (gaugeKnob d α β t).2 =
      (speed (fun t => (held d α β t).1) t, speed (fun t => (held d α β t).2) t) := by
  dsimp only [held, speed]
  rw [((ha.hasDifZ _).mul (hl.hasDifZ _)).difZ,
    (((ha.hasDifZ _).mul (hv.hasDifZ _)).add (hb.hasDifZ _)).difZ]
  unfold gaugeKnob dTime angular lev spinSlot dialL dialV
  ext <;> simp [add_comm]

theorem baton_trace (d r) :
    gaugeTrace (baton d r) (fun t => (grip d r t).1) (fun t => (grip d r t).2) :=
  fun _ _ => rfl

theorem arrears_terms {c : Pair} (h : Beat c.2) {X α β}
    (ht : gaugeTrace X α β) (D f t) :
    3^2 * ringAvg (fun x => purse (shortage c.1 D f) x ⬝ᵥ X x) t 3 =
      arrearsRow c D f (1, 0) t * (held c.2 α β t).1 +
      arrearsRow c D f (0, 1) t * (held c.2 α β t).2 := by
  have e n : X (spoke t 3 n) = baton c.2 (held c.2 α β t) (spoke t 3 n) := by
    change X (face t n) = _
    rw [ht, baton, swingField]
    change _ = (grip _ _ t).1 • dt + (grip _ _ t).2 • _
    rw [grip_held h]; rfl
  simp only [arrearsRow, ringAvg, e, baton_parts c.2 (held c.2 α β t), dotProduct_add,
    dotProduct_smul, smul_eq_mul, integralZ_add, integralZ_const_mul]
  ring

variable {I I' : Type} [Reps I I'] {S : Tile I} {p : Pilot} {W : Profile p}
variable {v : ℝ} {C : K} {c : I → Pair} {D : I → Patch} {f : I → Inn}

theorem hour_loop {g : K → K} (h : W.hour.Val g) : Loop cycle g where
  per := h.per
  smooth := ⟨0, h.lifts.mono (subset_univ _), fun t _ => (h.scan t).mono (disc_anti (W.hi t))⟩

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem amortize_cell {g q} (h : (W.desk S).Cell v g)
    (z : ∀ i ∈ S.dom, ave (fun t => g (i, t)) = 0)
    (pmt : S.Cell (v-2*life) q) :
    (W.desk S).Cell (-life+v) (fun i => amortize (fun t => g (i.1, t)) (q i.1) i.2) :=
  (((Cell.const cycle_price.low.inv).mul (pmt.comp .fst)).mono (by price [])).sub
    (h.slitting z)

variable [AxK.Theory] [KmanTheory] [KBridgeTheory]
variable [KShellTheory] [Cal.ZoomTheory] [EE.Theory]

namespace Fit

variable (F : Fit W S v C c D f)
include F
local notation "gapAt" => (fun i => shortage (Prod.fst (c i)) (D i) (f i))
local notation "put" => (fun i => restore (Prod.fst (c i)) (gapAt i))
local notation "closed" => (fun i => damp (Prod.fst (c i)) (D i) (f i))

variable {i : I}

theorem squares (hi : i ∈ S.dom) (r) : ave (arrearsRow (c i) (D i) (f i) r) = 0 := by
  obtain ⟨_, h⟩ := exists_price r
  have n := ((F.toBright.baton_field (.const h)).plays.lit hi).wide.neat
  obtain ⟨clean, owe⟩ := F.settled hi r
  have m := F.arrears hi n (baton_trace _ _)
  rw [F.unchanged hi (fun _ hx => lie_sym hx (F.bulk.here hi hx) (F.sym hi) _) clean,
    owe] at m
  have e := sub_eq_self.mp m.symm
  unfold ave arrearsRow
  rw [e, mul_zero]

omit [KShellTheory] [Cal.ZoomTheory] [EE.Theory] in
theorem row_field (r) (hr : Price 0 r) :
    (W.desk S).Cell (v-p.width)
      (fun z => arrearsRow (c z.1) (D z.1) (f z.1) r z.2) := by
  have e := (F.p_field.dot (F.toBright.baton_field (.const hr))).comp W.ground
  have k := (Cell.const (by zprice [] : Price 0 (3^2:K))).mul
    (e.integral₀ (exactPrice_mass_kArea 2).price)
  exact k.mono (by price [])

theorem completed {q} (h : S.Cell (v-2*life) q) :
    Film W S (v-2*life)
      (fun i => completion (c i) (D i) (f i) (q i)) where
  bulk := F.bulk_field.mono (by price [W.thin])
  sym hi := F.bulk_sym hi
  screen := by
    have x := amortize_cell (F.row_field (1, 0) (Price.one.pair .zero))
      (fun _ hi => F.squares hi _) (h.fst.mono (by price [W.width]))
    have y := amortize_cell (F.row_field (0, 1) (Price.zero.pair .one))
      (fun _ hi => F.squares hi _) (h.snd.mono (by price [W.width]))
    have e := stripe_cell (x.pair y)
    exact e.mono (by price [W.thin])

theorem post_row (hi : i ∈ S.dom) (r) (hr : Price 0 r)
    {a} (ha : Loop cycle a) (q) :
    (∫ᶻ t in 0..cycle, amortize (arrearsRow (c i) (D i) (f i) r) q t * difZ a t 1) =
      ∫ᶻ t in 0..cycle, arrearsRow (c i) (D i) (f i) r t * a t :=
  let g := F.row_field r hr
  amortize_ibp (g.at_i hi).lifts
    (hour_loop ((Val.const _).sub
      (((g.slitting fun _ h => F.squares h r).at_i hi).toVal))) ha

theorem gauge_work (hi : i ∈ S.dom)
    {X α β} (hX : NeatF cycle X) (ha : Loop cycle α) (hb : Loop cycle β)
    (ht : gaugeTrace X α β) (q) :
    work cycle (completion (c i) (D i) (f i) q) (gauge (c i) X α β) =
      tax (D i) X := by
  have l := hour_loop (F.toBright.L.at_i hi).toVal
  have k := hour_loop (F.toBright.V.at_i hi).toVal
  have e t := chordal (d := (c i).2) (l.holAt t) (k.holAt t) (ha.holAt t) (hb.holAt t)
  have x : Loop cycle (fun t => (held (c i).2 α β t).1) := ha.mul l
  have y : Loop cycle (fun t => (held (c i).2 α β t).2) := (ha.mul k).add hb
  rw [work]
  change spend (closed i) (EE.Spot.lieCov X (c i).1) + _ = _
  rw [F.arrears hi hX ht]
  simp only [completion, Kin.gauge, pay_stripe, e, speed, arrears_terms (F.beat hi) ht,
    integralZ_add]
  rw [F.post_row hi (1, 0) (Price.one.pair .zero) x,
    F.post_row hi (0, 1) (Price.zero.pair .one) y, sub_add_cancel]

omit [KBridgeTheory] [Cal.ZoomTheory] [EE.Theory] in
theorem clean_work (hi : i ∈ S.dom)
    {b : Pair} (hs : SymF b.1) (clean : Clean p.width b.1)
    {r} (h : ∀ t, (b.2 t).2 = r) (q) :
    work cycle (completion (c i) (D i) (f i) q) b =
      spend (f i) b.1 + (q.1 * r.1 + q.2 * r.2) := by
  rw [work]
  change spend (closed i) b.1 + _ = _
  rw [F.unchanged hi hs clean]
  simp only [completion, pay_stripe, h, integralZ_add, integralZ_mul_const, amortize_total]

theorem swing_work (hi : i ∈ S.dom)
    {X α β} (hX : NeatF cycle X) (ha : Loop cycle α) (hb : Loop cycle β)
    (ht : gaugeTrace X α β)
    {g : Pair} (e : EqOn g.1 (EE.Spot.lieCov X (c i).1) cabin)
    (row : ∀ t, (g.2 t).2 = difZ (held (c i).2 α β) t 1) (q) :
    work cycle (completion (c i) (D i) (f i) q) g = tax (D i) X := by
  rw [← F.gauge_work hi hX ha hb ht q, work, work]
  congr 1
  · exact slab_congr _ fun _ hx => congrArg _ (e hx)
  apply integralZ_congr'
  intro t _
  have l : HolAt (dialL (c i).2) t := (F.toBright.L.at_i hi).atZ t
  have k : HolAt (dialV (c i).2) t := (F.toBright.V.at_i hi).atZ t
  have m := ha.holAt t
  have n := hb.holAt t
  have j : HolAt (held (c i).2 α β) t := (m.mul l).pair ((m.mul k).add n)
  simp only [completion, pay_stripe, Kin.gauge, row, chordal l k m n, speed,
    (j.hasDifZ 1).fst.difZ, (j.hasDifZ 1).snd.difZ]

end Fit
end

/-! ## Another use of the radial operator: solving divergence -/

open ZoomCalc Kin Kin.Rock AxK Kiosk Tile Set Ext Kin.Slab StageFloor Filter
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

variable [ArcTheory] [AxK.Theory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KShellTheory] [WidthTheory]

theorem div_onto {f : KV 4 → K} (h : NeatF cycle f) :
    ∃ X, NeatF cycle X ∧ EqOn (divAll X) f cabin := by
  obtain ⟨w, r, v, g⟩ := quiet_exists cycle_pos h
  let a x := -tow 2 f x
  have b : (quiet cycle w r).Full .base v (fun _ => a) :=
    (tow_cell (f := fun _ => f) g.full 2).neg
  have k := quiet_neat b.base
  refine ⟨_, k.smul NeatF.radial, fun x hx => ?_⟩
  have d := (tow_step (f := fun _ => f) g.full 2 (i := 0)
    ⟨trivial, subset_kThick (sp_annulus hx)⟩ hx).neg
  rw [div_product (k.holAt hx) (here_dr hx), dr_div hx]
  unfold a
  rw [d.difZ, smul_eq_mul]
  push_cast
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling
