module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Sense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Bridle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import Mathlib.Tactic.ScopedNS

/-!
# Time normalization and separation for rays

Pointwise bounds for the incidence sweep. We differentiate the time-normalized Hamiltonian
field on the energy shell, in a phase-space frame with separate position and momentum scales.
See ADS breact, sweeping the incidence error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Leash

set_option autoImplicit false

noncomputable section

section
open scoped KArith
open ZoomCalc Plate Silo.Warden Geod
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-! ## Restriction of the vector field by time normalization -/

open Fly.Armor renaming energy → top, units → frame

def Y (g : Background K) (z : Pt K) : Phase K := ham g (shell (top g) z)

structure Post (g : Background K) (z : Pt K) : Prop where
  slit : z ∈ slit
  hol : HolAt g z.1
  family : ∀ x, Healthy (g x)

namespace Post

variable {g : Background K} {z : Pt K}

theorem healthy (h : Post g z) : Healthy (g z.1) := h.family _

theorem eventually (h : Post g z) : ∀ᶠ u in nhdsZ z, Post g u := by
  obtain ⟨p, hp⟩ := h.hol.eventually
  have aux : ∀ᶠ u in nhdsZ z, u.1 ∈ disc p z.1 :=
    ⟨p, fun _ hu => (mem_disc.mp hu).fst⟩
  exact (aux.and (eventually_slit h.slit)).mono fun _ ⟨hy, hb⟩ =>
    ⟨hb, hp hy, h.family⟩

variable [LowTheory]

theorem transverse (h : Post g z) : (Y g z).1 0 < 0 :=
  neg_neg_of_pos (h.healthy.root_transverse h.slit)

theorem energy_zero (h : Post g z) : Geod.energy g (shell (top g) z) = 0 := by
  unfold Geod.energy
  apply div_eq_zero_iff.mpr
  left
  rw [Geod.vel, dotProduct_neg, neg_eq_zero]
  exact h.healthy.root_quad z.2

variable [ArcTheory] [ElemTheory]

theorem hol_top (h : Post g z) : HolAt (top g) z := by
  have hc : Conic (top g) :=
    fun {_} _ {_} hr => (h.family _).root_smul hr.le _
  refine (holAt_rehang 1 h.slit (f := top g) ?_).congr
    ((eventually_slit h.slit).mono fun _ hz => hc.degree.rehang_eq hz)
  obtain ⟨p, hp⟩ := h.hol
  have aux : ∀ᶠ u in nhdsZ (snapUnit z), u.1 ∈ disc p z.1 :=
    ⟨p, fun _ hu => (mem_disc.mp hu).fst⟩
  obtain ⟨q, hq⟩ := aux.and (wideZ_band.near (snapUnit_mem_band h.slit))
  exact ⟨q, fun _ ha hm => (hp ha.fst (fun _ hx => (hq (hm hx)).1)).opticRoot ha.snd
    (fun _ _ => h.family _) (fun _ hx => (hq (hm hx)).2)⟩

variable [ActionAPI]

theorem orth (h : Post g z) (u : Pt K) :
    wr (hang u (-difZ (top g) z u)) (Y g z) = 0 := by
  obtain ⟨he, hd⟩ := ActionAPI.energy_deriv (z := shell (top g) z) h.hol
    h.healthy.symm h.healthy.det_neg.ne
  rw [Y, ← hd]
  have eq := ((hasDifZ_shell h.hol_top u).comp he).congr (g := fun _ => 0)
    (h.eventually.mono fun _ hx => hx.energy_zero)
  rw [← eq.difZ, difZ_const]

theorem wronskian (h : Post g z) (u : Pt K) :
    difZ (top g) z u * (Y g z).1 0 =
      u.2 ⬝ᵥ Fin.tail (Y g z).1 - (Y g z).2 ⬝ᵥ u.1 := by
  have e := h.orth u
  unfold wr hang at e
  dsimp only at e
  rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, neg_mul, add_sub_assoc, neg_add_eq_zero] at e
  simp only [Fin.cons_succ] at e
  exact e

theorem char (h : Post g z) : charVec (top g) z = ((Y g z).1 0)⁻¹ • drop (Y g z) := by
  rw [eq_inv_smul_iff₀ h.transverse.ne]
  apply Prod.ext
  · funext i
    cases i using Fin.cases with
    | zero => simp [charVec, drop]
    | succ i =>
      dsimp only [charVec, drop, Prod.smul_fst, Pi.smul_apply]
      rw [Fin.cons_succ, smul_eq_mul, mul_comm, dp, h.wronskian, single_dotProduct,
        dotProduct_zero, one_mul, sub_zero]
      rfl
  · funext i
    change _ * (-dx _ z i) = _
    rw [mul_neg, mul_comm, dx, h.wronskian, dotProduct_single, zero_dotProduct, mul_one,
      zero_sub, neg_neg]
    rfl

end Post

/-! ## Flow identification for rescaled momenta -/

section Flow
variable {g : Background K}

theorem unique {G : Mat4 K} {p q : Vec4 K} (h : Healthy G)
    (hp : quadForm G p = 0) (hq : quadForm G q = 0)
    (vp : 0 < (G⁻¹ *ᵥ p) 0) (vq : 0 ≤ (G⁻¹ *ᵥ q) 0)
    (tail : Fin.tail p = Fin.tail q) : p = q := by
  have e := Proof.vm_comm h.symm.inv q p
  have ort : (p-q) ⬝ᵥ (G⁻¹ *ᵥ p + G⁻¹ *ᵥ q) = 0 := by
    unfold quadForm at *
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, hp, hq, e, zero_add, add_zero, sub_self]
  have pair : p-q = Pi.single 0 (p 0 - q 0) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h' : p i.succ = q i.succ := congrFun tail i
      simp [h']
  rw [pair, single_dotProduct, Pi.add_apply] at ort
  rw [← sub_eq_zero, pair, (mul_eq_zero.mp ort).resolve_right
    (add_pos_of_pos_of_nonneg vp vq).ne', Pi.single_zero]

theorem tail_ne {G : Mat4 K} {p : Vec4 K} (h : Healthy G)
    (hp : quadForm G p = 0) (vp : 0 < (G⁻¹ *ᵥ p) 0) : Fin.tail p ≠ 0 := by
  intro hz
  have e : p = 0 := unique h hp (by simp [quadForm]) vp (by simp) hz
  rw [e] at vp
  simp at vp

theorem char_drop [LowTheory] [ArcTheory] [ElemTheory] [ActionAPI]
    {a : Phase K} (hh : ∀ x, Healthy (g x)) (hol : HolAt g a.1)
    (hq : quadForm (g a.1) a.2 = 0) (hv : Geod.vel g a 0 < 0) :
    drop (ham g a) = Geod.vel g a 0 • charVec (top g) (drop a) := by
  have vp := neg_neg_iff_pos.mp hv
  have h := hh a.1
  have ht := tail_ne h hq vp
  have near : Post g (drop a) := ⟨ht, hol, hh⟩
  have he : a = shell (top g) (drop a) :=
    Prod.ext rfl (unique h hq (h.root_quad _) vp (h.root_transverse ht).le (by
      funext i; simp [shell, hang, drop, Fin.tail]))
  rw [near.char, Y, ← he]
  exact (smul_inv_smul₀ hv.ne _).symm

theorem vel_retime (g : Background K) (a : Phase K) (c : K) :
    Geod.vel g (retime c a) = c • Geod.vel g a := by
  simp only [Geod.vel, retime, Matrix.mulVec_smul, smul_neg]

theorem ham_retime (g : Background K) (a : Phase K) (c : K) :
    ham g (retime c a) = c • retime c (ham g a) := by
  refine (one_smul K _).symm.trans (Proof.Retime.ret_field (one_mul c).symm a).symm

theorem flow [LowTheory] [ArcTheory] [ElemTheory] [ActionAPI]
    {a : Phase K} (hh : ∀ x, Healthy (g x)) (hol : HolAt g a.1)
    (hq : quadForm (g a.1) a.2 = 0) {c : K} (hv : c * Geod.vel g a 0 < 0) :
    drop (retime c (ham g a)) = Geod.vel g a 0 • charVec (top g) (drop (retime c a)) := by
  have hc := (mul_ne_zero_iff.mp hv.ne).1
  apply smul_right_injective _ hc
  change drop (c • _) = _
  rw [← ham_retime, char_drop (a := retime c a) hh hol, vel_retime, Pi.smul_apply,
    smul_eq_mul, mul_smul]
  · unfold quadForm at *
    simp only [retime, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hq, smul_zero]
  · rw [vel_retime]; exact hv

end Flow

/-! ## Lorentzian gap

Assume p and q null, and v a multiple of the raised q plus an error orthogonal to q.
If p·v is as small as the square of the error, p and q have nearby directions.
Scale q to match temporal components, subtract, then apply spatial coercivity to the
quadratic form of the difference. Some losses are allowed for scaling.
-/

section Gap
variable {g : Mat4 K} {p q : Vec4 K} {s : ℝ}

theorem quad_sub (hg : Healthy g) (hp : quadForm g p = 0) (hq : quadForm g q = 0) (a : K) :
    quadForm g (p - a • q) = -2 * a * (p ⬝ᵥ (g⁻¹ *ᵥ q)) := by
  have e := Proof.vm_comm hg.symm.inv q p
  unfold quadForm at *
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul, hp, hq, e]
  simp only [smul_eq_mul]
  karith

theorem level (hg : Healthy g) (hz : p 0 = 0) (hp : Low 0 p) : Low 0 (quadForm g p) := by
  have h : Fin.cons (0 : K) (Fin.tail p) = p := by
    funext i; cases i using Fin.cases <;> simp [hz, Fin.tail]
  rw [← h]
  apply hg.spatial_low
  rintro ⟨r, hr, hpr⟩
  refine hp ⟨r, hr, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => rw [hz]; exact .zero
  | succ i => exact hpr i

theorem level' (hg : Healthy g) (hz : p 0 = 0) (hp : ExactPrice s p) :
    Low (s+s) (quadForm g p) := by
  have he := ExactPrice.mon s
  have hs := he.inv.smul hp
  rw [neg_add_cancel] at hs
  have h := level hg (by simp [hz]) hs.low
  have h' := he.low.mul (he.low.mul h)
  unfold quadForm at *
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_inv_cancel_left₀ he.ne_zero, mul_inv_cancel_left₀ he.ne_zero, add_zero] at h'
  exact h'

variable {γ : K} {e v : Vec4 K} {r l : ℝ}

theorem compare (hg : Healthy g) (hp : quadForm g p = 0) (hq : quadForm g q = 0)
    (decomp : v = γ • (g⁻¹ *ᵥ q) + e) (orth : q ⬝ᵥ e = 0)
    (he : Price (r+2*l) e) (hγ : Low l γ) (touch : Price (2*r+2*l) (p ⬝ᵥ v))
    {a : K} (ha : Price (-l) a) (ratio : p 0 = a * q 0) :
    Price r (p - a • q) := by
  by_cases hz : p - a • q = 0
  · rw [hz]; exact .zero
  obtain ⟨s, hs⟩ := exists_exact hz
  apply hs.price.mono
  by_contra! hk
  have fee := hγ.mul (level' hg (by simp [ratio]) hs)
  apply fee
  have eq : γ * quadForm g (p - a • q) = -2 * a * (p ⬝ᵥ v - (p - a • q) ⬝ᵥ e) := by
    rw [quad_sub hg hp hq a, decomp, dotProduct_add, dotProduct_smul, sub_dotProduct,
      smul_dotProduct, orth, smul_zero, sub_zero, add_sub_cancel_right, smul_eq_mul]
    karith
  rw [eq]
  have fee2 : Price (s+(r+2*l)) ((p - a • q) ⬝ᵥ e) :=
    Price.sum fun i _ => (hs.price i).mul (he i)
  have fee3 : Price 0 (-2:K) := (Price.ofNat _).neg
  exact ((fee3.mul ha).mul ((touch.mono (by karith [hk])).sub fee2)).high
    (by karith [hk])

theorem gap [ArcTheory] [ElemTheory] (hg : Healthy g)
    (hp : quadForm g p = 0) (hq : quadForm g q = 0)
    (bp : ExactPrice 0 (Fin.tail p))
    (tp : p 0 < 0) (tq : q 0 < 0) (ep : Price 0 (p 0)) (eq : Low l (q 0))
    (decomp : v = γ • (g⁻¹ *ᵥ q) + e) (orth : q ⬝ᵥ e = 0)
    (he : Price (r+2*l) e) (hγ : Low l γ) (touch : Price (2*r+2*l) (p ⬝ᵥ v)) :
    Price r ((snapUnit (0, Fin.tail p)).2 - (snapUnit (0, Fin.tail q)).2) := by
  have paid (u : Pt K) : Price 0 (snapUnit u).2 := by
    by_cases hu : u.2 = 0
    · change Price 0 ((len u)⁻¹ • u.2)
      rw [hu, smul_zero]
      exact .zero
    exact (mem_band.mp (snapUnit_mem_band hu)).price
  rcases le_or_gt r 0 with hr | hr
  · exact ((paid _).sub (paid _)).mono hr
  let a := p 0 / q 0
  let L : Pt K := (0, Fin.tail p)
  let R := zoom a (0, Fin.tail q)
  have ha : Price (-l) a := by simpa using ep.div eq
  have hc := compare hg hp hq decomp orth he hγ touch ha
    (div_mul_cancel₀ _ tq.ne).symm
  have h : Price r (L - R) :=
    ⟨(Price.zero (p:=r)).sub Price.zero, fun i => hc i.succ⟩
  have hs := (hol_snapUnit (z:=L) bp).snd.price_sub_disc
    (fun _ _ => paid _)
    mem_disc_self (h.sub_symm.high hr) h
  simpa [R, a, snapUnit_zoom _ (div_pos_of_neg_of_neg tp tq)] using hs

end Gap

/-! ## Size and transversality at the root -/

open ZoomCalc.Cart

theorem bounds_aux {a b c s : K}
    (ha : 1e-7 ≤ -a) (ha' : -a ≤ 1e7) (hs : 0 ≤ s) (hb : |b| ≤ 4e7 * s)
    (hc : 1e-7 * s^2 ≤ c) (hc' : c ≤ 16e7 * s^2) :
    let e := (b - K.sqrt (b^2 - a*c)) / a
    |e| ≤ 1e16 * s ∧ 1e-7 * s ≤ b - a*e := by
  let d := b^2 - a*c
  have na := (by karith : (0 : K) < 1e-7).trans_le ha
  have anz := (neg_pos.mp na).ne
  have p : 0 ≤ 1e-7*s^2 := by karith [sq_nonneg s]
  have nc : 0 ≤ c := p.trans hc
  have dl : (1e-7*s)^2 ≤ d := calc
    _ = 1e-7 * (1e-7*s^2) := by karith
    _ ≤ -a*c := mul_le_mul ha hc p na.le
    _ ≤ d := by dsimp [d]; rw [neg_mul, sub_eq_add_neg]; exact le_add_of_nonneg_left (sq_nonneg _)
  have du : d ≤ (1e8*s)^2 := calc
    _ = |b|^2 + -a*c := by rw [sq_abs, neg_mul]; exact sub_eq_add_neg ..
    _ ≤ (4e7*s)^2 + 1e7 * (16e7*s^2) :=
      add_le_add (pow_le_pow_left₀ (abs_nonneg _) hb _) (mul_le_mul ha' hc' nc (by karith))
    _ ≤ _ := by karith [sq_nonneg s]
  have r := K.sq_sqrt ((sq_nonneg _).trans dl)
  constructor
  · rw [abs_div, abs_of_neg (neg_pos.mp na), div_le_iff₀ na]
    calc
      |b - K.sqrt d| ≤ |b| + K.sqrt d := by
        simpa [abs_of_nonneg (K.sqrt_nonneg d)] using abs_sub b (K.sqrt d)
      _ ≤ 4e7*s + 1e8*s := add_le_add hb (le_of_sq_le_sq (r.trans_le du) (by karith [hs]))
      _ ≤ 1e16*s * 1e-7 := by karith [hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by karith [hs])
  · rw [mul_div_cancel₀ _ anz, sub_sub_cancel]
    exact le_of_sq_le_sq (dl.trans_eq r.symm) (K.sqrt_nonneg d)

open ZoomCalc.BigZ
variable [GenericTheory]

theorem size_cons {p : KV 3} {a r : K} (ha : |a| ≤ r) (hp : size p ≤ r) :
    size (ktx a p) ≤ r :=
  size_vector_le_iff.mpr fun i => by
    cases i using Fin.cases with
    | zero => simpa [ktx] using ha
    | succ i => simpa [ktx] using (abs_apply_le_size p i).trans hp

theorem root_numeric {g : Mat4 K} (h : Wholesome 1e-7 g) (p : KV 3) :
    let q := ktx (-OpticK.root g p) p
    size q ≤ 1e16 * size p ∧ 1e-7 * size p ≤ (g⁻¹ *ᵥ q) 0 := by
  have bound : size g⁻¹ ≤ 1e7 :=
    size_matrixK_le_iff.mpr fun i j => (h.inv_size i j).trans (by karith)
  let x := ktx 0 p
  let v := g⁻¹ *ᵥ x
  let a := g⁻¹ 0 0
  have vx : size x ≤ size p := size_cons (by rw [abs_zero]; exact size_nonneg _) le_rfl
  have vv : size v ≤ 4e7 * size p :=
    (size_mulVec_le_of_le bound vx).trans_eq (by rw [Fintype.card_fin]; push_cast; karith)
  have spatial : size p ^ 2 ≤ p ⬝ᵥ p := by
    rw [show _ = _ from (len_sq (0, p)).symm]
    exact pow_le_pow_left₀ (size_nonneg p)
      (size_vector_le_iff.mpr fun i => abs_le_len (0, p) i) 2
  have pair : |OpticK.root g p| ≤ 1e16 * size p ∧
      1e-7 * size p ≤ v 0 - a * OpticK.root g p :=
    bounds_aux (a := a) (c := x ⬝ᵥ v) (neg_le_neg h.time |>.trans' (neg_neg _).ge)
      ((neg_le_abs _).trans ((abs_entry_le_size g⁻¹ 0 0).trans bound)) (size_nonneg _)
      ((abs_apply_le_size _ 0).trans vv)
      ((mul_le_mul_of_nonneg_left spatial (by karith)).trans (h.spatial p))
      (((le_abs_self _).trans (abs_dotProduct_le_of_le vx vv)).trans_eq
        (by rw [Fintype.card_fin]; push_cast; karith))
  intro q
  constructor
  · exact size_cons (by rw [abs_neg]; exact pair.1)
      (le_mul_of_one_le_left (size_nonneg _) (by karith))
  · refine pair.2.trans_eq ?_
    have qe : q = x - Pi.single 0 (OpticK.root g p) := by
      funext i; cases i using Fin.cases <;> simp [x, q, ktx]
    rw [qe, Matrix.mulVec_sub, Pi.sub_apply]
    congr 1
    exact (dotProduct_single (g⁻¹ 0) _ 0).symm

/-! ## The scaled gauge

The unnormalized time unit is `w.x/w.p`. First express the vector field in that
gauge (`field`); on the shell (`σ`) the absolute temporal velocity has a lower bound.
The shell tangent map is affordable without differentiating a root in bad scales:
orthogonality to the vector field is unchanged in gauge coordinates, so the temporal
momentum component can be solved for by division by that velocity.
-/

def field (w : Scale) (g : Background K) (z : Phase K) : Phase K :=
  w.un ((w.x/w.p) • ham g z)

def σ (w : Scale) (g : Background K) (z : Pt K) : Phase K :=
  field w g (shell (top g) z)

def k (w : Scale) (g : Background K) (z u : Pt K) : Phase K :=
  w.un (difZ (shell (top g)) z (frame w.x w.p u))

section Algebra

variable {w : Scale} {g : Background K} {z : Pt K}

omit [GenericTheory] in
theorem wr_un (w : Scale) (v u : Phase K) :
    wr (w.un v) (w.un u) = w.p⁻¹ * w.x⁻¹ * wr v u := by
  simp only [Scale.un, wr, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  karith

omit [GenericTheory] in
theorem frame_left (pos : w.Positive) (u : Pt K) :
    frame w.x⁻¹ w.p⁻¹ (frame w.x w.p u) = u :=
  Prod.ext (inv_smul_smul₀ pos.hx.ne' _) (inv_smul_smul₀ pos.hp.ne' _)

omit [GenericTheory] in
theorem σ_zero (g : Background K) (z : Pt K) (hx : w.x ≠ 0) :
    (σ w g z).1 0 = w.p⁻¹ * (Y g z).1 0 := by
  change w.x⁻¹ * ((w.x / w.p) * (Y g z).1 0) = _
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hx]

theorem σ_drop (g : Background K) (z : Pt K) (pos : w.Positive) :
    frame w.x w.p (drop (σ w g z)) = (w.x / w.p) • drop (Y g z) :=
  congrArg drop (pos.re_un _)

variable [LowTheory] [ArcTheory] [ElemTheory]

omit [GenericTheory] in
theorem Post.k_drop (h : Post g z) (pos : w.Positive) (u : Pt K) :
    drop (k w g z u) = u := by
  rw [k, (hasDifZ_shell h.hol_top _).difZ]
  rw [show ∀ v, drop (w.un v) = frame w.x⁻¹ w.p⁻¹ (drop v) from fun _ => rfl]
  rw [drop_hang, frame_left pos]

variable [ActionAPI]

omit [GenericTheory] in
theorem Post.k_orth (h : Post g z) (w : Scale) (u : Pt K) :
    wr (k w g z u) (σ w g z) = 0 := by
  rw [k, (hasDifZ_shell h.hol_top _).difZ, σ, field, wr_un, Proof.wr_smul, ← Y, h.orth,
    mul_zero, mul_zero]

theorem Post.char_σ (h : Post g z) (pos : w.Positive) :
    charVec (top g) z =
      w.x⁻¹ • frame w.x w.p (((σ w g z).1 0)⁻¹ • drop (σ w g z)) := by
  have hx := pos.hx.ne'
  have hp := pos.hp.ne'
  rw [map_smul, σ_drop _ _ pos, σ_zero _ _ hx, h.char, smul_smul, smul_smul, mul_inv_rev]
  congr 1
  field_simp

end Algebra

/-! ## Cost accounting -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem scale_le {B : K} (hB : 1 ≤ B) {j l : ℕ} {a : K} {v : A}
    (ha : |a| ≤ B^j) (hv : size v ≤ B^l) :
    size (a • v) ≤ B^(j+l) := by
  rw [size_smul, pow_add]
  exact mul_le_mul ha hv (size_nonneg v) (pow_nonneg (zero_le_one.trans hB) _)

end

theorem drop_le (v : Phase K) : size (drop v) ≤ size v :=
  size_prod_le (size_fst_le v) (size_pi_le_iff.mpr fun i =>
    (size_apply_le v.2 i.succ).trans (size_snd_le v))

/-- In gauge coordinates, tangent to the shell is affordable. -/
theorem orth_le {B : K} (hB : 8 ≤ B) {v J : Phase K} (h : wr v J = 0)
    (hd : size (drop v) ≤ 1)
    (hn : J.1 0 ≠ 0) (hi : |(J.1 0)⁻¹| ≤ B^2) (hs : size J ≤ B^80) :
    size v ≤ B^83 := by
  have eq : v.2 0 * J.1 0 = J.2 ⬝ᵥ v.1 - Fin.tail v.2 ⬝ᵥ Fin.tail J.1 := by
    rw [wr, dotProduct, Fin.sum_univ_succ, sub_eq_zero] at h
    exact eq_sub_of_add_eq h
  have hb : 1 ≤ B := (by karith : (1:K) ≤ 8).trans hB
  have nn : 0 ≤ B := zero_le_one.trans hb
  have hx : size v.1 ≤ 1 := (size_fst_le (drop v)).trans hd
  have hy : size (Fin.tail v.2) ≤ 1 := (size_snd_le (drop v)).trans hd
  have hx' : size (Fin.tail J.1) ≤ B^80 :=
    size_pi_le_iff.mpr fun i => (size_apply_le J.1 i.succ).trans ((size_fst_le J).trans hs)
  have ht : |v.2 0 * J.1 0| ≤ B^81 := by
    rw [eq]
    refine (abs_sub _ _).trans ((add_le_add
      (abs_dotProduct_le_of_le ((size_snd_le J).trans hs) hx)
      (abs_dotProduct_le_of_le hy hx')).trans ?_)
    rw [Fintype.card_fin, Fintype.card_fin, mul_one, one_mul, ← add_mul, pow_succ' B 80]
    exact mul_le_mul_of_nonneg_right ((by karith : (↑(4:ℕ):K)+(↑(3:ℕ):K) ≤ 8).trans hB)
      (pow_nonneg nn _)
  refine size_prod_le (hx.trans (one_le_pow₀ hb)) (size_vector_le_iff.mpr fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    rw [← mul_inv_cancel_right₀ hn (v.2 0), abs_mul, show 83 = 81 + 2 from rfl, pow_add]
    exact mul_le_mul ht hi (abs_nonneg _) (pow_nonneg nn _)
  | succ i => exact ((abs_apply_le_size _ i).trans hy).trans (one_le_pow₀ hb)

/-- Quotient-rule bound in gauge coordinates. -/
theorem ratio_le {B : K} (hB : 8 ≤ B) {J V : Phase K} (hi : |(J.1 0)⁻¹| ≤ B^2)
    (hs : size J ≤ B^80) (hv : size V ≤ B^201) :
    size ((-V.1 0 / J.1 0 ^ 2) • drop J + (J.1 0)⁻¹ • drop V) ≤ B^286 := by
  have hb : 1 ≤ B := (by karith : (1:K) ≤ 8).trans hB
  have nn : 0 ≤ B := zero_le_one.trans hb
  have a : |-V.1 0 / J.1 0 ^ 2| ≤ B^(201+2*2) := by
    rw [div_eq_mul_inv, abs_mul, abs_neg, ← inv_pow, abs_pow, pow_add, pow_mul]
    exact mul_le_mul ((abs_apply_le_size V.1 0).trans ((size_fst_le V).trans hv))
      (pow_le_pow_left₀ (abs_nonneg _) hi _) (sq_nonneg _) (pow_nonneg nn _)
  have x := scale_le hb a ((drop_le J).trans hs)
  have y := scale_le hb hi ((drop_le V).trans hv)
  refine (size_add_le _ _).trans ((add_le_add x (y.trans
    (pow_le_pow_right₀ hb (by decide : (2+201) ≤ 285)))).trans ?_)
  rw [← two_mul (B^285), pow_succ' B 285]
  exact mul_le_mul_of_nonneg_right ((by karith : (2:K) ≤ 8).trans hB) (pow_nonneg nn _)

/-! ## Pointwise slowdown

We separate hypotheses (`Tests`) on just the jet of the original Hamiltonian in
scaled coordinates. `slow` transports those bounds to the plate field, by the chain
rule. The size hypotheses in `Data` will then yield `Tests` by the background-metric
estimates from the geodesic API. Power costs here are only for convenience; what
matters in the application is a real bound.
-/

structure Tests (B : K) (w : Scale) (g : Background K) (z : Pt K) : Prop where
  big : 8 ≤ B
  hx : 0 < w.x
  hp : 0 < w.p
  value : size (σ w g z) ≤ B^80
  fee : |((σ w g z).1 0)⁻¹| ≤ B^2
  hol : HolAt (field w g) (shell (top g) z)
  rate (v : Phase K) (hv : size v ≤ B^83) :
    size (difZ (field w g) (shell (top g) z) (w.re v)) ≤ B^201

variable {B : K} {w : Scale} {g : Background K} {z : Pt K}

/-- Jacobian in the frame. -/
theorem slow [LowTheory] [ArcTheory] [ElemTheory] [ActionAPI] (h : Post g z) (c : Tests B w g z)
    {t : K} (ht : |t| ≤ B * w.x) {u : Pt K} (hu : size u ≤ 1) :
    size (frame w.x⁻¹ w.p⁻¹ (t • difZ (charVec (top g)) z (frame w.x w.p u))) ≤ B^287 := by
  have hx := c.hx.ne'
  have hp := c.hp.ne'
  have pos : w.Positive := ⟨c.hx, c.hp⟩
  have hn : (σ w g z).1 0 ≠ 0 := by
    rw [σ_zero _ _ hx]
    exact mul_ne_zero (inv_ne_zero hp) h.transverse.ne
  have hk := orth_le c.big (h.k_orth w u) (by rwa [h.k_drop pos]) hn c.fee c.value
  have hv := c.rate _ hk
  rw [k, pos.re_un] at hv
  have ds := ((holAt_shell h.hol_top).hasDifZ (frame w.x w.p u)).comp c.hol
  change HasDifZ (σ w g) _ _ _ at ds
  have dc := ((ds.fst.apply 0).inv hn).smul (ds.linear dropLin)
  have dh := ((dc.linear (frame w.x w.p)).const_smul w.x⁻¹).congr (g := charVec (top g))
    (h.eventually.mono fun _ g => (g.char_σ pos).symm)
  rw [dh.difZ, smul_smul, map_smul, frame_left pos, size_smul, pow_succ' B 286]
  refine mul_le_mul ?_ (ratio_le c.big c.fee c.value hv) (size_nonneg _)
    ((by karith : (0:K) ≤ 8).trans c.big)
  rwa [← div_eq_mul_inv, abs_div, abs_of_pos c.hx, div_le_iff₀ c.hx]

/-! ## Inputs from two derivatives -/

structure Data (B : K) (w : Scale) (g : Background K) (z : Pt K) : Prop where
  big : 1e8 ≤ B
  hx : 0 < w.x
  hp : 0 < w.p
  good : ∀ x, Wholesome 1e-7 (g x)
  hol : HolAt g z.1
  upper : size z.2 ≤ B * w.p
  lower : w.p ≤ B * size z.2
  bounds : Bounds w B B g z.1

omit [GenericTheory] in
theorem healthy [LowTheory] {G : Mat4 K} (h : Wholesome 1e-7 G) : Healthy G :=
  h.healthy (by karith) (by
    have q := (ExactPrice.real (show (1e-7:ℝ) ≠ 0 by karith)).low
    norm_num at q ⊢
    rw [one_div]
    rw [map_ofNat] at q
    exact q)

namespace Data

variable (c : Data B w g z)
include c

theorem post [LowTheory] : Post g z where
  hol := c.hol
  family x := healthy (c.good x)
  slit := by
    intro h
    have e := c.lower
    rw [h, size_zero, mul_zero] at e
    exact c.hp.not_ge e

omit [GenericTheory] in
theorem one : 1 ≤ B := (by karith : (1:K) ≤ 1e8).trans c.big

omit [GenericTheory] in
theorem nn : 0 ≤ B := zero_le_one.trans c.one

theorem fee [LowTheory] : |((σ w g z).1 0)⁻¹| ≤ B^2 := by
  rw [σ_zero _ _ c.hx.ne', mul_inv_rev, inv_inv, abs_mul, abs_inv, abs_of_neg c.post.transverse,
    abs_of_pos c.hp, ← div_eq_inv_mul, div_le_iff₀ (neg_pos.mpr c.post.transverse)]
  have ha : 1e-7 * size z.2 ≤ -((Y g z).1 0) := by
    change _ ≤ - -_
    rw [neg_neg]
    exact (root_numeric (c.good _) _).2
  rw [sq, mul_assoc]
  refine c.lower.trans (mul_le_mul_of_nonneg_left ?_ c.nn)
  calc
    _ = 1e7 * (1e-7 * size z.2) := by karith
    _ ≤ B * _ := mul_le_mul ((by karith : (1e7:K) ≤ 1e8).trans c.big) ha
      (mul_nonneg (by karith) (size_nonneg _)) c.nn

theorem momentum : size (w.p⁻¹ • (shell (top g) z).2) ≤ B^3 := by
  rw [size_smul, abs_inv, abs_of_pos c.hp, ← div_eq_inv_mul, div_le_iff₀ c.hp]
  refine (root_numeric (c.good _) _).1.trans ?_
  have h : 1e16 ≤ B^2 :=
    (show (1e16:K) ≤ 1e8 ^ 2 by karith).trans
      (pow_le_pow_left₀ (by karith) c.big _)
  rw [pow_succ, mul_assoc]
  exact mul_le_mul h c.upper (size_nonneg _) (sq_nonneg B)

end Data

theorem bounds [LowTheory] [ArcTheory]
    {x : Vec4 K} (hb : 1e8 ≤ B) (hw : 0 < w.x)
    (good : Wholesome 1e-7 (g x)) (hol : HolAt g x)
    (jet : ∀ n ≤ 2, ∀ v, size v ≤ 1 → w.x^n * size (iterZ n g x v) ≤ B) :
    Bounds w B B g x := by
  have hu (i : Fin 4) : size (Pi.single i 1 : Vec4 K) ≤ 1 := by
    rw [size_single, size_k, abs_one]
  refine ⟨(healthy good).det_neg.ne, ?_, ?_, ?_, ?_⟩
  · simpa using jet 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  · exact size_matrixK_le_iff.mpr fun i j =>
      (good.inv_size i j).trans (by karith [hb])
  · refine size_pi_le_iff.mpr fun i => ?_
    rw [gradG, size_smul, abs_of_pos hw]
    simpa only [iterZ_succ, iterZ_zero, pow_one] using
      jet 1 (by decide) (fun _ => Pi.single i 1) (size_pi_le_iff.mpr fun _ => hu i)
  · have h : HolAt (gradG w g) x :=
      holAt_pi_iff.mpr fun i => (HolAt.const _).smul (hol.holAt_difZ_const _)
    refine size_pi_le_iff.mpr fun i => size_pi_le_iff.mpr fun j => ?_
    rw [hessG, Pi.smul_apply, ← h.difZ_apply]
    simp only [gradG, (hol.holAt_difZ_const _).difZ_const_smul, smul_smul,
      ← sq, size_smul, abs_pow, abs_of_pos hw]
    let r : Fin 2 → Fin 4 := Fin.cons i (fun _ => j)
    simpa only [iterZ_succ, iterZ_zero, r, Fin.cons_zero, Fin.cons_succ] using
      jet 2 le_rfl (fun k => Pi.single (r k) 1) (size_pi_le_iff.mpr fun _ => hu _)

def scaled (w : Scale) (g : Background K) (z : Pt K) : Spot :=
  spot w g (w.x / w.p) (shell (top g) z)

theorem Data.tests [LowTheory] [ArcTheory] (c : Data B w g z) : Tests B w g z := by
  have reg : Proof.Regular g (shell (top g) z) := ⟨c.hol, c.bounds.det_ne⟩
  obtain ⟨h, d⟩ := reg.rhsField (w:=w) ⟨c.hx, c.hp⟩ (w.x/w.p)
  have hx := c.hx.ne'
  have hp := c.hp.ne'
  have ht : (scaled w g z).τ = 1 := by
    change w.p / w.x * (w.x / w.p) = 1
    field_simp
  have hb : 8 ≤ B := (by karith : (8:K) ≤ 1e8).trans c.big
  have hm : B ≤ B^3 := le_self_pow₀ c.one (by decide)
  have fit : (scaled w g z).Fits (B^3) :=
    ⟨by rw [ht, abs_one]; exact c.one.trans hm, c.momentum, c.bounds.det_ne,
      c.bounds.inv.trans hm, c.bounds.grad.trans hm⟩
  have sim := fit.similar_self (hb.trans hm) c.one
  refine ⟨hb, c.hx, c.hp, ?_, c.fee, h, ?_⟩
  · have e : (scaled w g z).rhs = σ w g z := spot_rhs ⟨c.hx, c.hp⟩ ..
    rw [← e, Spot.rhs, ht, one_smul]
    have cost := sim.speedTwin.left
    rw [mul_one, ← pow_mul] at cost
    exact cost.trans (pow_le_pow_right₀ c.one (by decide))
  · intro v hv
    unfold field; rw [d]
    have zero : |(0:K)| ≤ B ^ 83 := (abs_zero).trans_le (pow_nonneg c.nn _)
    refine (sim.variation c.bounds.hess c.bounds.hess
      (by rw [sub_self, size_zero, zero_mul]) hv hv zero zero
      (by rw [sub_self, abs_zero, zero_mul])).2.1.trans_eq ?_
    rw [← pow_mul, ← pow_succ, ← pow_add]

/-! ## Interface -/

omit [Zoom] in
public theorem makeBridle [LowTheory] [ArcTheory] [ElemTheory] [Geod.Theory] :
    Fly.Armor.Bridle where
  flow hh q v := flow (fun x => healthy (hh.wholesome x)) hh.hol q v
  soft C := by
    refine ⟨max C 1e8 ^ 287, ?_⟩
    intro g z X P t here hx hp ht jet hi lo u hu
    let B := K.real (max C 1e8)
    let w : Scale := ⟨X, P⟩
    have hb : 1e8 ≤ B := by
      refine le_trans ?_ (K.real_strictMono.monotone (le_max_right C 1e8))
      norm_num
      rw [map_ofNat]
    have hc : K.real C ≤ B := K.real_strictMono.monotone (le_max_left _ _)
    have data : Data B w g z :=
      ⟨hb, hx, hp, here.wholesome, here.hol,
        hi.trans (mul_le_mul_of_nonneg_right hc hp.le),
        lo.trans (mul_le_mul_of_nonneg_right hc (size_nonneg _)),
        bounds hb hx (here.wholesome _) here.hol
          (fun _ h _ hu => (jet _ h _ hu).trans hc)⟩
    rw [map_pow]
    exact slow data.post data.tests (ht.trans (mul_le_mul_of_nonneg_right hc hx.le)) hu
  gap := by
    intro _ G q e γ ξ r δ hh hq tq hδ _ eq hg hξ orth he touch
    have h := healthy hh
    have unit : (0, ξ) ∈ sphere := hξ
    have bp : ExactPrice 0 ξ := mem_band.mp (sphere_subset_band unit)
    let p := ktx (-OpticK.root G ξ) ξ
    have tail : Fin.tail p = ξ := by ext; simp [p, ktx, Fin.tail]
    have p0 : p 0 = -OpticK.root G ξ := Fin.cons_zero ..
    have result := gap (p:=p) (r:=r-10*δ) h (h.root_quad _) hq (tail.symm ▸ bp)
      (by rw [p0]; exact neg_neg_of_pos (h.root_pos bp.ne_zero)) tq
      (by rw [p0]; exact (h.root_exact bp).price.neg) eq rfl orth
      (he.mono (by karith [hδ])) hg (touch.mono (by karith [hδ]))
    rw [tail, snapUnit_sphere unit] at result
    exact result.sub_symm

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Leash.makeBridle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Leash
