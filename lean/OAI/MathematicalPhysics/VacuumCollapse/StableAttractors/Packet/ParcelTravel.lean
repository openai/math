module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelMotion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice

-- internal

/-!
# Flight geometry for packets

In the `Air` depth range:

* points of the box and band frequencies satisfy `NearPos`, `NearFreq`;
* the longitudinal aligned scale `b.L` lies in the expected high-frequency
  range; transverse frequencies are much smaller;
* Eulerian differentiation of rolling profiles costs at most `b.L`
  (`Roll.pt`); in time, adjusting for coordinate motion stays within
  the `fastT` cost;
* spacetime symbols induce slice symbols (`FlightOK.slice`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
open scoped Est Price

open Ep (K H)

open Ep (p)
open Gauge
open PO -- internal

variable [Epoch]

namespace Birth

variable (b : Birth)

theorem com_uncom (x : X 4) : b.com (b.uncom x) = x := /-impl-/
  Wedge.com_uncom ..

theorem uncom_com (x : X 4) : b.uncom (b.com x) = x := /-impl-/
  Wedge.uncom_com ..

theorem com_cons (t : ℝ) (x : X 3) : b.com (X.cons t x) = X.cons t (b.pos t x) := /-impl-/ rfl

theorem d_positive (t : ℝ) : 0 < b.d t := /-impl-/
  Real.exp_pos _

theorem scale_pos (t : ℝ) (i : Fin 3) : 0 < b.scale t i := /-impl-/
  Real.rpow_pos_of_pos (b.d_positive _) _

theorem scale_zero (t : ℝ) : b.scale t 0 = b.d t := /-impl-/ by
  rw [scale, Wedge.wt_zero, Real.rpow_one]

theorem pos_apply (t : ℝ) (x : X 3) (i : Fin 3) :
    b.pos t x i = Cyl.focus i + b.scale t i * x i := /-impl-/ rfl

theorem freq_apply (t : ℝ) (η : X 3) (i : Fin 3) :
    b.freq t η i = (b.scale t i)⁻¹ * η i := /-impl-/ by
  rw [freq, scale, Wedge.dil_apply, Real.inv_rpow (b.d_positive _).le]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E} {x : X 4}

theorem pt_fd (hf : CAt 1 f x) (i : Fin 4) :
    b.pt i f x = fderiv ℝ f x (pd i b.uncom (b.com x)) := /-impl-/ by
  have h : CAt ⊤ b.uncom (b.com x) := Wedge.uncom_reg _ _ _ _
  rw [pt, Function.comp_apply, pd, fderiv_comp _ _ (h.diff le_top), b.uncom_com]
  · rfl
  · rw [b.uncom_com]; exact hf.diff le_rfl

theorem pt_succ (hf : CAt 1 f x) (i : Fin 3) :
    b.pt i.succ f x = (b.scale (x 0) i)⁻¹ • pd i.succ f x := /-impl-/ by
  have e : pd i.succ b.uncom (b.com x) = (b.scale (x 0) i)⁻¹ • axis (X 4) i.succ := by
    rw [uncom, com, Wedge.pd_uncom_succ, Wedge.time_com,
      Real.rpow_neg (Wedge.depth_pos _ _ _).le]
    funext j; simp [scale, d, axis_apply, Pi.single_apply]
  rw [b.pt_fd hf, e, map_smul]
  rfl

theorem pt_zero (hf : CAt 1 f x) :
    b.pt 0 f x = pd 0 f x - ∑ i : Fin 3, (slope i * x i.succ) • pd i.succ f x := /-impl-/ by
  have e : pd 0 b.uncom (b.com x) = axis (X 4) 0 -
      ∑ i : Fin 3, (slope i * x i.succ) • axis (X 4) i.succ := by
    rw [uncom, com, Wedge.pd_uncom_time, Wedge.uncom_com]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [axis_apply, Finset.sum_apply, Fin.succ_ne_zero, eq_comm]
    · simp [axis_apply, Finset.sum_apply, slope, mul_assoc, X.tail]
  rw [b.pt_fd hf, e, map_sub, map_sum]
  simp only [map_smul, pd]

end Birth

theorem Birth.sym_depth (b : ℋ Birth) (t : ℋ ℝ) (e : ℝ) :
    K.g.Sym ⊤ (fun u => b.d u ^ e) t (fun _ => 1) (b.d t ^ e) := /-impl-/
  Wedge.sym_depth K.g Ep.rates b.center t e

theorem Birth.sym_scale (b : ℋ Birth) (t : ℋ ℝ) (i : Fin 3) :
    K.g.Sym ⊤ (fun u => b.scale u i) t (fun _ => 1) (b.scale t i) := /-impl-/
  Birth.sym_depth b t _

theorem Birth.sym_inv_scale (b : ℋ Birth) (t : ℋ ℝ) (i : Fin 3) :
    K.g.Sym ⊤ (fun u => (b.scale u i)⁻¹) t (fun _ => 1) (b.scale t i)⁻¹ := /-impl-/ by
  simpa only [Real.rpow_neg (Birth.d_positive _ _).le, Birth.scale] using
    Birth.sym_depth b t (-Wedge.wt Ep.rates i)

theorem fastT_mag : K.Mag (3*Ep.z) fastT := /-impl-/ by
  unfold fastT
  dust []

variable [Ladder]
    {b : ℋ Birth} {t : ℋ ℝ} {x : ℋ (X 3)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : ℋ ℝ}
    {f : ℋ (X 4 → E)}

theorem Roll.pt_zero (hf : Roll b.parcel f t fastT A) (hp : Shape b.parcel) :
    Roll b.parcel (b.pt 0 f) t fastT (A * fastT) := /-impl-/ by
  let g : ℋ (Fin 3 → X 4 → E) :=
    fun i z => Birth.slope i • z i.succ • pd i.succ f z
  have h (i : Fin 3) : Roll b.parcel (g i) t fastT (A * fastT) := by
    refine (((hf.spatial hp i).coord hp i).smul hp (Sym.const Dom.self_norm)).mono ?_
    dust [fastT_mag, hp.tone_hi]
  refine (hf.time.sub (((h 0).add (h 1) hp).add (h 2) hp) hp).congr hp ?_
  rw [Ev.forall_iff]; intro y
  rw [Ev.imp_iff]; intro hy
  evt [hf.loc y hy 1 le_top] with hh
  filter_upwards [hh.ev_nat] with z hz
  rw [b.pt_zero (by simpa using hz)]
  simp only [Fin.sum_univ_three, g, smul_smul]

theorem Roll.pt_succ (hf : Roll b.parcel f t fastT A) (hp : Shape b.parcel) (i : Fin 3) :
    Roll b.parcel (b.pt i.succ f) t fastT (A * (b.parcel.tone / b.scale t i)) := /-impl-/ by
  refine (((hf.spatial hp i).smul hp
    ((Birth.sym_inv_scale b t i).cost (fun _ => by dust [fastT_mag]))).mono (by dust [])).congr hp ?_
  rw [Ev.forall_iff]; intro y
  rw [Ev.imp_iff]; intro hy
  evt [hf.loc y hy 1 le_top] with hh
  filter_upwards [hh.ev_nat] with z hz
  exact (b.pt_succ (by simpa using hz) i).symm

theorem Air.L_hi (ht : Air b t) (hp : Shape b.parcel) :
    K.Bd (1.04 * p) (b.L t) := /-impl-/ by
  unfold Birth.L
  dust [ht.2, hp.tone_hi]

theorem Air.L_lo (ht : Air b t) (hp : Shape b.parcel) :
    K.Lo (0.97 * p) (b.L t) := /-impl-/ by
  unfold Birth.L
  dust [ht.1, ht.2, hp.tone_lo]

theorem FlightOK.slice {a : ℋ (PS.Z4 → E)} {m : ℝ}
    (ha : FlightOK b t a m) (ht : Air b t) (hp : Shape b.parcel) :
    SliceOK b t (fun z => a (X.cons t z.1, z.2)) m := /-impl-/ by
  refine ⟨fun x ξ hx hξ => ?_, ha.radial⟩
  have hz (u : ℝ) : AxisMap (fun i => some (Sum.map Fin.succ id i))
      (fun z : PS.Z3 => (X.cons u z.1, z.2)) :=
    ⟨fun z _ => by est, pd_phaseSlice u⟩
  refine (ha.sym x ξ hx hξ).pullAxes (A := fun z : PS.Z3 => (X.cons t z.1, z.2)) _
    (Ev.all (hz t)) ?_ (by intros; trivial)
  intro i j he; cases he
  cases i with
  | inl => exact Dom.refl
  | inr =>
    change K.g.Dom (fastT / b.L t) (K.val ^ (-0.90*p))
    dust [fastT_mag, ht.L_lo hp]

variable [Fact (Source.Good Ep.cfg Ep.rates)]

theorem Air.scale_tail (ht : Air b t) (i : Fin 2) :
    K.Lo (-1.06 * Ep.α * p) (b.scale t i.succ) ∧
    K.Bd (-0.95 * Ep.α * p) (b.scale t i.succ) := /-impl-/ by
  let a := Wedge.wt Ep.rates i.succ
  have hn : |a-Ep.α| < Ep.α^3 :=
    (Fact.out (p := Source.Good Ep.cfg Ep.rates)).near i
  have e : Ep.α^3 < 0.01*Ep.α := by price only
  obtain ⟨hl, hu⟩ := abs_lt.mp (hn.trans e)
  change K.Lo _ (b.d t ^ a) ∧ K.Bd _ (b.d t ^ a)
  have hd : Ev (0 < b.d t) := Ev.all (Birth.d_positive _ _)
  constructor <;> dust [hd, ht.1, ht.2, hl, hu]

theorem Air.scale_small (ht : Air b t) (i : Fin 3) :
    K.Bd (-0.95 * Ep.α * p) (b.scale t i) := /-impl-/ by
  cases i using Fin.cases with
  | zero => simp only [Birth.scale_zero]; dust [ht.1]
  | succ i => exact (ht.scale_tail i).2

theorem Air.scale_low (ht : Air b t) (i : Fin 3) :
    K.g.Dom (b.d t) (b.scale t i) := /-impl-/ by
  cases i using Fin.cases with
  | zero => simp only [Birth.scale_zero]; exact Dom.refl
  | succ i => dust [(ht.scale_tail i).1, ht.1]

theorem Air.pos_bd (ht : Air b t) (hx : K.Bd 0 x) :
    K.Bd (-0.95 * Ep.α * p) (b.pos t x - Cyl.focus) := /-impl-/ by
  refine Scale.Bd.of_dom (Dom.pi fun i => ?_)
  simp only [Pi.sub_apply, Birth.pos_apply, add_sub_cancel_left]
  have e : Ev (‖x i‖ ≤ ‖x‖) := Ev.all (norm_le_pi_norm x i)
  dust [e, hx, ht.scale_small i]

theorem Air.near_pos (ht : Air b t) (hp : Shape b.parcel) (hx : Ev (x ∈ b.parcel.box)) :
    NearPos (b.pos t x) := /-impl-/ by
  unfold NearPos pslope
  dust [ht.pos_bd (hp.box_size hx)]

open Net

theorem Air.band_freq (ht : Air b t) {k : ℋ Net.Key} (hk : Ev (k ∈ b.parcel.band)) :
    Ev (|-(b.freq t (eta k) 0) / b.L t - 1| ≤ 0.05) ∧
    K.Bd (0.01*p) (X.tail (b.freq t (eta k))) := /-impl-/ by
  obtain ⟨_, hk, hb⟩ := Parcel.band_bounds hk
  constructor
  · evt [hk]
    rw [Birth.freq_apply, Birth.scale_zero, Birth.L, inv_mul_eq_div, ← neg_div,
      div_div_div_cancel_right₀ (b.d_positive t).ne']
    exact hk
  · refine Scale.Bd.of_dom (Dom.pi fun i => ?_)
    change K.g.Dom (b.freq t (eta k) i.succ) _
    simp only [Birth.freq_apply]
    have e : Ev (‖eta k i.succ‖ ≤ ‖eta k‖) := Ev.all (norm_le_pi_norm _ _)
    dust [e, hb, (ht.scale_tail i).1]

theorem Air.near_freq (ht : Air b t) (_hp : Shape b.parcel)
    {k : ℋ Net.Key} (hk : Ev (k ∈ b.parcel.band)) :
    NearFreq b t (b.freq t (Net.eta k)) := /-impl-/ by
  obtain ⟨e, h⟩ := ht.band_freq hk
  refine ⟨?_, by dust [h]⟩
  evt [e]
  constructor <;> linarith [abs_le.mp e]

theorem Roll.pt (hf : Roll b.parcel f t fastT A) (ht : Air b t) (hp : Shape b.parcel) (i : Fin 4) :
    Roll b.parcel (b.pt i f) t fastT (A * b.L t) := /-impl-/ by
  cases i using Fin.cases with
  | zero => exact (hf.pt_zero hp).mono (by dust [fastT_mag, ht.L_lo hp])
  | succ i =>
    refine (hf.pt_succ hp i).mono ?_
    unfold Birth.L
    dust [ht.scale_low i, ht.2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
