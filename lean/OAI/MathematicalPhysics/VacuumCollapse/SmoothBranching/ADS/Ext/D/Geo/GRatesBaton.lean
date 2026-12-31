module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket

/-!
# Meridian staff proof

We pass the frame through the Jacobian. Some details are regularity in raw
pocket coordinates (without clipping out subbands), and how deck, rotations,
and reversal act on the basis changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

noncomputable section
section
namespace Mer

open ZoomCalc T.Glide Matrix Filter
variable [Zoom]
variable {b : Ann K} {u : KV 4} {w : ℝ} (h : b.Regular w)

local notation "R" => reversal

/-! ## The pocket map and its Cartesian chart -/

private abbrev D (b : Ann K) : Mat K := diagonal b.pocketDiag

private theorem affine (b : Ann K) :
    b.pocket = fun q => D b *ᵥ q + ![0,0,b.pdag,0] := by
  ext q i
  rw [Pi.add_apply, mulVec_diagonal]
  fin_cases i <;> simp [Ann.pocket, Ann.pocketDiag, Ann.atDepth] <;> ring

include h

private theorem red : 1.5 ≤ b.red ∧ b.red ≤ 2 := by
  have e : b.red ^ 2 = 3 := by rw [h.red, K.sq_sqrt (by norm_num)]
  constructor <;> nlinarith only [e, h.red_pos]

private theorem diag_price : Price (-w) (D b) := by
  have e : |b.pocketUnit * b.red| ≤ |b.a⁻¹| := by
    rw [abs_of_pos (mul_pos h.pocketUnit_pos h.red_pos), abs_of_pos (inv_pos.mpr h.a.pos),
      Spine.pocketUnit, div_eq_mul_inv, mul_right_comm]
    exact mul_le_of_le_one_left (inv_pos.mpr h.a.pos).le
      (by nlinarith only [h.len.pos, h.len_small, (red h).2])
  have each : Price (-w) b.pocketDiag := by
    intro i; fin_cases i
    · exact h.a.inv.of_abs_le e
    · exact h.a.inv.of_abs_le (le_trans
        (by
          change |b.pocketUnit / 3| ≤ _
          rw [abs_of_pos (div_pos h.pocketUnit_pos (by norm_num)),
            abs_of_pos (mul_pos h.pocketUnit_pos h.red_pos)]
          nlinarith only [h.pocketUnit_pos, (red h).1])
        e)
    · exact h.a.inv
    · exact h.a.inv
  intro i j
  by_cases e' : i = j
  · rw [e', D, diagonal_apply_eq]
    exact each j
  · rw [D, diagonal_apply_ne _ e']
    exact .zero

private theorem pocket_rate [ArcTheory] {S} :
    ShiftRate w S b.pocket := by
  rw [affine]
  apply ShiftRate.add _ (.const _)
  exact ((ShiftRate.id le_rfl).const_mulVec (diag_price h) h.width).mono (zero_add w).le

public theorem rate [ArcTheory] :
    ShiftRate (w+w) b.pocketBand b.pocketChart :=
  h.chart_reg.comp (pocket_rate h) (fun _ => id) h.width

private theorem near [ArcTheory] (hu : u ∈ b.pocketBand) : b.pocketBand ∈ nhdsZ u := by
  change |b.pocket u 2 - b.p₀| < b.wide at hu
  obtain ⟨p,hp⟩ := exists_low (sub_pos.mpr hu).ne'
  have c := ((pocket_rate h).atZ (Set.mem_univ u)).contAtZ
  filter_upwards [mem_nhdsZ.mpr (c p)] with v hv
  change High p (b.pocket v - b.pocket u) at hv
  have k := (hv.apply 2).abs_lt hp
  rw [Pi.sub_apply, abs_of_pos (sub_pos.mpr hu)] at k
  exact lt_of_le_of_lt (abs_sub_le (b.pocket v 2) _ b.p₀) (lt_sub_iff_add_lt.mp k)

private theorem adapted [ArcTheory] [TransferTheory] [FilterTheory] {S} (hw : WideZ S)
    (hu : S ⊆ b.pocketBand) :
    Adapted (5*w) S (N b) :=
  .smul (.const _) ((((rate h).toAdapted.restrict hu).jac hw).mono (by linarith only [h.width]))

private theorem jac_dif [ArcTheory] (hu : u ∈ b.pocketBand) (v) :
    difZ b.pocketChart u v = T.Glide.jac b.pocketChart u *ᵥ v := by
  have c := (rate h).atZ hu
  suffices c.difZLinear = mulVecLin (T.Glide.jac b.pocketChart u) from DFunLike.congr_fun this v
  ext i j
  simp only [LinearMap.comp_apply, LinearMap.single_apply, mulVecLin_apply, mulVec_single_one]
  exact (c.difZ_apply _ _).symm

/-! ## Differentiating symmetries -/

private theorem curve [ArcTheory] {f g : KV 4 → KV 4} {v r s}
    (hm : f u ∈ b.pocketBand) (hf : HasDifZ f u v r) (hg : HasDifZ g u v s)
    (e : (fun q => b.pocketChart (f q)) =ᶠ[nhdsZ u] g) :
    N b (f u) *ᵥ r = b.pocketUnit⁻¹ • s := by
  have e' := (hf.comp ((rate h).atZ hm)).difZ.symm.trans (hg.congr e.symm).difZ
  rw [N, smul_mulVec, ← jac_dif h hm, e']

private theorem equivariance [ArcTheory] (hu : u ∈ b.pocketBand)
    {f : KV 4 → KV 4} {A : Mat K} (hf : ∀ v, HasDifZ f u v (A *ᵥ v))
    (hm : f u ∈ b.pocketBand) (B : Mat K) (t : KV 4)
    (e : ∀ q ∈ b.pocketBand, b.pocketChart (f q) = (B *ᵥ b.pocketChart q) + t) :
    N b (f u) * A = B * N b u := by
  suffices ∀ v, N b (f u) *ᵥ A *ᵥ v = B *ᵥ N b u *ᵥ v by
    ext i j
    have p := this (Pi.single j 1)
    simp only [mulVec_single_one] at p
    exact congrFun p i
  intro v
  have d := ((((rate h).atZ hu).hasDifZ v).linear B.mulVecLin).add (.const t)
  rw [curve h hm (hf v) d ((near h hu).mono e)]
  rw [add_zero, mulVecLin_apply, jac_dif h hu, N, smul_mulVec, mulVec_smul]

private theorem translate [ArcTheory] (hu : u ∈ b.pocketBand) (r : KV 4)
    (hm : u + r ∈ b.pocketBand) (B : Mat K) (t : KV 4)
    (e : ∀ q ∈ b.pocketBand, b.pocketChart (q + r) = (B *ᵥ b.pocketChart q) + t) :
    N b (u + r) = B * N b u :=
  (mul_one _).symm.trans
    (equivariance h hu (f := fun q => q + r)
      (fun _ => by
        rw [one_mulVec]
        exact (HasDifZ.id.add (.const _)).congr_value (add_zero _)) hm B t e)

private theorem deck [ArcTheory] (hu : u ∈ b.pocketBand) {u'} (hu' : u' ∈ b.pocketBand)
    (e : b.pocketChart u = b.pocketChart u') : N b u = N b u' := by
  let r := u' - u
  have er : u + r = u' := add_sub_cancel _ _
  have d := (h.chart_eq (q := b.pocket u') hu' (r := b.pocket u) hu).mp e.symm
  symm; rw [← er, translate h hu r (er.symm ▸ hu') 1 0 _, one_mul]
  intro q hq
  rw [one_mulVec, add_zero]
  have dk : Deck (b.pocket (q + r) - b.pocket q) := by
    rw [show b.pocket (q + r) - b.pocket q = b.pocket u' - b.pocket u from by
      rw [← er, affine]
      simp only [mulVec_add]
      abel]
    exact d
  refine (h.chart_eq ?_ (r := b.pocket q) hq).mpr dk
  change b.Wide _
  rw [sub_eq_zero.mp dk.2.2.1]
  exact hq

section
omit h

private theorem shift (t p) : AxK.shiftT t p = p + Pi.single 0 t := by
  ext i
  rw [Pi.add_apply, Pi.single_apply]
  fin_cases i
  · rfl
  all_goals
    rw [ite_eq_right (by decide), add_zero]
    rfl

private theorem rot (z p) : AxK.rot z p = AxK.rotM z *ᵥ p := by
  ext i
  unfold mulVec dotProduct
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp [AxK.rot, AxK.rotM, sub_eq_add_neg]

private theorem rot_zero (p) : AxK.rot 0 p = p := by
  unfold AxK.rot
  rw [K.sin_zero, K.cos_zero, one_mul, zero_mul, zero_mul, one_mul, sub_zero, zero_add]
  ext i
  fin_cases i <;> rfl

private theorem rev (p) : AxK.rev p = AxK.revM *ᵥ p := by
  ext i
  rw [AxK.revM, mulVec_diagonal]
  fin_cases i <;> simp [AxK.rev]

private theorem flip_eq : T.Glide.flip = reversal.mulVec := by
  ext p i
  rw [reversal, mulVec_diagonal]
  fin_cases i <;> simp [T.Glide.flip]

private theorem rr : R * R = 1 := by
  rw [reversal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  fin_cases i <;> simp

end

private theorem slide_chart (hu : u ∈ b.pocketBand) (t z) :
    b.pocketChart (slide t z u) =
      AxK.rot (z * b.pocketUnit / 3) (b.pocketChart u) +
        Pi.single 0 (t * b.pocketUnit * b.red) := by
  have e : b.pocket (slide t z u) =
      slide (t * b.pocketUnit * b.red) (z * b.pocketUnit / 3) (b.pocket u) := by
    ext i
    fin_cases i <;> simp [slide, Ann.pocket, add_mul, add_div]
  change b.chart (b.pocket _) = _
  rw [e, h.chart_slide (q := b.pocket u) hu, shift]
  rfl

private theorem slide_N [ArcTheory] (hu : u ∈ b.pocketBand) (t z) :
    N b (slide t z u) = AxK.rotM (z * b.pocketUnit / 3) * N b u := by
  have hm : slide t z u ∈ b.pocketBand := by
    change b.Wide (b.atDepth (u 2 + 0))
    rwa [add_zero]
  exact translate h hu _ hm _ _ fun q hq => (rot _ (b.pocketChart q)) ▸ slide_chart h hq t z

private theorem flip_N [ArcTheory] (hu : u ∈ b.pocketBand) :
    N b (T.Glide.flip u) = AxK.revM * N b u * R := by
  have hf : ∀ v, HasDifZ T.Glide.flip u v (R *ᵥ v) := by
    rw [flip_eq]
    exact fun _ => HasDifZ.id.linear reversal.mulVecLin
  have hm : T.Glide.flip u ∈ b.pocketBand := hu
  rw [← equivariance h hu hf hm AxK.revM 0, mul_assoc, rr, mul_one]
  intro q hq
  rw [h.pocket_flip hq, rev, add_zero]

omit h in
private theorem single (x y : K) :
    x • (Pi.single 0 y : KV 4) = Pi.single 0 (x * y) := by
  ext i; simp [Pi.single_apply]

private theorem time [ArcTheory] (hu : u ∈ b.pocketBand) :
    (N b u).col 0 = Pi.single 0 b.red := by
  let v : KV 4 := Pi.single 0 (b.pocketUnit * b.red)
  have p : HasDifZ b.pocketChart u (Pi.single 0 1) v := by
    apply (HasDifZ.id (x := b.pocketChart u) (v := v)).congr_line
    apply Eventually.of_forall
    intro t
    have e := slide_chart h hu t 0
    rw [zero_mul, zero_div, rot_zero, mul_assoc] at e
    rw [single, single, mul_one, ← e]
    congr 1; unfold slide
    congr 1; ext i; fin_cases i <;> simp
  rw [← mulVec_single_one, N, smul_mulVec, ← jac_dif h hu, p.difZ, single,
    inv_mul_cancel_left₀ h.pocketUnit_pos.ne']

private theorem depth [ArcTheory] (hu : u ∈ b.pocketBand) (v) :
    difZ b.level (b.pocketChart u) (N b u *ᵥ v) = b.pocketUnit⁻¹ * v 2 := by
  have cl : HolAt b.level (b.pocketChart u) :=
    .mul (.const _) ((h.pitch_reg.atZ (h.toCharted.into (q := b.pocket u) hu)).sub (.const _))
  rw [N, smul_mulVec, ← jac_dif h hu, cl.difZ_dir_smul, ← cl.difZ_comp ((rate h).atZ hu)]
  refine congrArg (b.pocketUnit⁻¹ * ·) ?_
  refine ((HasDifZ.id.apply 2).congr ((near h hu).mono fun q hq => ?_)).difZ
  change q 2 = b.x (b.pitch (b.chart (b.pocket q)))
  symm
  rw [h.pitch_chart (q := b.pocket q) hq]
  exact b.x_atDepth h.a.pos.ne' _

private theorem bars [ArcTheory] [PocketTheory] (hu : u ∈ b.pocketBand) :
    Bars b u where
  basis := by
    rw [N, transpose_smul, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_smul, h.pocket_pull hu, ← pow_two, inv_pow]
    rfl
  price := by
    intro i j
    have ps : Price 0 (2 : K) := Price.ofNat 2
    exact ps.of_abs_le (by
      rw [abs_of_pos (by norm_num : (0:K)<2)]
      rw [N, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h.pocketUnit_pos),
        inv_mul_le_iff₀ h.pocketUnit_pos, mul_comm]
      exact h.pocket_jac hu i j)
  time := by
    change b.pocketUnit⁻¹ • T.Glide.jac b.pocketChart u 0 = _
    rw [h.pocket_time hu, single, inv_mul_cancel_left₀ h.pocketUnit_pos.ne']
  col_time := time h hu
  deck := deck h hu
  slide := slide_N h hu
  flip := flip_N h hu
  depth := depth h hu

/-! ## Reversal through Gram-Schmidt -/

section
omit h
open Meridian

private abbrev r : KV 4 := ![-1,-1,1,-1]

variable {g g' : Mat K} (hg : g' = R * g * R)
include hg

private theorem reversed (neg) :
    R * frame g' neg = frame g neg * signs := by
  have axis_flip (i) : R *ᵥ Pi.single i 1 = r i • Pi.single i 1 := by
    ext j
    rw [reversal, mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split
    · subst j; rfl
    · rw [mul_zero, mul_zero]

  have rr_dot (v w) : v ⬝ᵥ w = (R *ᵥ v) ⬝ᵥ (R *ᵥ w) := by
    have tr : Rᵀ = R := by simp [reversal]
    rw [dotProduct_mulVec, ← mulVec_transpose, tr, mulVec_mulVec, rr, one_mulVec]

  have rr_pair (v) :
      Meridian.pair g' v v = Meridian.pair g (R *ᵥ v) (R *ᵥ v) := by
    unfold Meridian.pair
    rw [hg, rr_dot v, mulVec_mulVec, ← mul_assoc, ← mul_assoc, rr, one_mul,
      mulVec_mulVec]

  -- Subtractions along a Gram-Schmidt axis v that reverses sign.
  have project (i) {v v'} (e : R *ᵥ v' = -v) :
      R *ᵥ ((g' *ᵥ v') i • v') = r i • (g *ᵥ v) i • v := by
    rw [mulVec_smul, hg, ← mulVec_mulVec, e, mulVec_neg, ← mulVec_mulVec, Pi.neg_apply,
      neg_smul_neg, reversal, mulVec_diagonal, mul_smul]

  have rz : R *ᵥ ez g' = -ez g := by
    have p : g' 1 1 = g 1 1 := by
      rw [hg, reversal, mul_diagonal, diagonal_mul]
      change -(1 : K) * g 1 1 * -1 = _
      ring
    rw [ez, mulVec_smul, axis_flip, p, show r 1 = -1 from rfl, neg_one_smul, smul_neg]
    rfl

  have strip_z (i) : R *ᵥ stripZ g' i = r i • stripZ g i := by
    unfold stripZ projZ
    rw [mulVec_sub, axis_flip, project i rz, smul_sub]

  have r0 : R *ᵥ stripZ g' 0 = -stripZ g 0 := by
    rw [strip_z, show r 0 = -1 from rfl, neg_one_smul]

  have pair_neg (g : Mat K) (v) :
      Meridian.pair g (-v) (-v) = Meridian.pair g v v := by
    simp [Meridian.pair, mulVec_neg]

  have nt : normT g' = normT g := by
    unfold normT
    rw [rr_pair, r0, pair_neg]

  have rt : R *ᵥ et g' = -et g := by
    unfold et
    rw [mulVec_smul, nt, r0, smul_neg]

  have strip_t (i) : R *ᵥ stripTZ g' i = r i • stripTZ g i := by
    unfold stripTZ
    rw [mulVec_add, strip_z, project i rt, smul_add]

  have ry : R *ᵥ ey g' = -ey g := by
    unfold ey Meridian.unit
    rw [mulVec_smul, rr_pair, strip_t, show r 3 = -1 from rfl, neg_one_smul,
      pair_neg, smul_neg]

  have rx : R *ᵥ ex g' = ex g := by
    unfold ex Meridian.unit
    rw [mulVec_smul, rr_pair, mulVec_sub, strip_t, project _ ry,
      show r 2 = 1 from rfl, one_smul, one_smul]

  have rf (neg) : R *ᵥ forward g' neg 0 = -forward g neg 0 := by
    unfold forward yaw Meridian.time
    simp only [zero_mul, zero_smul, sub_zero, nt, mulVec_add, mulVec_smul, ry, rt,
      smul_neg, neg_add]

  have rc (neg) : R *ᵥ counter g' neg = -counter g neg := by
    unfold counter
    rw [mulVec_smul, rf, smul_neg, nt]

  ext i j
  rw [signs, mul_diagonal]
  fin_cases j <;> simp
  · exact congrFun (rf neg) i
  · exact congrFun (rc neg) i
  · exact congrFun rz i
  · exact congrFun rx i

end

/-! ## Passing frames -/

open Meridian

private theorem close (hu : u ∈ b.pocketBand) : Close (b.gPocket u) where
  symm := h.pocket_symm hu
  bound i j := by
    rw [show mink = keta 4 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    exact le_trans (h.close hu i j) (by norm_num)

private theorem time_staff (neg) (f : IsFrame (b.gPocket u) neg) (p : Bars b u) :
    1 ≤ mer b u neg 0 0 := by
  have q := (abs_le.mp (f.bound 0 0)).1
  rw [show stdFrame neg 0 0 = (1 : K) from rfl] at q
  change 1 ≤ N b u 0 ⬝ᵥ (frame (b.gPocket u) neg).col 0
  rw [p.time, single_dotProduct]
  change 1 ≤ b.red * frame (b.gPocket u) neg 0 0
  nlinarith only [q, (red h).1]

private theorem axis_staff (neg) (hu : u ∈ b.pocketBand) :
    (mer b u neg).col 2 = ((3 * K.sqrt (b.gPocket u 1 1))⁻¹) • AxK.axis (b.pocketChart u) := by
  change N b u *ᵥ (frame (b.gPocket u) neg).col 2 = _
  rw [frame_axial, mulVec_smul, mulVec_single_one]
  ext i
  change (K.sqrt _)⁻¹ * (_ * T.Glide.jac _ _ i _) = _ * _
  rw [h.pocket_axis hu, ← mul_assoc _ (_ / 3), div_eq_mul_inv,
    inv_mul_cancel_left₀ h.pocketUnit_pos.ne', _root_.mul_inv_rev, mul_assoc]

omit h in
private theorem gram_price : Price 0 (nullGram : Mat K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first
  | exact Price.zero
  | exact Price.one
  | exact (Price.one (A:=K)).neg

omit h in
private theorem gram_sq {g : Mat K} {neg} (f : IsFrame g neg) :
    (nullGram : Mat K) * nullGram = 1 := by
  have e := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.det)
  rw [f.inv, mul_assoc nullGram, mul_assoc nullGram, f.basis] at e
  exact e

private theorem staff [ArcTheory] [PocketTheory] [MeridianTheory]
    (hu : u ∈ b.pocketBand) (neg) : Staff b u neg := by
  have p := bars h hu
  have f := MeridianTheory.isFrame (close h hu) neg
  let F := mer b u neg
  let g := b.gCart (b.pocketChart u)
  have basis : Fᵀ * g * F = nullGram := by
    change (N b u * _)ᵀ * b.gCart (b.pocketChart u) * (N b u * _) = _
    rw [transpose_mul, mul_assoc _ (N b u)ᵀ, ← mul_assoc _ (N b u), mul_assoc _ _ (N b u), p.basis,
      f.basis]
  have e : (nullGram * Fᵀ * g) * F = 1 := by
    rw [mul_assoc nullGram, mul_assoc nullGram, basis, gram_sq f]
  have price : Price 0 F := (p.price.matMul f.price).mono (zero_add _).ge
  exact
    { basis := basis
      g_inv := by
        refine inv_eq_left_inv ?_
        rw [mul_assoc F, mul_assoc F]
        exact _root_.mul_eq_one_comm.mp e
      det := fun he => by
        have q := congrArg det e
        rw [det_mul, show F.det = 0 from he, mul_zero, det_one] at q
        exact zero_ne_one q
      price := price
      price_inv := fun hg => by
        have pt : Price 0 Fᵀ := fun i j => price j i
        change Price 0 F⁻¹
        rw [inv_eq_left_inv e]
        simpa only [zero_add] using (gram_price.matMul pt).matMul hg
      time := time_staff h neg f p
      axis := axis_staff h neg hu
      depth := (p.depth ((frame (b.gPocket u) neg).col 0)).trans
        (mul_eq_zero_of_right _ (f.tangent 0 (by decide)))
      deck := fun {u'} hu' he => by
        have gg : b.gPocket u = b.gPocket u' := by
          rw [← p.basis, he, p.deck hu' he, (bars h hu').basis]
        rw [mer, mer, gg]
        exact congrArg (· * _) (p.deck hu' he)
      slide := fun t z => by
        change N b (slide t z u) * _ = _
        rw [p.slide, h.pocket_slide hu, mul_assoc]
        rfl
      flip := by
        change N b (T.Glide.flip u) * _ = _
        rw [flip_N h hu, mul_assoc _ R, reversed (h.pocket_flip_metric hu), mul_assoc,
          ← mul_assoc (N b u), ← mul_assoc]
        rfl }

private theorem line [ArcTheory] [PocketTheory] [MeridianTheory]
    [TransferTheory] [FilterTheory] : Line b w := by
  have holN (u) (hu : u ∈ b.pocketBand) : Hol (N b) (disc (5*w) u) := by
    obtain ⟨p,hp⟩ := mem_nhdsZ.mp (near h hu)
    exact (adapted h (.disc p u) hp).hol u mem_disc_self
  exact
    { staff := staff h
      hol := fun {u} hu neg _ ha hd =>
        ((holN u hu).mono (Set.inter_subset_left.trans
          (disc_anti (by linarith only [h.width]))) ha hd).mul
          (MeridianTheory.arc_frame
            ((h.pocket_reg.hol u hu).mono (Set.inter_subset_left.trans
              (disc_anti (by linarith only [h.width]))) ha hd)
            (fun _ ht => close h (hd ht).2) neg)
      lifts := fun hw hm neg => by
        apply (adapted h hw hm).lifts.matMul
          (q := fun u => frame (b.gPocket u) neg)
        obtain ⟨g,hg⟩ := h.pocket_reg.lifts
        exact ⟨fun u => frame (g u) neg, fun _ hu _ hr =>
          MeridianTheory.reads_frame (hg (hm hu) hr) (close h (hm hu)) neg⟩
      bars := bars h
      hol_N := holN _
      lifts_N := fun hw hm => (adapted h hw hm).lifts }

end Mer
end

section

open ZoomCalc T.Glide

public theorem staffTheory [ArcTheory] [PocketTheory] [MeridianTheory]
    [TransferTheory] [FilterTheory] : StaffTheory where
  line h := Mer.line h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.staffTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
