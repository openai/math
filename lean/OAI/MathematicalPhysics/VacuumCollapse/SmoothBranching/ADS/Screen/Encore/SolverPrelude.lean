module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SolverRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band.SweepStand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Prelude for matching

ADS qscreen. Starting at the regular solution, we will add a mass
mode (outer field) and an inner correction for the pilot. The mass
mode also tells us how to adjust the inner lapse.

Here is the matching calculation behind this. If `A` is the pilot
deviation from flat and `P` the mass monopole, then the correction
is `A` at the adjusted lapse minus `P` at the original lapse (both
in the rotating coframe). It vanishes to second order on the outer
band; on the inner band we get the adjusted-lapse pilot up to second
order, by the expansion of the mass mode and the central behavior
of the original filling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow

open Kiosk

variable {X Rx : Type} [Reps X Rx]

open Tip Outer

/-! ## Pilot and monopole -/

def excess (q : Pilot) : Inn := q.g - level

def tile (v : KV 4) := Matrix.vecMulVec v v

def pole (m : K) (y : KV 4) : Ten :=
  (2 * m * (srad y)⁻¹) • (tile dt + tile (dr y))

theorem tile_symm (v) : (tile v).IsSymm := by
  rw [tile, Matrix.IsSymm]
  ext i j; exact mul_comm (v j) (v i)

theorem tile_price {v} (h : Price 0 v) : Price 0 (tile v) :=
  fun i j => by change Price 0 (v i * v j); zprice [h]

theorem tile_smul (a : K) (v) : tile (a • v) = a ^ 2 • tile v := by
  ext i j
  simp only [tile, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tile_wrap (A v) : wrap A (tile v) = tile (Aᵀ *ᵥ v) := by
  rw [wrap_apply, tile, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
  rfl

variable [AxK.Theory]

theorem tile_mirror (v) : mirror (tile v) = tile (parity v) := by
  rw [mirror, tile_wrap, ←parityM_eq, transpose_parityM, parityM_mulVec]

theorem pole_signature (m y) : Signature (pole m) y := by
  rw [Signature.iff, even_iff]
  refine ⟨((tile_symm _).add (tile_symm _)).smul _, ?_⟩
  have d : parity dt = dt := by
    ext i; fin_cases i <;> first | rfl | exact neg_zero
  rw [pole, pole, Band.srad_parity, dr_parity, map_smul, map_add, tile_mirror, tile_mirror, d]

theorem level_signature (y) : Signature level y := by
  have h : (keta 4) = -parityM := by simp [parityM]
  rw [Signature.iff, EvenAt, level, level, h, mul_neg, neg_mul, parityM_mul_self, one_mul]
  exact ⟨by rw [Matrix.IsSymm, Matrix.transpose_neg, transpose_parityM], rfl⟩

theorem pole_price {m y r} (hm : Price 0 m) (hr : Price r (srad y)⁻¹) :
    Price r (pole m y) := by
  unfold pole
  zprice [hm, hr, tile_price Band.price_dt, tile_price (price_dr y)]

section
variable [EarTheory] {p : ℝ}

theorem note_dr (hp : 0 ≤ p) (i : Fin 4) :
    Note p 0 (fun y => dr y i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Note.zero
  · simpa using! (Note.rad hp (-1)).smul (Note.coord j)

theorem note_tile (hp : 0 ≤ p) : Note p 0 (fun y => tile (dr y)) := by
  exact Note.matrix fun i j => (note_dr hp i).smul (note_dr hp j)

theorem note_pole (hp : 0 ≤ p) (m) : Note p (-1) (pole m) := by
  simpa only [zpow_neg, zpow_one] using! ((Note.const (2 * m)).smul (Note.rad hp (-1))).smul
    ((Note.const (tile dt)).add (note_tile hp))

end

variable [ArcTheory] [EarTheory] [HearTheory] [HearMatchTheory] [BridgeTheory]
  [Neck.NeckTheory] [Neck.ExpansionTheory] [FixTheory] [SongTheory] [BellTheory]
namespace Room
variable (R : Room X)

theorem fixed_root {f : Inn}
    (h : ∀ p, Tuned R.w p R.T → Ear R.w p R.T (-1) f)
    (a : ∀ y ∈ extAF R.w, Price 0 (f y))
    (b : ∀ y ∈ extAF R.w, Hol (fun φ => f (rot φ y)) (disc 0 0)) :
    R.Root 0 (fun _ _ => f) where
  ear _ hx _ := (h _ (R.tuned hx)).up (R.tuned hx) (by decide)
  bell y hy := ⟨Rings.const (a y hy), fun _ => rfl⟩
  yaw _ hx _ y hy := (b y hy).mono (fun _ g => High.mono g (R.tuned hx).nonneg)
  joint := (h _ R.wide).reg.lifts.comp LiftsOn.id.snd.snd (fun _ g => g.2.2)

theorem pole_root : R.Root 0 (fun _ _ => pole R.q.mass) := by
  refine R.fixed_root (fun _ u => (note_pole u.nonneg _).ear u) ?_ ?_
  · intro y hy
    exact pole_price R.mass (by kgrow [Job.radius_large R.wide.nonneg hy])
  intro y hy φ a b
  have r : 0 < srad y := one_pos.trans_le (Job.radius_large R.wide.nonneg hy)
  exact (note_pole (le_refl 0) _).hol y r (rot_arc le_rfl a b y)
    (fun _ hz => rot_in r le_rfl (b hz))

theorem ok : SS.Okay R.q R.w := ⟨R.worthy.toGood, R.width.ge⟩

theorem excess_root [SS.EarOpsTheory] [SS.ToolsTheory] :
    R.Root 0 (fun _ _ => excess R.q) := by
  refine R.fixed_root (fun _ u =>
    (SS.EarOpsTheory.ops R.ok u.nonneg u.le u.one_le).metric) ?_ ?_
  · intro y hy
    have h := (boundAF_iff (k := -1) (q := 0) (f := excess R.q) R.wide.nonneg)
    norm_num at h
    have g := h.mp (fun z hz s e n hn => R.ok.facts.g_flat z hz s e n (by omega)) y hy
    have r := Job.radius_large R.wide.nonneg hy
    zprice [g, (one_pos.trans_le r).ne', show Price 0 (srad y)⁻¹ by kgrow [r]]
  intro y hy φ a b
  have h := R.worthy.toric y (R.width ▸ hy)
  simp only [excess, Pi.sub_apply, level, h.axial]
  have g := hol_rotM 0 a b
  exact ((g.mul (.const _)).mul
    (g.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap)).sub (.const _)

theorem excess_signature {y} (hy : 3 ≤ srad y) : Signature (excess R.q) y :=
  (Signature.iff.mpr ⟨R.worthy.symm y (.inl hy), R.worthy.even y (.inl hy)⟩).sub (level_signature y)

theorem spin_price (y) : Price 0 (spinTerm (sdir y)) := by
  have p : Price 0 (axis (dr y)) := by
    rw [axis_eq]
    apply price_hand
    exact fun i => (price_dr y) i.succ
  intro i j
  change Price 0 ((-2 : K) * (dt i * axis (dr y) j + axis (dr y) i * dt j))
  zprice [Band.price_dt, p]

theorem tail {y} {v : ℝ} (hy : 3 ≤ srad y)
    (hr : Price v (srad y)⁻¹) (hv : 0 < v) :
    Price (2 * v) (excess R.q y - pole R.q.mass y) := by
  obtain ⟨e, -, p, h⟩ := R.worthy.tail
  let z := (srad y)⁻¹
  let n := sdir y
  have hn : n ⬝ᵥ n = 1 := by
    have d : 0 < srad y := by linarith only [hy]
    have a : (ktx 0 n) ⬝ᵥ (ktx 0 n) = 1 := dr_dot_self d
    rw [dotProduct, Fin.sum_univ_succ, HearWork.temporal, zero_mul, zero_add] at a
    simpa only [ktx, Fin.cons_succ] using! a
  have pe := (p (z, n) ⟨hr.high hv, show High 0 (n ⬝ᵥ n - 1) by rw [hn]; zprice []⟩).2
  let u := 2 * R.q.mass * z
  have pu : Price v u := by unfold u z; zprice [R.mass, hr]
  have d : Price (2 * v) (u / (1 - u) - u) := by
    have b : ExactPrice 0 (1 - u) := by zprice [pu, hv]
    rw [div_sub' b.ne_zero]
    ring_nf
    zprice [pu, b]

  have k : excess R.q y - pole R.q.mass y =
      (u / (1 - u) - u) • tile (dr y) +
      (z ^ 2 * R.q.spin) • spinTerm n + z ^ 3 • e (z, n) := by
    change R.q.g y - keta 4 - u • (tile dt + tile (dr y)) = _
    rw [h y (.inl hy) (hr.high hv)]
    change keta 4 + u • tile dt + (u / (1 - u)) • tile (dr y) +
      (z ^ 2 * R.q.spin) • spinTerm n + z ^ 3 • e (z, n) - _ - _ = _
    rw [smul_add, sub_smul]
    abel
  rw [k]
  have pz : Price v z := hr
  have pn : Price 0 (spinTerm n) := spin_price y
  zprice [d, pz, hv, pn, pe, R.worthy.spin, tile_price (price_dr y)]

end Room

/-! ## Matched correction -/

abbrev spring : ℝ := 12.125

theorem mild : Heat spring := by unfold Heat spring; constructor <;> norm_num

namespace Booth

def low (B : Booth) : Baton := { B.b with lapse := fun _ => lapse B.G }

def stop (B : Booth) (y : KV 4) : Ten :=
  wrap (B.b.coframe y) (excess B.N.q y) -
  wrap (B.low.coframe y) (pole B.N.q.mass y)

def stitch (B : Booth) : LabTen :=
  lower B.s spring B.b.Q (fun _ x => B.stop (toCabin ftn B.b.Q x))

end Booth

theorem signature_wrap (b : Baton) {f : Inn} {y} (h : Signature f y) :
    Signature (fun z => wrap (b.coframe z) (f z)) y := by
  rw [Signature.iff, even_iff] at *
  exact ⟨wrap_symm _ h.1, h.2.symm ▸ wrap_coframe_parity b y (f y)⟩

namespace Room

variable (R : Room X) {x : X}

def low (x : X) : Baton := (R.booth x).low
def stop (x : X) := (R.booth x).stop
def track : X → LabTen := fun x _ y => R.stop x (toCabin ftn (R.Q x) y)
def stitch (x : X) : LabTen := (R.booth x).stitch

theorem warm : R.Valid spring := R.scope mild

theorem stop_signature (x) {y} (hy : 3 ≤ srad y) : Signature (R.stop x) y :=
  (signature_wrap (R.b x) (R.excess_signature hy)).sub
    (signature_wrap (R.low x) (pole_signature R.q.mass y))

theorem track_signature (hx : x ∈ R.F.dom) (θ) {y} (hy : y ∈ fieldSet ftn) :
    Signature (R.track x θ) y := by
  intro u
  change u.tensor (R.stop x (toCabin ftn (R.range x).Q y)) =
    R.stop x (toCabin ftn (R.range x).Q (u.act y))
  rw [(R.seat hx).cabin_act]
  exact R.stop_signature x ((R.seat hx).back_screen hy.2.1) u

theorem regular_lapse : R.Item 0 (fun x => lapse (R.G x)) := by
  have h := R.ref.lapse
  refine ⟨?_, fun r => sub_left_inj.mp (h.agree r)⟩
  have g := h.item.mono R.rich_pos.le
  have f : R.F.Item 0 (fun x => lapse (R.G x) - 1 + 1) :=
    ⟨fun x hx => (g.price x hx).add .one, g.lifts.add (.const _),
      fun k => (g.arc k).add (.const _)⟩
  simpa using f

theorem low_bell : R.Bell 0 (fun x => (R.low x).lapse) :=
  ⟨Rings.item R.regular_lapse.item, fun r => funext fun _ => R.regular_lapse.agree r⟩

theorem lyric [SS.EarOpsTheory] [SS.ToolsTheory] :
    R.Lyric ftn spring 0 0 R.stitch := by
  have g := R.warm
  have c := coframe_mantle g (b := R.b) R.bell R.ref.var
  have d := coframe_mantle g (b := R.low) R.low_bell R.ref.var
  refine lower_lyric g (f := R.track) ?_ (fun _ hx θ _ hy => (R.track_signature hx θ hy).symm)
    (fun _ hx θ _ hy => even_iff.mp (R.track_signature hx θ hy).even)
  exact (mantle_wrap g c (R.excess_root.introduce g)).sub
    (mantle_wrap g d (R.pole_root.introduce g)) g full

theorem stitch_lower (x) :
    R.stitch x = lower (R.range x).P.s spring (R.range x).Q (R.track x) := rfl

theorem off : R.Off R.stitch := by
  intro x hx θ y _ hy
  rw [stitch_lower, lower, HearWork.mask_one (wall (R.warm.range x hx) hy)]
  simp

theorem lower_stop (hx : x ∈ R.F.dom) {y} (hy : y ∈ innerBand R.D) :
    fromLab (R.range x) (R.stitch x) y = R.stop x y := by
  rw [stitch_lower, (R.hall mild hx).inner_lower _ hy]
  exact congrArg (R.stop x) ((R.seat hx).ship.cabin_lab y)

theorem coframe (hx : x ∈ R.F.dom) {y} (hy : Price (-life) (srad y)) :
    Price 0 ((R.b x).coframe y) :=
  price_coframe (R.bell.rings.price _ hx _) (R.rate_price hx) hy

theorem low_price (hx : x ∈ R.F.dom) {y} (hy : Price (-life) (srad y)) :
    Price 0 ((R.low x).coframe y) :=
  price_coframe (R.regular_lapse.item.price _ hx) (R.rate_price hx) hy

theorem low_diff (hx : x ∈ R.F.dom) (y) :
    Price life ((R.b x).coframe y - (R.low x).coframe y) := by
  rw [spoke_coframe, spoke_coframe]
  have e : (R.b x).omega = (R.low x).omega := rfl
  rw [e, spokes_lapse]
  apply price_tick
  exact (Price.smul (R.lap x hx _) Band.price_dt).mono (by rw [add_zero])

theorem wrap_diff {A B M : Ten} {v w : ℝ} (a : Price 0 A) (b : Price 0 B)
    (g : Price v (A - B)) (h : Price w M) :
    Price (v + w) (wrap A M - wrap B M) := by
  rw [wrap_apply, wrap_apply, show Aᵀ * M * A - Bᵀ * M * B =
    (A - B)ᵀ * M * A + Bᵀ * M * (A - B) by
      rw [Matrix.transpose_sub, sub_mul, sub_mul, mul_sub]; abel]
  zprice [a, b, g, h]

theorem far_stop (hx : x ∈ R.F.dom) {y} (hy : 3 ≤ srad y)
    (p : Price (-life) (srad y)) (k : Price (life - R.D) (srad y)⁻¹) :
    Price (2 * (life - R.D)) (R.stop x y) := by
  have c := R.coframe hx p
  have f := wrap_price c (R.tail hy k (by price [R.cash]))
  rw [map_sub] at f
  exact f.sub_trans ((wrap_diff c (R.low_price hx p) (R.low_diff hx y)
    (pole_price R.mass k)).mono (by price [R.cash]))

theorem far_stitch [KmanTheory] :
    R.Out (2 * (life - R.D)) R.stitch := by
  intro x hx θ y hy
  have h := R.seat hx
  have p : Price (2 * (life - R.D)) (R.track x θ y) := by
    refine R.far_stop hx (y := toCabin ftn (R.range x).Q y) (h.back_screen (h.out hy).2.1) ?_ ?_
    · rw [h.srad_cabin]; zprice [rho_price hy.1]
    · rw [h.srad_cabin]; zprice [hy.2.2]
  rw [stitch_lower, lower]
  zprice [wrap_price h.ship.cabin_price.2 p, price_kZ y,
    HearWork.mask_price (R.range x).P.s spring y]

end Room

/-! ## Algebra of the coframe -/

theorem vmv (u v w : KV 4) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm (u i) _

theorem axis_radial (y) : axis y ⬝ᵥ dr y = 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  change 0 * _ + (-y 2) * ((srad y)⁻¹ * y 1) + y 1 * ((srad y)⁻¹ * y 2) + 0 * _ = 0
  ring

theorem transpose_spokes (l a y v) :
    (spokes l a y)ᵀ *ᵥ v = v + ((l - 1) * v 0 + a * (axis y ⬝ᵥ v)) • dt := by
  change (1 + Matrix.vecMulVec _ _)ᵀ *ᵥ v = _
  rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_one, Matrix.add_mulVec,
    Matrix.one_mulVec, vmv, add_dotProduct, smul_dotProduct, dt_dotProduct, smul_dotProduct]
  rfl

theorem spacetime (l a y) : (spokes l a y)ᵀ *ᵥ dt = l • dt := by
  rw [transpose_spokes, dt_zero, dotProduct_comm _ dt, dt_dotProduct,
    show axis y 0 = 0 from rfl, mul_zero, add_zero, mul_one, sub_smul, one_smul, add_sub_cancel]

theorem radial (l a y) : (spokes l a y)ᵀ *ᵥ dr y = dr y := by
  simp [transpose_spokes, show dr y 0 = 0 from rfl, axis_radial]

theorem wrap_pole (l a y m) :
    wrap (spokes l a y) (pole m y) =
      (2 * m * (srad y)⁻¹) • (l ^ 2 • tile dt + tile (dr y)) := by
  rw [pole, map_smul, map_add, tile_wrap, tile_wrap, spacetime, radial, tile_smul]

def plane : Ten := keta 4 + tile dt

theorem plane_symm : plane.IsSymm :=
  ((level_signature 0).symm.add (tile_symm dt))

theorem plane_dt : plane *ᵥ dt = 0 := by
  have e : parity dt = dt := by
    ext i; fin_cases i <;> first | rfl | exact neg_zero
  have h : keta 4 = -parityM := by simp [parityM]
  rw [plane, h, Matrix.add_mulVec, Matrix.neg_mulVec, parityM_mulVec, e,
    tile, vmv, dt_dotProduct, dt_zero, one_smul, neg_add_cancel]

theorem plane_spokes (l l' a y) :
    plane * spokes l a y = plane * spokes l' a y := by
  rw [← sub_eq_zero, ← mul_sub, spokes_lapse]
  change plane * Matrix.vecMulVec _ _ = 0
  rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, plane_dt]
  simp

theorem plane_wrap (l l' a y) :
    wrap (spokes l a y) plane = wrap (spokes l' a y) plane := by
  have e := congrArg Matrix.transpose (plane_spokes l l' a y)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, plane_symm.eq] at e
  rw [wrap_apply, wrap_apply, e, mul_assoc, plane_spokes l l', ←mul_assoc]

theorem flat_eq (l a y) :
    wrap (spokes l a y) (keta 4) =
      wrap (spokes 1 a y) plane - l ^ 2 • tile dt := by
  rw [← plane_wrap l 1, plane, map_add, tile_wrap, spacetime, tile_smul, add_sub_cancel_right]

theorem flat_change (l l' a y) :
    wrap (spokes l a y) (keta 4) =
      wrap (spokes l' a y) (keta 4) - (l ^ 2 - l' ^ 2) • tile dt := by
  rw [flat_eq, flat_eq, sub_smul]
  abel

theorem cross_turn {Q : KMat 3 3} (h : Qᵀ * Q = 1) (d : Q.det = 1) (v w) :
    (Q *ᵥ v) ⨯₃ (Q *ᵥ w) = Q *ᵥ (v ⨯₃ w) := by
  have tr (z) : z ⬝ᵥ ((Q *ᵥ v) ⨯₃ (Q *ᵥ w)) = z ⬝ᵥ Q *ᵥ (v ⨯₃ w) := by
    have e : Matrix.of ![z ᵥ* Q, v, w] * Qᵀ = Matrix.of ![z, Q *ᵥ v, Q *ᵥ w] := by
      have u : (z ᵥ* Q) ᵥ* Qᵀ = z := by
        rw [Matrix.vecMul_vecMul, mul_eq_one_comm.mp h, Matrix.vecMul_one]
      ext i j
      rw [←Matrix.vecMul_transpose, ←Matrix.vecMul_transpose]
      fin_cases i
      · exact congrFun u j
      all_goals rfl
    rw [Matrix.dotProduct_mulVec, triple_product_eq_det, triple_product_eq_det]
    simpa only [Matrix.det_mul, Matrix.det_transpose, d, mul_one] using!
      (congrArg Matrix.det e.symm)
  funext i; simpa using tr (Pi.single i 1)

def topHat : KV 3 := Pi.single 2 1

theorem spokes_matrix (l a y) :
    spokes l a y = Collar.block l 0 (a • (topHat ⨯₃ ksp y)) 1 := by
  ext i j
  change (1 + Matrix.vecMulVec _ _ : Ten) i j = _
  have d (k : Fin 3) : dt k.succ = 0 := by fin_cases k <;> rfl
  have e (k : Fin 3) : (topHat ⨯₃ ksp y) k = axis y k.succ := by
    fin_cases k <;> simp [cross_apply, topHat] <;> rfl
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [d, e, Collar.block_succ, Collar.put_succ, Ne.symm (Fin.succ_ne_zero _),
      Matrix.vecMulVec_apply, Matrix.one_apply, show axis y 0 = 0 from rfl, dt_zero]

theorem cabin_block (Q) : cabinMat Q = Collar.block 1 0 0 ((2 : K)⁻¹ • Q) := by
  have : dt = Collar.put 1 0 := by ext i; fin_cases i <;> rfl
  rw [cabinMat, this]; rfl

theorem spin_cross (u v : KV 3) : Collar.spin u v = u ⨯₃ v := by
  ext i; fin_cases i <;> rfl

theorem tilt_cabin {Q : KMat 3 3} (h : Qᵀ * Q = 1) (d : Q.det = 1) (l a y) :
    Collar.tilt (l - 1) (-(a • Q.col 2)) ((ftn / 2) • (Q *ᵥ ksp y)) * cabinMat Q =
      cabinMat Q * spokes l (ftn * a) y := by
  have vc : Q.col 2 = Q *ᵥ topHat := (Matrix.mulVec_single_one _ _).symm
  simp [vc, cabin_block, spokes_matrix, Collar.tilt, spin_cross, Collar.block_mul, cross_turn h d]

  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul,
    show ftn / 2 * a = 2⁻¹ * (ftn * a) by ring]

def diskFlat : Ten := Matrix.diagonal fun i => if i = 0 then -1 else 4

theorem wrap_cabin {Q : KMat 3 3} (h : Qᵀ * Q = 1) :
    wrap (cabinMat Q) diskFlat = keta 4 := by
  have e : keta 4 = Collar.block (-1) 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have f : diskFlat = Collar.block (-1) 0 0 ((4 : K) • 1) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [diskFlat, Collar.block_succ, Collar.put_succ, Ne.symm (Fin.succ_ne_zero _),
        Matrix.diagonal_apply, Matrix.one_apply]
  rw [wrap_apply, cabin_block, Collar.block_transpose, f, e]
  simp [Collar.block_mul, h, smul_smul]
  norm_num

theorem disk_price {u : KV 4} {p} (h : Price p (kZ u - 1)) (hp : 0 ≤ p) :
    Price p (Collar.g u - diskFlat) := by
  have e : Price p ((kZ u + 1) ^ 2 - 4) := by
    rw [show (kZ u + 1) ^ 2 - 4 = (kZ u - 1) * (kZ u + 3) by ring]
    zprice [h, hp]
  rw [kZ, sub_add_cancel] at e
  intro i j
  simp only [Collar.g, diskFlat, Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> first | exact e | simp

theorem frame_estimate [FrameTheory] {P : Plan} {k D σ g}
    (h : P.Run k σ) (b : Budget k D) (cold : P.heat = none) (m : P.Metric k σ (reserve k) g)
    (c : Centered g) {u} (pos : 0 < rhoDisk u) (hu : Price (life - D) (rhoDisk u)) :
    Price (2 * (life - 2 * D))
      (g 0 u - Collar.shift (lapse g - 1) (-centerConn g) u) := by
  change Price _ (2 * krad (ksp u)) at hu
  have n : krad (ksp u) ≠ 0 := right_ne_zero_of_mul pos.ne'
  have a := h.valid.strip.floor (u 0)
  have d := h.valid.tier.2
  have e := FrameTheory.near h cold m c 0 u
    (by zprice [hu, a, d, b.low, b.high, h.valid.lower])
  zprice [e, n, hu, a, d, b.low, b.high, h.valid.lower, (h.valid.strip.pos (u 0)).ne']

namespace Room

variable (R : Room X) {x : X} {y : KV 4} [FrameTheory]

def platform (x : X) : Inn := fun y => wrap ((R.low x).coframe y) (keta 4)

theorem lowA (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price 0 ((R.low x).coframe y) :=
  R.low_price hx (hy.2.mono (by price [R.cash]))

theorem plat_price (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price 0 (R.platform x y) :=
  wrap_price (R.lowA hx hy)
    (by intro i j; rw [keta, Matrix.diagonal_apply]; split_ifs <;> zprice [])

theorem platform_near (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    let U := R.range x
    Price (2 * (life - 2 * R.D))
      (wrap (cabinMat U.Q) (R.G x 0 (toLab ftn U.Q y)) - R.platform x y) := by
  intro U
  have a := R.seat hx
  have richLe : reserve R.F.k ≤ rich R.F.k := by price [R.cash]
  have g := wrap_price a.ship.cabin_price.1
    (frame_estimate ⟨a.valid.plan, (R.ref.fast _ hx).mono richLe⟩ R.budget a.valid.cold
      ((R.ref.master.metric.eval _ hx).mono richLe) (R.ref.centered x hx)
      (a.into hy).1 (a.rho_in hy))
  rw [map_sub] at g
  apply g.sub_trans
  let u := toLab ftn U.Q y
  have v : Collar.tail u = (ftn / 2) • (U.Q *ᵥ ksp y) := by
    exact congrArg Collar.tail (a.ship.toLab_eq y)
  have q : centerConn (R.G x) = R.ω x • U.Q.col 2 := R.ref.conn _ hx
  change Price _ (wrap (cabinMat U.Q)
    (wrap (Collar.tilt _ _ (Collar.tail u)) (Collar.g u)) - _)
  rw [q, v, wrap_wrap, tilt_cabin a.valid.axes.1 a.valid.axes.2, ← wrap_wrap]
  have p := wrap_price (R.lowA hx hy)
    (wrap_price a.ship.cabin_price.1 (disk_price (a.in_z hy) (by price [R.cash])))
  rw [map_sub, map_sub, wrap_cabin a.valid.axes.1] at p
  exact p.mono (by price [R.cash])

theorem platform_inner (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price (2 * (life - 2 * R.D)) (fromLab (R.range x) (R.G x) y - R.platform x y) := by
  have a := R.seat hx
  let z := kZ (toLab ftn (R.range x).Q y)
  have e : ExactPrice 0 z := a.z_exact hy
  have f : Price (2 * (life - R.D)) (z - 1) := a.in_z hy
  have d : Price (2 * (life - R.D)) ((z ^ 2)⁻¹ - 1) := by
    rw [show (z ^ 2)⁻¹ - 1 = -(z - 1) * (z + 1) / (z ^ 2) by field_simp [e.ne_zero]; ring]
    zprice [f, e]
  rw [fromLab_apply]
  apply Price.sub_trans (b := (z ^ 2)⁻¹ • R.platform x y)
  · rw [←smul_sub]
    have h := R.platform_near hx hy
    dsimp only at h
    zprice [h, a.z_exact hy]
  · simpa only [sub_smul, one_smul] using!
      ((Price.smul d (R.plat_price hx hy)).mono (by price [R.cash] : 2 * (life - 2 * R.D) ≤ _))

end Room

/-! ## The overture -/

namespace Booth

def soloist (B : Booth) := J B.s B.σ B.b.Q B.G

def mono (B : Booth) := (ftn * B.N.q.mass) • B.soloist.1

def first (B : Booth) : Act := packet (B.G + B.mono + B.stitch) B.b.setting 0

def start (B : Booth) : Act := B.finish B.first

end Booth

namespace Room

variable (R : Room X)

def riff (x : X) := (R.booth x).soloist.1
def bar (x : X) := (R.booth x).soloist.2

def unit := ftn * R.q.mass
def mono : X → LabTen := R.unit • R.riff
def bench (x : X) := (R.b x).setting

def first : Songbook X := Encore.song (R.G + R.mono + R.stitch) R.bench 0
def start : Songbook X := R.finish R.first

abbrev soundPrice := life - (c 130 : ℝ) * R.D
abbrev plainPrice := 2 * life - (c 110 : ℝ) * R.D

structure Overture : Prop where
  none : R.N.marks = none
  adjusted (x t) : R.L x t = lapse (R.G x) + R.unit * R.bar x t

variable [OuterTheory]

theorem started : Started R.toScope R.G R.riff R.bar :=
  OuterTheory.starts (R.ref.base (R.scope ⟨le_rfl, by norm_num⟩))

theorem sole : Price life R.unit := by unfold unit; zprice [R.mass]

variable {x : X} {y : KV 4}

/-! ### Matching -/

def notchMass (x : X) (y : KV 4) :=
  R.unit • Jhead (lapse (R.G x)) (R.bar x (ftn * y 0)) y

theorem notch_inner (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price R.plainPrice (fromLab (R.range x) (R.mono x) y - R.notchMass x y) := by
  have a := R.hall mild hx
  have n := (a.into hy).1.ne'
  have yp : 0 < srad y := by linarith only [hy.1]
  have e : Price (-(Outer.loss R.F.k))
      ((rhoDisk (toLab ftn (R.range x).Q y))⁻¹ •
        (fromLab (R.range x) (R.riff x) y -
         Jhead (lapse (R.G x)) (R.bar x (toLab ftn (R.range x).Q y 0)) y)) :=
    R.started.expansion _ hx y yp (a.x_hi hy)
  rw [a.time_lab] at e
  rw [mono, Pi.smul_apply, fromLab_smul, Pi.smul_apply, notchMass, ← smul_sub]
  zprice [e, n, a.rho_in hy, R.sole, R.cash]

theorem notch_formula :
    R.notchMass x y =
      wrap ((R.low x).coframe y) (pole R.q.mass y) -
      (2 * lapse (R.G x) * R.bar x (ftn * y 0) * R.unit) • tile dt := by
  rw [notchMass, Jhead, smul_sub, smul_smul, smul_smul, spoke_coframe, wrap_pole]
  rw [show R.unit * (2 / (ftn * srad y)) = 2 * R.q.mass * (srad y)⁻¹ by
        rw [unit, div_eq_mul_inv, mul_inv]; linear_combination
          2 * R.q.mass * (srad y)⁻¹ * (mul_inv_cancel₀ pm.ne'),
    mul_comm R.unit]
  rfl

theorem flat (x y) :
    wrap ((R.b x).coframe y) (keta 4) =
      R.platform x y - (R.L x (ftn * y 0) ^ 2 - lapse (R.G x) ^ 2) • tile dt :=
  flat_change _ _ _ _

theorem balance (o : R.Overture) :
    R.platform x y + R.notchMass x y + R.stop x y -
      wrap ((R.b x).coframe y) (R.q.g y) =
    (R.L x (ftn * y 0) - lapse (R.G x)) ^ 2 • tile dt := by
  rw [notch_formula]
  rw [show R.stop x y = wrap ((R.b x).coframe y) (R.q.g y - keta 4) -
    wrap ((R.low x).coframe y) (pole R.q.mass y) from rfl]
  rw [map_sub, flat, o.adjusted]
  module

variable [FrameTheory] [BandTheory]

theorem inside (o : R.Overture) (hx : x ∈ R.F.dom) (hy : y ∈ innerBand R.D) :
    Price R.plainPrice
      (fromLab (R.range x) (bookG R.first x) y - model R.q (R.b x) 0 y) := by
  change Price _ (fromLab _ (R.G x + R.mono x + R.stitch x) _ - _)
  rw [fromLab_add, Pi.add_apply, R.lower_stop hx hy, fromLab_add, Pi.add_apply,
    (R.band mild hx).model_zero _ hy]
  apply Price.sub_trans (b := R.platform x y + R.notchMass x y + R.stop x y)
  · rw [add_sub_add_right_eq_sub, add_sub_add_comm]
    exact ((R.platform_inner hx hy).mono (by price [R.cash])).add (R.notch_inner hx hy)
  rw [← wrap_apply, R.balance o]
  zprice [R.cash, R.lap x hx (ftn * y 0), tile_price Band.price_dt]

/-! ### A trial -/

variable [ToneTheory] [PhasePaletteTheory] [HearReelTheory] [BraceTheory]
  [WinderTheory] [LinearTheory] [WidthTheory] [SS.EarOpsTheory] [SS.ToolsTheory] [KmanTheory]

-- For arithmetic on scores (nested products)

set_option synthInstance.maxSize 256

theorem far_mass : R.Out R.soundPrice R.mono := by
  intro x hx θ y hy
  have g : Price 0 (rhoDisk y ^ 1 • R.riff x θ y) :=
    (R.started.hold.field.eval R.warm front _ hx).price θ y (field0 hy)
  rw [mono, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  zprice [g, R.sole, R.cash, hy.2.1.ne', hy.2.2]

theorem mono_hold : R.Hold ftn spring 0 0 R.G R.mono := by
  rw [mono, unit, mul_comm, mul_smul]
  simpa only [add_zero] using (R.tones mild).smul_hold
    ((R.started.hold.full R.warm).lower_mass (R.strike mild) full (n := 0)) R.mass

theorem firstG : bookG R.first = R.G + R.mono + R.stitch := rfl

theorem far : R.Out R.soundPrice (bookG R.first - R.G) := by
  rw [firstG, add_assoc, add_sub_cancel_left]
  exact R.far_mass.add (R.far_stitch.mono (by price [R.cash]))

theorem first_line : R.Line ftn spring 0 0 (bookG R.first - R.bg) := by
  rw [firstG, add_assoc, add_sub_right_comm]
  have M := R.tones mild
  exact M.add_line (R.Gsong mild).line
    (M.add_line R.mono_hold.toLine (M.child R.lyric R.off R.G).1.toLine)

theorem bench_knows : R.Knows 0 R.bench := by
  let k (x t) := ((0 : K), R.L x t, ftn * R.ω x)
  have ω := (Rings.const (show Price 0 ftn by zprice [])).mul (Rings.item R.ref.var.item)
  rw [zero_add] at ω
  have h : Rings R.F 0 k := Rings.zero.pair (R.bell.rings.pair ω)
  have p (x t n) : Knob.point n (R.bench x (t / ftn)) = k x t := by
    change k x (ftn * (t / ftn)) = _
    rw [mul_div_cancel₀ _ pm.ne']
  exact {
    knows := fun x hx => {
      bell := fun n => by simp only [p]; exact h.bell x hx
      lifts := (h.bell x hx).lifts.comp ((LiftsOn.const ftn).mul LiftsOn.id.fst)
        (fun _ _ => trivial)
      hol := fun _ _ _ _ _ => .const _
      yaw := fun _ _ _ _ _ => .const _ }
    joint := h.lifts.comp (LiftsOn.id.fst.pair ((LiftsOn.const ftn).mul LiftsOn.id.snd.fst))
      (fun _ g => ⟨g, Set.mem_univ _⟩)
    arc := fun hp t n => by simp only [p]; exact h.arc hp t
    agree := fun g => by
      funext T
      change (0, R.L _ _, ftn * R.ω _) = _
      rw [R.bell.agree g, R.ref.var.agree g]
      rfl
  }

theorem zero_beat (x) : leadRate (R.b x) (R.first x).alpha = 0 := by
  funext t
  change difZ (fun _ => 0) t 1 + _ • ![-(0 : K), 0] = 0
  simp

namespace Overture
variable {R}
variable (o : R.Overture)
include o

theorem outfit : R.Outfit spring R.first where
  heat := mild
  line := R.first_line
  knows := R.bench_knows
  even _ _ _ _ := rfl
  angle := ⟨Rings.zero, fun _ => rfl⟩
  beat := (show R.rate R.first = 0 from funext R.zero_beat).symm ▸
    (show R.Bell 0 (0 : X → K → KV 2) from ⟨Rings.zero, fun _ => rfl⟩)
  bands x hx := {
    lap := fun t => (R.lap _ hx t).mono (by price [R.cash])
    tilt := fun _ => Price.zero
    rate := fun _ => by rw [R.zero_beat]; exact .zero
    knob := fun T _ => by
      change Price _ (Knob.point _ ((R.b x).setting T - _))
      rw [sub_self]; exact .zero
    inner := fun _ hy => (R.inside o hx hy).mono (by price [R.cash])
    outer := fun θ y hy => (R.far x hx θ y hy).mono (by price [R.cash])
  }

theorem fits (hx : x ∈ R.F.dom) :
    Cost (R.soundPrice + R.soundPrice) (brace R.q (R.localPair R.first x)) := by
  apply Kin.Short.cost
  intro T
  obtain ⟨c, h, e, z⟩ := (R.band mild hx).rest (R.vary hx) T _ Coda.cycle_pos
  have a : Kin.Short T R.plainPrice
      (R.localPair R.first x - (model R.q (R.b x) 0, (R.b x).setting)) :=
    ⟨fun _ hy _ => R.inside o hx ((R.seat hx).cabin_test hy), fun t _ n => by
      change Price _ (readK ((R.b x).setting - (R.b x).setting) (t, n))
      rw [sub_self]; exact .zero⟩
  have f := (R.braceOps.base (o.outfit.reliable hx)).lip h
    (a.sub_trans (z.mono (by price [R.cash])))
  rw [e, sub_zero] at f
  exact f.mono (by price [R.cash])

theorem trial : R.Trial spring R.soundPrice R.soundPrice R.G R.first R.mono where
  toOutfit := o.outfit
  gain := by price [R.cash]
  enough := le_rfl
  tall := by price [R.cash]
  high := by price [R.cash]
  base := (R.Gsong mild).mono R.toll_le
  hot := (R.Gsong R.valid.heat).mono R.toll_le
  tuned := R.ref.master.onTune
  near := by rw [sub_self]; exact .zero
  hold := R.mono_hold
  patch := by rw [firstG, ← sub_add_eq_sub_sub, add_sub_cancel_left]; exact R.off
  cost := R.far_mass
  predicts := by
    rw [firstG, ← sub_add_eq_sub_sub, add_sub_cancel_left]
    exact R.far_stitch.mono (by price [R.cash])
  fits _ hx := (o.fits hx).bulk

theorem state : R.State spring R.start :=
  o.trial.state (by simp [Cal, o.none])

end Overture

theorem smooth_riff (hx : x ∈ R.F.dom) : SmoothT (R.riff x) (shell gate 1) :=
  ((R.tones mild).output (R.started.hold.full R.warm).toLyric (.inl ⟨rfl, rfl⟩) x hx).toSmoothT

theorem zero_mode (hx : x ∈ R.F.dom) (θ) (hy : y ∈ fieldSet ftn) :
    R.linRes R.G R.mono x θ y = 0 := by
  have f := (R.tones mild).fit_song (R.Gsong mild) R.Gkey (.inl ⟨rfl, rfl⟩) x hx
  have h : R.linRes R.G R.mono x θ y = R.unit • R.linRes R.G R.riff x θ y :=
    (linRes_linear f θ (show y ∈ fieldShell ftn from field_shell ▸ hy)).smul
      (R.smooth_riff hx) R.unit
  rw [h, R.started.eq _ hx _ _ (back hy), smul_zero]

theorem zero_mom (hx : x ∈ R.F.dom) :
    R.dmom R.G R.mono x = 0 := by
  have f : SmoothT (R.riff x) (shell 1 1) := (R.smooth_riff hx).mono
    (fun _ hy => ⟨le_trans (by unfold gate; kgrow []) hy.1, hy.2⟩)
  have h : R.dmom R.G R.mono x = R.unit • R.dmom R.G R.riff x :=
    (dmom_linear _ _).smul f R.unit
  rw [h, R.started.mom _ hx, smul_zero]

abbrev tunedPrice := R.soundPrice + R.soundPrice - R.bend
abbrev debut := 2 * life - (c 135 : ℝ) * R.D

namespace Overture

variable {R}
variable (o : R.Overture)
include o

theorem played (hx : x ∈ R.F.dom) :
    IP R.D R.tunedPrice (fromLab (R.range x) (bookG R.start x) - model R.q (R.b x) 0) :=
  fun y hy => (o.trial.close.inner_sub hx y hy).sub_trans
    ((R.inside o hx hy).mono (by price [R.cash]))

theorem sound (hx : x ∈ R.F.dom) :
    IP R.D R.debut (Band.sound (R.range x) (R.σ x).ν (bookG R.start x)) :=
  fun y hy => ((R.band mild hx).start (R.vary hx) (by price [R.cash] : R.tunedPrice ≤ _)
    (o.state.well hx) (o.played hx) _ y hy).mono (by price [R.cash])

theorem outer (hx : x ∈ R.F.dom) (θ) (hy : y ∈ R.hotSet x) :
    Price R.debut (R.res (bookG R.start) x θ y) := by
  have h := (o.trial.sec hx).2.1 θ y hy
  have z : Lab.res (R.σ x).ν (R.G x) θ y = 0 :=
    (R.ref.master.vac _ hx).res θ y hy.1.2.2
  rw [R.zero_mode hx _ hy.1, z, sub_zero, sub_zero] at h
  exact h.mono (by price [R.cash])

theorem dial (hx : x ∈ R.F.dom) :
    Price R.debut (brace R.q (R.localPair R.start x)).2 := by
  have c := costK_iff.mp (Coda.brace_lip R.braceOps (o.state.reliable hx)
    (o.outfit.reliable hx) (o.trial.cost_finish hx)).screen
  have d := costK_iff.mp (o.fits hx).screen
  rw [Prod.snd_sub] at c
  simpa using (c.mono (show R.debut ≤ _ by price [R.cash])).add (d.mono (by price [R.cash]))

variable [Feedback] [RelayTheory] [CollarTheory]
variable {p : X → WallTen}

theorem audible (hx : x ∈ R.F.dom) (e : R.mom R.G x = p x) :
    R.Audible x R.debut (R.residual R.start p x) := by
  rw [residual_eq, feed_blank o.none, show ((0, 0) : Burden × WallTen) = 0 from rfl, add_zero,
    bare, Prod.mk_sub_mk, sub_zero]
  have h := (o.trial.sec hx).2.2
  rw [R.zero_mom hx, e, sub_zero] at h
  exact ⟨o.sound hx, fun θ _ => o.outer hx θ, o.dial hx, h.mono (by price [R.cash])⟩

theorem score (hp : R.Hymn 0 p) (e : ∀ x ∈ R.F.dom, R.mom R.G x = p x) :
    R.Score spring R.initial (R.residual R.start p) :=
  ((o.state.score hp).test (by unfold spring; norm_num)
    (fun _ hx => o.audible hx (e _ hx))).mono (by price [R.cash])

end Overture

/-! ### Drive and bass -/

def Beat (a : Songbook X) : Prop :=
  R.Out R.bottom (bookG a - (R.G + R.mono)) ∧
  ∀ x ∈ R.F.dom,
    Price R.bottom
      (R.drive (bookG a) x - (R.drive R.G x + R.unit • R.dDrive R.riff x))

variable {R} {a b : Songbook X}

theorem Beat.turn (h : R.Beat a) (z : R.Osc R.initial b a) : R.Beat b :=
  ⟨(z.out.mono (by price [R.cash])).trans h.1,
   fun x hx => ((z.drive x hx).mono (by price [R.cash])).sub_trans (h.2 x hx)⟩

theorem Overture.beat (o : R.Overture) : R.Beat R.start := by
  constructor
  · apply (o.trial.close.out.mono (by price [R.cash])).trans
    rw [firstG, add_sub_cancel_left]
    exact R.far_stitch.mono (by price [R.cash])
  · intro x hx
    rw [start, ← sub_sub, o.trial.drive hx, mono, Scope.dDrive, Scope.dDrive, Pi.smul_apply,
      dDrive_smul, sub_self]
    exact .zero

namespace Beat
open HearWork

theorem cover {M : KMat 3 3} (h : Mᵀ * M = 1) : Price 0 (Collar.border M) := by
  have p (j) : Price 0 (M.col j) := by
    rw [← Matrix.mulVec_single_one, ← price_krad_iff, krad_rot h, price_krad_iff]
    intro i; rw [Pi.single_apply]; split <;> zprice []
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  exacts [Price.one, Price.zero, Price.zero, p _ _]

variable (h : R.Beat a) (hx : x ∈ R.F.dom)
include h hx

theorem low (θ) (hy : y ∈ outerBand R.D) :
    Price (lumen / 2 - margin R.D)
      (bass (R.G x) (bookG a x) θ y - R.q.mass • pitch 1 R.riff x θ y) := by
  have e := h.1 _ hx θ _ hy
  simp only [mono, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at e
  rw [bass, pitch, pow_one, smul_smul,
    show R.q.mass * rhoDisk y = rhoDisk y / ftn * R.unit by
      rw [unit]; field_simp [pm.ne'],
    mul_smul, ← smul_sub, sub_sub]
  zprice [e, rho_price hy.1, R.cash]

theorem bassLine : BassLine R.D (bass (R.G x) (bookG a x)) where
  cost θ _ hy := by
    zprice [h.low hx θ hy, R.cash, R.mass,
      (R.started.hold.field.eval R.warm front _ hx).price θ _ (field0 hy)]
  steady θ φ t M hm y hy := by
    have hz : ktx t (M *ᵥ space y) ∈ outerBand R.D := by
      simp only [outerBand, Set.mem_ofPred_eq, tube_iff, rhoDisk, spatial, krad_rot hm] at *
      exact hy
    rw [← wrap_apply]
    apply (h.low hx θ hy).sub_trans
    have e := wrap_price (cover hm) (h.low hx φ hz)
    rw [map_sub, map_smul] at e
    refine Price.sub_trans ?_ e.sub_symm
    rw [← smul_sub, wrap_apply]
    exact (Price.smul R.mass (R.started.radial _ hx θ φ t M hm y (field0 hy))).mono
      (by price [R.cash])

end Beat
end Room

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore
