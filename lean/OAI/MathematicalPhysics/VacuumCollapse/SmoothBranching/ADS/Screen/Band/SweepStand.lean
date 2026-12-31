module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band.SweepMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Scope.SweepOrchestra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Rotating coframe

ADS qscreen matching. Lab profiles built starting with a field in the
inner coordinates often use the simple rotating coframe. This file
assists with the transformation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band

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

open scoped ZoomCalc.ZMove

/-! ### Coframe, pointwise -/

def hand : KV 3 →ₗ[K] KV 4 where
  toFun z := ![0, -z 1, z 0, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem axis_eq (y) : axis y = hand (ksp y) := by ext i; fin_cases i <;> rfl

theorem price_hand {z} {p} (h : Price p z) : Price p (hand z) := by
  change Price p ![0, -z 1, z 0, 0]
  zprice [h]

theorem price_axis {y} {p} (h : Price p (srad y)) : Price p (axis y) := by
  rw [srad_eq] at h
  rw [axis_eq]
  exact price_hand (price_krad_iff.mp h)

theorem price_dt : Price 0 dt := by
  rw [show dt = ![1, 0, 0, 0] by ext i; fin_cases i <;> rfl]
  zprice []

def tick : KV 4 →ₗ[K] Ten where
  toFun z := Matrix.vecMulVec z dt
  map_add' _ _ := by ext; simp [Matrix.vecMulVec, add_mul]
  map_smul' _ _ := by ext; simp [Matrix.vecMulVec, mul_assoc]

theorem price_tick {z} {p} (h : Price p z) : Price p (tick z) := by
  intro i j
  change Price p (z i * dt j)
  zprice [h, price_dt]

/-- Rotating coframe for scalar lapse and angular speed in inner units. -/
def spokes (l a : K) (y : KV 4) : Ten :=
  1 + tick ((l - 1) • dt + a • axis y)

theorem spokes_lapse (l l' a y) :
    spokes l a y - spokes l' a y = tick ((l - l') • dt) := by
  rw [spokes, spokes, add_sub_add_left_eq_sub, ← map_sub, add_sub_add_right_eq_sub,
    ← sub_smul, sub_sub_sub_cancel_right]

theorem spoke_coframe (b : Baton) (y) :
    b.coframe y = spokes (b.lapse (ftn * y 0)) (ftn * b.omega) y := rfl

theorem spokes_price {l a y} {v} (hl : Price v (l - 1)) (ha : Price life a)
    (hy : Price (v-life) (srad y)) :
    Price v (spokes l a y - 1) := by
  rw [spokes, add_sub_cancel_left]
  apply price_tick
  zprice [hl, price_dt, ha, price_axis hy]

theorem price_coframe {b : Baton} {y}
    (hl : Price 0 (b.lapse (ftn * y 0))) (ha : Price 0 b.omega)
    (hy : Price (-life) (srad y)) :
    Price 0 (b.coframe y) := by
  have h : Price 0 (b.coframe y - 1) := spokes_price (hl.sub .one)
    (show Price life (ftn * b.omega) by zprice [ha])
    (hy.mono (by rw [zero_sub]))
  zprice [h]

theorem coframe_parity (b : Baton) (y) :
    mirDisk * b.coframe (parity y) = b.coframe y * mirDisk := by
  simp only [Baton.coframe, time_parity, axis_eq, ksp_parity, map_neg,
    mul_add, add_mul, mul_one, one_mul]

  apply congrArg (mirDisk + ·)
  have dt0 : dt 0 = 1 := rfl
  have dtj (j : Fin 3) : dt j.succ = 0 := by fin_cases j <;> rfl
  have hand0 (z) : hand z 0 = 0 := rfl
  ext i j
  rw [mirDisk, Matrix.diagonal_mul, Matrix.mul_diagonal]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.vecMulVec, dt0, dtj, hand0]

theorem wrap_coframe_parity (b : Baton) (y X) :
    wrap (b.coframe (parity y)) (mirror X) = mirror (wrap (b.coframe y) X) := by
  rw [mirror, wrap_wrap, wrap_wrap, coframe_parity]

theorem block_eq (x : KV 4) (B : KMat 3 3) (a : K) :
    Matrix.of (Fin.cons x (fun i => ktx 0 (a • B i))) =
      Matrix.of (Matrix.vecCons x (fun i => Matrix.vecCons 0 (a • B i))) := rfl

/-! ### Family quantities -/

variable [BridgeTheory] {X RX : Type} [Reps X RX] {S : Scope X} {j : ℝ}

theorem axes_item (hs : S.Valid j) : S.Item 0 S.Q :=
  ⟨hs.axes, fun h => (hs.sync h).axes⟩

theorem cabin_item (hs : S.Valid j) : S.Item 0 (fun a => cabinMat (S.Q a)) where
  item :=
    { price := fun a ha => (max_hall (hs.range a ha)).ship.cabin_price.1
      lifts := by
        simp only [cabinMat, block_eq]
        zmove [hs.axes.lifts]
      arc := fun hp => by
        simp only [cabinMat, block_eq]
        zmove [hs.axes.arc hp] }
  agree h := by rw [(hs.sync h).axes]

theorem cabin_inv_item (hs : S.Valid j) :
    S.Item 0 (fun a => (cabinMat (S.Q a))⁻¹) := by
  let f (a) := Matrix.of (Fin.cons dt fun i => ktx 0 ((2 : K) • (S.Q a)ᵀ i))
  have eq (a) (ha : a ∈ S.F.dom) : f a = (cabinMat (S.Q a))⁻¹ :=
    (max_hall (hs.range a ha)).ship.cabin_inv.symm
  exact
    { agree := fun h => by rw [(hs.sync h).axes]
      item :=
        { price := fun a ha => (max_hall (hs.range a ha)).ship.cabin_price.2
          lifts := by
            apply LiftsOn.congr (f := f) _ (fun _ => eq _)
            simp only [f, block_eq]
            zmove [hs.axes.lifts]
          arc := fun hp => by
            apply Arc.congr _ (fun _ hz => eq _ (hs.family.mapsTo hp hz))
            simp only [f, block_eq]
            zmove [hs.axes.arc hp] } }

/-! ### Coframe as matched field -/

variable [HearTheory]

theorem space_mantle (hs : S.Valid j) : S.Mantle ftn j 0 (fun _ _ x => space x) := by
  have h := Scope.Mantle.smul (Scope.FieldOK.rho hs full).mantle
                                (Scope.FieldOK.dir hs full).mantle hs full
  rw [zero_add] at h
  exact h.congr hs full (fun _ _ _ _ hx => smul_inv_smul₀ hx.1.1.ne' _)

theorem axis_mantle (hs : S.Valid j) :
    S.Mantle ftn j 0 (fun a _ x => ftn • axis (toCabin ftn (S.Q a) x)) := by
  have h := (Scope.Mantle.of_item hs full (axes_item hs)).transposeB hs full
  have h' := h.bilinB (space_mantle hs) hs full (Matrix.mulVecBilin K K)
    (fun M z hM hz => by change Price 0 (M *ᵥ z); zprice [hM, hz])
  rw [add_zero] at h'
  have g := Scope.Mantle.smul
    (Scope.Mantle.const hs full (show Price 0 (2 : K) by zprice [])) h' hs full
  rw [add_zero] at g
  apply (g.linear hs full hand (fun _ => price_hand)).congr hs full
  intro a ha θ x _
  have e : ftn • ksp (toCabin ftn (S.Q a) x) = (2 : K) • ((S.Q a)ᵀ *ᵥ space x) := by
    have w := max_hall (hs.range a ha)
    have eq := w.ship.toCabin_eq x
    change toCabin _ (S.Q a) x = ktx _ (_ • ((S.Q a)ᵀ *ᵥ space x)) at eq
    have kt (t) (z : KV 3) : ksp (ktx t z) = z := rfl
    rw [eq, kt]
    rw [smul_smul, mul_div_cancel₀ _ pm.ne']
  rw [axis_eq, ← map_smul hand, e]; rfl

theorem coframe_mantle (hs : S.Valid j) {b : X → Baton}
    (hl : S.Bell 0 (fun a => (b a).lapse)) (ho : S.Item 0 (fun a => (b a).omega)) :
    S.Mantle ftn j 0 (fun a _ x => (b a).coframe (toCabin ftn (S.Q a) x)) := by
  have l := Scope.Mantle.of_bell hs full hl
  have l' := Scope.Mantle.smul (l.sub (.const hs full .one) hs full)
    (.const hs full price_dt) hs full
  have a := Scope.Mantle.smul (.of_item hs full ho) (axis_mantle hs) hs full
  rw [add_zero] at l' a
  apply (Scope.Mantle.add (.const hs full .one)
     ((l'.add a hs full).linear hs full tick (fun _ => price_tick)) hs full).congr hs full
  intro z hz θ x hx
  have eq : toCabin ftn (S.Q z) x 0 = x 0 / ftn :=
    congrFun ((max_hall (hs.range z hz)).ship.toCabin_eq x) 0
  rw [spoke_coframe, eq, mul_div_cancel₀ _ pm.ne', smul_smul, mul_comm _ ftn]
  rfl

theorem mantle_wrap (hs : S.Valid j) {v} {a f : X → LabTen}
    (ha : S.Mantle ftn j 0 a) (hf : S.Mantle ftn j v f) :
    S.Mantle ftn j v (fun z θ x => wrap (a z θ x) (f z θ x)) := by
  simpa only [zero_add, add_zero, wrap_apply] using
    ((ha.transposeB hs full).mul_matB hf hs full).mul_matB ha hs full

/-- Return a tensor from the inner components into the lab chart, cutting
off towards the exterior. The arguments of the tensor are still the lab
coordinates (it may involve fields evaluated at `toCabin`). -/
def lower (s : Strip) (j : ℝ) (Q : KMat 3 3) (f : LabTen) : LabTen :=
  fun θ x =>
    ((1 - mask s j x) * kZ x ^ 2) • wrap (cabinMat Q)⁻¹ (f θ x)

theorem lower_lyric (hs : S.Valid j) {v} {f : X → LabTen}
    (hf : S.Mantle ftn j v f)
    (symm : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet ftn → (f a θ x).IsSymm)
    (even : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet ftn → f a θ (parity x) = mirror (f a θ x)) :
    S.Lyric ftn j 0 v (fun a => lower (S.F.strip a) j (S.Q a) (f a)) where
  field := by
    rw [pitch_zero]
    have h := mantle_wrap hs (.of_item hs full (cabin_inv_item hs)) hf
    have z := (Scope.FieldOK.zCoord hs full).mantle
    have k := Scope.FieldOK.cut hs full (Scope.Mantle.smul z (Scope.Mantle.smul z h hs full) hs full)

    unfold lower
    simpa only [mul_smul, sq, zero_add, Family.strip] using k
  symm a ha θ x hx := (wrap_symm _ (symm a ha θ x hx)).smul _
  invt a ha := invt_iff.mpr fun θ x hx => by
    have h : Fixed (cabinMat (S.Q a))⁻¹ :=
      (max_hall (hs.range a ha)).cabin_inv_fixed
    rw [lower, lower, even a ha θ x hx, mask_parity, z_parity, h.wrap_mirror, map_smul]

theorem World.inner_lower {R : Range} {D} (w : World R j D) (f : LabTen) {y}
    (hy : y ∈ innerBand D) :
    fromLab R (lower R.P.s j R.Q f) y = f 0 (toLab ftn R.Q y) := by
  rw [fromLab_apply, lower, w.mask_in hy, sub_zero, one_mul, map_smul, wrap_wrap, w.inv_mul,
    wrap_id, inv_smul_smul₀]
  zprice [w.z_exact hy]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band
