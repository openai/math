module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Chart calculations and estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Gnomon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

/-- Homogeneous spatial coordinates. -/
def rise (x : KV 2) : KV 3 := vec3 (x 0) (x 1) 1
def alt (x : KV 2) : K := AxK.srad (ktx 0 (rise x))

theorem dot_rise (x : KV 2) : rise x ⬝ᵥ rise x = 1 + x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  change _ + (1:K)*1 = _
  rw [mul_one, add_comm]; rfl

theorem factor_alt (x : KV 2) : factor x = (alt x)⁻¹ := by
  rw [factor, alt, AxK.srad, ksp_ktx, dot_rise]

theorem dot_nonneg {n} (x : KV n) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem den_pos (x : KV 2) : 0 < 1 + x ⬝ᵥ x :=
  add_pos_of_pos_of_nonneg zero_lt_one (dot_nonneg x)

theorem factor_pos (x : KV 2) : 0 < factor x := inv_pos.mpr (K.sqrt_pos.mpr (den_pos x))

theorem factor_sq (x : KV 2) : (factor x)^2 = (1 + x ⬝ᵥ x)⁻¹ := by
  rw [factor, inv_pow, K.sq_sqrt (den_pos x).le]

theorem alt_pos (x : KV 2) : 0 < alt x :=
  inv_pos.mp (factor_alt x ▸ factor_pos x)

theorem unit_rise (x : KV 2) : unit x = factor x • rise x := rfl

theorem dot_unit (x : KV 2) : unit x ⬝ᵥ unit x = 1 := by
  rw [unit_rise, smul_dotProduct, dotProduct_smul, dot_rise, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, factor_sq, inv_mul_cancel₀ (den_pos x).ne']

theorem isom_zero (b) (x : KV 4) : isom b x 0 = sign b * x 0 := by
  cases b
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm

theorem isom_three (b) (x : KV 4) : isom b x 3 = sign b * x 3 := by
  cases b
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm

theorem embed_zero (b) (y : KV 4) : embed b y 0 = sign b * K.sqrt 27 * y 0 := by
  rw [embed, isom_zero, ktx_zero, mul_assoc]

theorem root_ne : (K.sqrt 27) ≠ 0 := (K.sqrt_pos.mpr (by norm_num)).ne'

theorem q_shift (y : KV 4) (t : K) : q (AxK.shiftT t y) = q y := by
  funext i
  exact ktx_succ (y 0 + t) (ksp y) i.castSucc

theorem shift_three (y : KV 4) (t : K) : AxK.shiftT t y 3 = y 3 := rfl

section Algebra
variable [AxK.Theory]

theorem isom_isom (b) (x : KV 4) : isom b (isom b x) = x := by
  cases b
  · rfl
  · exact AxK.rev_rev x

theorem srad_isom (b) (x : KV 4) : AxK.srad (isom b x) = AxK.srad x := by
  cases b
  · rfl
  · exact AxK.srad_rev x

theorem isom_shift (b) (x : KV 4) (t : K) :
    isom b (AxK.shiftT t x) = AxK.shiftT (sign b * t) (isom b x) := by
  cases b
  · change _ = AxK.shiftT (1 * t) x
    rw [one_mul]; rfl
  · change _ = AxK.shiftT (-1 * t) _
    rw [neg_one_mul]
    exact AxK.rev_shiftT ..

theorem embed_shift (b) (y : KV 4) (t : K) :
    embed b (AxK.shiftT t y) = AxK.shiftT (sign b * K.sqrt 27 * t) (embed b y) := by
  rw [embed, embed, q_shift, shift_three, mul_assoc, ← isom_shift]
  simp only [AxK.shiftT, ksp_ktx, ktx_zero, mul_add]

theorem coords_r (b) (x : KV 4) : coords b x 3 = AxK.srad x := srad_isom ..

theorem coords_shift (b) (x : KV 4) (t : K) :
    coords b (AxK.shiftT t x) = AxK.shiftT (sign b * t / K.sqrt 27) (coords b x) := by
  simp only [coords, isom_shift, AxK.srad_shiftT]
  ext i
  fin_cases i
  · exact add_div ((isom b x) 0) (sign b * t) (K.sqrt 27)
  all_goals rfl

omit [AxK.Theory] in
theorem srad_scaled (x : KV 2) (t : K) {r : K} (hr : 0 ≤ r) :
    AxK.srad (ktx t (r • unit x)) = r := by
  rw [AxK.srad, ksp_ktx, smul_dotProduct, dotProduct_smul, dot_unit, smul_eq_mul,
    smul_eq_mul, mul_one, ← sq]
  exact (sq_eq_sq₀ (K.sqrt_nonneg _) hr).mp (K.sq_sqrt (sq_nonneg _))

theorem srad_embed (b) {y : KV 4} (hy : 0 ≤ y 3) : AxK.srad (embed b y) = y 3 := by
  rw [embed, srad_isom, srad_scaled _ _ hy]

theorem coords_embed (b) {y : KV 4} (hy : 0 < y 3) : coords b (embed b y) = y := by
  simp only [coords, embed, isom_isom, srad_scaled _ _ hy.le, ktx_zero,
    mul_div_cancel_left₀ _ root_ne]
  rw [unit_rise, smul_smul]
  have h (x) : y 3 * factor (q y) * x / (y 3 * factor (q y) * 1) = x := by
    rw [mul_one, mul_div_cancel_left₀ _ (mul_pos hy (factor_pos _)).ne']
  conv_rhs => rw [← pt_q y, pt]
  congr 1
  · exact h (q y 0)
  · exact h (q y 1)

theorem embed_coords {b} {x : KV 4} (hx : 0 < isom b x 3) : embed b (coords b x) = x := by
  let z := isom b x
  let v := ![z 1 / z 3, z 2 / z 3]
  let y := pt (z 0 / K.sqrt 27) v (z 3 / factor v)
  have hy : 0 < y 3 := div_pos hx (factor_pos v)
  have he : embed b y = x := by
    unfold embed y
    rw [pt_0, pt_3, q_pt, unit_rise, smul_smul, mul_div_cancel₀ _ root_ne,
      div_mul_cancel₀ _ (factor_pos v).ne']
    have s : z 3 • rise v = ksp z := by
      funext i
      fin_cases i
      · exact mul_div_cancel₀ (z 1) hx.ne'
      · exact mul_div_cancel₀ (z 2) hx.ne'
      · exact mul_one _
    rw [s, ktx_ksp]
    exact isom_isom ..
  rw [← he, coords_embed b hy]

end Algebra

section Price

variable {p : ℝ} {x y : KV 2}

theorem price_rise (h : Price 0 x) : Price 0 (rise x) := by
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact Price.one

theorem price_rise_sub (h : Price p (x - y)) : Price p (rise x - rise y) := by
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · change Price p ((1:K) - 1)
    rw [sub_self]; exact .zero

theorem low_rise (x) : Low 0 (rise x) :=
  fun h => (ExactPrice.one (A := K)).low (h.apply 2)

theorem price_q {x : KV 4} (h : Price p (ksp x)) : Price p (q x) :=
  fun i => h.apply i.castSucc

variable [AxK.Theory]

theorem low_srad {z : KV 4} (h : Low p (ksp z)) : Low p (AxK.srad z) := by
  rintro ⟨q, g, r⟩
  exact h ⟨q, g, AxK.price_srad_iff.mp r⟩

theorem low_alt (x) : Low 0 (alt x) := low_srad (by rw [ksp_ktx]; exact low_rise x)

theorem price_factor (x) : Price 0 (factor x) := by
  rw [factor_alt]
  exact (low_alt x).inv.mono (neg_zero (G := ℝ)).ge

theorem low_factor (hx : Price 0 x) : Low 0 (factor x) := by
  have h : Price 0 (alt x) := AxK.price_srad_iff.mpr (by rw [ksp_ktx]; exact price_rise hx)
  rw [factor_alt]
  simpa only [neg_zero] using h.inv (alt_pos x).ne'

theorem price_alt_sub (h : Price p (x - y)) : Price p (alt x - alt y) := by
  apply AxK.price_srad_sub
  rw [← ktx_sub, sub_self]
  exact Price.zero.ktx (price_rise_sub h)

omit [AxK.Theory] in
theorem alt_unit (x) : alt x • unit x = rise x := by
  rw [unit_rise, factor_alt, smul_smul, mul_inv_cancel₀ (alt_pos x).ne', one_smul]

theorem price_unit (x) : Price 0 (unit x) := by
  have h : Price 0 (AxK.srad (ktx 0 (unit x))) := by
    have e := srad_scaled x 0 (r := 1) zero_le_one
    rw [one_smul] at e
    rw [e]; exact Price.one
  simpa only [ksp_ktx] using AxK.price_srad_iff.mp h

theorem price_unit_sub (h : Price p (x - y)) : Price p (unit x - unit y) := by
  have s : Price p ((alt x - alt y) • unit y) :=
    ((price_alt_sub h).smul (price_unit y)).mono (add_zero _).ge
  have g := (price_rise_sub h).sub s
  rw [← alt_unit x, ← alt_unit y, sub_smul, sub_sub_sub_cancel_right, ← smul_sub] at g
  have j := (price_factor x).smul g
  rw [zero_add, factor_alt, inv_smul_smul₀ (alt_pos x).ne'] at j
  exact j

theorem price_isom_sub (b) {z w : KV 4} (h : Price p (z - w)) :
    Price p (isom b z - isom b w) := by
  cases b
  · exact h
  · change Price p (AxK.rev z - AxK.rev w)
    rw [← AxK.revM_mulVec, ← AxK.revM_mulVec, ← Matrix.mulVec_sub]
    exact (AxK.price_revM.mulVec h).mono (zero_add _).ge

omit [AxK.Theory] in
theorem root_exact : ExactPrice 0 (K.sqrt 27) := by
  have h : ExactPrice 0 (27 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (27 : ℝ) ≠ 0))
  simpa only [zero_div] using h.sqrt (by norm_num)

theorem price_embed_sub (b) {w y : KV 4} (hy : Price 0 (y 3)) (h : Price p (w - y)) :
    Price p (embed b w - embed b y) := by
  apply price_isom_sub
  rw [← ktx_sub, ← mul_sub]
  refine Price.ktx ((root_exact.price.mul (h.apply 0)).mono (zero_add _).ge) ?_
  rw [← sub_add_sub_cancel (w 3 • unit (q w)) (y 3 • unit (q w)), ← sub_smul, ← smul_sub]
  exact (((h.apply 3).smul (price_unit _)).mono (add_zero _).ge).add
    ((hy.smul (price_unit_sub (price_q h.ksp))).mono (zero_add _).ge)

theorem price_ksp_isom (b) {z : KV 4} (h : Price p (ksp z)) :
    Price p (ksp (isom b z)) :=
  AxK.price_srad_iff.mp (by rw [srad_isom]; exact AxK.price_srad_iff.mpr h)

omit [AxK.Theory] in
theorem low_three_isom (b) {z : KV 4} (h : Low p (z 3)) : Low p (isom b z 3) := by
  cases b
  · exact h
  · exact h.neg

omit [AxK.Theory] in
theorem quot_gap {a b c d : K} (hd : Low 0 d) (hc : Low 0 c) (hb : Price 0 b)
    (h : Price p (a - b)) (g : Price p (c - d)) : Price p (a / c - b / d) := by
  have eqn : a / c - b / d = ((a - b) - (c - d) * (b / d)) / c := by
    rw [sub_mul, mul_div_cancel₀ _ hd.ne_zero, sub_sub_sub_cancel_right,
      sub_div, mul_div_cancel_left₀ _ hc.ne_zero]
  rw [eqn]
  have r := g.mul (hb.div hd)
  rw [sub_zero, add_zero] at r
  exact ((h.sub r).div hc).mono (sub_zero _).ge

theorem price_coords_sub (b) {x z : KV 4}
    (hx : Low 0 (x 3)) (hz : Low 0 (z 3)) (hg : Price 0 (ksp x)) (h : Price p (z - x)) :
    Price p (coords b z - coords b x) := by
  have k := price_isom_sub b h
  have e (i : Fin 3) : Price p (isom b z i.succ / isom b z 3 - isom b x i.succ / isom b x 3) :=
    quot_gap (low_three_isom b hx) (low_three_isom b hz) ((price_ksp_isom b hg).apply i)
      (k.apply _) (k.apply 3)
  intro i
  fin_cases i
  · change Price p (isom b z 0 / _ - isom b x 0 / _)
    rw [← sub_div]
    exact ((k.apply 0).div root_exact.low).mono (sub_zero _).ge
  · exact e 0
  · exact e 1
  · exact AxK.price_srad_sub k

end Price

section Arcs

def tip (x : KV 2) := ktx 0 (rise x)

theorem tip_close {p : ℝ} {x y} (h : y ∈ disc p x) : tip y ∈ disc p (tip x) := by
  obtain ⟨w, g, k⟩ := h
  refine ⟨w, g, ?_⟩
  rw [tip, tip, ← ktx_sub, sub_self]
  exact Price.zero.ktx (price_rise_sub k)

theorem hol_rise {U} : Hol rise U := by
  apply hol_pi_iff.mpr
  intro i
  fin_cases i
  · exact (Hol.id (A := KV 2)).apply 0
  · exact (Hol.id (A := KV 2)).apply 1
  · exact Hol.const 1

theorem hol_tip {U} : Hol tip U :=
  fun _ h k => (Arc.const 0).ktx (hol_rise h k)

theorem hol_q {U} : Hol q U := hol_pi_iff.mpr fun _ => Hol.id.apply _

theorem q_close {p : ℝ} {y z : KV 4} (h : z ∈ disc p y) : q z ∈ disc p (q y) := by
  obtain ⟨w, g, k⟩ := h
  exact ⟨w, g, price_q k.ksp⟩

theorem narrow_exact {A : Type} {f : A → K} {s : Set A} {x : A} {p : ℝ}
    (h : Low p (f x)) (g : ∀ y ∈ s, High p (f y - f x)) :
    ∃ w, ∀ y ∈ s, ExactPrice w (f y) := by
  obtain ⟨w, k⟩ := exists_exact h.ne_zero
  exact ⟨w, fun y hy => add_sub_cancel (f x) (f y) ▸ k.add ((g y hy).mono (k.low_iff.mp h))⟩

variable [AxK.Theory]

theorem hol_alt (x) : Hol alt (disc 0 x) :=
  (AxK.hol_srad (x := tip x) (low_alt x)).comp hol_tip (fun _ => tip_close)

theorem hol_isom (b) {U} : Hol (isom b) U := by
  cases b
  · exact Hol.id
  · exact AxK.hol_rev.mono (Set.subset_univ _)

variable [ArcTheory]

theorem hol_factor (x) : Hol factor (disc 0 x) := by
  obtain ⟨w, k⟩ := narrow_exact (s := disc 0 x) (low_alt x) (by
    rintro _ ⟨r, g, h⟩
    exact ⟨r, g, price_alt_sub h⟩)
  rw [funext factor_alt]
  exact (hol_alt x).inv k

theorem hol_unit (x) : Hol unit (disc 0 x) :=
  (hol_factor x).smul hol_rise

theorem hol_plain (y) : Hol (embed false) (disc 0 y) := by
  have f := (hol_unit (q y)).comp hol_q (U := disc 0 y) (fun _ => q_close)
  intro a h k
  exact ((Arc.const _).mul (h.apply 0)).ktx ((h.apply 3).smul (f h k))

theorem hol_embed (b) (y) : Hol (embed b) (disc 0 y) :=
  (hol_isom b).comp (hol_plain y) (Set.mapsTo_univ ..)

theorem hol_coords (b) {x : KV 4} (h : Low 0 (x 3)) : Hol (coords b) (disc 0 x) := by
  have g := low_three_isom b h
  have f := hol_isom b (U := disc 0 x)
  have k : Set.MapsTo (isom b) (disc 0 x) (disc 0 (isom b x)) := by
    rintro _ ⟨r, l, k⟩
    exact ⟨r, l, price_isom_sub b k⟩
  obtain ⟨_, w⟩ := narrow_exact (f := fun y => isom b y 3) (s := disc 0 x) g
    (fun _ hy => High.apply (k hy) 3)
  apply hol_pi_iff.mpr
  intro i
  fin_cases i
  · exact (f.apply 0).div (Hol.const (K.sqrt 27)) (fun _ _ => root_exact)
  · exact (f.apply 1).div (f.apply 3) w
  · exact (f.apply 2).div (f.apply 3) w
  · exact (AxK.hol_srad (low_srad fun r => g (r.apply 2))).comp f k

end Arcs

section Differentiation

variable [ArcTheory]

theorem dif_coord {n} (i : Fin n) (x v : KV n) :
    difZ (fun z => z i) x v = v i := by
  rw [HolAt.id.difZ_apply i v, difZ_id]

theorem dif_tx {m n} {t : KV m → K} {z : KV m → KV n} {x}
    (hz : HolAt z x)
    (h : HolAt (fun y => ktx (t y) (z y)) x)
    (v) :
    difZ (fun y => ktx (t y) (z y)) x v = ktx (difZ t x v) (difZ z x v) := by
  funext i
  rw [← h.difZ_apply]
  cases i using Fin.cases
  · rfl
  · simp only [ktx_succ, hz.difZ_apply]

theorem dif_rise (x v) : difZ rise x v = vec3 (v 0) (v 1) 0 := by
  funext i
  rw [← (show HolAt rise x from ⟨0, hol_rise⟩).difZ_apply]
  fin_cases i
  · exact dif_coord 0 ..
  · exact dif_coord 1 ..
  · exact difZ_const 1 ..

theorem dif_q (y v) : difZ q y v = q v := by
  funext i
  rw [← (show HolAt q y from ⟨0, hol_q⟩).difZ_apply]
  exact dif_coord i.castSucc.succ ..

variable [AxK.Theory]

theorem dif_alt (x v) : difZ alt x v = factor x * (x ⬝ᵥ v) := by
  have f : HolAt tip x := ⟨0, hol_tip⟩
  have g : HolAt AxK.srad (tip x) := ⟨0, AxK.hol_srad (low_alt x)⟩
  have h : AxK.dr (tip x) = ktx 0 (factor x • rise x) := by
    rw [AxK.dr, tip, factor_alt, ksp_ktx]
    rfl
  have k : rise x ⬝ᵥ vec3 (v 0) (v 1) 0 = x ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    change _ + (1:K)*0 = _
    rw [mul_zero, add_zero]; rfl
  refine (g.difZ_comp f v).trans ?_
  rw [AxK.difZ_srad (x := tip x) (alt_pos x), h]
  unfold tip
  rw [dif_tx (t := fun _ => 0) (z := rise) ⟨0, hol_rise⟩ f, ktx_dotProduct, zero_mul, zero_add, dif_rise,
    smul_dotProduct, k, smul_eq_mul]

theorem dif_factor (x v) : difZ factor x v = -(factor x)^3 * (x ⬝ᵥ v) := by
  have h : HolAt alt x := ⟨0, hol_alt x⟩
  rw [funext factor_alt, h.difZ_inv (alt_pos x).ne', dif_alt,
    factor_alt, div_eq_mul_inv, ← inv_pow]
  ring

theorem dif_unit (x v) : difZ unit x v = dUnit x v := by
  have h : HolAt factor x := ⟨0, hol_factor x⟩
  refine (h.difZ_smul (g := rise) ⟨0, hol_rise⟩ v).trans ?_
  have k : difZ factor x v = - (((factor x)^2 * (x ⬝ᵥ v)) * factor x) := by
    rw [dif_factor]; ring
  rw [dUnit, unit_rise, smul_smul, k, neg_smul, dif_rise, add_comm, sub_eq_add_neg]

theorem dif_plain (y v : KV 4) :
    difZ (embed false) y v =
      ktx (K.sqrt 27 * v 0) (v 3 • unit (q y) + y 3 • dUnit (q y) (q v)) := by
  have f (i) := (HolAt.id (x := y)).apply i
  have g : HolAt unit (q y) := ⟨0, hol_unit _⟩
  have k : HolAt q y := ⟨0, hol_q⟩
  refine (dif_tx (t := fun y => K.sqrt 27 • y 0)
    ((f 3).smul (g.comp k)) ⟨0, hol_plain y⟩ v).trans ?_
  rw [(f 0).difZ_const_smul, (f 3).difZ_smul (g.comp k), g.difZ_comp k, dif_unit,
    dif_q, dif_coord, dif_coord, smul_eq_mul]

omit [AxK.Theory] in
theorem jac_dif {n m} {f : KV n → KV m} {x} (h : HolAt f x) (v) :
    Jac f x *ᵥ v = difZ f x v := by
  have l : Matrix.toLin' (Jac f x) = h.difZLinear := by
    apply (Pi.basisFun K _).ext
    intro i
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
      HolAt.difZLinear_apply]
    funext j
    exact h.difZ_apply j _
  rw [← Matrix.toLin'_apply, l, HolAt.difZLinear_apply]

theorem dif_embed (b) (y v) : difZ (embed b) y v = dEmbed b y v := by
  cases b
  · exact dif_plain ..
  · have h : HolAt AxK.rev (embed false y) := ⟨0, AxK.hol_rev.mono (Set.subset_univ _)⟩
    refine (h.difZ_comp ⟨0, hol_plain y⟩ v).trans ?_
    rw [← jac_dif h, AxK.jac_rev, AxK.revM_mulVec, dif_plain]
    rfl

theorem jac_embed (b) (y v) : Jac (embed b) y *ᵥ v = dEmbed b y v :=
  (jac_dif ⟨0, hol_embed b y⟩ v).trans (dif_embed b y v)

theorem jac_embed_shift (b) (y) (t) :
    Jac (embed b) (AxK.shiftT t y) = Jac (embed b) y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_embed, jac_embed, dEmbed, dEmbed, q_shift, shift_three]

end Differentiation

section Determinant

private def last : KV 4 := Pi.single 3 1

private def shear (v w : KV 4) := 1 + Matrix.vecMulVec v w

private theorem shear_apply (v w x) :
    shear v w *ᵥ x = x + (w ⬝ᵥ x) • v := by
  rw [shear, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  congr 1
  funext i
  exact mul_comm (v i) _

private theorem shear_last {v : KV 4} (h : v 3 = 0) : (shear v last).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by
      rw [shear, Matrix.add_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply]
      by_cases hi : i = 3
      · rw [hi, h, zero_mul, add_zero]
      · rw [last, Pi.single_eq_of_ne hi, mul_zero, add_zero]
  · intro i j hij
    change j < i at hij
    rw [shear, Matrix.add_apply, Matrix.one_apply_ne hij.ne', Matrix.vecMulVec_apply,
      last, Pi.single_eq_of_ne (by omega), mul_zero, add_zero]

private theorem last_shear {v : KV 4} (h : v 3 = 0) : (shear last v).det = 1 := by
  rw [← Matrix.det_transpose, shear, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_vecMulVec]
  exact shear_last h

private def tri (r f : K) (x : KV 2) : KMat 4 4 :=
  shear (pt 0 x 0) last * Matrix.diagonal (vec4 (K.sqrt 27) (r*f) (r*f) f) *
    shear last ((-(r * f^2)) • pt 0 x 0)

private theorem tri_det (r f x) :
    (tri r f x).det = K.sqrt 27 * r^2 * f^3 := by
  rw [tri, Matrix.det_mul, Matrix.det_mul, shear_last rfl,
    last_shear (by rw [Pi.smul_apply, pt_3, smul_zero]), one_mul, mul_one,
    Matrix.det_diagonal, Fin.prod_univ_four]
  change K.sqrt 27 * (r*f) * (r*f) * f = _
  ring

private theorem tangent (r f s v x t : K) :
    s * (f*x) + r * (f*v - f^2*t*(f*x)) =
      r*f*(v + (-(r*f^2)*t)*0) + f*(s + (-(r*f^2)*t)*1)*x := by ring

private theorem normal (r f s t : K) :
    s * (f*1) + r * (f*0 - f^2*t*(f*1)) =
      f*(s + (-(r*f^2)*t)*1) + f*(s + (-(r*f^2)*t)*1)*0 := by ring

private theorem tri_apply (y v : KV 4) :
    dEmbed false y v = tri (y 3) (factor (q y)) (q y) *ᵥ v := by
  have last_dot (z) : last ⬝ᵥ z = z 3 := by simp [last]
  have e : pt 0 (q y) 0 ⬝ᵥ v = q y ⬝ᵥ q v := by
    simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, pt_0, pt_3, zero_mul,
      zero_add, add_zero]
    rfl
  rw [tri, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, shear_apply, shear_apply,
    last_dot, smul_dotProduct, e]
  funext i
  rw [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  fin_cases i
  · change K.sqrt 27 * v 0 = K.sqrt 27 * (v 0 + _*0) + _ * 0
    rw [mul_zero, add_zero, mul_zero, add_zero]
  · exact tangent (y 3) (factor (q y)) (v 3) (v 1) (y 1) (q y ⬝ᵥ q v)
  · exact tangent (y 3) (factor (q y)) (v 3) (v 2) (y 2) (q y ⬝ᵥ q v)
  · exact normal (y 3) (factor (q y)) (v 3) (q y ⬝ᵥ q v)

theorem det_embed [AxK.Theory] [ArcTheory] (b) (y : KV 4) :
    (Jac (embed b) y).det = sign b * K.sqrt 27 * (y 3)^2 * (factor (q y))^3 := by
  let M := tri (y 3) (factor (q y)) (q y)
  cases b
  · have h : Jac (embed false) y = M :=
      Matrix.ext_of_mulVec_single fun i => (jac_embed ..).trans (tri_apply ..)
    simp only [h, M, tri_det, sign, Bool.false_eq_true, ↓reduceIte, one_mul]
  · have h : Jac (embed true) y = AxK.revM * M := by
      apply Matrix.ext_of_mulVec_single; intro
      unfold M
      rw [jac_embed, ← Matrix.mulVec_mulVec, AxK.revM_mulVec, ← tri_apply]
      rfl
    rw [h, Matrix.det_mul, AxK.det_revM, tri_det, ← mul_assoc, ← mul_assoc]
    rfl

end Determinant

theorem price_single {n} (i : Fin n) : Price 0 (Pi.single i (1 : K) : KV n) := by
  intro j
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]
    exact .one
  · rw [Pi.single_eq_of_ne h]
    exact .zero

section Width
variable [ArcTheory] [AxK.Theory]

theorem hol_jac_embed (b) (y) : Hol (Jac (embed b)) (disc 0 y) :=
  hol_matrix_iffZ.mpr fun i j =>
    ((hol_embed b y).apply i).hol_difZ_const (.disc ..) (Pi.single j 1)

theorem price_jac_embed (b) {y : KV 4} (hy : Price 0 (y 3)) : Price 0 (Jac (embed b) y) := by
  intro i j
  have h := hol_embed b y
  have k : HolAt (embed b) y := ⟨0, h⟩
  have s := (h.sub (Hol.const (embed b y))).price_difZ_disc
    (fun _ g => price_embed_sub b hy (High.price g)) mem_disc_self (price_single j)
  rw [k.difZ_sub (HolAt.const _), difZ_const, sub_zero, zero_add, sub_zero] at s
  exact show Price 0 (difZ (fun y => embed b y i) y (Pi.single j 1)) by
    rw [k.difZ_apply]
    exact s.apply i

theorem det_low (b) {y : KV 4} (hp : Price 0 (ksp y)) (hl : Low 0 (y 3)) :
    Low 0 (Jac (embed b) y).det := by
  rw [det_embed]
  have hs : Low 0 (sign b) := by
    cases b
    · exact ExactPrice.one.low
    · exact ExactPrice.one.low.neg
  simpa only [mul_zero, zero_add] using
    ((hs.mul root_exact.low).mul (hl.pow 2)).mul ((low_factor (price_q hp)).pow 3)

theorem price_inv_jac_embed (b) {y : KV 4} (hp : Price 0 (ksp y)) (hl : Low 0 (y 3)) :
    Price 0 (Jac (embed b) y)⁻¹ := by
  simpa only [mul_zero, neg_zero, zero_add] using
    (price_jac_embed b (hp.apply 2)).matrix_invZ (det_low b hp hl)

end Width

section Lift

theorem lifts_rise : Lifts rise := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact (LiftsOn.id (A := KV 2)).apply 0
  · exact (LiftsOn.id (A := KV 2)).apply 1
  · exact LiftsOn.const 1

theorem lifts_tx {A B : Type} [Reps A B] {U : Set A} {n} {t : A → K} {z : A → KV n}
    (ht : LiftsOn t U) (hz : LiftsOn z U) :
    LiftsOn (fun x => ktx (t x) (z x)) U := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases
  · exact ht
  · simp only [ktx_succ]
    exact hz.apply _

theorem lifts_q : Lifts q := LiftsOn.pi fun _ => LiftsOn.id.apply _

variable [AxK.Theory]

theorem lifts_srad : Lifts AxK.srad := ⟨_, AxK.model_srad⟩

theorem lifts_factor : Lifts factor := by
  rw [funext factor_alt]
  exact (lifts_srad.comp (lifts_tx (LiftsOn.const 0) lifts_rise) (Set.mapsTo_univ ..)).inv
    (fun x _ => (alt_pos x).ne')

theorem lifts_unit : Lifts unit := lifts_factor.smul lifts_rise

theorem lifts_isom (b) : Lifts (isom b) := by
  cases b
  · exact LiftsOn.id
  · exact ⟨_, AxK.model_rev⟩

theorem lifts_embed (b) : Lifts (embed b) :=
  (lifts_isom b).comp (lifts_tx ((LiftsOn.const _).mul (LiftsOn.id.apply _))
    ((LiftsOn.id.apply _).smul (lifts_unit.comp lifts_q (Set.mapsTo_univ ..))))
    (Set.mapsTo_univ ..)

theorem lifts_coords (b) : LiftsOn (coords b) {x | x 3 ≠ 0} := by
  have f := (lifts_isom b).mono (Set.subset_univ {x | x 3 ≠ 0})
  have k : ∀ x ∈ {x : KV 4 | x 3 ≠ 0}, isom b x 3 ≠ 0 := by
    intro _ h
    cases b
    · exact h
    · exact neg_ne_zero.mpr h
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact (f.apply 0).div (LiftsOn.const _) (fun _ _ => root_ne)
  · exact (f.apply 1).div (f.apply 3) k
  · exact (f.apply 2).div (f.apply 3) k
  · exact lifts_srad.comp f (Set.mapsTo_univ ..)

theorem lifts_dUnit (v) : Lifts (fun x => dUnit x v) := by
  have d : Lifts (fun x => x ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact ((LiftsOn.id.apply _).mul (.const _)).add ((LiftsOn.id.apply _).mul (.const _))
  exact (lifts_factor.smul (.const _)).sub
    (((lifts_factor.pow 2).mul d).smul lifts_unit)

theorem lifts_dEmbed (b) (v) : Lifts (fun y => dEmbed b y v) :=
  (lifts_isom b).comp (lifts_tx (.const _)
    (((LiftsOn.const _).smul (lifts_unit.comp lifts_q (Set.mapsTo_univ ..))).add
     ((LiftsOn.id.apply _).smul ((lifts_dUnit _).comp lifts_q (Set.mapsTo_univ ..)))))
    (Set.mapsTo_univ ..)

theorem lifts_jac_embed [ArcTheory] (b) : Lifts (Jac (embed b)) := by
  apply LiftsOn.matrix
  intro i j
  refine ((lifts_dEmbed b (Pi.single j 1)).apply i).congr (fun y _ => ?_)
  change dEmbed b y _ i = _
  rw [← jac_embed, Matrix.mulVec_single_one]
  rfl

end Lift

omit [Zoom] in
theorem book [ArcTheory] [AxK.Theory] : Book where
  factor_pos := factor_pos
  factor_sq := factor_sq
  dot_unit := dot_unit
  isom_isom := isom_isom
  embed_zero := embed_zero
  embed_shift := embed_shift
  srad_embed := srad_embed
  coords_r := coords_r
  coords_shift := coords_shift
  coords_embed := coords_embed
  embed_coords := embed_coords
  price_factor := price_factor
  low_factor := low_factor
  price_unit := price_unit
  hol_factor := hol_factor
  hol_unit := hol_unit
  hol_embed := hol_embed
  hol_coords := hol_coords
  price_embed_sub := price_embed_sub
  price_coords_sub := price_coords_sub
  dif_factor := dif_factor
  dif_unit := dif_unit
  dif_embed := dif_embed
  jac_embed := jac_embed
  det_embed := det_embed
  hol_jac_embed := hol_jac_embed
  price_jac_embed := price_jac_embed
  price_inv_jac_embed := price_inv_jac_embed
  jac_embed_shift := jac_embed_shift
  lifts_factor := lifts_factor
  lifts_unit := lifts_unit
  lifts_embed := lifts_embed
  lifts_jac_embed := lifts_jac_embed
  lifts_coords := lifts_coords

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Polaris.Gnomon.book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Gnomon
