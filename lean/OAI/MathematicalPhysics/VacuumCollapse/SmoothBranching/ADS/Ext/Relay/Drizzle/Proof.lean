module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeUntwist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit

/-!
# Moving congruence charts: proof

See map in `Drizzle.API`. Assembly provider for `Drizzle.Theory`.

## Disc inversion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Set ZoomCalc DSL Geod
open scoped Matrix

variable [Zoom]

abbrev V (ι : Type) := ι → K

section Disc
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jacmat (f : V ι → V ι) (x : V ι) : Matrix ι ι K :=
  Matrix.of fun i j => difZ f x (Pi.single j 1) i

/-- Holomorphic self-map with unit Jacobian determinant at the center. -/
structure UnitDisc (q : ℝ) (f : V ι → V ι) : Prop where
  hol : Hol f (disc q 0)
  into : MapsTo f (disc q 0) (disc q 0)
  det : Low 0 (jacmat f 0).det

variable [ArcTheory] {q : ℝ} {f : V ι → V ι} {x y : V ι}

theorem jac_eq (h : HolAt f x) :
    jacmat f x = LinearMap.toMatrix' h.difZLinear := by
  ext
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem jac_price (hf : Hol f (disc q 0)) (hp : ∀ y ∈ disc q 0, Price q (f y)) :
    Price 0 (jacmat f 0) := by
  intro i j
  have h : Price 0 (Pi.single j 1 : V ι) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have a := hf.price_difZ_disc hp mem_disc_self h
  rw [add_zero, sub_self] at a
  exact a.apply i

namespace UnitDisc

private def L (f : V ι → V ι) := (jacmat f 0)⁻¹

omit [ArcTheory] in
private theorem bound (h : UnitDisc q f) : ∀ y ∈ disc q 0, Price q (f y) :=
  fun _ hy => by simpa only [sub_zero] using (mem_disc.mp (h.into hy)).price

private theorem mul_price (h : UnitDisc q f) {r} (hx : Price r x) :
    Price r (L f *ᵥ x) := by
  simpa [L] using ((jac_price h.hol h.bound).matrix_invZ h.det).mulVec hx

private theorem cancel (h : UnitDisc q f) (z) : L f *ᵥ difZ f 0 z = z := by
  have a : HolAt f 0 := ⟨_, h.hol⟩
  rw [← a.difZLinear_apply, ← LinearMap.toMatrix'_mulVec, ← jac_eq, Matrix.mulVec_mulVec,
    L, Matrix.nonsing_inv_mul _ h.det.ne_zero.isUnit, Matrix.one_mulVec]

private def step (f : V ι → V ι) (x) := x - L f *ᵥ f x

private theorem lip (h : UnitDisc q f) {s} (hs : q ≤ s) :
    PriceLip (s - q) (step f) (disc s 0) := by
  intro x hx y hy r hd
  have px := (mem_disc.mp hx).price
  have py := (mem_disc.mp hy).price
  have d : Price (max s r) (x-y) := by
    rcases le_total s r with l|l
    · rwa [max_eq_right l]
    · rw [max_eq_left l]
      exact px.sub_trans py.sub_symm
  have e := h.hol.price_secant_disc h.bound (disc_anti hs hy) (disc_anti hs hx)
    (le_max_left ..) py d
  have a := h.mul_price e
  rw [Matrix.mulVec_sub, h.cancel, Matrix.mulVec_sub] at a
  unfold step
  rw [sub_sub_sub_comm]
  exact a.sub_symm.mono (by linarith only [le_max_right s r])

theorem price (h : UnitDisc q f) (hx : x ∈ disc q 0) (hy : y ∈ disc q 0)
    {r} (hd : Price r (f x - f y)) :
    Price r (x-y) := by
  obtain ⟨a, ha, xp⟩ := mem_disc.mp hx
  obtain ⟨b, hb, yp⟩ := mem_disc.mp hy
  obtain ⟨s, hq, hs⟩ := exists_between (lt_min ha hb)
  have ha := mem_disc.mpr (xp.high (lt_min_iff.mp hs).1)
  have hb := mem_disc.mpr (yp.high (lt_min_iff.mp hs).2)
  have fin := (mem_disc.mp ha).price.sub_trans (mem_disc.mp hb).price.sub_symm
  rw [(h.lip hq.le).price_iff (sub_pos.mpr hq) ha hb ⟨_, fin⟩]
  simp only [step, sub_right_comm x, sub_right_comm y, sub_self, zero_sub, neg_sub_neg]
  rw [← Matrix.mulVec_sub]
  exact h.mul_price hd.sub_symm

theorem inj (h : UnitDisc q f) : InjOn f (disc q 0) := by
  intro _ hx _ hy e
  exact eq_of_price fun _ => h.price hx hy (by simp [e])

theorem root (h : UnitDisc q f) : ∃ x ∈ disc q 0, f x = 0 := by
  have u := mem_disc.mp (h.into mem_disc_self)
  rw [sub_zero] at u
  obtain ⟨a, ha, hp⟩ := u
  obtain ⟨s, hq, hs⟩ := exists_between ha
  have basin : BasinZ (step f) (disc s 0) := by
    refine BasinZ.of_disc (h.lip hq.le) (sub_pos.mpr hq) ?_
    simpa only [step, zero_sub, mem_disc, sub_zero] using ((h.mul_price hp).high hs).neg
  obtain ⟨x, ⟨hx, e⟩, _⟩ := basin.existsUnique
  refine ⟨x, disc_anti hq.le hx, ?_⟩
  have d : L f *ᵥ f x = 0 := sub_eq_self.mp e
  have z := congrArg ((jacmat f 0).mulVec) d
  rwa [Matrix.mulVec_mulVec, L, Matrix.mul_nonsing_inv _ h.det.ne_zero.isUnit,
    Matrix.one_mulVec, Matrix.mulVec_zero] at z

end UnitDisc
end Disc

/-! ## A radial chart -/

open AxK

section

/-- Radial-coordinate replacement. -/
def mark (σ : K) (k : Fin 3) (x : K4) : K4 :=
  fun i => if i = k.succ then srad x ^ 2 / (2 * σ) else x i

variable [AxK.Theory]

private theorem srad_sum (x : K4) :
    srad x ^ 2 = ∑ j : Fin 3, x j.succ * x j.succ := by
  rw [srad_sq, Fin.sum_univ_three, pow_two, pow_two, pow_two]
  rfl

theorem mark_hol (σ : K) (k : Fin 3) : Hol (mark σ k) univ := by
  intro a ha _ i
  by_cases hi : i = k.succ
  · simp only [mark, ite_eq_left hi, srad_sum, div_eq_mul_inv]
    exact (Arc.sum fun j _ => (ha.apply j.succ).mul (ha.apply j.succ)).mul (.const _)
  · simpa only [mark, ite_eq_right hi] using ha.apply i

variable {σ : K} {k : Fin 3} {x y : K4}

theorem mark_inj (hσ : σ ≠ 0) (h : mark σ k x = mark σ k y)
    (hk : x k.succ + y k.succ ≠ 0) : x = y := by
  have row (i) (hi : i ≠ k.succ) : x i = y i := by
    simpa only [mark, ite_eq_right hi] using congrFun h i
  have hz : 2 * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
  have e := congrFun h k.succ
  simp only [mark, ite_true, div_left_inj' hz, srad_sum] at e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e
  have eq :
      ∑ j ∈ Finset.univ.erase k, x j.succ * x j.succ =
        ∑ j ∈ Finset.univ.erase k, y j.succ * y j.succ := Finset.sum_congr rfl fun j hj => by
    rw [row _ ((Fin.succ_injective _).ne (Finset.mem_erase.mp hj).1)]
  rw [eq, add_left_inj] at e
  funext i
  by_cases hi : i = k.succ
  · rw [hi]
    apply mul_right_cancel₀ hk
    rw [mul_add, mul_add, e, mul_comm (y _) (x _), add_comm]
  · exact row i hi

theorem mark_det [ArcTheory] (σ : K) (k : Fin 3) (x : K4) :
    (jacmat (mark σ k) x).det = x k.succ / σ := by
  let M := jacmat (mark σ k) x
  let r := k.succ
  have a : HolAt (mark σ k) x := ⟨0, (mark_hol ..).mono (subset_univ _)⟩
  have eq (i j) : difZ (fun x => mark σ k x i) x (Pi.single j 1) = M i j :=
    ((a.hasDifZ _).apply i).difZ
  let I : Mat4 K := 1
  have row (i j) (hi : i ≠ r) : M i j = I i j := by
    rw [← eq]
    change i ≠ k.succ at hi
    simpa only [mark, ite_eq_right hi, Pi.single_apply, I, Matrix.one_apply] using
      ((HasDifZ.id (x := x) (v := Pi.single j 1)).apply i).difZ
  have e : I.updateRow r (∑ j, M r j • I j) = M := by
    ext i j
    by_cases h : i = r
    · simp [h, I, Matrix.one_apply]
    · simp [h, row i j h]
  change M.det = _
  have one : I.det = 1 := Matrix.det_one
  rw [← e, Matrix.det_updateRow_sum, one, smul_eq_mul, mul_one, ← eq]
  let v : K4 := Pi.single r 1
  have d (j : Fin 3) : HasDifZ (fun x : K4 => x j.succ) x v (v j.succ) :=
    HasDifZ.id.apply _
  have dh := HasDifZ.sum (s := Finset.univ) (f := fun (x : K4) (j : Fin 3) => x (Fin.succ j) * x j.succ)
    (fun j _ => (d j).mul (d j))
  have dv := (dh.mul (.const (2 * σ)⁻¹)).difZ
  simp only [mark, r, ite_true, srad_sum, div_eq_mul_inv]
  rw [dv]
  simp [v, r, Pi.single_apply, Finset.sum_add_distrib]
  ring

omit [AxK.Theory] in
theorem mark_high {σ : K} (k : Fin 3) {x y : K4} {q : ℝ} (hx : Price 0 (srad x))
    (hy : Price 0 (srad y)) (h : High q (x - y)) (hr : High q ((srad x - srad y) / σ)) :
    High q (mark σ k x - mark σ k y) := by
  rw [high_pi_iff]
  intro i
  by_cases hi : i = k.succ
  · have hp : Price 0 ((2 : K)⁻¹) := by simpa [← one_add_one_eq_two] using Price.real (2⁻¹)
    have e := (hr.mul_price (hx.add hy)).mul_price hp
    rw [add_zero, add_zero] at e
    simp only [mark, Pi.sub_apply, ite_eq_left hi]
    rw [← sub_div, sq_sub_sq, mul_comm, div_eq_mul_inv, mul_inv]
    convert e using 1
    ring
  · simpa only [mark, Pi.sub_apply, ite_eq_right hi] using h.apply i
end

/-! ## Normalized label coordinates -/

def un : K4 ≃ₗ[K] Coord K where
  toFun := unpack
  invFun a := pack a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := Fin.snoc_init_self
  right_inv a := by simp only [unpack, pack, Fin.snoc_castSucc, Fin.snoc_last]

theorem high_un {r : ℝ} {x : K4} : High r (un x) ↔ High r x := by
  constructor
  · intro h
    rw [high_pi_iff]
    intro i
    exact Fin.lastCases (motive := fun i => High r (x i)) h.snd (fun j => h.fst.apply j) i
  · intro h
    have a : High r (fun j : Fin 3 => x j.castSucc) := high_pi_iff.mpr fun j => h.apply _
    exact a.pair (h.apply _)

section
variable (n : Launch K ≃ₗ[K] Launch K)

/-- Label-and-time correction from four normalized coordinates. -/
def adjust : K4 ≃ₗ[K] Coord K :=
  un.trans (n.symm.prodCongr (.refl K K))

private def adjust4 : K4 →ₗ[K] K4 :=
  un.symm.toLinearMap ∘ₗ (n.symm.toLinearMap.prodMap .id) ∘ₗ un.toLinearMap

private theorem adjust4_apply (x) : un (adjust4 n x) = adjust n x :=
  un.apply_symm_apply _

private theorem adjust4_det :
    (adjust4 n).det = n.toLinearMap.det⁻¹ := by
  have h := LinearMap.det_conj (n.symm.toLinearMap.prodMap (LinearMap.id : K →ₗ[K] K)) un.symm
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h
  refine h.trans ?_
  exact n.det_coe_symm

private theorem un_last :
    un (Pi.single (Fin.last 3) 1) = (0, 1) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · exact Pi.single_eq_of_ne j.castSucc_ne_last _
  · change Pi.single (M := fun _ => K) (Fin.last 3) 1 (Fin.last 3) = _
    simp

private theorem un_castSucc (i : Fin 3) :
    un (Pi.single i.castSucc 1) = (Pi.single i 1, 0) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · change Pi.single (M := fun _ => K) _ 1 j.castSucc = Pi.single (M := fun _ => K) i 1 j
    simp [Pi.single_apply]
  · exact Pi.single_eq_of_ne i.castSucc_ne_last.symm _

variable [ArcTheory]

private theorem square {f : Coord K → K4} {a} (h : HolAt f a) :
    LinearMap.toMatrix' (h.difZLinear ∘ₗ un.toLinearMap) =
      basis4 (fun i => difZ f a (Pi.single i 1, 0)) (difZ f a (0, 1)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change h.difZLinear (un _) i = _
  induction j using Fin.lastCases with
  | last => rw [un_last]; simp only [basis4, pack, Matrix.of_apply, Fin.snoc_last]; rfl
  | cast j => rw [un_castSucc]; simp only [basis4, pack, Matrix.of_apply, Fin.snoc_castSucc]; rfl

/-- Determinant in the radial chart at center of normalized corrections. -/
theorem jac_mark [AxK.Theory] {f : Coord K → K4} {a} (h : HolAt f a)
    (σ : K) (k : Fin 3) (y : K4) :
    (jacmat (fun w => mark σ k (f (a + adjust n w)) - y) 0).det =
      f a k.succ *
      ((basis4 (fun i => difZ f a (Pi.single i 1, 0)) (difZ f a (0, 1))).det /
        (σ * n.toLinearMap.det)) := by
  have g : HolAt (mark σ k) (f a) := ⟨0, (mark_hol ..).mono (subset_univ _)⟩
  let L := g.difZLinear ∘ₗ (h.difZLinear ∘ₗ un.toLinearMap) ∘ₗ adjust4 n
  have e : jacmat (fun w => mark σ k (f (a + adjust n w)) - y) 0 =
      LinearMap.toMatrix' L := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    let w : K4 := Pi.single j 1
    have d : HasDifZ (fun w => a + adjust n w) 0 w (adjust n w) := by
      have r := (HasDifZ.const a).add
        ((HasDifZ.id (x := 0) (v := w)).linear (adjust n).toLinearMap)
      rw [zero_add] at r
      exact r
    have df := d.comp (g := f) (by simpa)
    rw [map_zero, add_zero] at df
    have dm := df.comp (g := mark σ k) (by simpa)
    rw [map_zero, add_zero] at dm
    have eq := (dm.sub (.const y)).difZ
    rw [sub_zero, ← adjust4_apply] at eq
    exact congrFun eq i
  rw [e]
  unfold L
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, square, ← jac_eq,
    Matrix.det_mul, Matrix.det_mul, mark_det, LinearMap.det_toMatrix', adjust4_det]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end

/-! ## Calculus of rigid shifts -/

section Shift

theorem time_shift (θ φ : K) (x : K4) : shift θ φ x 0 = x 0 + θ := rfl

theorem third_shift (θ φ : K) (x : K4) : shift θ φ x 3 = x 3 := rfl

variable [AxK.Theory] {θ θ' φ φ' : K} {x y : K4} {q : ℝ}

theorem srad_shift (θ φ : K) (x : K4) : srad (shift θ φ x) = srad x := by
  rw [shift, srad_shiftT, srad_rot]

theorem shift_zero (x : K4) : shift 0 0 x = x := by rw [shift, rot_zero, shiftT_zero]

theorem shift_add (θ θ' φ φ' : K) (x : K4) :
    shift (θ + θ') (φ + φ') x = shift θ φ (shift θ' φ' x) := by
  rw [shift, rot_add, shiftT_add, ← rot_shiftT]
  rfl

theorem shift_neg (θ φ : K) (x : K4) : shift (-θ) (-φ) (shift θ φ x) = x := by
  rw [← shift_add, neg_add_cancel, neg_add_cancel, shift_zero]

theorem rot_sub (φ : K) (x y : K4) : rot φ (x-y) = rot φ x - rot φ y := by
  simp only [← rotM_mulVec, Matrix.mulVec_sub]

theorem shift_sub (θ φ : K) (x y : K4) : shift θ φ x - shift θ φ y = rot φ (x-y) := by
  simp only [shift, shiftT_eq_add_smul, add_sub_add_right_eq_sub, rot_sub]

theorem high_rot (φ : K) (h : High q x) : High q (rot φ x) :=
  have ⟨_, hq, h⟩ := h; ⟨_, hq, price_rot φ h⟩

theorem high_shift (θ φ : K) (h : High q (x-y)) : High q (shift θ φ x - shift θ φ y) := by
  rw [shift_sub]
  exact high_rot φ h

theorem arc_rot {a : K → K4} {f : K → K} (ha : Arc a) (hf : Arc f)
    (h : ∀ t ∈ delta, High 0 (f t)) :
    Arc (fun t => rot (f t) (a t)) :=
  (hol_rot 0).arc (c := fun t => (f t, a t)) (hf.pair ha)
    fun t ht => ⟨by simpa [mem_disc] using h t ht, mem_univ _⟩

theorem arc_shift {a : K → K4} {f g : K → K} (ha : Arc a) (hf : Arc f) (hg : Arc g)
    (h : ∀ t ∈ delta, High 0 (g t)) :
    Arc (fun t => shift (f t) (g t) (a t)) := by
  simp only [shift, shiftT_eq_add_smul]
  exact (arc_rot ha hg h).add (hf.smul (.const _))

theorem pivot (h : Low 0 (srad x)) : ∃ k : Fin 3, Low 0 (x k.succ) := by
  by_contra! hn
  have hh : High 0 (ksp x) := high_pi_iff.mpr fun i =>
    Classical.byContradiction fun u => hn i u
  obtain ⟨_, hq, hh⟩ := hh
  exact h ⟨_, hq, price_srad_iff.mpr hh⟩

private theorem low_axis (h : Low 0 (cylrad x)) : Low 0 (axis x) := by
  intro g
  have h1 : High 0 (x 1) := g.apply 2
  have h2 : High 0 (-x 2) := g.apply 1
  have h2' : High 0 (x 2) := by simpa only [neg_neg] using h2.neg
  have a := h.mul h
  rw [← sq, cylrad_sq] at a
  exact a (by simpa only [sq] using (h1.mul h1).add (h2'.mul h2'))

private def chord (x : K4) (φ : K) := rot φ x - x

private theorem hol_turn (x : K4) : Hol (fun t => rot t x) (disc 0 0) :=
  fun _ ha ma => arc_rot (.const _) ha fun _ ht => by
    simpa only [mem_disc, sub_zero] using ma ht

private theorem hol_chord (x : K4) : Hol (chord x) (disc 0 0) :=
  (hol_turn x).sub (.const _)

private theorem chord_price (hx : Price 0 (srad x)) : ∀ t ∈ disc (0:ℝ) (0:K), Price 0 (chord x t) := by
  intro t _ i
  have ht : Price 0 (srad (rot t x)) := by rwa [srad_rot]
  cases i using Fin.cases with
  | zero => change Price _ (x 0 - x 0); simp
  | succ i => exact ((price_srad_iff.mp ht).apply i).sub ((price_srad_iff.mp hx).apply i)

variable [ArcTheory]

theorem small_turn (hx : Price 0 (srad x)) (hq : 0 ≤ q) (hφ : High q φ) :
    High q (rot φ x - x) := by
  have mem : φ ∈ disc 0 (0:K) := by simpa [mem_disc] using hφ.mono hq
  simpa [chord, rot_zero] using
    (hol_chord x).high_sub_disc (q := q) (chord_price hx) mem mem_disc_self (by simpa)

private theorem lower_turn (hx : Price 0 (srad x)) (hl : Low 0 (cylrad x))
    (hφ : High 0 φ) (h : High q (rot φ x - x)) : High q φ := by
  by_cases hz : φ = 0
  · simp [hz]
  obtain ⟨p, hp⟩ := exists_exact hz
  have hp0 := hφ.lt hp.low
  have mem : φ ∈ disc 0 (0:K) := by simpa [mem_disc]
  have a : HolAt (fun t => rot t x) 0 := ⟨_, hol_turn x⟩
  have d : difZ (chord x) 0 φ = φ • axis x := by
    have b := ((a.hasDifZ φ).sub (.const x)).difZ
    have m := map_smul a.difZLinear φ (1:K)
    rw [smul_eq_mul, mul_one, a.difZLinear_apply, a.difZLinear_apply, difZ_rot, rot_zero] at m
    rw [sub_zero, m] at b
    exact b
  have e := (hol_chord x).price_sub_difZ_disc (q := p) (chord_price hx) mem (by simpa using hp.price)
  have z : chord x 0 = 0 := by simp [chord, rot_zero]
  simp only [z, sub_zero, d] at e
  have lead := hp.low.smul (low_axis hl)
  rw [add_zero] at lead
  have ch := lead.add (e.high (by linarith only [hp0]))
  rw [add_sub_cancel] at ch
  exact hp.price.high (h.lt ch)

theorem recover (hx : Price 0 (srad x)) (hl : Low 0 (cylrad x))
    (hφ : High 0 (φ - φ')) (h : High q (shift θ φ x - shift θ' φ' x)) :
    High q (θ-θ') ∧ High q (φ-φ') := by
  have t := h.apply 0
  rw [Pi.sub_apply, time_shift, time_shift, add_sub_add_left_eq_sub] at t
  refine ⟨t, lower_turn hx hl hφ ?_⟩
  have g := high_shift (-θ') (-φ') h
  rw [shift_neg, ← shift_add, neg_add_eq_sub, neg_add_eq_sub, shift, shiftT_eq_add_smul] at g
  have fee := t.smul_price AxK.price_dt
  rw [add_zero] at fee
  have d := g.sub fee
  rwa [sub_right_comm, add_sub_cancel_right] at d

end Shift

open Room Room.Zones Heel

/-! ## Gust geometry -/

namespace Profile

variable [AxK.Theory] [ArcTheory]

variable {p P : Profile} {n : Ruler} {θ φ : K} {x y : Pin}

omit [AxK.Theory] [ArcTheory] in
theorem Gust.rad (h : p.Gust x y θ φ) (hp : p.Valid) (hx : ExactPrice 0 (radius x.2)) :
    ExactPrice 0 (radius y.2) := by
  simpa only [add_sub_cancel] using
    hx.add ((stride_high hp.price hp.ne h.stride).mono hp.t)

theorem Gust.spatial (h : p.Gust x y θ φ) (hp : p.Valid) (hx : ExactPrice 0 (radius x.2)) :
    High p.J (ksp y.2 - ksp x.2) := by
  have a := (h.loc.mono p.J_le_T).ksp
  have b := (small_turn hx.price hp.j h.whiff.turn).ksp
  rw [ksp_sub, shift, ksp_shiftT] at a
  rw [ksp_sub] at b
  exact a.sub_trans b

omit [ArcTheory] in
private theorem ray_high (h : p.Gust x y θ φ) (hp : p.Valid) (hx : ExactPrice 0 (radius x.2))
    {q : ℝ} (hq : q ≤ p.T) (j : Fin 3) (hc : High q (y.2 j.succ - x.2 j.succ)) :
    High q (ray y.2 j.succ - ray x.2 j.succ) := by
  have eq (z : K4) : radius z * ray z j.succ = z j.succ := congrFun (ray_ksp z) j
  have hy : Price 0 (ray y.2) := by rw [ray_dr]; exact price_dr _
  have d := ((stride_high hp.price hp.ne h.stride).mono hq).mul_price (hy.apply j.succ)
  rw [add_zero, sub_mul, eq] at d
  have c := d.sub_symm.sub_trans hc
  rw [← eq x.2, ← mul_sub] at c
  simpa only [sub_zero, mul_div_cancel_left₀ _ hx.low.ne_zero] using c.div hx.low

theorem Gust.to_grid (h : p.Gust x y θ φ) (hp : p.Valid) (hx : ExactPrice 0 (radius x.2)) :
    p.grid.near x y := by
  have h₃ := h.loc.apply 3
  rw [Pi.sub_apply, third_shift] at h₃
  have ht := hp.mu.mul_high ((h.loc.apply 0).mono p.J_le_T)
  rw [Pi.sub_apply, time_shift, ← sub_sub, mul_sub, zero_add] at ht
  have a := ht.add h.whiff.time
  rw [sub_add_cancel] at a
  have r : High p.J (ray y.2 - ray x.2) := by
    rw [high_pi_iff]
    intro i
    cases i using Fin.cases with
    | zero => simp [ray]
    | succ j => exact ray_high h hp hx p.J_le_T j ((h.spatial hp hx).apply j)
  cases p with
  | pace _ =>
    have v := h.loc
    rw [h.whiff.1, h.whiff.2, shift_zero] at v
    exact ⟨h.dv.pair v, h.stride⟩
  | wind _ _ => exact ⟨h.dv, a, r, ray_high h hp hx le_rfl 2 h₃, h.stride⟩

theorem from_grid (hp : p.Valid) (hx : ExactPrice 0 (radius x.2))
    (hl : p.windy → Low 0 (cylrad x.2))
    {a} (ha : Arc a) (m : ∀ t ∈ delta, p.grid.near x (a t)) :
    ∃ θ φ, Arc θ ∧ Arc φ ∧ ∀ t ∈ delta, p.Gust x (a t) (θ t) (φ t) := by
  cases p with
  | pace _ =>
    refine ⟨_, _, Arc.const 0, Arc.const 0, ?_⟩
    intro t ht
    obtain ⟨h, k⟩ := m t ht
    exact ⟨h.fst, whiff_zero _, by rw [shift_zero]; exact h.snd, k⟩
  | wind F b =>
    obtain ⟨φ, θ, X, hφ, hθ, _, h⟩ :=
      untwist (F := F) (b := b) hp.price hp.ne hp.j hx.price (hl trivial) ha m
    refine ⟨_, _, hθ, hφ, ?_⟩
    intro t ht
    obtain ⟨e, u, v, w, _⟩ := h t ht
    refine ⟨(m t ht).1, ⟨v, u⟩, ?_, (m t ht).2.2.2.2⟩
    rw [e]
    exact high_shift _ _ w

/-! ## Mileage -/

variable {e b : Step}

section

omit [AxK.Theory] [ArcTheory]

/-- Interpolate two poses along a disc. The occurrence of the second pose
gets to be as close to the first as wanted for mileage. -/
structure Bridge (p : Profile) (n : Ruler) (e b : Step) (θ φ : K) (r : ℝ) where
  t : K
  path : K → Step
  shift : K → K
  turn : K → K
  ap : Arc path
  ash : Arc shift
  atr : Arc turn
  high : High r t
  mem : t ∈ delta
  path0 : path 0 = e
  shift0 : shift 0 = 0
  turn0 : turn 0 = 0
  patht : path t = b
  shiftt : shift t = θ
  turnt : turn t = φ
  surge (i) : i ∈ delta → p.Surge n e (path i) (shift i) (turn i)

private theorem whiff_of {w : K} (h : p.whiff θ φ)
    (hu : High p.J (w * (p.μ * θ))) (hv : High p.J (w * φ)) :
    p.whiff (w * θ) (w * φ) := by
  cases p with
  | pace _ => simp [whiff, h.1, h.2]
  | wind _ _ => exact ⟨by rw [mul_left_comm]; exact hu, hv⟩

theorem Surge.bridge (h : P.Surge n e b θ φ) (k : P.Raises p) :
    Nonempty (Bridge p n e b θ φ (P.T - p.T)) := by
  have hθ : High P.J (p.μ * θ) := by
    cases P with
    | pace _ => simp [h.whiff.1]
    | wind _ _ => rw [← (k.wind trivial).2]; exact h.whiff.time
  have j := h.dv.pair (hθ.pair h.whiff.turn)
  obtain ⟨q, hq, j⟩ := j
  obtain ⟨s, hs, a⟩ := h.lab.pair h.time
  obtain ⟨d, hd, hds⟩ := exists_between (show P.T - p.T < min (q-p.J) (s-p.T) from
    lt_min (lt_of_le_of_lt k.gain (by linarith only [hq])) (by linarith only [hs]))
  obtain ⟨u, v⟩ := lt_min_iff.mp hds
  let z := mon d
  have ez : ExactPrice d z := ExactPrice.mon d
  have dz := ez.price.high hd
  let w (i : K) := i / z
  have aw : Arc w := by
    simp only [w, div_eq_mul_inv]
    exact Arc.id.mul (.const _)
  have w0 : w 0 = 0 := zero_div z
  have wz : w z = 1 := div_self ez.low.ne_zero
  refine ⟨⟨z, fun i => e + w i • (b-e), fun i => w i * θ, fun i => w i * φ,
    (Arc.const _).add (aw.smul (.const _)), aw.mul (.const _), aw.mul (.const _),
    dz, mem_delta.mpr (dz.mono (sub_nonneg.mpr k.le)), by simp [w0], by simp [w0],
    by simp [w0], by simp [wz], by simp [wz], by simp [wz], ?_⟩⟩
  intro i hi
  have dw : High (0-d) (w i) := (mem_delta.mp hi).div ez.low
  have f := (dw.smul_price j).mono (show p.J ≤ _ from by linarith only [u])
  have g := (dw.smul_price a).mono (show p.T ≤ _ from by linarith only [v])
  constructor
  · simpa using f.fst
  · exact whiff_of (h.whiff.down k) f.snd.fst f.snd.snd
  · have eq : ![w i * θ, w i * φ, 0] = w i • ![θ, φ, 0] := by
      ext l
      fin_cases l <;> simp
    simp only [Prod.snd_add, Prod.fst_add, add_sub_cancel_left, Prod.smul_snd, Prod.smul_fst,
      map_smul, eq, ← smul_sub]
    exact g.fst
  · simpa using g.snd

theorem Bridge.maps {r} (c : Bridge p n e b θ φ r) (hp : p.Valid) :
    MapsTo c.path delta (p.box n e) := fun i hi => (c.surge i hi).run hp

theorem Bridge.spin {r} (c : Bridge p n e b θ φ r) (hp : p.Valid) (i) (hi : i ∈ delta) :
    High 0 (c.turn i) :=
  (c.surge i hi).whiff.turn.mono hp.j

end

omit [AxK.Theory] in
theorem Bridge.gain {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {q : ℝ} (c : Bridge p n e b θ φ (q-p.T)) {f : K → A} (hf : Arc f)
    (h0 : f 0 = 0) (h : ∀ i ∈ delta, High p.T (f i)) :
    High q (f c.t) := by
  obtain ⟨a, ha, ht⟩ := c.high
  have g := hf.price_sub (fun i hi => (h i hi).price) c.mem zero_mem_delta
    (q := a) (by rwa [sub_zero])
  rw [h0, sub_zero] at g
  exact g.high (by linarith only [ha])

/-! ## Forward-only estimates -/

variable {Z : Step → K4}

namespace Drift

omit [ArcTheory] in
theorem there (h : p.Drift n Z e) (k : p.run n e b) : p.Drift n Z b := by
  obtain ⟨θ, φ, s⟩ := k.surge
  refine {
    rad := (h.gust s).rad h.valid h.rad
    stride := ?_
    valid := h.valid
    hol := k.box_eq.symm ▸ h.hol
    fast := ?_ }
  · intro _ hb
    have r := (h.stride (k.trans hb)).sub (h.stride k)
    rwa [← sub_div, sub_sub_sub_cancel_right] at r
  · intro c θ' φ' t
    have r := h.fast (s.trans t)
    rw [add_comm θ, add_comm φ, shift_add] at r
    exact r.sub_trans (high_shift _ _ (h.fast s).sub_symm)

theorem nearby (h : p.Drift n Z e) (k : p.run n e b) :
    p.grid.near (post Z e) (post Z b) :=
  have ⟨_, _, s⟩ := k.surge
  (h.gust s).to_grid h.valid h.rad

omit [ArcTheory] in
private theorem arc_radius (h : p.Drift n Z e) {r} (c : Bridge p n e b θ φ r) :
    Arc (fun i => radius (Z (c.path i))) := by
  have a := arc_shift (h.hol.arc c.ap (c.maps h.valid)) c.ash.neg c.atr.neg
    (fun i hi => (c.spin h.valid i hi).neg)
  have ht := (hol_srad h.rad.low).arc a (by
    intro i hi
    have t := high_shift (-(c.shift i)) (-(c.turn i)) (h.fast (c.surge i hi))
    rw [shift_neg] at t
    exact t.mono h.valid.t)
  simp only [srad_shift] at ht
  exact ht

theorem up (h : p.Drift n Z e) (k : P.Raises p) : P.Drift n Z e := by
  refine {
    rad := h.rad
    stride := ?_
    valid := k.valid h.valid
    hol := h.hol.mono (k.subset_box h.valid)
    fast := ?_ }
  · intro b hb
    obtain ⟨θ, φ, s⟩ := hb.surge
    obtain ⟨c⟩ := s.bridge k
    have a : Arc (fun i => (radius (Z (c.path i)) - radius (Z e)) / p.σ) := by
      simp only [div_eq_mul_inv]
      exact ((arc_radius h c).sub (.const _)).mul (.const _)
    rw [k.scale, ← c.patht]
    exact c.gain a (by simp [c.path0]) fun _ hi => h.stride (c.maps h.valid hi)
  · intro b θ φ s
    obtain ⟨c⟩ := s.bridge k
    have a := (h.hol.arc c.ap (c.maps h.valid)).sub
      (arc_shift (.const (Z e)) c.ash c.atr (c.spin h.valid))
    simpa only [c.patht, c.shiftt, c.turnt] using
      c.gain a (by simp [c.path0, c.shift0, c.turn0, shift_zero])
        fun i hi => h.fast (c.surge i hi)

end Drift

/-! ## Jacobian price -/

section

omit [AxK.Theory] [ArcTheory]

theorem exists_enough (p : Profile) (n : Ruler) : ∃ r, p.Enough n r := by
  obtain ⟨q, hq⟩ := exists_price (LinearMap.toMatrix' n.toLinearMap)
  refine ⟨max p.T (p.T-q), le_max_left .., ?_⟩
  rintro l ⟨s, hs, hl⟩
  have a := hq.mulVec hl
  rw [LinearMap.toMatrix'_mulVec] at a
  exact a.high (by linarith only [(max_lt_iff.mp hs).2])

theorem wide_box (hp : p.Valid) : WideZ (p.box n e) := by
  obtain ⟨r, hr⟩ := exists_enough p n
  refine ⟨r, ?_⟩
  intro b hb c hc
  have d := mem_disc.mp hc
  apply (mem_box.mp hb).trans
  exact (surge_zero_iff.mpr ⟨d.fst.mono (p.J_le_T.trans hr.le), hr.lab d.snd.fst,
    d.snd.snd.mono hr.le⟩).run hp

end

namespace Drift

omit [AxK.Theory] in
theorem hol_cortex (h : p.Drift n Z e) : Hol (p.cortex n Z) (p.box n e) := by
  intro a ha m
  have wide := wide_box (n := n) (e := e) h.valid
  have d (v : Coord K) :
      Arc (fun t => difZ (fun b => Z ((a t).1, b)) (a t).2 v) := by
    refine (h.hol.arc_difZ wide ha (.const (0, v)) m).congr ?_
    intro t ht
    have hd := (HasDifZ.const (a t).1).pair (HasDifZ.id (x := (a t).2) (v := v))
    exact (hd.comp (g := Z) (h.hol.atZ (wide.near (m ht)))).difZ.symm
  have mj : Arc (fun t => jac Z (a t)) := by
    intro i j
    cases j using Fin.lastCases with
    | last =>
      simp only [jac, basis4, pack, Matrix.of_apply, Fin.snoc_last]
      exact (d _).apply i
    | cast j =>
      simp only [jac, basis4, pack, Matrix.of_apply, Fin.snoc_castSucc]
      exact (d _).apply i
  simp only [cortex, div_eq_mul_inv]
  exact mj.detZ.mul (.const _)

end Drift

/-- A normalized correction. -/
def tweak (n : Ruler) (e : Step) (w : K4) : Step :=
  (e.1, e.2 + adjust n w)

section
omit [ArcTheory] [AxK.Theory]

theorem tweak_zero (n : Ruler) (e : Step) : tweak n e 0 = e := by simp [tweak]

theorem tweak_surge {w : K4} :
    p.Surge n e (tweak n e w) 0 0 ↔ w ∈ disc p.T 0 := by
  simp only [surge_zero_iff, tweak, sub_self, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    mem_disc, sub_zero, ← high_un (x := w), High.zero, true_and]
  change High _ (n (n.symm _)) ∧ High _ (un w).2 ↔ _
  rw [n.apply_symm_apply]
  exact ⟨fun h => h.1.pair h.2, fun h => ⟨h.fst, h.snd⟩⟩

theorem Surge.tweak {w} (h : p.Surge n e b θ φ) (hw : w ∈ disc p.T 0) :
    p.Surge n e (Drizzle.Profile.tweak n b w) θ φ := by
  simpa only [add_zero] using h.trans (tweak_surge.mpr hw)

theorem arc_tweak {a w} (ha : Arc a) (hw : Arc w) : Arc (fun t => tweak n (a t) (w t)) :=
  ha.fst.pair (ha.snd.add (hw.linear (adjust n).toLinearMap))

theorem Surge.of_zero (h : p.Surge n e b 0 0) (hv : e.1 = b.1) :
    ∃ w ∈ disc p.T 0, Profile.tweak n e w = b := by
  let w := (adjust n).symm (b.2 - e.2)
  have eq : Profile.tweak n e w = b := by simp [Profile.tweak, w, hv]
  exact ⟨w, tweak_surge.mp (eq.symm ▸ h), eq⟩

end

/-- Position residual on the disc of corrections. -/
def residual (p : Profile) (n : Ruler) (Z : Step → K4) (k : Fin 3) (e : Step) (y w : K4) : K4 :=
  mark p.σ k (Z (tweak n e w)) - y

namespace Drift

omit [ArcTheory] in
theorem hol_residual (h : p.Drift n Z e) (k y) : Hol (p.residual n Z k e y) (disc p.T 0) := by
  intro a ha m
  have hz := h.hol.arc (arc_tweak (.const e) ha) fun _ ht =>
    (tweak_surge.mpr (m ht)).run h.valid
  exact ((mark_hol ..).arc hz (fun _ _ => mem_univ _)).sub (.const _)

theorem det_residual (h : p.Drift n Z e) (k y) :
    (jacmat (p.residual n Z k e y) 0).det = Z e k.succ * p.cortex n Z e := by
  have hz : HolAt (fun b => Z (e.1, b)) e.2 :=
    HolAt.comp (f := fun b => (e.1, b)) (g := Z)
      (h.hol.atZ ((wide_box h.valid).near here)) ((HolAt.const _).pair .id)
  exact jac_mark n hz p.σ k y

end Drift

omit [AxK.Theory] [ArcTheory] in
theorem Gust.mark_gap {z} (h : p.Gust x y θ φ) (g : p.Gust x z θ φ)
    (hp : p.Valid) (hx : ExactPrice 0 (radius x.2)) (k : Fin 3) :
    High p.T (mark p.σ k y.2 - mark p.σ k z.2) := by
  have d := h.stride.sub g.stride
  unfold Zones.stride at d
  rw [← sub_div, sub_sub_sub_cancel_right] at d
  exact mark_high k (h.rad hp hx).price (g.rad hp hx).price (h.loc.sub_trans g.loc.sub_symm) d

theorem Drift.cost (h : p.Drift n Z e) : Price 0 (p.cortex n Z e) := by
  obtain ⟨k, hk⟩ := pivot h.rad.low
  let y := mark p.σ k (Z e)
  have d := (jac_price (h.hol_residual k y) (fun _ hw =>
    ((h.gust (tweak_surge.mpr hw)).mark_gap (h.gust (.refl ..)) h.valid h.rad k).price)).detZ
  rw [mul_zero, h.det_residual] at d
  simpa only [sub_zero, mul_div_cancel_left₀ _ hk.ne_zero] using d.div hk

/-! ## Re-centering and inverting -/

namespace Trust

theorem up (h : p.Trust n Z e) (k : P.Raises p) : P.Trust n Z e :=
  ⟨h.toDrift.up k, by simpa only [cortex, k.scale] using h.det, fun a => h.off (k.wind a).1⟩

theorem there (h : p.Trust n Z e) (hb : p.run n e b) : p.Trust n Z b := by
  refine ⟨h.toDrift.there hb, ?_, ?_⟩
  · obtain ⟨θ, φ, s⟩ := hb.surge
    obtain ⟨c⟩ := s.bridge (.refl p)
    have a := h.toDrift.hol_cortex.arc c.ap (c.maps h.valid)
    have d := a.high_sub (fun _ hi => (h.toDrift.there (c.maps h.valid hi)).cost)
      c.mem zero_mem_delta
    rw [c.patht, c.path0] at d
    simpa using h.det.add d
  · cases p with
    | pace _ => exact False.elim
    | wind F q =>
      intro w
      have d := wind_cyl (F := F) (b := q) h.valid.price h.valid.ne h.valid.j
        (h.toDrift.nearby hb) h.rad.price (h.off w)
      simpa [post] using (h.off w).add (d.mono h.valid.t)

private theorem offset (h : p.Trust n Z e) {θ' φ'}
    (g : p.Gust (post Z e) y θ φ) (g' : p.Gust (post Z e) y θ' φ') :
    High p.T (![θ, φ, 0] - ![θ', φ', 0]) := by
  by_cases w : p.windy
  · obtain ⟨d, r⟩ := recover h.rad.price (h.off w)
      ((g.whiff.turn.sub g'.whiff.turn).mono h.valid.j)
      (g.loc.sub_symm.sub_trans g'.loc)
    rw [high_pi_iff]
    intro i
    fin_cases i
    · exact d
    · exact r
    · simp
  · cases p with
    | wind _ _ => exact False.elim (w trivial)
    | pace _ => simp [g.whiff.1, g.whiff.2, g'.whiff.1, g'.whiff.2]

theorem matches_surge (h : p.Trust n Z e) (hb : p.run n e b) (θ φ) :
    p.Surge n e b θ φ ↔ p.Gust (post Z e) (post Z b) θ φ := by
  refine ⟨h.toDrift.gust, fun g => ?_⟩
  obtain ⟨_, _, s⟩ := hb.surge
  exact ⟨g.dv, g.whiff, s.lab.sub_trans (offset h (h.toDrift.gust s) g), s.time⟩

variable {k : Fin 3}

private theorem pivot_gap (h : p.Trust n Z e) (g : p.Gust (post Z e) y θ φ) (k : Fin 3) :
    High 0 (y.2 k.succ - Z e k.succ) :=
  ((g.spatial h.valid h.rad).mono h.valid.j).apply k

theorem unit (h : p.Trust n Z e) (hk : Low 0 (Z e k.succ)) (s : p.Surge n e b θ φ)
    (g : p.Gust (post Z e) y θ φ) :
    UnitDisc p.T (p.residual n Z k b (mark p.σ k y.2)) := by
  have hb := h.there (s.run h.valid)
  have hk' : Low 0 (Z b k.succ) := by
    simpa [post] using hk.add (pivot_gap h (h.toDrift.gust s) k)
  refine ⟨hb.toDrift.hol_residual .., ?_, ?_⟩
  · intro w hw
    rw [mem_disc, sub_zero]
    exact (h.toDrift.gust (s.tweak hw)).mark_gap g h.valid h.rad k
  · rw [hb.toDrift.det_residual]
    simpa using hk'.mul hb.det

theorem eq (h : p.Trust n Z e) (hb : p.run n e b) (he : post Z e = post Z b) : e = b := by
  have hv : e.1 = b.1 := congrArg (fun x : Pin => x.1) he
  have hz : Z e = Z b := congrArg Prod.snd he
  have s := Surge.refl p n e
  have g := h.toDrift.gust s
  have t := (h.matches_surge hb 0 0).mpr (by rw [← he]; exact g)
  obtain ⟨w, hw, hb⟩ := t.of_zero hv
  obtain ⟨k, hk⟩ := pivot h.rad.low
  have ew := (h.unit hk s g).inj hw mem_disc_self (by simp [residual, tweak_zero, hb, hz])
  rwa [ew, tweak_zero] at hb

theorem inj (h : p.Trust n Z e) : InjOn (post Z) (p.box n e) :=
  fun _ hb _ hc => (h.there hb).eq ((run.symm hb).trans hc)

private theorem solve (h : p.Trust n Z e) (hk : Low 0 (Z e k.succ))
    (s : p.Surge n e b θ φ) (g : p.Gust (post Z e) y θ φ)
    {w} (hw : w ∈ disc p.T 0)
    (eq : p.residual n Z k b (mark p.σ k y.2) w = 0) :
    Z (tweak n b w) = y.2 := by
  have d := (pivot_gap h (h.toDrift.gust (s.tweak hw)) k).add (pivot_gap h g k)
  rw [sub_add_sub_comm, ← two_mul] at d
  have two : Low 0 (2:K) := ExactPrice.one.low.of_abs_le (by norm_num)
  have l := two.mul hk
  rw [add_zero] at l
  have u := l.add d
  rw [add_sub_cancel] at u
  exact mark_inj h.valid.ne (sub_eq_zero.mp eq) u.ne_zero

private theorem family (h : p.Trust n Z e) {a b} {θ φ : K → K}
    (ha : Arc a) (g : ∀ i ∈ delta, p.Gust (post Z e) (a i) (θ i) (φ i))
    (hb : Arc b) (s : ∀ i ∈ delta, p.Surge n e (b i) (θ i) (φ i))
    (v : ∀ i, (b i).1 = (a i).1) :
    ∃ c, Arc c ∧ ∀ i ∈ delta, p.run n e (c i) ∧ post Z (c i) = a i := by
  obtain ⟨k, hk⟩ := pivot h.rad.low
  let R i := p.residual n Z k (b i) (mark p.σ k (a i).2)
  have u (i) (hi : i ∈ delta) : UnitDisc p.T (R i) :=
    h.unit hk (s i hi) (g i hi)
  choose! w hw hr using fun i hi => (u i hi).root
  have run (i) (hi : i ∈ delta) {z} (hz : z ∈ disc p.T 0) :=
    ((s i hi).tweak hz).run h.valid
  have aw : Arc w := by
    refine arc_implicit p.T p.T R (.const 0) (hw 0 zero_mem_delta) hr ?_ ?_ ?_
    · intro z az mz
      have hz := h.hol.arc (arc_tweak hb az) fun i hi => run i hi (mz i hi)
      exact ((mark_hol ..).arc hz (fun _ _ => mem_univ _)).sub
        ((mark_hol ..).arc ha.snd (fun _ _ => mem_univ _))
    · exact fun i hi => (u i hi).bound
    · intro i hi z hz q _ gap
      apply Price.sub_symm
      exact (u i hi).price hz (hw i hi) (by rwa [hr i hi, sub_zero])
  refine ⟨_, arc_tweak (n := n) hb aw, fun i hi =>
    ⟨run i hi (hw i hi), Prod.ext (v i) ?_⟩⟩
  exact solve h hk (s i hi) (g i hi) (hw i hi) (hr i hi)

theorem invert (h : p.Trust n Z e) {a} (ha : Arc a)
    (ma : ∀ t ∈ delta, p.grid.near (post Z e) (a t)) :
    ∃ c, Arc c ∧ ∀ i ∈ delta, p.run n e (c i) ∧ post Z (c i) = a i := by
  obtain ⟨θ, φ, hθ, hφ, g⟩ := from_grid (x := post Z e) h.valid h.rad h.off ha ma
  let d (i) := ![θ i, φ i, 0]
  have ad : Arc d := by
    intro j
    fin_cases j
    · exact hθ
    · exact hφ
    · exact Arc.const 0
  let b (i) : Step := ((a i).1, e.2.1 + n.symm (d i), e.2.2)
  have ab : Arc b :=
    ha.fst.pair (((Arc.const _).add (ad.linear n.symm.toLinearMap)).pair (.const _))
  refine family h ha g ab (fun i hi => ?_) (fun _ => rfl)
  exact ⟨(g i hi).dv, (g i hi).whiff, by simp [b, d], by simp [b]⟩

theorem full (h : p.Trust n Z e) :
    BijOn (post Z) (p.box n e) {x | p.grid.near (post Z e) x} := by
  refine ⟨fun _ => h.toDrift.nearby, h.inj, ?_⟩
  intro x hx
  obtain ⟨c, _, m⟩ := h.invert (.const x) (fun _ _ => hx)
  exact ⟨_, m 0 zero_mem_delta⟩

theorem on_cut (h : p.Trust n Z e) {c s q} (k : p.Cut n Z e c s q) :
    Ticket p.grid s c e q := by
  have pos : EqOn (pin c) (post Z) (cloud p.grid s e) :=
    fun _ hb => Prod.ext rfl (k.pos _ hb)
  constructor
  · intro b hb
    rw [pos hb]
    exact (k.iff_mem (k.sub hb)).mpr hb
  · intro b ab mb
    have a : Arc (fun t => post Z (b t)) :=
      ab.fst.pair ((h.hol.mono k.sub).arc ab mb)
    exact a.congr fun _ ht => (pos (mb ht)).symm
  · intro a t ha ht he ma
    obtain ⟨b, hb, m⟩ := h.invert ha (fun _ hi => k.near _ (ma hi))
    have mb : MapsTo b delta (cloud p.grid s e) :=
      fun i hi => (k.iff_mem (m i hi).1).mp ((m i hi).2.symm ▸ ma hi)
    exact ⟨b, hb, h.inj (m t ht).1 here (by rw [(m t ht).2, he, pos k.self]),
      fun i hi => (pos (mb hi)).trans (m i hi).2,
      fun _ hi _ hj => k.pair _ (mb hi) _ (mb hj)⟩

end Trust
end Profile
end

section

open Set ZoomCalc Room Room.Zones DSL Stave
open Heel Geod
open scoped Matrix

section

variable [Zoom]

/-! ## Normalizing tanks -/

namespace Fresh

variable {h : ℝ} {g : Background K} {z : Phase K} {s : K}

private theorem rebase {B : ℝ} {v r L} (reach : Reaches g z s)
    (k : Tank ⟨1, v⟩ (K.real B) r L g (track g z s) s)
    (p : PrefixBudget (K.real B) L) (low : Low h r) (fv : fits v) :
    Fresh h g z s := by
  obtain ⟨C, hC, d, u⟩ := fv
  have c : 0 < K.real C := by simpa using K.real_strictMono hC
  have vpos : 0 < v := k.pos_p
  rw [abs_of_pos vpos] at d u
  have bp : 0 ≤ K.real B := zero_le_one.trans k.one_le
  refine ⟨reach, B+B*C, r, L, ?_⟩
  rw [map_add, map_mul]
  have bd := le_add_of_nonneg_right (a := K.real B) (mul_nonneg bp c.le)
  refine ⟨?_, fun t ht => (p t ht).trans bd, low⟩
  refine {
    pos_x := zero_lt_one
    pos_p := zero_lt_one
    one_le := k.one_le.trans bd
    pos_r := k.pos_r
    le_one := k.le_one
    major := k.major
    lifts_major := k.lifts_major
    budget := k.budget.trans bd
    lifts := k.lifts
    time := ?_
    momentum := ?_
    breathes := k.breathes
    bounds := ?_
  }
  · have a : |s| * v ≤ K.real B := by
      rw [mul_comm]
      simpa [Scale.time, abs_mul, abs_of_pos vpos] using k.time
    have d' := (mul_le_mul_of_nonneg_left d (abs_nonneg s)).trans a
    rw [← div_eq_mul_inv, div_le_iff₀ c] at d'
    simpa [Scale.time, units] using d'.trans (le_add_of_nonneg_left bp)
  · intro _ ht
    rw [units, mul_one]
    exact (k.momentum ht).trans ((mul_le_mul_of_nonneg_left u bp).trans
      (le_add_of_nonneg_left bp))
  · intro t x ht hx
    have b := k.bounds ht hx
    exact ⟨b.det_ne, b.val.trans bd, b.inv.trans bd, b.grad.trans bd, b.hess⟩

theorem from_fuel {C : ℝ} {r lam} (k : Round.Fuel g z s (K.real C) r)
    (fit : fits lam) (low : Low h r) :
    Fresh h g (Round.rescale lam z) (s / lam) := by
  obtain ⟨c, hc, d, u⟩ := fit
  have cp : 0 < K.real c := by simpa using K.real_strictMono hc
  have nz := abs_pos.mp ((inv_pos.mpr cp).trans_le d)
  obtain ⟨L, t, p⟩ := k.tank lam nz
  exact rebase (k.reach lam nz) t p low ⟨c, hc, by simpa, by simpa⟩

theorem from_safe {v} (k : Safe h ⟨1, v⟩ g z s) (fv : fits v) :
    Fresh h g z s := by
  obtain ⟨_, _, _, t, p, l⟩ := k.tank
  exact rebase k.reach t p (by simpa using l) fv

theorem for_safe (k : Fresh h g z s) (hh : 0 ≤ h)
    (hol : ∀ t ∈ Icc 0 1, Hol g (disc h (track g z s t).1)) :
    Safe h units g z s := by
  obtain ⟨B, r, L, t, p, l⟩ := k.tank
  have a : Price (-h) (1:K) := Price.one.mono (neg_nonpos.mpr hh)
  have b : Low h (1:K) := ExactPrice.one.low.mono hh
  exact ⟨hh, ⟨a, a, b, b⟩, k.reach, ⟨B, r, L, t, p, by simpa [units]⟩, hol⟩

theorem time (k : Fresh h g z s) : Price 0 s := by
  obtain ⟨B, _, _, t, _⟩ := k.tank
  exact (Price.real B).of_abs_le (by
    simpa [Scale.time, units] using t.time.trans (le_abs_self _))

theorem lifts (k : Fresh h g z s) : LiftsOn (track g z s) (Icc 0 1) :=
  have ⟨_, _, _, t, _⟩ := k.tank
  t.lifts

private theorem det [GenericTheory] {B : ℝ} {m : Mat4 K}
    (p : Cart.size m ≤ K.real B) (q : Cart.size m⁻¹ ≤ K.real B) (nz : m.det ≠ 0) :
    ExactPrice 0 m.det := by
  have pm := Cart.price_size.mp ((Price.real B).of_le (Cart.size_nonneg _) p)
  have qm := Cart.price_size.mp ((Price.real B).of_le (Cart.size_nonneg _) q)
  have b := qm.detZ
  rw [Matrix.det_nonsing_inv, mul_zero] at b
  refine ⟨by simpa using pm.detZ, fun h => (ExactPrice.one (A := K)).low ?_⟩
  simpa [nz] using h.mul_price b

theorem metric [GenericTheory] (k : Fresh h g z s) {t} (ht : t ∈ Icc 0 1) :
    ExactPrice 0 (g (track g z s t).1).det := by
  obtain ⟨_, _, _, tk, _⟩ := k.tank
  have b := tk.bounds (x := (track g z s t).1) ht (by
    simpa [Cart.size_zero, units] using tk.pos_r.le)
  exact det b.val b.inv b.det_ne

end Fresh

/-! ## Shifted metric probes -/

open AxK

namespace Profile

variable [AxK.Theory] {p P : Profile} {g : K → Background K}

namespace Mist

variable {x : Pin}

theorem from_pull (hp : p.Valid)
    (hol : Hol (fun a : K × K × K × K4 => g a.1 (shift a.2.1 a.2.2.1 a.2.2.2))
      {a | High p.J (a.1 - x.1) ∧ p.whiff a.2.1 a.2.2.1 ∧ a.2.2.2 ∈ disc p.T x.2}) :
    p.Mist g x := by
  intro v θ φ y hv hθ hφ hy m
  have a := arc_shift hy hθ.neg hφ.neg
    (fun i hi => ((m i hi).2.1.turn.mono hp.j).neg)
  have r := hol.arc (hv.pair (hθ.pair (hφ.pair a))) (by
    intro i hi
    obtain ⟨dv, w, h⟩ := m i hi
    have d := high_shift (-(θ i)) (-(φ i)) h
    rw [shift_neg] at d
    exact ⟨dv, w, d⟩)
  simpa only [← shift_add, add_neg_cancel, shift_zero] using r

theorem from_hol {F : Frame}
    (hol : Hol (Function.uncurry g) (disc F.T x)) :
    (pace F).Mist g x := by
  intro v θ φ y hv _ _ hy m
  refine hol.arc (hv.pair hy) ?_
  intro i hi
  obtain ⟨dv, w, h⟩ := m i hi
  rw [w.1, w.2, shift_zero] at h
  exact dv.pair h

theorem there (h : p.Mist g x) {y : Pin} {θ φ}
    (dv : High p.J (y.1 - x.1)) (w : p.whiff θ φ)
    (hy : High p.T (y.2 - shift θ φ x.2)) : p.Mist g y := by
  intro v θ' φ' z hv hθ hφ hz m
  refine h hv (hθ.add (.const θ)) (hφ.add (.const φ)) hz ?_
  intro i hi
  obtain ⟨d, w', u⟩ := m i hi
  rw [shift_add]
  exact ⟨d.sub_trans dv, w'.add w, u.sub_trans (high_shift _ _ hy)⟩

theorem hol (h : p.Mist g x) : Hol (g x.1) (disc p.T x.2) := by
  intro z hz m
  refine h (.const x.1) (.const 0) (.const 0) hz ?_
  intro i hi
  exact ⟨by simp, whiff_zero _, by rw [shift_zero]; exact m hi⟩

omit [AxK.Theory] in
theorem up (h : p.Mist g x) (k : P.Raises p) : P.Mist g x :=
  fun _ _ _ _ hv hθ hφ hy m => h hv hθ hφ hy fun i hi =>
    have ⟨d, w, u⟩ := m i hi; ⟨d.mono k.J_le, w.down k, u.mono k.le⟩

end Mist
end Profile

section

variable [AxK.Theory]

theorem blow_zero (z : Phase K) : blow 0 0 z = z := by
  simp [blow, shift_zero, rot_zero]

theorem blow_add (θ θ' φ φ') (z : Phase K) :
    blow (θ+θ') (φ+φ') z = blow θ φ (blow θ' φ' z) := by
  simp [blow, shift_add, rot_add]

theorem high_blow {q} {x y : Phase K} (θ φ) (h : High q (x-y)) :
    High q (blow θ φ x - blow θ φ y) := by
  have a : High q (rot φ x.2 - rot φ y.2) := by
    rw [← rot_sub]
    exact high_rot _ h.snd
  exact (high_shift θ φ h.fst).pair a

theorem arc_blow {z θ φ} (hz : Arc z) (hθ : Arc θ) (hφ : Arc φ)
    (high : ∀ i ∈ delta, High 0 (φ i)) :
    Arc (fun i => blow (θ i) (φ i) (z i)) :=
  (arc_shift hz.fst hθ hφ high).pair (arc_rot hz.snd hφ high)

theorem lifts_blow {z : K → Phase K} {U} (h : LiftsOn z U) (θ φ) :
    LiftsOn (fun i => blow θ φ (z i)) U := by
  simp only [blow, shift, shiftT_eq_add_smul, ← rotM_mulVec]
  exact (((LiftsOn.const _).mulVec h.fst).add (.const _)).pair ((LiftsOn.const _).mulVec h.snd)

end

/-! ## Moving along paths -/

theorem units_path : Scale.Path (fun _ => units) :=
  ⟨.const _, .const _, .const _, .const _⟩

theorem units_un (z : Phase K) : units.un z = z := by simp [Scale.un, units]

namespace Profile

variable {p P : Profile} {n : Ruler} {e b : Step}

theorem arc_surge {a} (ha : Arc a) (m : MapsTo a delta (p.box n e)) :
    ∃ θ φ, Arc θ ∧ Arc φ ∧ ∀ i ∈ delta, p.Surge n e (a i) (θ i) (φ i) := by
  cases p with
  | pace _ => exact ⟨_, _, .const 0, .const 0, fun _ hi => run.surge_pace (m hi)⟩
  | wind _ _ =>
    have d := (ha.snd.fst.sub (.const e.2.1)).linear n.toLinearMap
    exact ⟨_, _, d.apply 0, d.apply 1, fun _ hi => run.surge_wind (m hi)⟩

namespace Rain

variable [AxK.Theory] {g : K → Background K} {z : Step → Phase K} {s : Step → K}

theorem there (h : p.Rain n g z s e) (k : p.run n e b) : p.Rain n g z s b := by
  obtain ⟨θ, φ, u⟩ := k.surge
  refine ⟨h.valid, fun r => h.fresh (k.trans r), ?_, ?_⟩
  · exact fun t ht => (h.mist t ht).there u.dv u.whiff (h.swing u t ht).fst
  · intro b' θ' φ' v t ht
    have a := h.swing (u.trans v) t ht
    rw [add_comm θ, add_comm φ, blow_add] at a
    exact a.sub_trans (high_blow _ _ (h.swing u t ht).sub_symm)

theorem safe_there (h : p.Rain n g z s e) (k : p.run n e b) :
    Safe p.T units (g b.1) (z b) (s b) :=
  (h.fresh k).for_safe h.valid.t fun t ht => ((h.there k).mist t ht).hol

omit [AxK.Theory] in
/-- Arc of metrics, without yet needing the path itself to be analytic. -/
theorem metric_arc (h : p.Rain n g z s e) {t} (ht : t ∈ Icc 0 1)
    {a} (ha : Arc a) (m : MapsTo a delta (p.box n e))
    {y} (hy : Arc y) (my : ∀ i ∈ delta, High p.T (y i - (pass g z s t (a i)).1)) :
    Arc (fun i => g (a i).1 (y i)) := by
  obtain ⟨θ, φ, hθ, hφ, u⟩ := arc_surge ha m
  exact h.mist t ht ha.fst hθ hφ hy fun i hi =>
    ⟨(u i hi).dv, (u i hi).whiff, (my i hi).sub_trans (h.swing (u i hi) t ht).fst⟩

variable [Geod.Theory]

/-- Follow a congruence probe, controlling the corridor by the shifted
base trajectory. -/
theorem path (h : p.Rain n g z s e) (hz : Hol z (p.box n e)) (hs : Hol s (p.box n e))
    (t) (ht : t ∈ Icc 0 1) : Hol (pass g z s t) (p.box n e) := by
  intro a ha m
  have az := hz.arc ha m
  obtain ⟨θ, φ, hθ, hφ, u⟩ := arc_surge ha m
  let c i j := blow (θ i) (φ i) (pass g z s j e)
  have ac (j) : Arc (fun i => c i j) :=
    arc_blow (.const _) hθ hφ fun i hi => (u i hi).whiff.turn.mono h.valid.j
  have r : Corridor p.T (fun _ => units) (fun i => g (a i).1)
      (fun i => z (a i)) (fun i => s (a i)) c := by
    refine {
      reach := fun _ hi => (h.fresh (m hi)).reach
      tank := ?_
      close := ?_
      scales := units_path
      time := hs.arc ha m
      momentum := az.snd
      lifts := fun _ _ => lifts_blow (h.fresh here).lifts _ _
      center := fun j _ => (ac j).sub (az.fst.pair (.const _))
      metric := ?_
    }
    · intro _ hi
      obtain ⟨_, _, _, k, _, l⟩ := (h.fresh (m hi)).tank
      exact ⟨_, _, _, k, l⟩
    · intro i hi j hj
      rw [units_un]
      exact h.swing (u i hi) j hj
    · intro j hj v av hv
      simp only [units, one_smul]
      refine h.mist j hj ha.fst hθ hφ ((ac j).fst.add av) ?_
      intro i hi
      refine ⟨(u i hi).dv, (u i hi).whiff, ?_⟩
      simpa [c, blow] using hv i hi
  have g' := (r.arc t ht).add (az.fst.pair (.const 0))
  simp only [sub_add_cancel] at g'
  exact g'

variable [ArcTheory]

theorem up (h : p.Rain n g z s e) (hz : Hol z (p.box n e)) (hs : Hol s (p.box n e))
    (k : P.Raises p) : P.Rain n g z s e := by
  refine ⟨k.valid h.valid, fun r => (h.fresh (r.down k h.valid)).mono k.le,
    fun t ht => (h.mist t ht).up k, ?_⟩
  intro b θ φ u t ht
  obtain ⟨c⟩ := u.bridge k
  have a := ((h.path hz hs t ht).arc c.ap (c.maps h.valid)).sub
    (arc_blow (.const (pass g z s t e)) c.ash c.atr (c.spin h.valid))
  simpa only [c.patht, c.shiftt, c.turnt] using
    c.gain a (by simp [c.path0, c.shift0, c.turn0, blow_zero])
      fun i hi => h.swing (c.surge i hi) t ht

theorem clear [GenericTheory] (h : p.Rain n g z s e)
    (hz : Hol z (p.box n e)) (hs : Hol s (p.box n e))
    (t) (ht : t ∈ Icc 0 1) : p.Clear n g z s e t := by
  have path' := h.path hz hs t ht
  have metric : Hol (fun b => g b.1 (pass g z s t b).1) (p.box n e) :=
    fun _ ha m => h.metric_arc ht ha m (path'.arc ha m).fst (by simp)
  refine ⟨path', metric, ?_⟩
  intro a ha m
  have d (i) (hi : i ∈ delta) : ExactPrice 0 (g (a i).1 (pass g z s t (a i)).1).det :=
    (h.fresh (m hi)).metric ht
  have v := (metric.arc ha m).matrix_invZ (fun i hi => (d i hi).price) (d 0 zero_mem_delta).low
  exact (v.mulVecZ (path'.arc ha m).snd).neg

end Rain
end Profile

/-! ## Launch momentum along paths -/

/-- Common price. -/
def level (f : K → K) : Prop := ∃ q, ∀ i ∈ delta, ExactPrice q (f i)

theorem fixed.level {U f} (h : fixed U f) {a} (m : MapsTo a delta U) :
    level (fun i => f (a i)) :=
  h.imp fun _ k _ hi => k _ (m hi)

namespace level

variable {f g : K → K}

theorem add (h : level f) (k : level g) (pf : ∀ i ∈ delta, 0 ≤ f i) (pg : ∀ i ∈ delta, 0 ≤ g i) :
    level (fun i => f i + g i) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  refine ⟨min p q, fun i hi => ?_⟩
  refine ⟨((hp i hi).price.mono (min_le_left ..)).add ((hq i hi).price.mono (min_le_right ..)), ?_⟩
  rcases le_total p q with l|l
  · rw [min_eq_left l]
    exact (hp i hi).low.of_abs_le (by
      rw [abs_of_nonneg (pf i hi)]
      exact (le_add_of_nonneg_right (pg i hi)).trans (le_abs_self _))
  · rw [min_eq_right l]
    exact (hq i hi).low.of_abs_le (by
      rw [abs_of_nonneg (pg i hi)]
      exact (le_add_of_nonneg_left (pf i hi)).trans (le_abs_self _))

theorem sqrt (h : level f) (pf : ∀ i ∈ delta, 0 ≤ f i) :
    level (fun i => K.sqrt (f i)) :=
  have ⟨_, hq⟩ := h; ⟨_, fun i hi => (hq i hi).sqrt (pf i hi)⟩

theorem arc_sqrt [ElemTheory] (h : level f) (a : Arc f) :
    Arc (fun i => K.sqrt (f i)) :=
  have ⟨_, hq⟩ := h
  a.sqrt (hq 0 zero_mem_delta).low fun i hi => (hq i hi).price.sub (hq 0 zero_mem_delta).price

variable [ArcTheory]

theorem arc_div (h : level g) (a : Arc f) (b : Arc g) : Arc (fun i => f i / g i) :=
  have ⟨_, hq⟩ := h
  a.div b (fun i hi => (hq i hi).price) (hq 0 zero_mem_delta).low

theorem arc_mat {m : K → Mat4 K} (h : level (fun i => (m i).det)) (a : Arc m) :
    Arc (fun i => (m i)⁻¹) :=
  have ⟨_, hq⟩ := h
  a.matrix_invZ (fun i hi => (hq i hi).price) (hq 0 zero_mem_delta).low

theorem steady (h : level f) (a : Arc f) : Geod.Steady f := by
  obtain ⟨_, hq⟩ := h
  intro i hi
  simpa only [sub_self] using (a.high_sub (fun i hi => (hq i hi).price) hi zero_mem_delta).div
    (hq 0 zero_mem_delta).low

end level

theorem arc_pack {x : K → Launch K} {t : K → K} (hx : Arc x) (ht : Arc t) :
    Arc (fun i => pack (x i) (t i)) :=
  (hx.pair ht).linear un.symm.toLinearMap

theorem arc_bil {m : K → Mat4 K} {x y} (hm : Arc m) (hx : Arc x) (hy : Arc y) :
    Arc (fun i => Geod.bil (m i) (x i) (y i)) :=
  Arc.sum (s := Finset.univ) fun j _ => (hx.apply j).mul ((hm.mulVecZ hy).apply j)

/-- Consequences at sockets along any path. -/
structure Smooth (f : K → Socket K) : Prop where
  frame : Geod.Steady (fun i => (f i).E.det)
  b : Geod.Steady (fun i => (f i).b)
  delta : Geod.Steady (fun i => (f i).delta)
  root : Arc (fun i => (f i).root)

theorem smooth [ArcTheory] [ElemTheory] (f : K → Socket K)
    (ag : Arc (fun i => (f i).g)) (ae : Arc (fun i => (f i).E)) (ak : Arc (fun i => (f i).k))
    (pg : level (fun i => (f i).g.det)) (pe : level (fun i => (f i).E.det))
    (pb : level (fun i => (f i).b)) (pd : level (fun i => (f i).delta))
    (sb : ∀ i ∈ delta, 0 ≤ (f i).b) (sd : ∀ i ∈ delta, 0 ≤ (f i).delta) :
    Smooth f := by
  have l := (pe.arc_mat ae).transposeZ
  have r := pg.arc_mat ag
  have n : Arc (fun i => (f i).n) := l.mulVecZ (.const _)
  have p : Arc (fun i => (f i).P) := l.mulVecZ (arc_pack ak (.const _))
  have a : Arc (fun i => (f i).a) := arc_bil r n n
  have b : Arc (fun i => (f i).b) := (arc_bil r n p).neg
  have c : Arc (fun i => (f i).c) := arc_bil r p p
  have d : Arc (fun i => (f i).delta) := (b.pow 2).sub (a.mul c)
  refine ⟨pe.steady ae.detZ, pb.steady b, pd.steady d, ?_⟩
  simp only [Socket.root_def]
  have fee := pb.add (pd.sqrt sd) sb fun _ _ => K.sqrt_nonneg _
  exact p.add ((fee.arc_div c (b.add (pd.arc_sqrt d))).smul n)

theorem hol_duration {U} : Hol duration U := fun _ h _ => h.snd.snd

theorem position (d : K → Guide K) (e) :
    (pass (ambient d) (start d) duration 1 e).1 = pose d e := by
  rw [pass, track_one]; rfl

/-! ## Flying -/

namespace Profile.Flies

variable {p P : Profile} {n : Ruler} {e : Step} {d : K → Guide K}

private theorem transport (h : p.Flies n d e) {b}
    (k : P.Rain n (ambient d) (start d) duration b)
    (sub : P.box n b ⊆ p.box n e) :
    P.Flies n d b :=
  ⟨k, h.q.mono sub, h.lead.mono sub, h.j.mono sub, fun _ hb => h.pos_b _ (sub hb),
   fun _ hb => h.pos_delta _ (sub hb), h.det.mono sub, h.b.mono sub, h.delta.mono sub⟩

theorem there [AxK.Theory] (h : p.Flies n d e) {b} (k : p.run n e b) :
    p.Flies n d b :=
  transport h (h.toRain.there k) (fun _ => k.trans)

variable [ArcTheory] {a : K → Step}

private theorem arc_frame (h : p.Flies n d e) (ha : Arc a) (m : MapsTo a ZoomCalc.delta (p.box n e)) :
    Arc (fun i => (socket d (a i)).E) := by
  have wide := wide_box (n := n) (e := e) h.valid
  have diff (v) : Arc (fun i => difZ (d (a i).1).q (a i).2.1 v) := by
    refine (h.q.arc_difZ wide ha (.const (0, v, 0)) m).congr ?_
    intro i hi
    have hd := (HasDifZ.const (a i).1).pair
      ((HasDifZ.id (x := (a i).2.1) (v := v)).pair (.const (a i).2.2))
    exact (hd.comp (g := fun x : Step => (d x.1).q x.2.1)
      (h.q.atZ (wide.near (m hi)))).difZ.symm
  intro j k
  exact (arc_pack (x := fun i l => difZ (d (a i).1).q (a i).2.1 (Pi.single l 1) j)
    (fun _ => (diff _).apply j) ((h.lead.arc ha m).apply j)).apply k

variable [GenericTheory] [ElemTheory]

theorem socket_result (h : p.Flies n d e) (ha : Arc a) (m : MapsTo a ZoomCalc.delta (p.box n e)) :
    Smooth (fun i => socket d (a i)) := by
  have zero : (0:K) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine smooth _ ?_ (arc_frame h ha m) (h.j.arc ha m) ?_ (h.det.level m)
    (h.b.level m) (h.delta.level m) (fun _ hi => (h.pos_b _ (m hi)).le)
    (fun _ hi => (h.pos_delta _ (m hi)).le)
  · refine h.toRain.metric_arc zero ha m (h.q.arc ha m) ?_
    intro i _
    simp [pass, start, Guide.start]
  · refine ⟨0, fun _ hi => ?_⟩
    have v := (h.fresh (m hi)).metric zero
    rw [track_zero] at v
    exact v

theorem launch (h : p.Flies n d e) : Hol (start d) (p.box n e) :=
  fun _ ha m => (h.q.arc ha m).pair (h.socket_result ha m).root

variable [AxK.Theory] [Geod.Theory]

theorem through (h : p.Flies n d e) :
    ∀ t ∈ Icc 0 1, p.Clear n (ambient d) (start d) duration e t :=
  h.toRain.clear h.launch hol_duration

theorem pose_hol (h : p.Flies n d e) : Hol (pose d) (p.box n e) := by
  have k := (h.through 1 (by simp)).phase.fst
  simpa only [position] using k

theorem to_drift (h : p.Flies n d e) (r : p.Rim n (pose d) e) : p.Drift n (pose d) e := by
  refine ⟨r, h.valid, h.pose_hol, ?_⟩
  intro _ _ _ s
  simpa only [blow, Prod.fst_sub, position] using (h.swing s 1 (by simp)).fst

theorem up (h : p.Flies n d e) (k : P.Raises p) : P.Flies n d e :=
  transport h (h.toRain.up h.launch hol_duration k) (k.subset_box h.valid)

end Profile.Flies

/-! ## To lens probes -/

private def offset (l : Launch K) (e : Step) : Step := (e.1, e.2.1 + l, e.2.2)

private theorem slide {h U b} (hb : Arc b) (m : MapsTo b delta U)
    {l : Launch K} (hl : High h l) :
    Arc (fun i => offset l (b i)) ∧ MapsTo (fun i => offset l (b i)) delta (apron h U) :=
  ⟨hb.fst.pair ((hb.snd.fst.add (.const l)).pair hb.snd.snd),
    fun _ hi => ⟨_, m hi, l, hl, rfl⟩⟩

theorem Silk.for_fringe {h f d U} (k : Silk f (apron h U))
    {b} (hb : Arc b) (m : MapsTo b delta U) (g : ∀ t ∈ delta, ok' h d f (b t)) :
    Fringe.Along h (fun t => f (b t).1) (fun t => d (b t).1) (fun t => (b t).2) := by
  constructor
  · intro t ht
    obtain ⟨_, le, z⟩ := g t ht
    exact ⟨z.wide.mono le, fun _ hl => z.slope _ (disc_anti le hl), z.bias_j, z.bias_tile⟩
  · intro l hl
    have m0 : MapsTo b delta (apron h U) := fun i hi =>
      ⟨_, m hi, 0, .zero, by simp⟩
    obtain ⟨a, ma⟩ := slide hb m hl
    exact ((k.tile.arc a ma).sub (k.tile.arc hb m0)).pair
      (((k.base.arc a ma).sub (k.base.arc hb m0)).pair
        ((k.tilt.arc a ma).pair ((k.focus.arc a ma).pair (k.bias.arc a ma))))

variable [AxK.Theory] {p : Profile} {n : Ruler} {d : K → Guide K} {e : Step} {h : ℝ}

theorem Profile.Flies.ready (k : p.Flies n d e) (ht : p.T ≤ h)
    {b} (hb : b ∈ p.box n e) (g : ok h d b) :
    (d b.1).Ready h units b.2 := by
  obtain ⟨_, le, _, z⟩ := g
  refine {
    wide := z.wide.mono le
    margin := ⟨z.margin.low_det.mono le, z.margin.pos_b, z.margin.low_b.mono le,
      z.margin.pos_delta, z.margin.low_delta.mono le⟩
    safe := ((k.fresh hb).mono ht).for_safe (k.valid.t.trans ht)
      (fun j hj => ((k.toRain.safe_there hb).hol j hj).mono (disc_anti ht))
    symm := fun j hj _ hx => z.symm j hj _ (disc_anti le hx)
  }

variable [GenericTheory] [ElemTheory] [ArcTheory] [Geod.Theory]

theorem Profile.Flies.for_guide (k : p.Flies n d e) (w : p.Enough n h)
    {b} (hb : Arc b) (m : MapsTo b ZoomCalc.delta (p.box n e))
    (g : ∀ t ∈ ZoomCalc.delta, ok h d (b t)) :
    Guide.Along h (fun _ => units) (fun t => d (b t).1) (fun t => (b t).2) := by
  have r := k.socket_result hb m
  have q' := k.q.arc hb m
  have phase := fun t ht => (k.through t ht).phase.arc hb m
  refine {
    ready := fun t ht => k.ready w.le (m ht) (g t ht)
    scales := units_path
    time := hb.snd.snd
    launch := ?_
    center := fun t ht => (phase t ht).sub (q'.pair (.const 0))
    metric := ?_
    steady_frame := r.frame
    steady_b := r.b
    steady_delta := r.delta
  }
  · intro l hl
    obtain ⟨a, ma⟩ := slide hb m hl
    have ma' := ma.mono_right (w.apron k.valid)
    exact ((k.q.arc a ma').sub q').pair ((k.lead.arc a ma').pair (k.j.arc a ma'))
  · intro j hj x hx
    have out := k.toRain.metric_arc hj hb m ((phase j hj).fst.add (.const x))
      (fun _ _ => by simpa using hx.mono w.le)
    exact out

section
omit [AxK.Theory] [GenericTheory] [ElemTheory] [ArcTheory] [Geod.Theory]

private theorem part (s : K) {j} (hj : j ∈ Icc (0:K) 1) : s * j ∈ uIcc 0 s := by
  rcases le_total 0 s with l|l
  · rw [uIcc_of_le l]
    exact ⟨mul_nonneg l hj.1, by simpa using mul_le_mul_of_nonneg_left hj.2 l⟩
  · rw [uIcc_of_ge l]
    exact ⟨by simpa using mul_le_mul_of_nonpos_left hj.2 l,
      mul_nonpos_of_nonpos_of_nonneg l hj.1⟩

theorem Spry.stable {o U} (k : Spry o U) {b} (m : MapsTo b delta U)
    (p : ∀ t ∈ delta, Price 0 (b t).2.2)
    {j} (hj : j ∈ Icc (0:K) 1) :
    Lens.Shot.Stable 0 (fun t => o (b t).1)
      (fun t => ((b t).2.1, (b t).2.2*j)) (fun t => (b t).2.2) := by
  have s := fun t ht => k.screen (b t) (m ht) _ (part _ hj)
  have i := fun t ht => k.inv (b t) (m ht) _ (part _ hj)
  have d := fun t ht => k.ds (b t) (m ht) _ (part _ hj)
  constructor <;> simp only [neg_zero, mul_zero]
  · exact p
  · exact s
  · exact i
  · exact d
  · exact fun t ht => (p t ht).sub (p 0 zero_mem_delta)
  · exact fun t ht => (s t ht).sub (s 0 zero_mem_delta)
  · exact fun t ht => (d t ht).sub (d 0 zero_mem_delta)

end

theorem to_lens [Geod.LensTheory] [Lens.PreciseTheory]
    (k : p.Flies n d e) (w : p.Enough n h)
    {f r o U} (z : Trim h d f r o U)
    {b} (hb : Arc b) (m : MapsTo b delta (p.box n e)) (u : MapsTo b delta U)
    (ink : ∀ t ∈ delta, 9/10 ≤ (o (b t).1).ink (b t).2)
    {v} (solo : ∀ t, Lens.Shot.Solo v r (o t)) :
    Lens.Shot.Along r (fun t => o (b t).1) (fun t => (b t).2) := by
  have a := k.for_guide w hb m (fun _ ht => z.guide _ (u ht))
  have c := z.silk.for_fringe hb u (fun _ ht => z.fringe _ (u ht))
  have protocol := a.protocol c (o := fun t => o (b t).1) (fun _ _ => z.overlay _) z.pay
  refine Lens.Shot.Precise.along ?_ (fun _ _ => solo _)
  exact {
    tau := fun _ => z.tau _ _
    port := fun _ => z.port _ _
    ink := ink _
    route := ⟨_, _, protocol.route, 0, le_rfl, fun j hj =>
      ⟨⟨protocol.hit j hj, protocol.g j hj⟩,
        z.spry.stable u (fun _ ht => (k.fresh (m ht)).time) hj⟩⟩
    tile := protocol.tile
    u := protocol.u
    q := z.spry.q.arc hb u
    p := z.spry.p.arc hb u
    opt := z.spry.opt.level u
    core := z.spry.core.level u
    charge := z.spry.charge.level u
    rate := z.spry.rate.level u
    ratio := .inl ⟨z.cap, fun _ ht => z.spry.ratio _ (u ht)⟩
  }

end

open Profile

theorem provider [AxK.Theory] [GenericTheory] [ElemTheory] [ArcTheory]
    [Geod.Theory] [Geod.LensTheory] [Lens.PreciseTheory] : Drizzle.Theory where
  gust_near := Gust.to_grid
  arc_gust := from_grid
  center_drift h := h.there
  raise_drift h := h.up
  near h := h.nearby
  price h := h.cost
  center h := h.there
  raise h := h.up
  bij h := h.full
  surge_iff h := h.matches_surge
  pull h := h.invert
  ticket h := h.on_cut
  of_fuel := Fresh.from_fuel
  of_safe := Fresh.from_safe
  safe := Fresh.for_safe
  of_pull := Mist.from_pull
  of_hol := Mist.from_hol
  center_rain h := h.there
  safe_box h := h.safe_there
  clears := Rain.clear
  raise_rain := Rain.up
  center_flies h := h.there
  raise_flies h := h.up
  hol_start := Flies.launch
  sky := Flies.through
  hol_pose := Flies.pose_hol
  drift := Flies.to_drift
  guide := Flies.for_guide
  fringe := Silk.for_fringe
  along := to_lens

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Drizzle.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle
