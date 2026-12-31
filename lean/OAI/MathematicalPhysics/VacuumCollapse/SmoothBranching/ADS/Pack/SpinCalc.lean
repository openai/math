module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinAlgebra

/-!
# Coefficient estimates in spinor geometry

* Many tensors have no price cost; we bundle this as `FreeLin` or
  `FreeBil`. For instance `free_spSigma`; use `.price`, `.arc`,
  `.lifts` or `.dif` to operate on variables or families.
* The quadratics of one spinor amount to its energy and its direction,
  the latter given by the Hopf map. We spell out their regularity and
  response to boosts.
* We provide local sections (`spSection`) over the sphere of directions.
  Of course there is no distinguished unit spinor for a given direction;
  `momUnit` makes some choice. For functions on directions given in
  terms of a spinor, `liftsOn_descend_dir` can show they lift; and
  `lift_arc_dir` is useful to show they are smooth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin Matrix
open scoped ComplexConjugate

variable [Zoom]

section

variable {A B C D : Type} [AddCommGroup A] [Module K A] [Prices A]
  [AddCommGroup B] [Module K B] [Prices B]
  [AddCommGroup C] [Module K C] [Prices C]

/-- Linear at no price cost. -/
structure FreeLin (f : A → B) : Prop where
  add (x y) : f (x+y) = f x + f y
  smul (t : K) (x) : f (t • x) = t • f x
  price {p : ℝ} {x} : Price p x → Price p (f x)

/-- Bilinear at no price cost. -/
structure FreeBil (f : A → B → C) : Prop where
  add_left (x x' y) : f (x+x') y = f x y + f x' y
  add_right (x y y') : f x (y+y') = f x y + f x y'
  smul_left (t : K) (x y) : f (t • x) y = t • f x y
  smul_right (t : K) (x y) : f x (t • y) = t • f x y
  price {p q : ℝ} {x y} : Price p x → Price q y → Price (p+q) (f x y)

variable {X R S T U : Type}

namespace FreeLin
variable {f : A → B} (h : FreeLin f)

def toLinearMap (h : FreeLin f) : A →ₗ[K] B := ⟨⟨f,h.add⟩,h.smul⟩
@[simp] theorem apply (x) : h.toLinearMap x = f x := rfl
include h

theorem zero : f 0 = 0 := map_zero h.toLinearMap
theorem neg (x) : f (-x) = -f x := map_neg h.toLinearMap _
theorem sub (x y) : f (x-y) = f x - f y := map_sub h.toLinearMap _ _

theorem comp {g : C → A} (hg : FreeLin g) : FreeLin (fun x => f (g x)) where
  add x y := by rw [hg.add, h.add]
  smul t x := by rw [hg.smul, h.smul]
  price hx := h.price (hg.price hx)

variable [Arcs A] [Cart A] [Arcs B] [Cart B]

theorem arc {x : K → A} (hx : Arc x) : Arc (fun t => f (x t)) :=
  hx.linear h.toLinearMap

theorem dif [Add X] [SMul K X] {x : X → A} {t v w} (hx : HasDifZ x t v w) :
    HasDifZ (fun t => f (x t)) t v (f w) :=
  hx.linear h.toLinearMap

theorem lifts [Reps X R] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T] {s : Set X}
    {x : X → A} (hx : LiftsOn x s) : LiftsOn (fun t => f (x t)) s :=
  hx.linear h.toLinearMap

end FreeLin

namespace FreeBil
variable {f : A → B → C} (h : FreeBil f)

def toBilin (h : FreeBil f) : A →ₗ[K] B →ₗ[K] C :=
  LinearMap.mk₂ K f h.add_left h.smul_left h.add_right h.smul_right

@[simp] theorem apply (x y) : h.toBilin x y = f x y := rfl
include h

theorem symm : FreeBil (fun y x => f x y) where
  add_left _ _ _ := h.add_right ..
  add_right _ _ _ := h.add_left ..
  smul_left _ _ _ := h.smul_right ..
  smul_right _ _ _ := h.smul_left ..
  price hy hx := by rw [add_comm]; exact h.price hx hy

theorem zero_right (x) : f x 0 = 0 := map_zero (h.toBilin x)
theorem zero_left (y) : f 0 y = 0 := h.symm.zero_right y
theorem neg_right (x y) : f x (-y) = -f x y := map_neg (h.toBilin x) y
theorem neg_left (x y) : f (-x) y = -f x y := h.symm.neg_right y x
theorem sub_right (x y z) : f x (y-z) = f x y - f x z := map_sub (h.toBilin x) y z
theorem sub_left (x y z) : f (x-y) z = f x z - f y z := h.symm.sub_right z x y

/-- Telescoping estimate, with separate exponents for each slot. -/
theorem price_sub [PriceGroup C] {x x' y y'} {p q a b t : ℝ}
    (hx : Price p x') (hy : Price q y)
    (ha : Price a (x-x')) (hb : Price b (y-y'))
    (h₁ : t ≤ a+q) (h₂ : t ≤ p+b) :
    Price t (f x y - f x' y') := by
  have hh := ((h.price ha hy).mono h₁).add ((h.price hx hb).mono h₂)
  rwa [h.sub_left, h.sub_right, sub_add_sub_cancel] at hh

theorem left {x} (hx : Price 0 x) : FreeLin (f x) where
  add := h.add_right x
  smul t y := h.smul_right t x y
  price hy := by simpa using h.price hx hy

variable [AddCommGroup D] [Module K D] [Prices D]

theorem comp_left {g : D → A} (hg : FreeLin g) : FreeBil (fun x => f (g x)) where
  add_left x x' y := by rw [hg.add, h.add_left]
  add_right x := h.add_right (g x)
  smul_left t x y := by rw [hg.smul, h.smul_left]
  smul_right t x := h.smul_right t (g x)
  price hx hy := h.price (hg.price hx) hy

theorem post {g : C → D} (hg : FreeLin g) : FreeBil (fun x y => g (f x y)) where
  add_left x x' y := by rw [h.add_left, hg.add]
  add_right x y y' := by rw [h.add_right, hg.add]
  smul_left t x y := by rw [h.smul_left, hg.smul]
  smul_right t x y := by rw [h.smul_right, hg.smul]
  price hx hy := hg.price (h.price hx hy)

variable [Arcs A] [Cart A] [Arcs B] [Cart B] [Arcs C] [Cart C]

theorem arc {x : K → A} {y : K → B} (hx : Arc x) (hy : Arc y) :
    Arc (fun t => f (x t) (y t)) :=
  hx.bilinear hy h.toBilin

theorem dif [Add X] [SMul K X] {x : X → A} {y : X → B} {t v a b}
    (hx : HasDifZ x t v a) (hy : HasDifZ y t v b) :
    HasDifZ (fun t => f (x t) (y t)) t v (f a (y t) + f (x t) b) :=
  hx.bilinear hy h.toBilin

theorem lifts [Reps X R] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    [Reps C U] [AddCommGroup U] [Module ℝ U] [RepsCart C U] {s : Set X}
    {x : X → A} {y : X → B} (hx : LiftsOn x s) (hy : LiftsOn y s) :
    LiftsOn (fun t => f (x t) (y t)) s := by
  let := Fintype.ofFinite (Cart.Index B)
  have he : LiftsOn (fun t => ∑ i, Cart.coord (y t) i • h.toBilin (x t) (Cart.unit i)) s :=
    .sum fun i _ => (hy.coord.apply i).smul (hx.linear (h.toBilin.flip _))
  exact he.congr fun t _ => by simp_rw [← map_smul, ← map_sum, Cart.sum_coord, apply]

end FreeBil

end

theorem KOrth.free {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : A → A} (hf : KOrth f) : FreeLin f where
  add := hf.linear.map_add
  smul := hf.linear.map_smul
  price hx := hf.price_iff.mpr hx

theorem free_asSpin : FreeLin asSpin where
  add := asSpin_add
  smul := asSpin_smul
  price hx i := by
    fin_cases i
    · exact (hx.apply 0).mk (hx.apply 2)
    · exact (hx.apply 1).mk (hx.apply 3)

theorem free_asReal : FreeLin asReal where
  add := asReal_add
  smul := asReal_smul
  price hx i := by
    fin_cases i
    · exact (hx.apply 0).re
    · exact (hx.apply 1).re
    · exact (hx.apply 0).im
    · exact (hx.apply 1).im

theorem free_spC : FreeBil spC where
  add_left := add_spC
  add_right := spC_add
  smul_left t a z := by
    rw [Algebra.smul_def, mul_spC]
    exact ofK_spC ..
  smul_right t a := spC_smul a t
  price ha hx := free_asReal.price (ha.smul (free_asSpin.price hx))

theorem free_spIP : FreeBil spIP where
  add_left := spIP_add_left
  add_right := spIP_add_right
  smul_left t z w := by rw [spIP_smul_left, Algebra.smul_def]; rfl
  smul_right t z w := by rw [spIP_smul_right, Algebra.smul_def]; rfl
  price hx hy := by
    unfold spIP dotProduct
    apply Price.sum
    exact fun i _ => ((free_asSpin.price hx).apply i).conj.mul ((free_asSpin.price hy).apply i)

theorem free_spdet : FreeBil spdet where
  add_left := spdet_add_left
  add_right := spdet_add_right
  smul_left t z w := by rw [spdet_smul_left, Algebra.smul_def]; rfl
  smul_right t z w := by rw [spdet_smul_right, Algebra.smul_def]; rfl
  price hx hy := by
    unfold spdet
    exact (((free_asSpin.price hx).apply 0).mul ((free_asSpin.price hy).apply 1)).sub
      (((free_asSpin.price hx).apply 1).mul ((free_asSpin.price hy).apply 0))

theorem free_spMat : FreeBil spMat where
  add_left := add_spMat
  add_right := spMat_add
  smul_left t m z := by
    rw [spMat, spMat, smul_mulVec, asReal_smul]
  smul_right t m z := spMat_smul ..
  price hm hx := by
    apply free_asReal.price
    intro i
    unfold mulVec dotProduct
    exact Price.sum fun j _ => (hm i j).mul ((free_asSpin.price hx).apply j)

theorem price_pauli (k : Fin 3) : Price 0 (pauli k) := by
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, mat2, Price.one, Price.I, Price.zero, Price.one.neg, Price.I.neg]

theorem free_psigma : FreeLin psigma where
  add := psigma_add
  smul t v := by
    rw [psigma_smul]
    exact IsScalarTower.algebraMap_smul KC t _
  price hx := .sum fun i _ => by simpa using ((hx.apply i).ofK.smul (price_pauli i))

theorem free_spSigma : FreeBil spSigma := free_spMat.comp_left free_psigma

private theorem exact_two : ExactPrice 0 (2 : K) := by
  rw [← map_ofNat K.real 2]
  exact (ExactPrice.real (c := 2) (by norm_num))

private theorem low_two : Low 0 (2 : KC) := by
  simpa using exact_two.ofK.low

theorem free_spinGen : FreeBil spinGen :=
  free_spSigma.post (free_spC.left (x := -KC.I/2) (by simpa using Price.I.neg.div low_two))

theorem free_qa : FreeLin qa where
  add x y := by ext <;> simp [qa, add_comm]
  smul t x := by ext <;> simp [qa]
  price hx := (hx.apply 3).mk (hx.apply 0).neg

theorem free_qb : FreeLin qb where
  add x y := by ext <;> simp [qb, add_comm]
  smul t x := by ext <;> simp [qb]
  price hx := (hx.apply 2).mk (hx.apply 1).neg

theorem free_ofCol : FreeLin (Function.uncurry ofCol) where
  add x y := by funext i; fin_cases i <;> simp [Function.uncurry, ofCol, add_comm]
  smul t x := by funext i; fin_cases i <;> simp [Function.uncurry, ofCol]
  price hx i := by
    fin_cases i
    · exact hx.fst.im.neg
    · exact hx.snd.im.neg
    · exact hx.snd.re
    · exact hx.fst.re

theorem price_ofCol {a b : KC} {p : ℝ} : Price p (ofCol a b) ↔ Price p (a,b) := by
  refine ⟨fun h => ?_, free_ofCol.price (x := (a,b))⟩
  simpa using (free_qa.price h).pair (free_qb.price h)

theorem free_qmat : FreeLin qmat where
  add x y := by
    simp only [qmat_eq, free_qa.add, free_qb.add, map_add, neg_add]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  smul t x := by
    simp only [qmat_eq, free_qa.smul, free_qb.smul]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [mat2, Algebra.smul_def]
  price hx := by
    rw [qmat_eq]
    intro i j
    fin_cases i <;> fin_cases j
    · exact free_qa.price hx
    · exact (free_qb.price hx).conj.neg
    · exact free_qb.price hx
    · exact (free_qa.price hx).conj

theorem free_twC : FreeBil twC where
  add_left _ _ _ := Prod.ext (add_spC ..) (add_spC ..)
  add_right _ _ _ := Prod.ext (spC_add ..) (spC_add ..)
  smul_left _ _ _ := Prod.ext (free_spC.smul_left ..) (free_spC.smul_left ..)
  smul_right _ _ _ := Prod.ext (spC_smul ..) (spC_smul ..)
  price ha hz := (free_spC.price ha hz.fst).pair (free_spC.price ha hz.snd)

theorem free_twX : FreeBil twX where
  add_left Z W V := by simp [twX_eq]; ring
  add_right := twX_add_right
  smul_left t Z W := by
    rw [← twC_ofK, twX_twC_left, KC.conj_ofK, Algebra.smul_def]; rfl
  smul_right t Z W := by
    rw [← twC_ofK, twX_twC_right, Algebra.smul_def]; rfl
  price hz hw := by
    rw [twX_eq]
    simpa using ((free_spIP.price hz.fst hw.snd).sub
      (free_spIP.price hz.snd hw.fst)).div low_two

theorem free_flip : FreeLin KSpin.flip where
  add x y := by funext i; fin_cases i <;> simp [KSpin.flip, add_comm]
  smul t x := by funext i; fin_cases i <;> simp [KSpin.flip]
  price hx i := by
    fin_cases i
    · exact hx.apply 0
    · exact hx.apply 1
    · exact (hx.apply 2).neg
    · exact (hx.apply 3).neg

theorem free_twFlip : FreeLin twFlip where
  add _ _ := Prod.ext (free_flip.add ..) (free_flip.add ..)
  smul _ _ := Prod.ext (free_flip.smul ..) (free_flip.smul ..)
  price hz := (free_flip.price hz.fst).pair (free_flip.price hz.snd)

theorem free_twY : FreeBil twY := by
  rw [show twY = _ from funext₂ twY_eq]
  exact free_twX.comp_left free_twFlip

/-! ## The energy-direction map -/

def spDot (z w : Sp) : K := (z ⬝ᵥ w) / 4

theorem free_spDot : FreeBil spDot where
  add_left z w v := by rw [spDot, spDot, spDot, add_dotProduct, add_div]
  add_right z w v := by rw [spDot, spDot, spDot, dotProduct_add, add_div]
  smul_left t z w := by rw [spDot, spDot, smul_dotProduct, smul_eq_mul, mul_div_assoc]; rfl
  smul_right t z w := by rw [spDot, spDot, dotProduct_smul, smul_eq_mul, mul_div_assoc]; rfl
  price hz hw := by
    rw [spDot, ← map_ofNat K.real 4, ← spIP_re]
    simpa using (free_spIP.price hz hw).re.div (ExactPrice.real (c := 4) (by norm_num)).low

theorem spDot_comm (z w : Sp) : spDot z w = spDot w z := by
  rw [spDot, spDot, dotProduct_comm]

theorem erg_spDot (z : Sp) : erg z = spDot z z := rfl

theorem hasDifZ_erg (z w : Sp) : HasDifZ erg z w (2 * spDot z w) := by
  rw [two_mul]
  nth_rw 1 [spDot_comm]
  exact free_spDot.dif (HasDifZ.id (x := z) (v := w)) HasDifZ.id

theorem arc_erg {z : K → Sp} (hz : Arc z) : Arc (fun t => erg (z t)) :=
  free_spDot.arc hz hz

theorem hol_erg : Hol erg Set.univ := fun _ hz _ => arc_erg hz

theorem spDot_sigma (b : Fin 3 → K) (z : Sp) :
    spDot z (spSigma b z) = (b ⬝ᵥ (dir z).1) * erg z := by rw [spDot, spSigma_quad]; ring

private theorem num (z : Sp) (i : Fin 3) :
    spDot z (spSigma (Pi.single i 1) z) = (dir z).1 i * erg z := by
  simp [spDot_sigma]

private theorem num_div {z : Sp} (hz : z ≠ 0) (i : Fin 3) :
    spDot z (spSigma (Pi.single i 1) z) / erg z = (dir z).1 i := by
  rw [num, mul_div_cancel_right₀ _ (erg_pos.mpr hz).ne']

theorem liftsOn_dir : LiftsOn dir {z | z ≠ 0} := by
  refine liftsOn_ksph_iff.mpr (.pi fun i => ?_)
  exact ((free_spDot.lifts .id (free_spSigma.lifts (.const _) .id)).div
    (free_spDot.lifts .id .id) (fun _ hz => (erg_pos.mpr hz).ne')).congr fun z hz => num_div hz i

theorem arc_dir [ArcTheory] {z : K → Sp} (hz : Arc z)
    {p : ℝ} (h : ∀ t ∈ delta, ExactPrice p (z t)) :
    Arc (fun t => dir (z t)) := by
  refine KSph.arc_iff.mpr fun i => ?_
  refine ((free_spDot.arc hz (free_spSigma.arc (.const (Pi.single i 1)) hz)).div
    (arc_erg hz) (fun t ht => price_erg.mpr (h t ht).price)
    (low_erg.mpr (h 0 zero_mem_delta).low)).congr ?_
  exact fun t ht => num_div (h t ht).ne_zero i

/-- Infinitesimal Lorentz boost. -/
def spBoost (b : Fin 3 → K) (z : Sp) : Sp := (1/2 : K) • spSigma b z

theorem free_spBoost : FreeBil spBoost where
  add_left b c z := by unfold spBoost; rw [free_spSigma.add_left, smul_add]
  add_right b z w := by unfold spBoost; rw [free_spSigma.add_right, smul_add]
  smul_left t b z := by unfold spBoost; rw [free_spSigma.smul_left, smul_comm]
  smul_right t b z := by unfold spBoost; rw [free_spSigma.smul_right, smul_comm]
  price hb hz := by
    simpa [spBoost] using (Price.one.div exact_two.low).smul (free_spSigma.price hb hz)

theorem hasDifZ_erg_spBoost (b : Fin 3 → K) (z : Sp) :
    HasDifZ erg z (spBoost b z) ((b ⬝ᵥ (dir z).1) * erg z) := by
  have h := hasDifZ_erg z (spBoost b z)
  rw [spBoost, free_spDot.smul_right, spDot_sigma, smul_eq_mul, ← mul_assoc] at h
  rw [mul_one_div_cancel (by norm_num : (2 : K) ≠ 0), one_mul] at h
  exact h

private theorem hasDifZ_num (b : Fin 3 → K) (z : Sp) (i : Fin 3) :
    HasDifZ (fun x => spDot x (spSigma (Pi.single i 1) x)) z (spBoost b z) (b i * erg z) := by
  have h : HasDifZ (fun x => spSigma (Pi.single i 1) x) z (spBoost b z)
      (spSigma (Pi.single i 1) (spBoost b z)) :=
    HasDifZ.id.linear (free_spSigma.toBilin (Pi.single i 1))
  have d := free_spDot.dif HasDifZ.id h
  apply (fun (e : _ = b i * erg z) => Eq.mp (congrArg _ e) d)
  rw [spDot, spDot, ← spSigma_symm _ z, dotProduct_comm _ (spBoost b z),
    spBoost, smul_dotProduct, spSigma_dot]
  simp; ring

theorem hasDifZ_dir_spBoost (b : Fin 3 → K) {z : Sp} (hz : z ≠ 0) :
    HasDifZ (fun x => (dir x).1) z (spBoost b z)
      (b - (b ⬝ᵥ (dir z).1) • (dir z).1) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  have he := (erg_pos.mpr hz).ne'
  have h := (hasDifZ_num b z i).div (hasDifZ_erg_spBoost b z) he
  rw [num] at h
  rw [show (b i * erg z * erg z - (dir z).1 i * erg z * ((b ⬝ᵥ (dir z).1) * erg z)) /
      erg z ^ 2 = b i - (b ⬝ᵥ (dir z).1) * (dir z).1 i by field_simp] at h
  apply h.congr
  obtain ⟨p,hp⟩ := exists_exact hz
  refine eventually_nhdsZ_iff.mpr ⟨p+1, fun w hw => num_div ?_ i⟩
  simpa using (hp.add (hw.high (by linarith))).ne_zero

theorem price_sub_erg {p q : ℝ} {z w : Sp} (hz : Price p z) (hw : Price p w)
    (h : Price q (z-w)) : Price (p+q) (erg z - erg w) :=
  free_spDot.price_sub hw hz h h (add_comm p q).le le_rfl

theorem price_sub_dir {p q : ℝ} {z w : Sp} (hz : Low p z) (h : Price q (z-w)) :
    Price (q-p) ((dir z).1 - (dir w).1) := by
  have nz : Price 0 (dir z).1 := KSph.price_zero _
  have nw : Price 0 (dir w).1 := KSph.price_zero _
  rcases le_total q p with hh | hh
  · exact (nz.sub nw).mono (sub_nonpos.mpr hh)
  obtain ⟨r,hr⟩ := exists_exact hz.ne_zero
  have le := hr.low_iff.mp hz
  have pw : Price r w := by simpa using hr.price.sub (h.mono (le.trans hh))
  intro i
  have hi : Price 0 (Pi.single i 1 : Fin 3 → K) := by
    intro j; rw [Pi.single_apply]; split; exact .one; exact .zero
  have s := free_spSigma.left hi
  have d := s.price h
  rw [s.sub] at d
  have e := free_spDot.price_sub pw (s.price hr.price) h d (add_comm r q).le le_rfl
  rw [num, num] at e
  have f := (nw.apply i).mul (price_sub_erg hr.price pw h)
  rw [zero_add] at f
  rw [Pi.sub_apply, show (dir z).1 i - (dir w).1 i =
    ((dir z).1 i * erg z - (dir w).1 i * erg w - (dir w).1 i * (erg z - erg w)) / erg z by
      field_simp [(erg_pos.mpr hz.ne_zero).ne']; ring]
  exact ((e.sub f).div (low_erg.mpr hr.low)).mono (by linarith)

theorem hol_dir [ArcTheory] {p : ℝ} {z : Sp} (hz : Low p z) :
    Hol dir (disc p z) := by
  obtain ⟨r,hr⟩ := exists_exact hz.ne_zero
  refine fun x hx hm => arc_dir hx (p := r) fun t ht => ?_
  have : High p (x t-z) := hm ht
  simpa using hr.add (this.mono (hr.low_iff.mp hz))

/-! ## Local sections -/

/-- Projection onto the complex line belonging to n. -/
def spProj (z : Sp) (n : KS2) : Sp := (1/2 : K) • z + spBoost n.1 z

/-- Local section of `dir` where the projection is nonzero. -/
def spSection (z : Sp) (n : KS2) : KS3 := KSph.toSph (spProj z n)

theorem spProj_dir (z : Sp) : spProj z (dir z) = z := by
  rw [spProj, spBoost, spSigma_dir, ← add_smul]
  norm_num

theorem spProj_ne {z : Sp} (hz : z ≠ 0) {n : KS2} (hn : -n ≠ dir z) :
    spProj z n ≠ 0 := by
  intro h
  apply hn
  apply eq_dir_of_spSigma hz
  rw [spProj, spBoost, ← smul_add, smul_eq_zero] at h
  change spSigma (-n.1) z = _
  rw [neg_spSigma]
  exact (eq_neg_of_add_eq_zero_left (h.resolve_left (by norm_num))).symm

theorem spSigma_sq (n : KS2) (z : Sp) : spSigma n.1 (spSigma n.1 z) = z := by
  have e : cross3 n.1 n.1 = 0 := by
    funext i; fin_cases i <;> simp [cross3, mul_comm]
  rw [spSigma_mul, n.2, e, free_spSigma.zero_left]
  simp

theorem dir_spSection {z : Sp} {n : KS2} (h : spProj z n ≠ 0) :
    dir (spSection z n).1 = n := by
  rw [spSection, KSph.val_toSph h, dir_smul (inv_ne_zero (KSph.krad_ne h))]
  symm
  apply eq_dir_of_spSigma h
  rw [spProj, spBoost, free_spSigma.add_right, free_spSigma.smul_right,
    free_spSigma.smul_right, spSigma_sq, add_comm]

private theorem cover (z : KS3) (n : KS2) :
    spProj z.1 n ≠ 0 ∨ spProj (antip z.1) n ≠ 0 := by
  have hz := KSph.val_ne_zero z
  have ha : antip z.1 ≠ 0 := erg_pos.mp (by rw [erg_antip]; exact erg_pos.mpr hz)
  by_cases h : -n = dir z.1
  · right
    refine spProj_ne ha fun hn => ?_
    rw [h, dir_antip hz] at hn
    exact KSph.val_ne_zero _ (neg_eq_self.mp (congrArg Subtype.val hn.symm))
  · exact .inl (spProj_ne hz h)

theorem momUnit_spec (n : KS2) :
    dir (momUnit n) = n ∧ momUnit n ⬝ᵥ momUnit n = 1 := by
  unfold momUnit
  apply Classical.epsilon_spec (p := fun z => dir z = n ∧ z ⬝ᵥ z = 1)
  have : ∃ z, spProj z n ≠ 0 := (cover 1 n).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨z,h⟩ := this
  exact ⟨_,dir_spSection h,(spSection z n).2⟩

theorem spSection_base (z : KS3) : spSection z.1 (dir z.1) = z := by
  rw [spSection, spProj_dir, KSph.toSph_val_self]

theorem lifts_spProj (z : Sp) : Lifts (spProj z) :=
  LiftsOn.add (.const _) (free_spBoost.lifts (.ksph_val .id) (.const _))

theorem liftsOn_spSection (z : Sp) : LiftsOn (spSection z) {n | spProj z n ≠ 0} :=
  liftsOn_toSph.comp ((lifts_spProj z).mono (Set.subset_univ _)) fun _ h => h

/-- To prove liftability downstairs one may adjoin unit spinors at a
liftable angular parameter. -/
theorem liftsOn_descend_dir {A R B S : Type} [Reps A R] [Reps B S]
    {n : A → KS2} {s : Set A} (hn : LiftsOn n s) {f : A → B}
    (hf : LiftsOn (fun x : A × KS3 => f x.1)
      {x | x.1 ∈ s ∧ dir x.2.1 = n x.1}) :
    LiftsOn f s := by
  let p (z : Sp) (x : A) := spProj z (n x) ≠ 0
  have d z : DetectOn s (p z) := .ne (hn.post (lifts_spProj z)) (.const 0)
  have l z : LiftsOn f {x ∈ s | p z x} := by
    have k : LiftsOn (fun x => spSection z (n x)) {x ∈ s | p z x} :=
      (liftsOn_spSection z).comp (hn.mono (fun _ h => h.1)) (fun _ h => h.2)
    exact hf.comp (.pair .id k) (fun _ h => ⟨h.1,dir_spSection h.2⟩)
  exact .glue₂ (d _) (d _) (fun _ _ => cover 1 _) (l _) (l _)

theorem high_spProj {p : ℝ} {z : KS3} {n : KS2}
    (hn : High p (n.1 - (dir z.1).1)) : High p (spProj z.1 n - z.1) := by
  obtain ⟨r,hr,h⟩ := hn
  have e := free_spBoost.price h (show Price 0 z.1 from KSph.price_zero z)
  rw [add_zero, free_spBoost.sub_left] at e
  nth_rw 2 [← spProj_dir z.1]
  rw [spProj, spProj, add_sub_add_left_eq_sub]
  exact e.high hr

section
variable [KGeom] {z : KS3}

theorem exact_spProj {n : KS2} (hn : High 0 (n.1 - (dir z.1).1)) :
    ExactPrice 0 (spProj z.1 n) := by
  simpa using (exactPrice_ksph_val z).add (high_spProj hn)

theorem high_spSection {p : ℝ} (hp : 0 ≤ p) {n : KS2}
    (hn : High p (n.1 - (dir z.1).1)) :
    High p ((spSection z.1 n).1 - z.1) := by
  have e := (tightZ_toSph 3).mapsTo hp z.1 (exactPrice_ksph_val z)
  rw [KSph.toSph_val_self] at e
  exact e (high_spProj hn)

theorem hol_spSection (z : KS3) :
    Hol (spSection z.1) (kBall 0 (dir z.1)) := by
  intro n hn hm
  have h : Arc (fun t => spProj z.1 (n t)) :=
    .add (.const _) (free_spBoost.arc (KSph.arc_iff.mp hn) (.const _))
  exact h.toSph fun t ht => exact_spProj (hm ht)

/-- An angular arc lifts to an arc of unit spinors. -/
theorem lift_arc_dir [ArcTheory] {n : K → KS2} (h : Arc n) :
    ∃ z : K → KS3, Arc z ∧ (∀ t ∈ delta, dir (z t).1 = n t) ∧
      ∀ p : ℝ, 0 ≤ p → ∀ t, High p ((n t).1 - (n 0).1) →
        High p ((z t).1 - (z 0).1) := by
  let z : KS3 := ⟨momUnit (n 0), (momUnit_spec _).2⟩
  have e : dir z.1 = n 0 := (momUnit_spec _).1
  have m : Set.MapsTo n delta (kBall 0 (dir z.1)) := by
    rw [e]
    exact fun _ ht => (KSph.arc_iff.mp h).high_sub (fun t _ => KSph.price_zero (n t))
      ht zero_mem_delta
  refine ⟨_, hol_spSection z h m, fun t ht => ?_, ?_⟩
  · exact dir_spSection (exact_spProj (m ht)).ne_zero
  · intro p hp t hr
    rw [← e, spSection_base]
    exact high_spSection hp (by rw [e]; exact hr)
end

/-! ## Rotation and other coordinates -/

theorem arc_spin {r : K → KS3} {z : K → Sp} (hr : Arc r) (hz : Arc z) :
    Arc (fun t => spin (r t) (z t)) :=
  free_spMat.arc (free_qmat.arc (KSph.arc_iff.mp hr)) hz

theorem price_sub_spin {p q : ℝ} {r r' : KS3} {z z' : Sp}
    (hr : Price p (r.1 - r'.1)) (hz : Price q z) (h : Price (p+q) (z-z')) :
    Price (p+q) (spin r z - spin r' z') := by
  have e := free_qmat.price hr
  rw [free_qmat.sub] at e
  have m : Price 0 r'.1 := KSph.price_zero _
  exact free_spMat.price_sub (free_qmat.price m) hz e h le_rfl (by simp)

theorem free_tdir : FreeLin tdir where
  add := smul_add _
  smul t z := smul_comm _ t z
  price hz := by simpa [tdir] using (Price.one.div exact_two.low).smul hz

theorem bdir_eq (i : Fin 3) (z : Sp) :
    bdir i z = spBoost (Pi.single i 1 - (dir z).1 i • (dir z).1) z := rfl

theorem arc_bdir [ArcTheory] (i : Fin 3) {z : K → Sp} (hz : Arc z)
    {p : ℝ} (h : ∀ t ∈ delta, ExactPrice p (z t)) :
    Arc (fun t => bdir i (z t)) :=
  have n := KSph.arc_iff.mp (arc_dir hz h)
  free_spBoost.arc (.sub (.const _) ((n.apply i).smul n)) hz

theorem price_bdir (i : Fin 3) {p : ℝ} {z : Sp} (hz : Price p z) :
    Price p (bdir i z) := by
  have hi : Price 0 (Pi.single i 1 : Fin 3 → K) := by
    intro j; rw [Pi.single_apply]; split; exact .one; exact .zero
  have n : Price 0 (dir z).1 := KSph.price_zero _
  exact (free_spBoost.left (hi.sub (by simpa using (n.apply i).smul n))).price hz

theorem liftsOn_bdir (i : Fin 3) : LiftsOn (bdir i) {z | z ≠ 0} :=
  have n := liftsOn_dir.ksph_val
  free_spBoost.lifts (.sub (.const _) ((n.apply i).smul n)) .id

theorem free_dot_sp : FreeBil (fun z w : Sp => z ⬝ᵥ w) where
  add_left := add_dotProduct
  add_right := dotProduct_add
  smul_left := smul_dotProduct
  smul_right _ _ _ := dotProduct_smul ..
  price hz hw := Price.sum fun i _ => (hz.apply i).mul (hw.apply i)

theorem arc_twTime [ArcTheory] {Z : K → Zond} (hz : Arc Z)
    {p : ℝ} (h : ∀ t ∈ delta, ExactPrice p (Z t).1) :
    Arc (fun t => twTime (Z t)) :=
  (free_dot_sp.arc (free_tdir.arc hz.fst) hz.snd).div (arc_erg hz.fst)
    (fun _ ht => price_erg.mpr (h _ ht).price) (low_erg.mpr (h _ zero_mem_delta).low)

theorem arc_twImpact [ArcTheory] {Z : K → Zond} (hz : Arc Z)
    {p : ℝ} (h : ∀ t ∈ delta, ExactPrice p (Z t).1) :
    Arc (fun t => twImpact (Z t)) := fun i =>
  (free_dot_sp.arc (arc_bdir i hz.fst h) hz.snd).div (arc_erg hz.fst)
    (fun _ ht => price_erg.mpr (h _ ht).price) (low_erg.mpr (h _ zero_mem_delta).low)

theorem liftsOn_twTime : LiftsOn twTime {Z | Z.1 ≠ 0} :=
  (free_dot_sp.lifts (free_tdir.lifts (.fst .id)) (.snd .id)).div
    (free_spDot.lifts (.fst .id) (.fst .id)) (fun _ h => (erg_pos.mpr h).ne')

theorem liftsOn_twImpact : LiftsOn twImpact {Z | Z.1 ≠ 0} := .pi fun i =>
  (free_dot_sp.lifts ((liftsOn_bdir i).comp (.fst .id) (fun _ h => h)) (.snd .id)).div
    (free_spDot.lifts (.fst .id) (.fst .id)) (fun _ h => (erg_pos.mpr h).ne')

theorem price_twTime {Z : Zond} {p q : ℝ} (h : Low p Z.1) (g : Price q Z.2) :
    Price (q-p) (twTime Z) := by
  obtain ⟨r,e⟩ := exists_exact h.ne_zero
  exact ((free_dot_sp.price (free_tdir.price e.price) g).div
    (low_erg.mpr e.low)).mono (by linarith [e.low_iff.mp h])

theorem price_twImpact {Z : Zond} {p q : ℝ} (h : Low p Z.1) (g : Price q Z.2) :
    Price (q-p) (twImpact Z) := by
  obtain ⟨r,e⟩ := exists_exact h.ne_zero
  exact fun i => ((free_dot_sp.price (price_bdir i e.price) g).div
    (low_erg.mpr e.low)).mono (by linarith [e.low_iff.mp h])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
