module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.Exhibit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Heights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BiHeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Lattice and height formula
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

/-! ## Lattice witnesses -/

abbrev R5 := F1.extend ℚ H R

lemma R5_bij : Function.Bijective (fun n : ℤ => n • R5) := by
  simpa [Function.comp_def, R5] using
    Function.Bijective.comp ⟨F1.extend_injective .., Fiber.prior_stable⟩ P6.Three89.cyclicF1

def cell : ℤ ≃+ F1.pts H where
  toEquiv := Equiv.ofBijective _ R5_bij
  map_add' _ _ := add_zsmul ..

lemma cell_val (k) : cell k = k • R5 := rfl

abbrev Vec := Five → ℤ

def n : A.pts H →+ Vec where
  toFun x i := cell.symm (chart x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma n_val (x) (i) : chart x i = cell (n x i) :=
  (cell.apply_symm_apply _).symm

lemma n_inj : Function.Injective n := by
  intro x y e
  apply Fiber.kcoords_injective F1 (.id _ _)
  change chart x = chart y
  ext1
  rw [n_val, n_val, e]

lemma sum_n (x) : ∑ i, n x i = 0 := by
  apply cell.injective
  rw [map_sum, map_zero]
  simp_rw [← n_val]
  exact Fiber.sum_kcoords ..

lemma range_n (w) : (∃ x, n x = w) ↔ ∑ i, w i = 0 := by
  refine ⟨by rintro ⟨x,rfl⟩; exact sum_n _, fun h => ?_⟩
  have : ∃ x, chart x = fun i => cell (w i) :=
    (Fiber.kcoords_image ..).mpr (by rw [←map_sum, h,map_zero])
  obtain ⟨x,e⟩ := this
  refine ⟨x, funext fun i => cell.injective ?_⟩
  rw [← n_val, e]

lemma n_s (x) (i) : n (s.onPts H x) i = n x (i-1) :=
  congrArg cell.symm (shift_chart ..)

lemma n_rot (x) (r i) : n (A.mapPts (rot r).toAlgHom x) i = n x (i-r) := by
  apply cell.injective
  rw [← n_val]
  refine (Fiber.kcoords_natural F1 (.id ..) _ _ r (fun _ => rfl) x i).trans ?_
  rw [n_val, cell_val,map_zsmul,R5,F1.mapPts_extend]

/-- Slot dual classes Dᵢ. -/
def day (i) := (J i).onBase R5

def spike (i : Five) : Vec := fun j => if i = j then 1 else 0

def D : Vec →+ A.pts H where
  toFun w := ∑ i, w i • day i
  map_zero' := by simp
  map_add' _ _ := by simp [add_zsmul, Finset.sum_add_distrib]

lemma D_apply (w) : D w = ∑ i, w i • day i := rfl

lemma unit_spike : unitVector = spike 0 := funext fun _ => if_congr eq_comm rfl rfl

lemma D_spike (i) : D (spike i) = day i := by
  simp [D_apply, spike, ite_smul]

lemma n_day (j i) : n (day j) i = spike j i - spike j (i-1) := by
  apply cell.injective
  rw [←n_val, map_sub]
  change (J j ≫ kp i).onBase R5 = _
  rw [J_kp]
  unfold spike
  split_ifs <;> simp [cell_val]

lemma day_rot (r) : A.mapPts (rot r).toAlgHom (day 0) = day r := by
  apply n_inj; ext i
  rw [n_rot,n_day,n_day, sub_right_comm]
  simp only [spike, eq_sub_iff_add_eq, zero_add]

lemma n_D (w i) : n (D w) i = w i - w (i-1) := by
  simp [D_apply, n_day, spike, mul_sub, Finset.sum_sub_distrib]

lemma n_Λ (x i) : n (Λ.onPts H x) i = n x i - n x (i-1) := by
  change n (x - s.onPts H x) i = _
  rw [map_sub,Pi.sub_apply,n_s]

lemma image (x) : Λ.onPts H x = D (n x) :=
  n_inj (funext fun i => by rw [n_D,n_Λ])

lemma D_ker (w) : D w = 0 ↔ ∀ i, w i = w 0 := by
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, (j : Five)=i := ⟨_,ZMod.natCast_zmod_val i⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have he := n_D w (↑j+1)
      rw [h,map_zero,Pi.zero_apply,eq_comm,sub_eq_zero,add_sub_cancel_right] at he
      rw [Nat.cast_succ,he,ih]
  · intro h
    exact n_inj (funext fun i => by rw [map_zero,Pi.zero_apply,n_D,h i,h (i-1),sub_self])

lemma range_five {B : Type*} [AddCommMonoid B] (f : Five → B) :
    ∑ k ∈ Finset.range 5, f (k : ℕ) = ∑ i, f i :=
  Finset.sum_bij' (fun k _ => k) (fun i _ => i.val)
    (by simp) (fun i _ => Finset.mem_range.mpr i.val_lt)
    (fun _ h => ZMod.val_natCast_of_lt (Finset.mem_range.mp h))
    (fun i _ => ZMod.natCast_zmod_val i) (by intros; rfl)

lemma D_surj : Function.Surjective D := by
  intro x
  let w := fun i : Five => ∑ k ∈ Finset.range (i.val+1), n x (k : ℕ)
  refine ⟨w,n_inj (funext fun i => ?_)⟩
  rw [n_D, show w i = _ from Finset.sum_range_succ _ _,
    ZMod.natCast_zmod_val]
  by_cases h : i = 0
  · subst i
    unfold w
    rw [show ((0:Five)-1).val+1 = 5 from rfl, range_five, sum_n]
    simp
  · have hp : (1:Five).val ≤ i.val := ZMod.val_pos.mpr h
    unfold w
    rw [show (i-1).val + 1 = i.val by rw [ZMod.val_sub hp]; exact Nat.sub_add_cancel hp, add_sub_cancel_left]

lemma sum_const (k : ℤ) : ∑ _i : Five, k = 5*k := by
  rw [Finset.sum_const, Finset.card_univ]
  erw [ZMod.card]
  simp

lemma index (w) : (∃ x, Λ.onPts H x = D w) ↔ 5 ∣ ∑ i, w i := by
  simp_rw [image]
  constructor
  · rintro ⟨x,e⟩
    have h := (D_ker (w-n x)).mp (by rw [map_sub,e,sub_self])
    use (w-n x) 0
    calc
      _ = ∑ i, (w-n x) i := by simp [Finset.sum_sub_distrib,sum_n]
      _ = _ := by rw [←sum_const]; exact Finset.sum_congr rfl fun i _ => h i
  · rintro ⟨k,e⟩
    obtain ⟨x,h⟩ := (range_n (w - fun _ => k)).mpr (by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_const,e,sub_self])
    exact ⟨x, by rw [h,map_sub,(D_ker (fun _ => k)).mpr (fun _ => rfl),sub_zero]⟩

lemma Λ_inj : Function.Injective (Λ.onPts H) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  rw [image, D_ker] at h
  have he : 5*n x 0 = 0 := by
    rw [←sum_const]
    exact (Finset.sum_congr rfl fun i _ => (h i).symm).trans (sum_n x)
  exact n_inj (funext fun i => by rw [h,map_zero,Pi.zero_apply]; omega)

lemma empty (x : A.pts ℚ) : x = 0 := by
  let y := A.extend ℚ H x
  have h (i) : n y i = n y 0 := by
    simpa [y,A.mapPts_extend] using n_rot y i i
  apply A.extend_injective ℚ H
  rw [map_zero]
  exact Λ_inj (by rw [map_zero,image,D_ker]; exact h)

/-! ## The vector singled out by theta -/

section
variable {K : Type} [Field K] [Algebra ℚ K]
variable (f g : End A.toGS) (x : A.pts K)

lemma run_mul : (f*g).onPts K x = f.onPts K (g.onPts K x) := rfl
lemma run_add : (f+g).onPts K x = f.onPts K x + g.onPts K x := rfl
lemma run_sub : (f-g).onPts K x = f.onPts K x - g.onPts K x := rfl
lemma run_one : (1 : End A.toGS).onPts K x = x := rfl
lemma run_two : (2 : End A.toGS).onPts K x = x+x := by rw [←one_add_one_eq_two, run_add,run_one]

lemma run_cast (z : ℤ) : (z : End A.toGS).onPts K x = z • x := by
  rw [←zsmul_one]
  rfl

end

lemma n_U (x i) : n (U.onPts H x) i = n x (i-1) + n x (i+1) := by
  rw [U_eq, run_add,map_add,Pi.add_apply,n_s]
  have : s.onPts H ((s^4).onPts H x) = x := by rw [←run_mul, ←pow_succ', s_pow5,run_one]
  have h := n_s ((s^4).onPts H x) (i+1)
  rw [this,add_sub_cancel_right] at h
  rw [h]

lemma marked : ∃ x, n x = vector :=
  (range_n _).mpr (by rw [←range_five]; decide)

def Q := marked.choose
lemma n_Q : n Q = vector := marked.choose_spec

lemma theta_Q : ∀ i, n ((ev theta).onPts H Q) i = 2 * (5 * unitVector i - 1) := by
  rw [theta_eq, sq, run_mul, run_mul, run_mul, run_two,map_add]
  simp only [Pi.add_apply,n_Λ,n_U,n_Q]
  decide

lemma price : Λ.onPts H ((ev theta).onPts H Q) = (10:ℤ) • D unitVector := by
  apply n_inj; ext i
  rw [n_Λ,theta_Q,theta_Q,map_zsmul,Pi.smul_apply, n_D,smul_eq_mul]
  ring

lemma U_inj : Function.Injective (U.onPts H) :=
  Function.LeftInverse.injective (g := (1+U).onPts H)
    (fun _ => by rw [←run_mul,U_inv,run_one])

lemma double_inj : Function.Injective ((2:End A.toGS).onPts H) := by
  intro x y e
  apply n_inj; ext i
  have : n _ i = n _ i := congrArg (fun z => n z i) e
  simp only [run_two, map_add, Pi.add_apply] at this
  omega

lemma determines (x) :
    Λ.onPts H ((ev theta).onPts H x) = (10:ℤ) • D unitVector ↔ x = Q := by
  rw [←price, Λ_inj.eq_iff, theta_eq, sq]
  simp only [run_mul]
  rw [double_inj.eq_iff, Λ_inj.eq_iff, U_inj.eq_iff, U_inj.eq_iff]

/-! ## The height pairing on the lattice -/

open BSDSpec.Quintic (h)

lemma h_eq : h = F1.pairing R R :=
  Comparator.Elliptic.canonical_eq Fiber.Point.W _

lemma h_pos : 0 < h :=
  h_eq.symm ▸ lt_trans (by norm_num) P6.Three89.heightF1.1

local notation "ι" => algebraMap ℚ ℚ
local notation "η" => algebraMap ℚ H

open scoped TensorProduct in
lemma pf_height : PF.height ι R R = -h := by
  have : IsIso PF.linear := (Biext.isDuality_iff _).mp PF_seal.dual
  let e := GS.isoPt (asIso PF.linear) ι
  have neg : F1.height ι R (e R) ≤ 0 := by
    let f := -PF.linear
    have nn (x : ℝ ⊗[ℤ] F1.pt ι) :
        0 ≤ F1.heightPair ι ℝ x ((f.app ι).toIntLinearMap.baseChange ℝ x) := by
      rcases eq_or_ne x 0 with rfl | hx
      · erw [(F1.heightPair ι ℝ).map_zero, LinearMap.zero_apply]
      exact (F1.heightPair_pos ι PF_seal.polar hx).le
    have h0 := nn (1 ⊗ₜ R)
    rw [LinearMap.baseChange_tmul, AV.heightPair_tmul_tmul, one_mul,one_mul] at h0
    change 0 ≤ F1.height ι R (-(e R)) at h0
    rwa [AV.height_neg_right,neg_nonneg] at h0
  have basis := P6.Three89.mwF1
  rw [h_eq, ← P6.Three89.regF1, F1.regulator_eq basis (basis.map e),
      Matrix.det_fin_one,Matrix.of_apply,Function.comp_apply,abs_of_nonpos neg, neg_neg]
  exact (F1.poincare.heightFacts ι).adjoint PF.linear_isAdjoint R R

section
variable [Places H]

abbrev pairingH := PA.heightHom η

lemma pf_cell (k) : PF.heightHom η (cell k) R5 = -(5 * h * k) := by
  have ht : PF.heightHom η R5 R5 = 5 * (-h) :=
    ((PF.heightFacts ι).map (M := H) (IsScalarTower.algebraMap_eq ℚ ℚ H).symm R R).trans (by
      rw [pf_height,finrank_H]; simp)
  rw [cell_val,map_zsmul, AddMonoidHom.smul_apply,zsmul_eq_mul,ht]
  ring

lemma cost (x i) : pairingH x (day i) = 5*h*n x i := by
  have q := ((PA.bc η).heightFacts (.id H)).adjoint (kp_adj i) x R5
  change PF.heightHom η (chart x i) R5 = pairingH x (-(day i)) at q
  rw [n_val,pf_cell,map_neg,neg_inj] at q
  exact q.symm

lemma price_D (x w) : pairingH x (D w) = 5*h*↑(∑ i, n x i * w i) := by
  rw [D_apply,map_sum, Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul,cost,zsmul_eq_mul,Int.cast_mul]; ring

lemma price_day (i y) : pairingH (day i) y = -(5*h*n y (i+1)) := by
  obtain ⟨w,rfl⟩ := D_surj y
  rw [price_D,n_D]
  simp only [n_day, spike, sub_mul,ite_mul,zero_mul,one_mul, eq_sub_iff_add_eq,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true,add_sub_cancel_right,
    Int.cast_sub]
  ring

lemma pair_spec (x y) : (PA.spec.bc η).height x y = pairingH x y :=
  (PA.bc η).spec_height x y

lemma polar_symm (g : End A.toGS) (hg : AV.IsPolarization (g ≫ PA.linear)) (x y) :
    pairingH x (g.onPts H y) = pairingH y (g.onPts H x) := by
  have pq (u v) : pairingH u (g.onPts H v) = A.height η u ((g ≫ PA.linear).app η v) :=
    (A.poincare.heightFacts η).adjoint PA.linear_isAdjoint _ _
  rw [pq, pq]
  exact hg.height_symm ..

end

/-! ## Height formula -/

lemma dir_z (j) : χ.dir (z j) = psi j := by
  ext a
  exact (χ.dir_pow (by decide) (z_five _) a).trans (by
    rw [z_pow, ZMod.natCast_zmod_val,mul_comm]
    exact (psi_eq j a.ne_zero).symm)

lemma weight (i) : BSDSpec.Quintic.Fourier.ζ ^ i.val = z i :=
  (z_val i).symm

lemma gauss_G (j) : gauss χ j = G j := by
  rw [gauss,weight,dir_z,psi_inv]
  rfl

-- Evaluating `P` at `z j` gives the jth Fourier sum of `vector`.
private lemma coeffs_sum (j : Five) :
    ∑ i, z (j*i) * vector i = P (z j) := by
  rw [show (Finset.univ : Finset Five) = {0,1,2,3,4} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, show vector 0 = 3 from rfl, show vector 1 = 4 from rfl,
    show vector 2 = 0 from rfl, show vector 3 = -4 from rfl, show vector 4 = -3 from rfl]
  norm_num [P,z_pow]
  ring_nf

lemma projected (j : Five) : projHeight b fieldData PA.spec j Q (day 0) = h*P (z j) := by
  let := Places.canonical H
  unfold projHeight
  calc
    _ = ∑ _r : Five, ((h:ℂ)/5) * P (z j) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [←coeffs_sum, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight r)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Equiv.coe_addRight, weight,weight,div_mul_div_comm, ←z.map_add_eq_mul,
        show -j*r+j*(i+r) = j*i by ring]
      erw [pair_spec]
      change _ * Complex.ofReal (pairingH (A.mapPts (rot r).toAlgHom Q)
        (A.mapPts (rot (i+r)).toAlgHom (day 0))) = _
      rw [day_rot,cost,n_rot,add_sub_cancel_right,n_Q]
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ,ZMod.card,nsmul_eq_mul]
      push_cast
      ring

def height (sync : ∀ j, BSDSpec.Quintic.Fourier.d fieldData j = d j) (v : ℝ) :
    Height b χ R PA.spec v Fiber.kernel where
  n := n
  chart x i := n_val x i
  injective := n_inj
  range := range_n
  D := D
  D_coord := n_D
  D_kernel := D_ker
  D_surj := D_surj
  pairing x w := by
    let := Places.canonical H
    exact (pair_spec ..).trans (price_D x w)
  image := image
  index := index
  Q := Q
  n_Q := n_Q
  theta_Q i := by rw [spec_poly]; exact theta_Q i
  determines x := by rw [spec_poly]; exact determines x
  formula j _ := by
    erw [unit_spike,D_spike,projected,gauss_G,sync,d_eq]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
