module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.Approximation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FormalGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Closed

/-!
# The missing smooth case: the circle at two

After reduction modulo 4, we use formal exponentiation on Gm over the dyadic
Gaussian integers.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo

open Common Common.GS CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dyad

local notation "O" => ℤ_[2]
local notation "D" => Plane O
local notation "K" => ℚ_[2]
private abbrev p : Nat.Primes := ⟨2,Nat.prime_two⟩

local instance : FormalBase p D where
  isLocal := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit,
      PadicInt.isUnit_iff, PadicInt.isUnit_iff,
      ← reduction_unit p, ← reduction_unit p]
    simp [Plane.norm_formula, show (1 : D).re = 1 from rfl, show (1 : D).im = 0 from rfl]
    generalize PadicInt.toZMod a.re = x, PadicInt.toZMod a.im = y
    revert x y; decide
  complete := by
    let I := Ideal.span {(p.val : O)}
    have : IsAdicComplete I O :=
      (inferInstance : FormalBase p (LocalInt K)).complete
    have h : I.map (algebraMap O D) = Ideal.span {(p.val : D)} := by
      unfold I; rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← h,IsAdicComplete.map_algebraMap_iff]
    exact Neron.finite_complete ..
  regular := by
    rw [← map_natCast (algebraMap O D)]
    suffices h : IsLeftRegular ((algebraMap O D) p.val) by
      exact ⟨h, fun _ _ e => h ((mul_comm ..).trans (e.trans (mul_comm ..)))⟩
    intro x y e
    have hr : IsRegular (p.val : O) := isRegular_iff_ne_zero.mpr (by norm_num [p])
    exact Module.IsTorsionFree.isSMulRegular hr (by simpa only [Algebra.smul_def])

variable [FormalBase p R] [FormalBase p S]

def ex : R →+ Additive Rˣ :=
  ((Gm R).formalExp p le_rfl).comp (Gm.dlog R).symm.toLinearMap.toAddMonoidHom

def e (x : R) : R := (ex x).toMul.val

lemma e_zero : e (0 : R) = 1 := by simp [e]

lemma e_add (x y : R) : e (x + y) = e x * e y := by simp [e]

lemma map_e (f : R →+* S) (x : R) : f (e x) = e (f x) := by
  have hz : ((Gm R).lieBaseChange f ((Gm.dlog R).symm x) : (Gm S).Lie) = (Gm.dlog S).symm (f x) :=
    (Gm.dlog S).injective (by rw [Gm.dlog_lieBaseChange]; simp)
  have h := (Gm R).map_formalExp p le_rfl f ((Gm.dlog R).symm x)
  rw [hz] at h
  exact congrArg (fun y : Additive Sˣ => y.toMul.val) h

lemma inj_e : Function.Injective (e (R := R)) :=
  Units.val_injective.comp (Additive.toMul.injective.comp
    (((Gm R).formalExp_injective p le_rfl).comp (Gm.dlog R).symm.injective))

lemma exists_e (u : Rˣ) : (∃ x, e x = u.val) ↔ 4 ∣ u.val - 1 := by
  have hi : (p.val : R)^2 = 4 := by norm_num [p]
  rw [← hi,
    ← show (Gm R).reducePow p 2 (Additive.ofMul u) = 0 ↔ (p.val : R)^2 ∣ u.val - 1 from
      Gm.reducePow_eq_zero _,
    ← AddMonoidHom.mem_ker, ← (Gm R).formalExp_range p le_rfl, AddMonoidHom.mem_range]
  rw [(Gm.dlog R).symm.surjective.exists]
  exact exists_congr fun _ => (Units.val_injective.comp Additive.toMul.injective).eq_iff

lemma e_unitary (x : D) : e x ∈ unitary D ↔ x.re = 0 := by
  have hstar : star (e x) = e (star x) := map_e (starRingEnd D) x
  rw [Unitary.mem_iff,mul_comm (e x),and_self,hstar,← e_add,← e_zero (R := D),inj_e.eq_iff]
  constructor
  · intro h
    have hh : 2 * x.re = 0 := by
      simpa [two_mul] using congrArg QuadraticAlgebra.re h
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  · intro h
    ext <;> simp [h]

def spin : O →+ Loop O where
  toFun t := Additive.ofMul ⟨e ⟨0,t⟩,(e_unitary _).mpr rfl⟩
  map_zero' := z_inj e_zero
  map_add' t u := z_inj (show e (⟨0,t+u⟩ : D) = e (⟨0,t⟩ : D) * e (⟨0,u⟩ : D) by
    rw [← e_add]
    congr 1
    ext <;> simp)

lemma spin_inj : Function.Injective spin := fun _ _ h =>
  congrArg QuadraticAlgebra.im (inj_e (congrArg z h))

lemma mem_spin (y : Loop O) : y ∈ spin.range ↔ 4 ∣ z y - 1 := by
  have h : (∃ x : D, e x = z y) ↔ 4 ∣ z y - 1 := exists_e (Unitary.toUnits y.toMul)
  rw [← h]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⟨0,t⟩,rfl⟩
  · rintro ⟨x,hx⟩
    have hr := (e_unitary x).mp (hx.symm ▸ y.toMul.prop)
    have h0 : (⟨0,x.im⟩ : D) = x := QuadraticAlgebra.ext hr.symm rfl
    exact ⟨x.im,z_inj ((congrArg e h0).trans hx)⟩

def red : Loop O →+ Loop (ZMod (2^2)) := turn (PadicInt.toZModPow 2)

lemma ker_red : spin.range = red.ker := by
  ext y
  rw [mem_spin, AddMonoidHom.mem_ker, ← z_inj.eq_iff, red,z_turn,z_zero,
    ← map_one (Plane.push (PadicInt.toZModPow (p := 2) 2)), ← sub_eq_zero, ← map_sub]
  generalize z y - 1 = w
  constructor
  · rintro ⟨t,rfl⟩
    have h4 : (4 : Plane (ZMod (2^2))) = 0 := QuadraticAlgebra.ext (by decide) (by decide)
    rw [map_mul,map_ofNat,h4,zero_mul]
  · intro hw
    have hf (a : O) (h : PadicInt.toZModPow 2 a = 0) : 4 ∣ a := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
      norm_num at h; exact h
    obtain ⟨x,hx⟩ := hf _ (congrArg QuadraticAlgebra.re hw)
    obtain ⟨t,ht⟩ := hf _ (congrArg QuadraticAlgebra.im hw)
    refine ⟨⟨x,t⟩,?_⟩
    rw [show (4 : D) = ⟨4,0⟩ from rfl]
    ext <;> simp [hx,ht]

local notation "R4" => ZMod (2^2)

lemma residue (y : Loop O) :
    let a := z (red y)
    a = 1 ∨ a = -1 ∨ a = QuadraticAlgebra.omega ∨ a = star QuadraticAlgebra.omega := by
  let f : ZMod (2^3) →+* R4 := ZMod.castHom (by decide) R4
  let g := PadicInt.toZModPow (p := 2) 3
  have h : ∀ x y, x ^ 2 + y ^ 2 = 1 →
      (f x = 1 ∧ f y = 0) ∨ (f x = -1 ∧ f y = 0) ∨
      (f x = 0 ∧ f y = 1) ∨ (f x = 0 ∧ f y = -1) := by
    unfold f; decide
  dsimp only
  rw [red,z_turn,← PadicInt.zmod_cast_comp_toZModPow 2 3 (by decide)]
  specialize h (g (z y).re) (g (z y).im) (by rw [← map_pow,← map_pow,← map_add,equation,map_one])
  refine h.imp ?_ (Or.imp ?_ (Or.imp ?_ ?_))
  all_goals rintro ⟨hr,hi⟩; exact QuadraticAlgebra.ext hr hi

lemma range_red : red.range = AddSubgroup.zmultiples (quarter R4) := by
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr ⟨quarter O, turn_quarter _⟩)
  rintro _ ⟨y,rfl⟩
  have hm := AddSubgroup.mem_zmultiples (quarter R4)
  rcases residue y with h|h|h|h
  · rw [show red y = 0 from z_inj h]; exact zero_mem _
  · rw [← double_quarter] at h
    rw [z_inj h]; exact nsmul_mem hm _
  · rw [show red y = quarter R4 from z_inj h]; exact hm
  · rw [show red y = -quarter R4 from z_inj h]; exact neg_mem hm

lemma spin_index : Nat.card (Loop O ⧸ spin.range) = 4 := by
  rw [ker_red, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange red).toEquiv,
    range_red, Nat.card_zmultiples]
  exact order_quarter (by decide)

def over : Loop O ≃+ (C K).bounded :=
  AddEquiv.ofBijective
    ((turn _).codRestrict _ (fun y => (include_range p).le ⟨_,rfl⟩))
    ⟨fun _ _ h => include_inj p (congrArg Subtype.val h),fun x => by
      obtain ⟨y,hy⟩ := (include_range p).ge x.prop
      exact ⟨y,Subtype.ext hy⟩⟩

def spinB : O →+ (C K).bounded := over.toAddMonoidHom.comp spin

lemma index_spinB : Nat.card ((C K).bounded ⧸ spinB.range) = 4 := by
  rw [spinB,AddMonoidHom.range_comp, ← spin_index]
  exact spin.range.index_map_equiv over

section Split

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra K F]

local notation "T" => LocalInt F
local notation "ι" => algebraMap T F

lemma log_e (t : T) (x : (Gm F).bounded) (hx : x.val.toMul.val = ι (e t)) :
    Gm.dlog F ((Gm F).padicLog x) = 4 * ι t := by
  let M : GroupModel T (Gm F) := ⟨Gm T,𝟙 _⟩
  have hp : ‖(p.val : F)‖ < 1 := by
    rw [← map_natCast (algebraMap K F), norm_algebraMap']
    exact Padic.norm_p_lt_one
  let w := (Gm.dlog T).symm t
  obtain ⟨h,hlog⟩ := (Gm F).isPadicLog M
    (inferInstanceAs (Gm T).IsSmooth) (inferInstanceAs (Gm T).Separated)
    p hp 2 le_rfl _ ((Gm T).reducePow_formalExp p le_rfl w) _
    ((Gm T).isFormalLog_formalExp p le_rfl w)
  have hw : x = ⟨_,h⟩ := Subtype.ext (Additive.toMul.injective (Units.ext hx))
  have hd : Gm.dlog F (M.lie w) = ι t := by
    convert Gm.dlog_lieBaseChange ι w using 1
    · rfl
    · simp [w]
  rw [hw,hlog,map_nsmul,hd, nsmul_eq_mul]
  norm_num [p]

def incO : O →+* T :=
  ((algebraMap K F).comp (algebraMap O K)).codRestrict _ (fun x =>
    show ‖algebraMap K F (algebraMap O K x)‖ ≤ 1 by
      rw [norm_algebraMap']
      exact x.prop)

lemma log_test (i : F) (hi : i ^ 2 = -1) (t : O) :
    Gm.dlog F
      ((tune i hi).lie ((C K).lieBaseChange (algebraMap K F) ((C K).padicLog (spinB t)))) =
      4 * (i * algebraMap K F (algebraMap O K t)) := by
  let j : T := ⟨i,(norm_i i hi).le⟩
  have hj : j ^ 2 = -1 := Subtype.ext hi
  let f := algebraMap K F
  let g : O →+* T := incO
  let r := (Plane.read j hj).toRingHom.comp (Plane.push g)
  let x := (C K).boundedBaseChange f (continuous_algebraMap ..) (spinB t)
  let y := (tune i hi).bounded x
  have hx : (C F).padicLog x = (C K).lieBaseChange f ((C K).padicLog (spinB t)) :=
    (C K).padicLog_boundedBaseChange _ _ _
  have hy : (Gm F).padicLog y = (tune i hi).lie ((C F).padicLog x) :=
    (tune i hi).padicLog_bounded _
  rw [← hx, ← hy]
  let a : D := ⟨0,t⟩
  have hr (w : D) :
      ι (r w) = f (algebraMap O K w.re) + i * f (algebraMap O K w.im) := by
    change ι (Plane.read j hj (Plane.push g w)) = _
    rw [Plane.read_apply,map_add,map_mul]
    rfl
  have hy' : y.val.toMul.val = ι (e (r a)) := by
    change (coord i hi x.val).toMul.val = _
    rw [coord_val, ← map_e, hr]
    rfl
  rw [log_e _ _ hy',hr]
  simp [a,f]

lemma spin_log (t : O) :
    (C K).padicLog (spinB t) = 4 • (algebraMap O K t • axis K) := by
  obtain ⟨L,_,_,_,_,i,hi⟩ := split_over K
  let f := algebraMap K L
  obtain ⟨u,hu⟩ : ∃ u : K, u • axis K = (C K).padicLog (spinB t) :=
    (axisLine (by norm_num)).surjective _
  have h := log_test i hi t
  rw [← hu] at h
  rw [← hu, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  congr 1
  rw [map_smulₛₗ,axis_baseChange,map_smul,map_smul,tune_axis,smul_eq_mul] at h
  apply f.injective
  rw [map_mul,map_natCast,Nat.cast_ofNat]
  exact (im_unit i hi).mul_left_inj.mp (h.trans (by ring))

end Split

/-! Export the calculation as the lattice input to the local-index formula. -/

public theorem four :
    ∃ f : O →+ (C K).bounded, Function.Injective f ∧
      (C K).padicLog (f 1) = 4 • axis K ∧ Nat.card ((C K).bounded ⧸ f.range) = 4 :=
  ⟨spinB, over.injective.comp spin_inj,
    (spin_log 1).trans (by rw [map_one,one_smul]), index_spinB⟩

end Dyad

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo
