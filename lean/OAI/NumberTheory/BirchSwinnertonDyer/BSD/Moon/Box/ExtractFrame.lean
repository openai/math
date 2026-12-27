module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Vm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geometric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Scale

/-! Vector and covector presentations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {p : Nat.Primes}

section

open scoped nonZeroDivisors

variable {W : Type} [AddCommGroup W] [Module ℚ_[p] W]
variable {H : Type} [AddCommGroup H]

theorem denom_frame (n : ℕ) : ((p.val ^ n : ℕ) : ℚ_[p]) ≠ 0 := by
  exact_mod_cast pow_ne_zero n p.prop.ne_zero

private theorem clear_frame {I : Type} [Fintype I] (n : ℕ) (f : H →+ W)
    (u : I → H) (c : I → ℚ_[p]) (w : W)
    (t : ∀ (z : ℤ_[p]) h, ∃ g, f g = (z : ℚ_[p]) • f h)
    (s : ∑ i, c i • f (u i) = p.val ^ n • w) :
    ∃ (a : ℚ_[p]) (h : H), w = a • f h := by
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples_of_finite (ℤ_[p])⁰ c
  have d (i) : ∃ g, f g = ((algebraMap ℤ_[p] ℚ_[p] r) * c i) • f (u i) := by
    obtain ⟨z,hz⟩ := hr i
    rw [← Algebra.smul_def, ← hz]
    exact t z _
  have rn : algebraMap ℤ_[p] ℚ_[p] r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero _)
  choose g hg using d
  refine ⟨_,∑ i, g i, (inv_smul_eq_iff₀ (mul_ne_zero rn (denom_frame n))).mpr ?_ |>.symm⟩
  simp only [map_sum,hg,mul_smul,← Finset.smul_sum]
  rw [s,Nat.cast_smul_eq_nsmul]

end

variable {X Y : Land} (x : X.Pt) {A B : Box X}

theorem vm_z (f : ℤ_[p] →+ (A ⟶ B)) (z a) :
    vm p x (f z) a = (z : ℚ_[p]) • vm p x (f 1) a :=
  Vdg.map_scale ((germ x).toAddMonoidHom.comp (Hmap.comp f)) z a

theorem vm_scale (ha : Primary p A) (z a) :
    vm p x (scale ha z) a = (z : ℚ_[p]) • a := by
  rw [vm_z,scale_one, vm_id]; rfl

/-- Vector from a map out of U. -/
def enter : (U p X ⟶ A) →+ V p x A :=
  (LinearMap.applyₗ (vunit p x)).toAddMonoidHom.comp (vm p x)

/-- Covector from a map into U. -/
def see : (A ⟶ U p X) →+ (V p x A →ₗ[ℚ_[p]] ℚ_[p]) :=
  (LinearMap.llcomp _ _ _ _ (vunitEquiv p x).toLinearMap).toAddMonoidHom.comp (vm p x)

theorem enter_eq (f : U p X ⟶ A) : enter x f = vm p x f (vunit p x) := rfl

theorem enter_comp (f : U p X ⟶ A) (g : A ⟶ B) :
    enter x (f ≫ g) = vm p x g (enter x f) :=
  vm_comp_apply ..

@[simp] theorem enter_id : enter x (𝟙 (U p X)) = vunit p x := by simp [enter_eq]

theorem see_eq (f : A ⟶ U p X) (a) :
    see x f a = vunitEquiv p x (vm p x f a) := rfl

theorem see_comp (f : A ⟶ B) (g : B ⟶ U p X) (a) :
    see x (f ≫ g) a = see x g (vm p x f a) := by rw [see_eq,vm_comp_apply]; rfl

theorem see_enter (f : U p X ⟶ A) (g : A ⟶ U p X) :
    see x g (enter x f) = vunitEquiv p x (enter x (f ≫ g)) := by rw [enter_comp]; rfl

theorem enter_scale (z) :
    enter x (scale (primary_U p X) z) = (z : ℚ_[p]) • vunit p x :=
  vm_scale ..

theorem enter_smul (z) (f : U p X ⟶ A) :
    enter x (scale (primary_U p X) z ≫ f) = (z : ℚ_[p]) • enter x f := by
  rw [enter_comp,enter_scale,map_smul]; rfl

theorem see_smul (z) (f : A ⟶ U p X) :
    see x (f ≫ scale (primary_U p X) z) = (z : ℚ_[p]) • see x f := by
  refine LinearMap.ext fun a => ?_
  rw [see_eq,vm_comp_apply,vm_scale,map_smul]; rfl

theorem enter_pb (s : Y ⟶ X) (y : Y.Pt) (f : U p X ⟶ A) :
    enter y (pb s f) = enter (s y) f := by erw [enter_eq,vm_pb p s y f]; rfl

theorem see_pb (s : Y ⟶ X) (y : Y.Pt) (f : A ⟶ U p X) (a) :
    see y (pb s f) a = see (s y) f a := by erw [see_eq,vm_pb p s y f]; rfl

theorem vfly_enter {x y : X.Pt} (t : Jet x y) (f : U p X ⟶ A) :
    vfly p t A (enter x f) = enter y f := by rw [enter_eq,vfly_vm,vfly_vunit]; rfl

theorem enter_part (f : U p X ⟶ A) (i) :
    enter x (part i f) = (V p x A).part i (enter x f) := by
  rw [enter_eq,vm_part _ _ _ (deg_vunit ..),zero_add]; rfl

theorem Deg.enter {f : U p X ⟶ A} {i} (df : Deg i f) :
    (V p x A).Deg i (enter x f) := by rw [DG.Deg,← enter_part,df.eq]

theorem see_part (g : A ⟶ U p X) (i) {a} (da : (V p x A).Deg (-i) a) :
    see x (part i g) a = see x g a := by
  rw [see_eq,vm_part _ _ _ da,neg_add_cancel,(V_unit_single p x _).eq]; rfl

theorem Deg.see {g : A ⟶ U p X} {i} (dg : Deg i g) (a) :
    see x g a = see x g ((V p x A).part (-i) a) := by
  rw [see_eq,← (V_unit_single p x (Box.vm p x g a)).eq,(dg.vm p x).part,zero_sub]; rfl

theorem rank_one (f : A ⟶ U p X) (g : U p X ⟶ B) (a) :
    vm p x (f ≫ g) a = see x f a • enter x g := by
  rw [vm_comp_apply,enter_eq,see_eq,← map_smul,vunit_apply]

theorem frame_formula {I : Type} [Fintype I] {u : I → (U p X ⟶ A)} {v : I → (A ⟶ U p X)} {n : ℕ}
    (s : ∑ i, v i ≫ u i = p.val ^ n • 𝟙 A) (a) :
    ∑ i, see x (v i) a • enter x (u i) = p.val ^ n • a := by
  simp_rw [← rank_one]
  rw [← LinearMap.sum_apply,← map_sum,s,map_nsmul,vm_id]
  rfl

theorem HasFrame.enter (ha : HasFrame p A) (a : V p x A) :
    ∃ (r : ℚ_[p]) (f : U p X ⟶ A), a = r • enter x f := by
  obtain ⟨_,_,_,_,_,s⟩ := ha
  exact clear_frame _ _ _ _ a (fun z h => ⟨_,enter_smul x z h⟩) (frame_formula x s a)

theorem HasFrame.enter_deg (ha : HasFrame p A) {a i} (da : (V p x A).Deg i a) :
    ∃ (r : ℚ_[p]) (f : U p X ⟶ A), Deg i f ∧ a = r • Box.enter x f := by
  obtain ⟨r,f,rfl⟩ := ha.enter x a
  exact ⟨r,part i f,deg_part ..,by rw [enter_part,← DG.Linear.part_smul,da.eq]⟩

theorem HasFrame.see (ha : HasFrame p A) (l : V p x A →ₗ[ℚ_[p]] ℚ_[p]) :
    ∃ (r : ℚ_[p]) (f : A ⟶ U p X), l = r • see x f := by
  obtain ⟨I,i,u,v,n,s⟩ := ha
  refine clear_frame n _ v (fun i => l (Box.enter x (u i))) l (fun z h => ⟨_,see_smul x z h⟩) ?_
  refine LinearMap.ext fun a => ?_
  rw [LinearMap.sum_apply,LinearMap.smul_apply,←map_nsmul,←frame_formula x s,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply,map_smul]
  exact mul_comm ..

open Preadditive

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]

theorem ac_scale (f : U p (spec K) ⟶ U p _) :
    ∃ z, f = scale (primary_U p _) z := by
  simpa only [scale_U] using ac_unit_scalar p (pt K) f

theorem ac_enter_injective (p : Nat.Primes) (x : (spec K).Pt) :
    Function.Injective (enter (p := p) (A := U p _) x) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨z,rfl⟩ := ac_scale f
  rw [enter_scale,smul_eq_zero] at hf
  rw [show z = 0 from Subtype.ext (hf.resolve_right (vunit_ne_zero p x)),map_zero]

variable {D : Box (spec K)} {y : (spec K).Pt}

theorem ac_enter_zero (h : HasFrame p D) (f : U p _ ⟶ D) (hf : enter y f = 0) :
    ∃ n : ℕ, p.val ^ n • f = 0 := by
  obtain ⟨_,_,_,v,n,s⟩ := h
  have e (i) : f ≫ v i = 0 := ac_enter_injective p y (by rw [enter_comp,hf,map_zero,map_zero])
  refine ⟨n,?_⟩
  rw [← Category.comp_id f,←comp_nsmul,←s,comp_sum]
  simp [← Category.assoc,e]

theorem ac_see_zero (h : HasFrame p D) (f : D ⟶ U p _) (hf : see y f = 0) :
    ∃ n : ℕ, p.val ^ n • f = 0 := by
  obtain ⟨_,_,u,_,n,s⟩ := h
  have e (i) : u i ≫ f = 0 :=
    ac_enter_injective p y ((vunitEquiv p y).injective (by rw [← see_enter,hf]; simp))
  refine ⟨n,?_⟩
  rw [← Category.id_comp f,←nsmul_comp,←s,sum_comp]
  simp [e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
