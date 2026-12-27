module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-!
# Extension calculus: functoriality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {G : Mesh} {A B X Y Z : Cord G}

namespace Edge

theorem ext {r s : X.Edge Y} (h : ∀ {v w} (e : G.E v w) (x), r e x = s e x) : r = s := by
  funext _ _ e
  exact LinearMap.ext (h e)

theorem ext_fly {r s : X.Edge Y}
    (h : ∀ {v w} (e : G.E v w) (x), r e (X.fly e x) = s e (X.fly e x)) : r = s :=
  ext fun e x => by obtain ⟨x,rfl⟩ := (X.fly e).surjective x; exact h e x

/-- Left-compose edge representatives with rational maps. -/
def post (Z : Cord G) (f : ∀ v, Y v →ₗ[ℚ] Z v) : X.Edge Y →ₗ[ℚ] X.Edge Z where
  toFun r {_ w} e := (f w).baseChange ℂ ∘ₗ r e
  map_add' _ _ := by apply ext; intros; simp
  map_smul' _ _ := by apply ext; intros; simp [map_rat_smul]

/-- Right-compose edge representatives with rational maps. -/
def pre (X : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v) : Y.Edge Z →ₗ[ℚ] X.Edge Z where
  toFun r {_ w} e := r e ∘ₗ (f w).baseChange ℂ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem post_apply (Z : Cord G) (f : ∀ v, Y v →ₗ[ℚ] Z v) (r : X.Edge Y) {v w}
    (e : G.E v w) (x) : post Z f r e x = (f w).baseChange ℂ (r e x) := rfl

theorem pre_apply (X : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v) (r : Y.Edge Z) {v w}
    (e : G.E v w) (x) : pre X f r e x = r e ((f w).baseChange ℂ x) := rfl

theorem post_injective (Z : Cord G) {f : ∀ v, Y v →ₗ[ℚ] Z v}
    (inj : ∀ v, Injective (f v)) : Injective (post (X := X) Z f) := fun _ _ h =>
  ext fun {_ w} e x => (BC.injective_bc ℂ).mpr (inj w)
    (congrArg (fun r : X.Edge Z => r e x) h)

theorem pre_injective (X : Cord G) {f : ∀ v, X v →ₗ[ℚ] Y v}
    (surj : ∀ v, Surjective (f v)) : Injective (pre (Z := Z) X f) :=
  fun _ _ h => ext fun {_ w} e x => by
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr (surj w) x
    exact congrArg (fun r : X.Edge Z => r e x) h

end Edge

theorem Hom.post_delta {f} (hf : Y.Hom Z f) (g : ∀ v, X v →ₗ[ℚ] Y v) :
    Edge.post Z f (X.delta Y g) = X.delta Z (fun v => f v ∘ₗ g v) :=
  Edge.ext_fly fun _ _ => by
    rw [Edge.post_apply, delta_fly, delta_fly, map_sub, hf.comm]
    simp [LinearMap.baseChange_comp]

theorem Hom.pre_delta {f} (hf : X.Hom Y f) (g : ∀ v, Y v →ₗ[ℚ] Z v) :
    Edge.pre X f (Y.delta Z g) = X.delta Z (fun v => g v ∘ₗ f v) :=
  Edge.ext_fly fun _ _ => by
    rw [Edge.pre_apply, hf.comm, delta_fly, delta_fly]
    simp [LinearMap.baseChange_comp, hf.comm]

namespace Ext

variable {V : Type} [AddCommGroup V] [Module ℚ V]

-- Avoid unfolding through the quotient equivalence in definitional equality checks.
private opaque liftData (f : X.Edge Y →ₗ[ℚ] V) (h : ∀ g, f (X.delta Y g) = 0) :
    {e : X.Ext Y →ₗ[ℚ] V // ∀ r, e (mk X Y r) = f r} :=
  ⟨((mk X Y).ker.liftQ f (by rw [ker_mk]; rintro _ ⟨g,rfl⟩; exact h g)) ∘ₗ
    ((mk X Y).quotKerEquivOfSurjective (mk_surj X Y)).symm.toLinearMap, by simp⟩

/-- Descend a linear function on representatives. -/
@[no_expose] def lift (f : X.Edge Y →ₗ[ℚ] V) (h : ∀ g, f (X.delta Y g) = 0) : X.Ext Y →ₗ[ℚ] V :=
  (liftData f h).1

theorem lift_mk (f : X.Edge Y →ₗ[ℚ] V) (h) (r) :
    lift f h (mk X Y r) = f r := (liftData f h).2 r

end Ext

namespace Hom

/-- Pushout along a map on the kernel. -/
@[no_expose] def push {f} (hf : Y.Hom Z f) : X.Ext Y →ₗ[ℚ] X.Ext Z :=
  Ext.lift (Ext.mk X Z ∘ₗ Edge.post Z f) (fun _ => by simp [hf.post_delta])

theorem push_mk {f} (hf : Y.Hom Z f) (r : X.Edge Y) :
    hf.push (Ext.mk X Y r) = Ext.mk X Z (Edge.post Z f r) :=
  Ext.lift_mk ..

/-- Pullback along a map on the quotient. -/
@[no_expose] def pull {f} (hf : X.Hom Y f) : Y.Ext Z →ₗ[ℚ] X.Ext Z :=
  Ext.lift (Ext.mk X Z ∘ₗ Edge.pre X f) (fun _ => by simp [hf.pre_delta])

theorem pull_mk {f} (hf : X.Hom Y f) (r : Y.Edge Z) :
    hf.pull (Ext.mk Y Z r) = Ext.mk X Z (Edge.pre X f r) :=
  Ext.lift_mk ..

theorem push_congr {f g} (hf : Y.Hom Z f) (hg : Y.Hom Z g) (eq : ∀ v, f v = g v) :
    hf.push (X := X) = hg.push := by cases funext eq; rfl

theorem pull_congr {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) (eq : ∀ v, f v = g v) :
    hf.pull (Z := Z) = hg.pull := by cases funext eq; rfl

theorem push_id (x : A.Ext X) : (hom_id X).push x = x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk]
  exact congrArg _ (Edge.ext fun _ _ => by simp [Edge.post_apply])

theorem pull_id (x : X.Ext A) : (hom_id X).pull x = x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk]
  exact congrArg _ (Edge.ext fun _ _ => by simp [Edge.pre_apply])

theorem push_push {g f} (hg : Y.Hom Z g) (hf : X.Hom Y f) (x : A.Ext X) :
    hg.push (hf.push x) = (hg.comp hf).push x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk, push_mk, push_mk]
  exact congrArg _ (Edge.ext fun _ _ => by simp [Edge.post_apply, LinearMap.baseChange_comp])

theorem pull_pull {f g} (hf : X.Hom Y f) (hg : Y.Hom Z g) (x : Z.Ext A) :
    hf.pull (hg.pull x) = (hg.comp hf).pull x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, pull_mk, pull_mk]
  exact congrArg _ (Edge.ext fun _ _ => by simp [Edge.pre_apply, LinearMap.baseChange_comp])

theorem push_pull {g f} (hg : A.Hom B g) (hf : X.Hom Y f) (x : Y.Ext A) :
    hg.push (hf.pull x) = hf.pull (hg.push x) := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, push_mk, push_mk, pull_mk]
  rfl

theorem push_add {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) (x : A.Ext X) :
    (hf.add hg).push x = hf.push x + hg.push x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk, push_mk, push_mk, ← map_add]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.post_apply]

theorem push_smul {f} (hf : X.Hom Y f) (a : ℚ) (x : A.Ext X) :
    (hf.smul a).push x = a • hf.push x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk, push_mk, ← map_smul]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.post_apply]

theorem pull_add {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) (x : Y.Ext A) :
    (hf.add hg).pull x = hf.pull x + hg.pull x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, pull_mk, pull_mk, ← map_add]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.pre_apply]

theorem pull_smul {f} (hf : X.Hom Y f) (a : ℚ) (x : Y.Ext A) :
    (hf.smul a).pull x = a • hf.pull x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, pull_mk, ← map_smul]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.pre_apply, map_rat_smul]

theorem push_zero (Y : Cord G) (x : A.Ext X) :
    (hom_zero X Y).push x = 0 := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk, ← map_zero (Ext.mk _ _)]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.post_apply]

theorem push_neg {f} (hf : X.Hom Y f) (x : A.Ext X) :
    hf.neg.push x = -hf.push x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk, push_mk, ← map_neg]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.post_apply]

theorem push_sub {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) (x : A.Ext X) :
    (hf.sub hg).push x = hf.push x - hg.push x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [push_mk, push_mk, push_mk, ← map_sub]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.post_apply]

theorem pull_zero (X : Cord G) (x : Y.Ext A) :
    (hom_zero X Y).pull x = 0 := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, ← map_zero (Ext.mk _ _)]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.pre_apply]

theorem pull_neg {f} (hf : X.Hom Y f) (x : Y.Ext A) :
    hf.neg.pull x = -hf.pull x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, pull_mk, ← map_neg]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.pre_apply]

theorem pull_sub {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) (x : Y.Ext A) :
    (hf.sub hg).pull x = hf.pull x - hg.pull x := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [pull_mk, pull_mk, pull_mk, ← map_sub]
  apply congrArg (Ext.mk _ _)
  exact Edge.ext fun _ _ => by simp [Edge.pre_apply]

theorem push_sum {ι : Type*} {f : ι → ∀ v, X v →ₗ[ℚ] Y v}
    (hf : ∀ i, X.Hom Y (f i)) (s : Finset ι) (x : A.Ext X) :
    (hom_sum (s := s) (fun i _ => hf i)).push x = ∑ i ∈ s, (hf i).push x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [push_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih, ← push_add]

theorem push_sum_apply {ι : Type*} {f : ι → ∀ v, X v →ₗ[ℚ] Y v}
    (hf : ∀ i, X.Hom Y (f i)) (s : Finset ι) (x : A.Ext X) :
    (hom_sum_apply (s := s) (fun i _ => hf i)).push x = ∑ i ∈ s, (hf i).push x := by
  rw [← push_sum]
  exact DFunLike.congr_fun (push_congr _ _ (by simp)) x

theorem pull_sum {ι : Type*} {f : ι → ∀ v, X v →ₗ[ℚ] Y v}
    (hf : ∀ i, X.Hom Y (f i)) (s : Finset ι) (x : Y.Ext A) :
    (hom_sum (s := s) (fun i _ => hf i)).pull x = ∑ i ∈ s, (hf i).pull x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pull_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih, ← pull_add]

theorem pull_sum_apply {ι : Type*} {f : ι → ∀ v, X v →ₗ[ℚ] Y v}
    (hf : ∀ i, X.Hom Y (f i)) (s : Finset ι) (x : Y.Ext A) :
    (hom_sum_apply (s := s) (fun i _ => hf i)).pull x = ∑ i ∈ s, (hf i).pull x := by
  rw [← pull_sum]
  exact DFunLike.congr_fun (pull_congr _ _ (by simp)) x

theorem push_push_id {g f} (hg : Y.Hom X g) (hf : X.Hom Y f)
    (h : ∀ v, g v ∘ₗ f v = LinearMap.id) (x : A.Ext X) :
    hg.push (hf.push x) = x := by
  rw [push_push, (hg.comp hf).push_congr (hom_id X) h, push_id]

theorem pull_pull_id {f g} (hf : X.Hom Y f) (hg : Y.Hom X g)
    (h : ∀ v, g v ∘ₗ f v = LinearMap.id) (x : X.Ext A) :
    hf.pull (hg.pull x) = x := by
  rw [pull_pull, (hg.comp hf).pull_congr (hom_id X) h, pull_id]

theorem push_injective {f g} (hf : X.Hom Y f) (hg : Y.Hom X g)
    (h : ∀ v, g v ∘ₗ f v = LinearMap.id) : Injective (hf.push (X := A)) :=
  Function.LeftInverse.injective (hg.push_push_id hf h)

theorem pull_injective {g f} (hg : Y.Hom X g) (hf : X.Hom Y f)
    (h : ∀ v, g v ∘ₗ f v = LinearMap.id) : Injective (hg.pull (Z := A)) :=
  Function.LeftInverse.injective (hf.pull_pull_id hg h)

end Hom

theorem Over.push_injective_of {f} (hf : X.Over Y f) : Injective (hf.push (X := A)) :=
  Hom.push_injective hf hf.symm (by simp)

theorem Over.pull_injective_of {f} (hf : X.Over Y f) : Injective (hf.pull (Z := A)) :=
  Hom.pull_injective hf hf.symm (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
