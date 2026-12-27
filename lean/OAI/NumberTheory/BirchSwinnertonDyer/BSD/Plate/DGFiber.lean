module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops
public import Mathlib.Algebra.Module.Prod

/-!
# Binary products, fibers, cones

We adopt `d(a,b) = (d a,f a - d b)` on the fiber and
`d(a,b) = (-d a,f a + d b)` on the cone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
@[simp] theorem prod_fst_tw (i) (x : M × N) : (tw i x).1 = tw i x.1 :=
  map_tw (AddMonoidHom.fst M N) i x
@[simp] theorem prod_snd_tw (i) (x : M × N) : (tw i x).2 = tw i x.2 :=
  map_tw (AddMonoidHom.snd M N) i x
end

namespace DG

variable {A B C D : DG} {i j : ℤ} {R S : Type} [CommRing R] [CommRing S]

@[instance_reducible]
def prod (A B : DG) : DG where
  carrier := A × B
  d := A.d.prodMap B.d
  part i := (A.part i).prodMap (B.part i)
  d_d x := Prod.ext (A.d_d _) (B.d_d _)
  part_d i x := Prod.ext (A.part_d i _) (B.part_d i _)
  part_part i j x := by
    by_cases h : i = j <;> ext <;> simp [h]
  sum_part x := by
    use A.supp x.1 ∪ B.supp x.2
    apply Prod.ext
    · exact (map_sum (AddMonoidHom.fst A B) _ _).trans (sum_part_of_superset Finset.subset_union_left)
    · exact (map_sum (AddMonoidHom.snd A B) _ _).trans (sum_part_of_superset Finset.subset_union_right)

instance [Module R A] [Module R B] : Module R (A.prod B) :=
  (inferInstance : Module R (A × B))

namespace prod

@[ext] theorem ext {x y : A.prod B} (h : x.1 = y.1) (k : x.2 = y.2) : x = y := Prod.ext h k

@[simp] theorem fst_zero : (0 : A.prod B).1 = 0 := rfl
@[simp] theorem fst_add (x y : A.prod B) : (x+y).1 = x.1+y.1 := rfl
@[simp] theorem fst_neg (x : A.prod B) : (-x).1 = -x.1 := rfl
@[simp] theorem fst_sub (x y : A.prod B) : (x-y).1 = x.1-y.1 := rfl
@[simp] theorem fst_smul [Module R A] [Module R B] (r : R) (x : A.prod B) :
    (r • x).1 = r • x.1 := rfl
@[simp] theorem fst_nsmul (n : ℕ) (x : A.prod B) : (n • x).1 = n • x.1 := rfl
@[simp] theorem fst_tw (i) (x : A.prod B) : (tw i x).1 = tw i x.1 := map_tw (AddMonoidHom.fst A B) i x
theorem fst_sum {I : Type*} (s : Finset I) (u : I → A.prod B) :
    (∑ i ∈ s, u i).1 = ∑ i ∈ s, (u i).1 := map_sum (AddMonoidHom.fst A B) u s

@[simp] theorem snd_zero : (0 : A.prod B).2 = 0 := rfl
@[simp] theorem snd_add (x y : A.prod B) : (x+y).2 = x.2+y.2 := rfl
@[simp] theorem snd_neg (x : A.prod B) : (-x).2 = -x.2 := rfl
@[simp] theorem snd_sub (x y : A.prod B) : (x-y).2 = x.2-y.2 := rfl
@[simp] theorem snd_smul [Module R A] [Module R B] (r : R) (x : A.prod B) :
    (r • x).2 = r • x.2 := rfl
@[simp] theorem snd_nsmul (n : ℕ) (x : A.prod B) : (n • x).2 = n • x.2 := rfl
@[simp] theorem snd_tw (i) (x : A.prod B) : (tw i x).2 = tw i x.2 := map_tw (AddMonoidHom.snd A B) i x
theorem snd_sum {I : Type*} (s : Finset I) (u : I → A.prod B) :
    (∑ i ∈ s, u i).2 = ∑ i ∈ s, (u i).2 := map_sum (AddMonoidHom.snd A B) u s

@[simp] theorem fst_d (x) : ((A.prod B).d x).1 = A.d x.1 := rfl
@[simp] theorem snd_d (x) : ((A.prod B).d x).2 = B.d x.2 := rfl
@[simp] theorem fst_part (i x) : ((A.prod B).part i x).1 = A.part i x.1 := rfl
@[simp] theorem snd_part (i x) : ((A.prod B).part i x).2 = B.part i x.2 := rfl

instance [Module R A] [Module R B] [A.Linear R] [B.Linear R] : (A.prod B).Linear R where
  d_smul _ _ := by ext <;> simp
  part_smul _ _ _ := by ext <;> simp

end prod

def fst (A B : DG) : (A.prod B).Hom A :=
  .mkZero (.fst _ _) (.of_part (fun _ _ => rfl)) (fun _ => rfl)

def snd (A B : DG) : (A.prod B).Hom B :=
  .mkZero (.snd _ _) (.of_part (fun _ _ => rfl)) (fun _ => rfl)

@[simp] theorem fst_apply (A B : DG) (x) : fst A B x = x.1 := rfl
@[simp] theorem snd_apply (A B : DG) (x) : snd A B x = x.2 := rfl

@[simp] theorem prod.fst_odd (x) : ((A.prod B).odd x).1 = A.odd x.1 :=
  ((fst A B).odd_apply₀ x).symm

@[simp] theorem prod.snd_odd (x) : ((A.prod B).odd x).2 = B.odd x.2 :=
  ((snd A B).odd_apply₀ x).symm

theorem prod_deg {x} : (A.prod B).Deg i x ↔ A.Deg i x.1 ∧ B.Deg i x.2 :=
  ⟨fun h => ⟨(fst A B).deg₀ h,(snd A B).deg₀ h⟩,fun h => prod.ext h.1 h.2⟩

theorem prod_cycle {x} : (A.prod B).Cycle x ↔ A.Cycle x.1 ∧ B.Cycle x.2 :=
  ⟨fun h => ⟨(fst A B).cycle h,(snd A B).cycle h⟩,fun h => prod.ext h.1 h.2⟩

theorem Vanishes.prod (h : A.Vanishes i) (h' : B.Vanishes i) : (A.prod B).Vanishes i :=
  fun _ e => prod.ext (h (prod_deg.mp e).1) (h' (prod_deg.mp e).2)

theorem GE.prod (h : A.GE i) (h' : B.GE i) : (A.prod B).GE i :=
  fun _ e => (h e).prod (h' e)
theorem LE.prod (h : A.LE i) (h' : B.LE i) : (A.prod B).LE i :=
  fun _ e => (h e).prod (h' e)

namespace Hom

def prod (f : A.Hom B i) (g : A.Hom C i) : A.Hom (B.prod C) i where
  toAddMonoidHom := f.toAddMonoidHom.prod g.toAddMonoidHom
  map_deg _ _ h := prod_deg.mpr ⟨f.deg h,g.deg h⟩
  d_map x := by
    apply DG.prod.ext
    · rw [DG.prod.fst_tw]; exact f.d_apply x
    · rw [DG.prod.snd_tw]; exact g.d_apply x

@[simp] theorem prod_apply (f : A.Hom B i) (g : A.Hom C i) (x) :
    f.prod g x = (f x,g x) := rfl

def coprod (f : A.Hom C i) (g : B.Hom C i) : (A.prod B).Hom C i :=
  f.composeRight (fst A B) + g.composeRight (snd A B)

@[simp] theorem coprod_apply (f : A.Hom C i) (g : B.Hom C i) (x) :
    f.coprod g x = f x.1 + g x.2 := rfl

def prodMap (f : A.Hom C i) (g : B.Hom D i) : (A.prod B).Hom (C.prod D) i :=
  (f.composeRight (fst A B)).prod (g.composeRight (snd A B))

@[simp] theorem prodMap_apply (f : A.Hom C i) (g : B.Hom D i) (x) :
    f.prodMap g x = (f x.1,g x.2) := rfl

variable {σ : R →+* S}

theorem Semilinear.prod [Module R A] [Module S B] [Module S C]
    {f : A.Hom B i} {g : A.Hom C i}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) : (f.prod g).Semilinear σ :=
  fun r x => DG.prod.ext (hf r x) (hg r x)

theorem Semilinear.coprod [Module R A] [Module R B] [Module S C]
    {f : A.Hom C i} {g : B.Hom C i}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) : (f.coprod g).Semilinear σ := by
  intro r x
  simp [hf.map_smul,hg.map_smul,smul_add]

theorem Semilinear.prodMap [Module R A] [Module R B] [Module S C] [Module S D]
    {f : A.Hom C i} {g : B.Hom D i}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) : (f.prodMap g).Semilinear σ :=
  fun r x => DG.prod.ext (hf r x.1) (hg r x.2)

end Hom

def inl (A B : DG) : A.Hom (A.prod B) := A.id.prod 0
def inr (A B : DG) : B.Hom (A.prod B) := Hom.prod 0 B.id

@[simp] theorem inl_apply (A B : DG) (x) : inl A B x = (x,0) := rfl
@[simp] theorem inr_apply (A B : DG) (x) : inr A B x = (0,x) := rfl

section

variable (A B R) [Module R A] [Module R B]

theorem fst_linear : (fst A B).Linear R := fun _ _ => rfl
theorem snd_linear : (snd A B).Linear R := fun _ _ => rfl
theorem inl_linear : (inl A B).Linear R := (id_linear A R).prod .zero
theorem inr_linear : (inr A B).Linear R := Hom.Semilinear.prod .zero (id_linear B R)

end

namespace Hom

variable (f : A.Hom B)

@[instance_reducible]
def Fiber : DG where
  carrier := A × B
  d :=
    { toFun := fun x => (A.d x.1, f x.1 - B.d x.2)
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp [add_sub_add_comm] }
  part i := (A.part i).prodMap (B.part (i-1))
  d_d x := by ext <;> simp
  part_d j x := by ext <;> simp
  part_part := (A.prod (B.raise 1)).part_part
  sum_part := (A.prod (B.raise 1)).sum_part

instance [Module R A] [Module R B] : Module R f.Fiber :=
  (inferInstance : Module R (A × B))

namespace Fiber
variable {f}
@[ext] theorem ext {x y : f.Fiber} (h : x.1 = y.1) (k : x.2 = y.2) : x = y := Prod.ext h k

@[simp] theorem fst_zero : (0 : f.Fiber).1 = 0 := rfl
@[simp] theorem fst_add (x y : f.Fiber) : (x+y).1 = x.1+y.1 := rfl
@[simp] theorem fst_neg (x : f.Fiber) : (-x).1 = -x.1 := rfl
@[simp] theorem fst_sub (x y : f.Fiber) : (x-y).1 = x.1-y.1 := rfl
@[simp] theorem fst_smul [Module R A] [Module R B] (r : R) (x : f.Fiber) :
    (r • x).1 = r • x.1 := rfl
@[simp] theorem fst_nsmul (n : ℕ) (x : f.Fiber) : (n • x).1 = n • x.1 := rfl
@[simp] theorem fst_tw (i) (x : f.Fiber) : (tw i x).1 = tw i x.1 := map_tw (AddMonoidHom.fst A B) i x
theorem fst_sum {I : Type*} (s : Finset I) (u : I → f.Fiber) :
    (∑ i ∈ s, u i).1 = ∑ i ∈ s, (u i).1 := map_sum (AddMonoidHom.fst A B) u s

@[simp] theorem snd_zero : (0 : f.Fiber).2 = 0 := rfl
@[simp] theorem snd_add (x y : f.Fiber) : (x+y).2 = x.2+y.2 := rfl
@[simp] theorem snd_neg (x : f.Fiber) : (-x).2 = -x.2 := rfl
@[simp] theorem snd_sub (x y : f.Fiber) : (x-y).2 = x.2-y.2 := rfl
@[simp] theorem snd_smul [Module R A] [Module R B] (r : R) (x : f.Fiber) :
    (r • x).2 = r • x.2 := rfl
@[simp] theorem snd_nsmul (n : ℕ) (x : f.Fiber) : (n • x).2 = n • x.2 := rfl
@[simp] theorem snd_tw (i) (x : f.Fiber) : (tw i x).2 = tw i x.2 := map_tw (AddMonoidHom.snd A B) i x
theorem snd_sum {I : Type*} (s : Finset I) (u : I → f.Fiber) :
    (∑ i ∈ s, u i).2 = ∑ i ∈ s, (u i).2 := map_sum (AddMonoidHom.snd A B) u s

variable (f)

@[simp] theorem fst_d (x) : (f.Fiber.d x).1 = A.d x.1 := rfl
@[simp] theorem snd_d (x) : (f.Fiber.d x).2 = f x.1 - B.d x.2 := rfl
@[simp] theorem fst_part (i x) : (f.Fiber.part i x).1 = A.part i x.1 := rfl
@[simp] theorem snd_part (i x) : (f.Fiber.part i x).2 = B.part (i-1) x.2 := rfl

theorem deg_iff {x} :
    f.Fiber.Deg i x ↔ A.Deg i x.1 ∧ B.Deg (i-1) x.2 :=
  Prod.ext_iff

theorem cycle_iff {x} :
    f.Fiber.Cycle x ↔ A.Cycle x.1 ∧ f x.1 = B.d x.2 := by
  rw [Cycle,Prod.ext_iff,fst_d,snd_d,fst_zero,snd_zero,sub_eq_zero]
  rfl

theorem ge (h : A.GE i) (k : B.GE (i-1)) : f.Fiber.GE i :=
  fun _ e _ hx => ext (h e ((deg_iff f).mp hx).1) (k (by omega) ((deg_iff f).mp hx).2)

end Fiber

def fiberFst : f.Fiber.Hom A :=
  .mkZero (.fst A B) (.of_part (fun _ _ => rfl)) (fun _ => rfl)

def fiberIn : B.Hom f.Fiber 1 where
  toAddMonoidHom := .inr A B
  map_deg j x hx := (Fiber.deg_iff f).mpr ⟨deg_zero .., hx.cast (by omega)⟩
  d_map x := by
    change f.Fiber.d (0,x) = tw 1 ((0,B.d x) : f.Fiber)
    ext <;> simp

@[simp] theorem fiberFst_apply (x) : f.fiberFst x = x.1 := rfl
@[simp] theorem fiberIn_apply (x) : f.fiberIn x = (0,x) := rfl

@[simp] theorem Fiber.fst_odd (x) : (f.Fiber.odd x).1 = A.odd x.1 :=
  (f.fiberFst.odd_apply₀ x).symm

@[simp] theorem Fiber.snd_odd (x) : (f.Fiber.odd x).2 = - B.odd x.2 := by
  have h : OfDeg f.Fiber B (-1) (AddMonoidHom.snd A B) :=
    fun _ _ hx => by simpa [sub_eq_add_neg] using ((Fiber.deg_iff f).mp hx).2
  simpa using! (congrArg Neg.neg (h.odd x)).symm

section

variable (R) [Module R A] [Module R B]

theorem fiberFst_linear : f.fiberFst.Linear R := fun _ _ => rfl

theorem fiberIn_linear : f.fiberIn.Linear R := by
  intro r x
  ext <;> simp

variable {f R}

theorem Linear.fiber [A.Linear R] [B.Linear R] (hf : f.Linear R) :
    f.Fiber.Linear R where
  d_smul _ _ := by ext <;> simp [hf.map_smul,smul_sub]
  part_smul _ _ _ := by ext <;> simp

end

/-- A map into the fiber from a nullhomotopy after `f`. -/
def toFiber (u : C.Hom A i) (s : C →+ B)
    (deg : OfDeg C B (i-1) s)
    (h : ∀ x, f (u x) = B.d (s x) + tw i (s (C.d x))) :
    C.Hom f.Fiber i where
  toAddMonoidHom := u.toAddMonoidHom.prod s
  map_deg _ _ hx :=
    (Fiber.deg_iff f).mpr ⟨u.deg hx,(deg hx).cast (by omega)⟩
  d_map x := by
    change f.Fiber.d (u x,s x) = tw i ((u (C.d x),s (C.d x)) : f.Fiber)
    ext <;> simp [h]

@[simp] theorem toFiber_apply (u : C.Hom A i) (s : C →+ B) (deg h x) :
    f.toFiber u s deg h x = (u x,s x) := rfl

def fiberMap (g : C.Hom D) (u : A.Hom C i) (v : B.Hom D i)
    (h : ∀ x, g (u x) = v (f x)) :
    f.Fiber.Hom g.Fiber i where
  toAddMonoidHom := u.toAddMonoidHom.prodMap ((twHom i).comp v.toAddMonoidHom)
  map_deg _ _ hx :=
    let e := (Fiber.deg_iff f).mp hx
    (Fiber.deg_iff g).mpr ⟨u.deg e.1, ((v.deg e.2).tw i).cast (by omega)⟩
  d_map x := by
    let y := f.Fiber.d x
    change g.Fiber.d (u x.1,tw i (v x.2)) = tw i ((u y.1,tw i (v y.2)) : g.Fiber)
    ext <;> simp [y,h]

@[simp] theorem fiberMap_apply (g : C.Hom D) (u : A.Hom C i) (v : B.Hom D i) (h x) :
    f.fiberMap g u v h x = (u x.1, tw i (v x.2)) := rfl

theorem fiberMap_semilinear [Module R A] [Module R B] [Module S C] [Module S D]
    (g : C.Hom D) {σ : R →+* S} {u : A.Hom C i} {v : B.Hom D i}
    (hu : u.Semilinear σ) (hv : v.Semilinear σ) (h) :
    (f.fiberMap g u v h).Semilinear σ := by
  intro r x
  ext <;> simp [hu.map_smul,hv.map_smul,smul_tw]

@[instance_reducible]
def Cone : DG where
  carrier := A × B
  d :=
    { toFun := fun x => (-A.d x.1, f x.1 + B.d x.2)
      map_zero' := by ext <;> simp
      map_add' := by
        intro x y
        apply Prod.ext
        · change -(A.d _) = -_ + -_
          rw [Prod.fst_add,map_add,neg_add]
        · simp; rw [add_add_add_comm] }
  part i := (A.part (i+1)).prodMap (B.part i)
  d_d x := by ext <;> simp
  part_d j x := by ext <;> simp
  part_part i j x := by ext <;> by_cases h : i = j <;> simp [h]
  sum_part x := by
    obtain ⟨s,h⟩ := ((A.raise (-1)).prod B).sum_part x
    use s
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((A.part (i+1)).prodMap _) x = ((A.part (i - -1)).prodMap _) x
    rw [sub_neg_eq_add]

instance [Module R A] [Module R B] : Module R f.Cone :=
  (inferInstance : Module R (A × B))

namespace Cone
variable {f}
@[ext] theorem ext {x y : f.Cone} (h : x.1 = y.1) (k : x.2 = y.2) : x = y := Prod.ext h k

@[simp] theorem fst_zero : (0 : f.Cone).1 = 0 := rfl
@[simp] theorem fst_add (x y : f.Cone) : (x+y).1 = x.1+y.1 := rfl
@[simp] theorem fst_neg (x : f.Cone) : (-x).1 = -x.1 := rfl
@[simp] theorem fst_sub (x y : f.Cone) : (x-y).1 = x.1-y.1 := rfl
@[simp] theorem fst_smul [Module R A] [Module R B] (r : R) (x : f.Cone) :
    (r • x).1 = r • x.1 := rfl
@[simp] theorem fst_nsmul (n : ℕ) (x : f.Cone) : (n • x).1 = n • x.1 := rfl
@[simp] theorem fst_tw (i) (x : f.Cone) : (tw i x).1 = tw i x.1 := map_tw (AddMonoidHom.fst A B) i x
theorem fst_sum {I : Type*} (s : Finset I) (u : I → f.Cone) :
    (∑ i ∈ s, u i).1 = ∑ i ∈ s, (u i).1 := map_sum (AddMonoidHom.fst A B) u s

@[simp] theorem snd_zero : (0 : f.Cone).2 = 0 := rfl
@[simp] theorem snd_add (x y : f.Cone) : (x+y).2 = x.2+y.2 := rfl
@[simp] theorem snd_neg (x : f.Cone) : (-x).2 = -x.2 := rfl
@[simp] theorem snd_sub (x y : f.Cone) : (x-y).2 = x.2-y.2 := rfl
@[simp] theorem snd_smul [Module R A] [Module R B] (r : R) (x : f.Cone) :
    (r • x).2 = r • x.2 := rfl
@[simp] theorem snd_nsmul (n : ℕ) (x : f.Cone) : (n • x).2 = n • x.2 := rfl
@[simp] theorem snd_tw (i) (x : f.Cone) : (tw i x).2 = tw i x.2 := map_tw (AddMonoidHom.snd A B) i x
theorem snd_sum {I : Type*} (s : Finset I) (u : I → f.Cone) :
    (∑ i ∈ s, u i).2 = ∑ i ∈ s, (u i).2 := map_sum (AddMonoidHom.snd A B) u s

variable (f)

@[simp] theorem fst_d (x) : (f.Cone.d x).1 = -A.d x.1 := rfl
@[simp] theorem snd_d (x) : (f.Cone.d x).2 = f x.1 + B.d x.2 := rfl
@[simp] theorem fst_part (i x) : (f.Cone.part i x).1 = A.part (i+1) x.1 := rfl
@[simp] theorem snd_part (i x) : (f.Cone.part i x).2 = B.part i x.2 := rfl

theorem deg_iff {x} :
    f.Cone.Deg i x ↔ A.Deg (i+1) x.1 ∧ B.Deg i x.2 :=
  Prod.ext_iff

theorem cycle_iff {x} :
    f.Cone.Cycle x ↔ A.Cycle x.1 ∧ f x.1 + B.d x.2 = 0 := by
  rw [Cycle,Prod.ext_iff,fst_d,snd_d,fst_zero,snd_zero,neg_eq_zero]
  rfl

theorem ge (h : A.GE (i+1)) (k : B.GE i) : f.Cone.GE i :=
  fun _ e _ hx => ext (h (by omega) ((deg_iff f).mp hx).1) (k e ((deg_iff f).mp hx).2)

end Cone

def coneFst : f.Cone.Hom A 1 :=
  ⟨.fst A B,fun _ _ h => ((Cone.deg_iff f).mp h).1,
    fun x => show A.d x.1 = - -A.d x.1 by simp⟩

def coneIn : B.Hom f.Cone :=
  .mkZero (.inr A B)
    (fun _ _ h => (Cone.deg_iff f).mpr ⟨deg_zero ..,h⟩)
    (fun x => by
      change f.Cone.d (0,x) = (0,B.d x)
      ext <;> simp)

@[simp] theorem coneFst_apply (x) : f.coneFst x = x.1 := rfl
@[simp] theorem coneIn_apply (x) : f.coneIn x = (0,x) := rfl

@[simp] theorem Cone.fst_odd (x) : (f.Cone.odd x).1 = - A.odd x.1 := by
  simpa using (congrArg Neg.neg (f.coneFst.odd_apply x)).symm

@[simp] theorem Cone.snd_odd (x) : (f.Cone.odd x).2 = B.odd x.2 :=
  (Graded.odd (A := f.Cone) (B := B) (f := AddMonoidHom.snd A B)
    (fun _ _ h => ((Cone.deg_iff f).mp h).2) x).symm

section

variable (R) [Module R A] [Module R B]

theorem coneFst_linear : f.coneFst.Linear R := fun _ _ => rfl

theorem coneIn_linear : f.coneIn.Linear R := by
  intro r x
  ext <;> simp

variable {f R}

theorem Linear.cone [A.Linear R] [B.Linear R] (hf : f.Linear R) :
    f.Cone.Linear R where
  d_smul _ _ := by ext <;> simp [hf.map_smul,smul_add]
  part_smul _ _ _ := by ext <;> simp

end

/-- A map from the cone from a nullhomotopy after precomposing by `f`. -/
def fromCone (u : B.Hom C i) (s : A →+ C)
    (deg : OfDeg A C (i-1) s)
    (h : ∀ x, u (f x) = C.d (s x) + tw i (s (A.d x))) :
    f.Cone.Hom C i where
  toAddMonoidHom := ((twHom i).comp s).coprod u.toAddMonoidHom
  map_deg j _ hx :=
    let e := (Cone.deg_iff f).mp hx
    (((deg e.1).cast (by omega : (j+1)+(i-1) = j+i)).tw i).add (u.deg e.2)
  d_map x := by
    change C.d (tw i (s x.1) + u x.2) =
      tw i (tw i (s (-A.d x.1)) + u (f x.1 + B.d x.2))
    simp [h]
    rw [← add_assoc, add_left_comm (-_), neg_add_cancel, add_zero]

@[simp] theorem fromCone_apply (u : B.Hom C i) (s : A →+ C) (deg h x) :
    f.fromCone u s deg h x = tw i (s x.1) + u x.2 := rfl

def coneMap (g : C.Hom D) (u : A.Hom C i) (v : B.Hom D i)
    (h : ∀ x, g (u x) = v (f x)) :
    f.Cone.Hom g.Cone i where
  toAddMonoidHom := ((twHom i).comp u.toAddMonoidHom).prodMap v.toAddMonoidHom
  map_deg _ _ hx :=
    let e := (Cone.deg_iff f).mp hx
    (Cone.deg_iff g).mpr ⟨((u.deg e.1).tw i).cast (by omega),v.deg e.2⟩
  d_map x := by
    let y := f.Cone.d x
    change g.Cone.d (tw i (u x.1),v x.2) = tw i ((tw i (u y.1),v y.2) : g.Cone)
    ext <;> simp [y,h]

@[simp] theorem coneMap_apply (g : C.Hom D) (u : A.Hom C i) (v : B.Hom D i) (h x) :
    f.coneMap g u v h x = (tw i (u x.1),v x.2) := rfl

theorem coneMap_semilinear [Module R A] [Module R B] [Module S C] [Module S D]
    (g : C.Hom D) {σ : R →+* S} {u : A.Hom C i} {v : B.Hom D i}
    (hu : u.Semilinear σ) (hv : v.Semilinear σ) (h) :
    (f.coneMap g u v h).Semilinear σ := by
  intro r x
  ext <;> simp [hu.map_smul,hv.map_smul,smul_tw]

/-- The degree-one isomorphism Cone → Fiber, sign on first argument. -/
def coneToFiber : f.Cone.Hom f.Fiber 1 where
  toAddMonoidHom := (-AddMonoidHom.id A).prodMap (.id B)
  map_deg _ _ hx :=
    let e := (Cone.deg_iff f).mp hx
    (Fiber.deg_iff f).mpr ⟨e.1.neg,e.2.cast (by omega)⟩
  d_map x := by
    change f.Fiber.d (-x.1,x.2) = - (- - A.d x.1, f x.1 + B.d x.2)
    ext <;> simp [sub_eq_add_neg,add_comm]

@[simp] theorem coneToFiber_apply (x) : f.coneToFiber x = (-x.1,x.2) := rfl

theorem coneToFiber_bijective : Function.Bijective f.coneToFiber :=
  Function.bijective_iff_has_inverse.mpr ⟨fun x => (-x.1,x.2),by intro; simp,by intro; simp⟩

theorem coneToFiber_linear [Module R A] [Module R B] : f.coneToFiber.Linear R := by
  intro r x
  ext <;> simp

end Hom
end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
