module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Ops

/-!
# Homotopy fibers of sheaf maps

Compatible with pullback and sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf X} {C D : Sheaf Y} {f : CMap Y X}

namespace Map
variable (u : A.Hom B)

@[instance_reducible]
def Fiber : Sheaf X :=
  { A.prod B with
    stalk := fun x => (u x).Fiber
    good_part := fun h i => ⟨h.1.part i,h.2.part (i-1)⟩
    good_d := fun h =>
      ⟨h.1.d, (u.good h.1).sub h.2.d⟩
    bdd := by
      obtain ⟨i,h⟩ := A.bdd
      obtain ⟨j,k⟩ := B.bdd
      exact ⟨min i j,fun x =>
        DG.Hom.Fiber.ge _ ((h x).mono (min_le_left ..)) ((k x).mono (by omega))⟩ }

theorem fiber_good {w} :
    u.Fiber.Good x w ↔ A.Good x (fun z => (w z).1) ∧ B.Good x (fun z => (w z).2) :=
  Iff.rfl

instance [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] :
    Module K (u.Fiber.stalk x) :=
  (inferInstance : Module K (u x).Fiber)

theorem fiber_ge (a : A.GE i) (b : B.GE (i-1)) : u.Fiber.GE i :=
  fun x => DG.Hom.Fiber.ge _ (a x) (b x)

namespace Fiber
variable {u}
@[ext] theorem ext {p y : u.Fiber.stalk x} (h : p.1 = y.1) (k : p.2 = y.2) : p = y := Prod.ext h k

@[simp] theorem fst_zero : (0 : u.Fiber.stalk x).1 = 0 := rfl
@[simp] theorem fst_add (p y : u.Fiber.stalk x) : (p+y).1 = p.1+y.1 := rfl
@[simp] theorem fst_neg (p : u.Fiber.stalk x) : (-p).1 = -p.1 := rfl
@[simp] theorem fst_sub (p y : u.Fiber.stalk x) : (p-y).1 = p.1-y.1 := rfl
@[simp] theorem fst_smul [∀ z, Module K (A.stalk z)] [∀ z, Module K (B.stalk z)]
    (r : K) (p : u.Fiber.stalk x) :
    (r • p).1 = r • p.1 := rfl
@[simp] theorem fst_nsmul (n : ℕ) (p : u.Fiber.stalk x) : (n • p).1 = n • p.1 := rfl
@[simp] theorem fst_tw (i) (p : u.Fiber.stalk x) : (tw i p).1 = tw i p.1 := map_tw (AddMonoidHom.fst (A.stalk x) (B.stalk x)) i p
theorem fst_sum {I : Type*} (s : Finset I) (v : I → u.Fiber.stalk x) :
    (∑ i ∈ s, v i).1 = ∑ i ∈ s, (v i).1 := map_sum (AddMonoidHom.fst (A.stalk x) (B.stalk x)) v s

@[simp] theorem snd_zero : (0 : u.Fiber.stalk x).2 = 0 := rfl
@[simp] theorem snd_add (p y : u.Fiber.stalk x) : (p+y).2 = p.2+y.2 := rfl
@[simp] theorem snd_neg (p : u.Fiber.stalk x) : (-p).2 = -p.2 := rfl
@[simp] theorem snd_sub (p y : u.Fiber.stalk x) : (p-y).2 = p.2-y.2 := rfl
@[simp] theorem snd_smul [∀ z, Module K (A.stalk z)] [∀ z, Module K (B.stalk z)]
    (r : K) (p : u.Fiber.stalk x) :
    (r • p).2 = r • p.2 := rfl
@[simp] theorem snd_nsmul (n : ℕ) (p : u.Fiber.stalk x) : (n • p).2 = n • p.2 := rfl
@[simp] theorem snd_tw (i) (p : u.Fiber.stalk x) : (tw i p).2 = tw i p.2 := map_tw (AddMonoidHom.snd (A.stalk x) (B.stalk x)) i p
theorem snd_sum {I : Type*} (s : Finset I) (v : I → u.Fiber.stalk x) :
    (∑ i ∈ s, v i).2 = ∑ i ∈ s, (v i).2 := map_sum (AddMonoidHom.snd (A.stalk x) (B.stalk x)) v s

end Fiber

namespace Fiber
@[simp] theorem fst_d (p) : ((u.Fiber.stalk x).d p).1 = (A.stalk x).d p.1 := rfl
@[simp] theorem snd_d (p) : ((u.Fiber.stalk x).d p).2 = u x p.1 - (B.stalk x).d p.2 := rfl
@[simp] theorem fst_part (i p) : ((u.Fiber.stalk x).part i p).1 = (A.stalk x).part i p.1 := rfl
@[simp] theorem snd_part (i p) : ((u.Fiber.stalk x).part i p).2 = (B.stalk x).part (i-1) p.2 := rfl
@[simp] theorem fst_odd (p) : ((u.Fiber.stalk x).odd p).1 = (A.stalk x).odd p.1 :=
  DG.Hom.Fiber.fst_odd (u x) p
@[simp] theorem snd_odd (p) : ((u.Fiber.stalk x).odd p).2 = -(B.stalk x).odd p.2 :=
  DG.Hom.Fiber.snd_odd (u x) p
end Fiber

def fiberFst : u.Fiber.Hom A :=
  ⟨fun x => (u x).fiberFst,fun h => h.1⟩

def fiberIn : B.Hom u.Fiber 1 :=
  ⟨fun x => (u x).fiberIn,fun h => ⟨A.good_zero _,h⟩⟩

@[simp] theorem fiberFst_apply (z p) : u.fiberFst.here z p = p.1 := rfl
@[simp] theorem fiberIn_apply (z b) : u.fiberIn.here z b = (0,b) := rfl

theorem fiber_ses : SES u.fiberIn.fromRaise u.fiberFst :=
  SES.of_stalk fun x => (u x).fiber_ses

theorem qi_iff_fiber_acyclic : u.QI ↔ u.Fiber.Acyclic :=
  forall_congr' fun x => (u x).qi_iff_fiber_acyclic

section
variable (K) [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]

theorem fiberFst_linear : u.fiberFst.Linear K := fun _ _ _ => rfl
theorem fiberIn_linear : u.fiberIn.Linear K := fun x => (u x).fiberIn_linear K

variable {K u}

theorem Linear.fiber [A.Linear K] [B.Linear K] (h : u.Linear K) :
    u.Fiber.Linear K where
  stalk x := DG.Hom.Linear.fiber (h x)
  smul g r := ⟨g.1.smul r,g.2.smul r⟩

end

section

variable (v : C.Hom D) (p : A.Map f C i) (q : B.Map f D i)
  (e : ∀ y a, v y (p y a) = q y (u (f y) a))

def fiberMap : u.Fiber.Map f v.Fiber i where
  at_ y := (u (f y)).fiberMap (v y) (p y) (q y) (e y)
  good' g := ⟨p.good g.1,(q.good g.2).tw i⟩

@[simp] theorem fiberMap_apply (y r) :
    (u.fiberMap v p q e).getHere y r = (p y r.1, tw i (q y r.2)) := rfl

theorem fiberMap_qi (hp : p.QI) (hq : q.QI) : (u.fiberMap v p q e).QI :=
  fun y => (u (f y)).fiberMap_qi _ _ _ (e y) (hp y) (hq y)

theorem fiberMap_semilinear [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]
    [∀ y, Module L (C.stalk y)] [∀ y, Module L (D.stalk y)] {σ : K →+* L}
    (hp : p.Semilinear σ) (hq : q.Semilinear σ) :
    (u.fiberMap v p q e).Semilinear σ :=
  fun y => (u (f y)).fiberMap_semilinear (v y) (hp y) (hq y) (e y)

end

def pullFiber (f : CMap Y X) : (u.Fiber.pull f).Hom (u.pull f).Fiber :=
  (u.fiberMap (u.pull f) (A.toPull f) (B.toPull f) (fun _ _ => rfl)).adjoint

theorem pullFiber_apply (y p) : u.pullFiber f y p = p := rfl
theorem pullFiber_bijective (f : CMap Y X) : (u.pullFiber f).Bijective :=
  fun _ => Function.bijective_id

def fiberPull (f : CMap Y X) : (u.pull f).Fiber.Hom (u.Fiber.pull f) where
  at_ _ := DG.id _
  good' h := ((u.pullFiber f).good_iff (u.pullFiber_bijective f).injective).mp h

theorem fiberPull_apply (y p) : u.fiberPull f y p = p := rfl
theorem fiberPull_bijective (f : CMap Y X) : (u.fiberPull f).Bijective :=
  fun _ => Function.bijective_id

/-- Fiber of global sections to sections of fiber. -/
def fiberΓ : u.Γ.Fiber.Hom u.Fiber.Γ :=
  Sheaf.Γ.lift
    (fun x => u.Γ.fiberMap (u x) (A.eval x) (B.eval x) (fun _ => rfl))
    (fun p x => ⟨p.1.good x,p.2.good x⟩)

@[simp] theorem fiberΓ_apply (p z) : u.fiberΓ p z = (p.1 z,p.2 z) := rfl

theorem fiberΓ_bijective : Function.Bijective u.fiberΓ := by
  constructor
  · intro p q e
    have e' (z) := DFunLike.congr_fun e z
    exact DG.Hom.Fiber.ext
      (Sheaf.Γ.ext fun z => congrArg Prod.fst (e' z))
      (Sheaf.Γ.ext fun z => congrArg Prod.snd (e' z))
  · refine u.fiberΓ.surjective_of_deg ?_
    intro i w dw
    have m (z) := (DG.Hom.Fiber.deg_iff (u z)).mp ((Sheaf.Γ.deg_iff w).mp dw z)
    exact ⟨(Sheaf.Γ.mk _ (fun z => (w.good z).1) (DG.joint_of_deg i fun z => (m z).1),
      Sheaf.Γ.mk _ (fun z => (w.good z).2) (DG.joint_of_deg _ fun z => (m z).2)),rfl⟩

theorem qi_Γ_iff_fiber : u.Γ.QI ↔ u.Fiber.Γ.Acyclic :=
  u.Γ.qi_iff_fiber_acyclic.trans
    (u.fiberΓ.qi_of_bijective u.fiberΓ_bijective).acyclic_iff

def fiberOn (U : Set X) : (u.on U).Fiber.Hom (u.Fiber.ΓOn U) :=
  (u.fiberPull (.subtype U)).Γ.comp (u.pull _).fiberΓ

@[simp] theorem fiberOn_apply (U) (p z) : u.fiberOn U p z = (p.1 z,p.2 z) := rfl

theorem fiberOn_bijective (U) : Function.Bijective (u.fiberOn U) :=
  (u.fiberPull_bijective (.subtype U)).Γ.comp (u.pull (.subtype U)).fiberΓ_bijective

theorem qi_on_iff_fiber (U) : (u.on U).QI ↔ (u.Fiber.ΓOn U).Acyclic :=
  (u.on U).qi_iff_fiber_acyclic.trans
    ((u.fiberOn U).qi_of_bijective (u.fiberOn_bijective U)).acyclic_iff

section
variable (K) [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]

theorem pullFiber_linear (f : CMap Y X) : (u.pullFiber f).Linear K := fun _ _ _ => rfl
theorem fiberPull_linear (f : CMap Y X) : (u.fiberPull f).Linear K := fun _ _ _ => rfl

variable [A.Linear K] [B.Linear K] [u.Fiber.Linear K]

theorem fiberΓ_linear : u.fiberΓ.Linear K := fun _ _ => rfl
theorem fiberOn_linear (U) : (u.fiberOn U).Linear K := fun _ _ => rfl

end

end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
