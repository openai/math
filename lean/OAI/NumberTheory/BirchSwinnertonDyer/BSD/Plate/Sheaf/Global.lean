module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic

/-!
# Sections

Global sections are degree-finite families good everywhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}

/-- Underlying sections. Prefer to write `A.Γ` rather than this type. -/
structure Sections (A : Sheaf X) where
  val : ∀ x, A.stalk x
  good' (x : X) : A.Good x val
  joint' : DG.Joint A.stalk val

namespace Sections

theorem inj : Function.Injective (val (A:=A)) := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

instance : Zero A.Sections := ⟨⟨0,A.good_zero,DG.joint_zero _⟩⟩
instance : Add A.Sections :=
  ⟨fun s t => ⟨s.val + t.val,fun x => (s.good' x).add (t.good' x),s.joint'.add t.joint'⟩⟩
instance : Neg A.Sections :=
  ⟨fun s => ⟨-s.val,fun x => (s.good' x).neg,s.joint'.neg⟩⟩
instance : _root_.Sub A.Sections :=
  ⟨fun s t => ⟨s.val - t.val,fun x => (s.good' x).sub (t.good' x),s.joint'.sub t.joint'⟩⟩
instance [∀ x, Module R (A.stalk x)] [A.Linear R] : SMul R A.Sections :=
  ⟨fun r s => ⟨r • s.val,fun x => (s.good' x).smul r,s.joint'.smul r⟩⟩
instance : SMul ℕ A.Sections :=
  ⟨fun n s => ⟨n • s.val,fun x => (s.good' x).nsmul n,
    (DG.weakPi A.stalk).subgroup.nsmul_mem s.joint' n⟩⟩

instance : AddCommGroup A.Sections :=
  inj.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def valHom : A.Sections →+ ∀ x, A.stalk x := ⟨⟨val,rfl⟩,fun _ _ => rfl⟩

instance [∀ x, Module R (A.stalk x)] [A.Linear R] : Module R A.Sections :=
  Function.Injective.module R valHom inj (fun _ _ => rfl)

def d : A.Sections →+ A.Sections where
  toFun s := ⟨_,fun x => (s.good' x).d,s.joint'.diff⟩
  map_zero' := inj (funext fun _ => map_zero _)
  map_add' _ _ := inj (funext fun _ => map_add ..)

def part (n : ℤ) : A.Sections →+ A.Sections where
  toFun s := ⟨_,fun x => (s.good' x).part n,DG.joint_part ..⟩
  map_zero' := inj (funext fun _ => map_zero _)
  map_add' _ _ := inj (funext fun _ => map_add ..)

end Sections

/-- Global sections as complex. -/
@[instance_reducible]
def Γ (A : Sheaf X) : DG where
  carrier := A.Sections
  d := Sections.d
  part := Sections.part
  d_d s := Sections.inj ((DG.weakPi A.stalk).d_d s.val)
  part_d n s := Sections.inj ((DG.weakPi A.stalk).part_d n s.val)
  part_part i j s := by
    apply Sections.inj
    rw [apply_ite Sections.val]
    exact (DG.weakPi A.stalk).part_part i j s.val
  sum_part s := by
    obtain ⟨t,h⟩ := (DG.weakPi A.stalk).small_iff.mp s.joint'
    refine ⟨t,Sections.inj ?_⟩
    change Sections.valHom _ = _
    rw [map_sum]
    exact h

instance : DFunLike A.Γ X (fun x => (A.stalk x).carrier) where
  coe := Sections.val
  coe_injective := Sections.inj

instance [∀ x, Module R (A.stalk x)] [A.Linear R] : Module R A.Γ :=
  (inferInstance : Module R A.Sections)

theorem Sections.good (s : A.Γ) (x : X) : A.Good x s := s.good' x
theorem Sections.joint (s : A.Γ) : DG.Joint A.stalk s := s.joint'

namespace Γ

@[ext] theorem ext {s t : A.Γ} (h : ∀ x, s x = t x) : s = t := DFunLike.ext _ _ h

def mk (s) (g : ∀ x, A.Good x s) (j : DG.Joint A.stalk s) : A.Γ := ⟨s,g,j⟩

@[simp] theorem mk_apply (s) (g : ∀ x, A.Good x s) (j z) : mk s g j z = s z := rfl

variable (s t : A.Γ)

@[simp] theorem zero_apply (z) : (0 : A.Γ) z = 0 := rfl
@[simp] theorem add_apply (z) : (s+t) z = s z + t z := rfl
@[simp] theorem neg_apply (z) : (-s) z = -s z := rfl
@[simp] theorem sub_apply (z) : (s-t) z = s z - t z := rfl
@[simp] theorem nsmul_apply (n : ℕ) (z) : (n • s) z = n • s z := rfl
@[simp] theorem smul_apply [∀ x, Module R (A.stalk x)] [A.Linear R] (r : R) (z) :
    (r • s) z = r • s z := rfl

@[simp] theorem d_apply (z) : A.Γ.d s z = (A.stalk z).d (s z) := rfl
@[simp] theorem part_apply (k z) : A.Γ.part k s z = (A.stalk z).part k (s z) := rfl

theorem deg_iff : A.Γ.Deg i s ↔ ∀ z, (A.stalk z).Deg i (s z) := DFunLike.ext_iff
theorem cycle_iff : A.Γ.Cycle s ↔ ∀ z, (A.stalk z).Cycle (s z) := DFunLike.ext_iff

end Γ

/-- Evaluation / germ. -/
def eval (A : Sheaf X) (x : X) : A.Γ.Hom (A.stalk x) where
  toFun s := s x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun _ _ h => (Γ.deg_iff _).mp h x
  d_map _ := rfl

@[simp] theorem eval_apply (s : A.Γ) (z) : A.eval z s = s z := rfl

theorem eval_linear (A : Sheaf X) (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R]
    (z) : (A.eval z).Linear R := fun _ _ => rfl

instance [∀ x, Module R (A.stalk x)] [A.Linear R] : A.Γ.Linear R where
  d_smul r s := Γ.ext fun x => (A.stalk x).d_smul r (s x)
  part_smul k r s := Γ.ext fun x => (A.stalk x).part_smul k r (s x)

theorem Sections.move (s : A.Γ) {x' : X} (e : x = x') : A.move e (s x) = s x' :=
  A.move_apply e s

namespace Γ

@[simp] theorem tw_apply (n) (s : A.Γ) (z) : tw n s z = tw n (s z) :=
  map_tw (A.eval z) _ _

@[simp] theorem par_apply (n) (s : A.Γ) (z) : A.Γ.par n s z = (A.stalk z).par n (s z) :=
  ((A.eval z).graded.par n s).symm
@[simp] theorem odd_apply (s : A.Γ) (z) : A.Γ.odd s z = (A.stalk z).odd (s z) := par_apply 1 s z

theorem sum_apply {I : Type*} (t : Finset I) (s : I → A.Γ) (z) :
    (∑ i ∈ t, s i) z = ∑ i ∈ t, s i z :=
  map_sum (A.eval z) _ _

section Lift
variable {L : DG} (u : ∀ x, L.Hom (A.stalk x) i)
  (h : ∀ a z, A.Good z (fun x => u x a))

def lift : L.Hom A.Γ i where
  toFun a := mk _ (h a) ((DG.joint_const _ a).map u)
  map_zero' := ext fun x => map_zero (u x)
  map_add' _ _ := ext fun x => map_add (u x) _ _
  map_deg _ _ ha := (deg_iff _).mpr fun x => (u x).deg ha
  d_map a := ext fun x => by simp

@[simp] theorem lift_apply (a z) : lift u h a z = u z a := rfl

theorem lift_semilinear [Module R L] [∀ x, Module S (A.stalk x)] [A.Linear S]
    {σ : R →+* S} (hu : ∀ x, (u x).Semilinear σ) :
    (lift u h).Semilinear σ :=
  fun r a => ext fun x => hu x r a

end Lift

section Pair
variable {L M : DG} (p : ∀ x, DG.Pair L M (A.stalk x))
    (h : ∀ a b z, A.Good z (fun x => p x a b))

def liftPair : DG.Pair L M A.Γ :=
  .mk'
    (fun a b => mk _ (h a b) ((DG.joint_const _ a).pair (DG.joint_const _ b) p))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (fun _ _ _ _ ha hb => (deg_iff _).mpr fun x => (p x).deg ha hb)
    (by intros; ext; simp)

@[simp] theorem liftPair_apply (a b z) : liftPair p h a b z = p z a b := rfl

end Pair

end Γ

theorem Γ_vanishes (h : ∀ x, (A.stalk x).Vanishes i) : A.Γ.Vanishes i :=
  fun _ hs => Γ.ext fun x => h x ((Γ.deg_iff _).mp hs x)

theorem GE.Γ (h : A.GE i) : A.Γ.GE i := fun _ hj => Γ_vanishes (fun x => h x hj)
theorem LE.Γ (h : A.LE i) : A.Γ.LE i := fun _ hj => Γ_vanishes (fun x => h x hj)

theorem Single.Γ (h : A.Single i) : A.Γ.Single i :=
  fun _ => (Γ.deg_iff _).mpr fun x => h x _

theorem Γ_bdd (A : Sheaf X) : A.Γ.BddBelow := A.exists_ge.imp fun _ => GE.Γ

instance [IsEmpty X] : Subsingleton A.Γ := ⟨fun _ _ => Γ.ext isEmptyElim⟩

def Map.Γ (u : A.Map f B i) : A.Γ.Hom B.Γ i :=
  Sheaf.Γ.lift (fun y => (u y).composeRight (A.eval (f y))) (fun s _ => u.good (s.good _))

@[simp] theorem Map.Γ_apply (u : A.Map f B i) (s y) : u.Γ s y = u y (s (f y)) := rfl

theorem Map.Semilinear.Γ [∀ x, Module R (A.stalk x)] [A.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S] {σ : R →+* S} {u : A.Map f B i}
    (h : u.Semilinear σ) :
    u.Γ.Semilinear σ :=
  fun _ _ => Sheaf.Γ.ext fun y => h y _ _

@[simp] theorem id_Γ (A : Sheaf X) : A.id.Γ = A.Γ.id := rfl
@[simp] theorem differential_Γ (A : Sheaf X) : A.differential.Γ = A.Γ.differential := rfl
@[simp] theorem scale_Γ (A : Sheaf X) (R : Type) [CommRing R]
    [∀ x, Module R (A.stalk x)] [A.Linear R] (r : R) :
    (A.scale R r).Γ = A.Γ.scale R r := rfl

namespace Map

@[simp] theorem compose_Γ (v : B.Map g C j) (u : A.Map f B i) :
    (v.compose u).Γ = v.Γ.compose u.Γ := rfl

@[simp] theorem composeLeft_Γ (v : B.Map g C) (u : A.Map f B i) :
    (v.composeLeft u).Γ = v.Γ.composeLeft u.Γ := rfl

@[simp] theorem composeRight_Γ (v : B.Map g C i) (u : A.Map f B) :
    (v.composeRight u).Γ = v.Γ.composeRight u.Γ := rfl

@[simp] theorem comp_Γ (v : B.Map g C) (u : A.Map f B) :
    (v.comp u).Γ = v.Γ.comp u.Γ := rfl

@[simp] theorem cast_Γ (u : A.Map f B i) (e : i = j) : (u.cast e).Γ = u.Γ.cast e := rfl

@[simp] theorem rebase_Γ (u : A.Map f B i) {f' : CMap Y X} (e : f = f') :
    (u.rebase e).Γ = u.Γ := by subst f'; rfl

@[simp] theorem zero_Γ : (0 : A.Map f B i).Γ = 0 := rfl
@[simp] theorem add_Γ (u v : A.Map f B i) : (u+v).Γ = u.Γ + v.Γ := rfl
@[simp] theorem neg_Γ (u : A.Map f B i) : (-u).Γ = -u.Γ := rfl
@[simp] theorem sub_Γ (u v : A.Map f B i) : (u-v).Γ = u.Γ - v.Γ := rfl
@[simp] theorem nsmul_Γ (u : A.Map f B i) (n : ℕ) : (n • u).Γ = n • u.Γ := rfl
@[simp] theorem smul_Γ [∀ y, Module R (B.stalk y)] [B.Linear R] (u : A.Map f B i) (r : R) :
    (r • u).Γ = r • u.Γ := rfl

def ΓHom : A.Map f B i →+ A.Γ.Hom B.Γ i := ⟨⟨Γ,rfl⟩,fun _ _ => rfl⟩

@[simp] theorem sum_Γ {I : Type*} (t : Finset I) (u : I → A.Map f B i) :
    (∑ i ∈ t, u i).Γ = ∑ i ∈ t, (u i).Γ :=
  map_sum ΓHom _ _

theorem Injective.Γ_of_surjective {u : A.Map f B i} (h : u.Injective) (hf : Function.Surjective f) :
    Function.Injective u.Γ := by
  intro s t e
  ext x
  obtain ⟨y,rfl⟩ := hf x
  exact h y (DFunLike.congr_fun e y)

theorem Injective.Γ {u : A.Hom D i} (h : u.Injective) : Function.Injective u.Γ :=
  h.Γ_of_surjective fun x => ⟨x,rfl⟩

theorem Bijective.Γ {u : A.Hom D i} (h : u.Bijective) : Function.Bijective u.Γ :=
  ⟨h.injective.Γ, fun t => ⟨(u.inverse h).Γ t,by ext; simp⟩⟩

theorem Injective.lift_Γ {u : A.Hom D i} (h : u.Injective) (t : D.Γ)
    (e : ∀ x, ∃ a, u x a = t x) :
    ∃ s, u.Γ s = t := by
  choose s hs using e
  refine ⟨Sheaf.Γ.mk s (fun x => (u.good_iff h).mp ?_) ?_, Sheaf.Γ.ext hs⟩
  · simpa only [hs] using t.good x
  · obtain ⟨k,hk⟩ := DG.joint_iff.mp t.joint
    refine DG.joint_iff.mpr ⟨k.image (· - i),fun j hj x => h x ?_⟩
    rw [(u x).map_part,hs,map_zero]
    exact hk _ (fun hm => hj (Finset.mem_image.mpr ⟨_,hm,add_sub_cancel_right ..⟩)) x

end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
