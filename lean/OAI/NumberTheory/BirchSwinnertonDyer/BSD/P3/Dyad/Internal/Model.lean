module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RegularModel.RegularModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RegularModel.Language.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
import OAI.NumberTheory.BirchSwinnertonDyer.ElementExact
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Concrete elements in a model for arrays

A regular array-site language on diagrams of reduced abelian sheaves. An
array of Parts gives a predicate; implication means negligible relative
capacity. In the model provided by the regular representation theorem,
predicates are *exactly* the orbits of elements. Finite intersections,
inverse images and direct images work literally.

This lets us handle the exponential germ spaces by actual sets. Existential
claims, local in a sheaf formulation, will be actual existence.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter _root_.CategoryTheory CategoryTheory
open scoped ENNReal Topology
open Vol Probe

universe u

variable {G : Grid} {P : Probe.{u}}

@[expose] public def language (G : Grid) (P : Probe.{u}) :
    RegularModel.Language (Discrete G.I ⥤ P.RAb) where
  pred X := (i : G.I) → (X.obj ⟨i⟩).Part
  rel S T := Grid.Small fun i => h (S i) (T i)
  top _ _ := ⊤
  meet S T i := S i ⊓ T i
  pull f S i := (S i).preimage (f.app _)
  push f S i := (S i).image (f.app _)

section Law
open Element


private theorem cost_pb {X Y Z W : P.RAb} {p : W ⟶ X} {q : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback p q a b) (S : X.Part) (T : Y.Part) :
    h S ((S.preimage p ⊓ T.preimage q).image p) ≤ h (S.image a) (T.image b) := by
  rw [h_image, ← h_inf_self S ((T.image b).preimage a)]
  apply h_anti_right
  rw [ele]
  intro x hx
  rw [emem_inf, emem_preimage, emem_image] at hx
  obtain ⟨hx,y,hy,e⟩ := hx
  obtain ⟨w,rfl,rfl⟩ := pb.ex_elt x y e.symm
  exact emem_image.mpr ⟨w,emem_inf.mpr ⟨emem_preimage.mpr hx,emem_preimage.mpr hy⟩,rfl⟩

private local instance : (language G P).Law where
  refl _ := Grid.Small.zero.mono (Eventually.of_forall fun _ => (h_self _).le)
  trans h k := by
    simp only [language] at *
    exact (Grid.Small.add h k).mono (Eventually.of_forall fun _ => h_triangle ..)
  top _ := Grid.Small.zero.mono (Eventually.of_forall fun _ => (h_top _).le)
  meet R S T := by
    simp only [language]
    exact ⟨fun h => ⟨Grid.Small.mono h (Eventually.of_forall fun _ => h_anti_right _ inf_le_left),
               Grid.Small.mono h (Eventually.of_forall fun _ => h_anti_right _ inf_le_right)⟩,
     fun h => (Grid.Small.add h.1 h.2).mono (Eventually.of_forall fun _ => h_inf_le ..)⟩
  adj f S T := by simp only [language, h_image]
  id _ := rfl
  comp _ _ _ := rfl
  zero S T := by
    simp only [language]
    exact Grid.Small.zero.mono (Eventually.of_forall fun i => le_of_eq (h_eq_zero.mpr
      (RAb.Part.image_le_iff_le_preimage.mpr fun _ _ _ => (T i).zero)))
  base pb S T h := by
    simp only [language] at *
    exact Grid.Small.mono h (Eventually.of_forall fun i =>
      cost_pb (pb.map ((evaluation (Discrete G.I) P.RAb).obj ⟨i⟩)) (S i) (T i))

public def model (G : Grid) (P : Probe.{u}) : (language G P).Model :=
  Classical.choice (language G P).exists_model

end Law


@[expose] public section

structure Obj (G : Grid) (P : Probe.{u}) where
  atCell : G.I → Ban ℝ P

instance : CoeFun (Obj G P) (fun _ => G.I → Ban ℝ P) := ⟨Obj.atCell⟩

variable {X Y Z : Obj G P}

structure Raw (X Y : Obj G P) where
  atCell : ∀ i, X i ⟶ Y i

instance : CoeFun (Raw X Y) (fun _ => ∀ i, X i ⟶ Y i) := ⟨Raw.atCell⟩

structure Pack (X : Obj G P) where
  atCell : ∀ i, (X i).obj.Part

instance : CoeFun (Pack X) (fun _ => ∀ i, (X i).obj.Part) := ⟨Pack.atCell⟩

def Obj.diag (X : Obj G P) : Discrete G.I ⥤ P.RAb := Discrete.functor fun i => (X i).obj

def Raw.nt (f : Raw X Y) : X.diag ⟶ Y.diag :=
  Discrete.natTrans fun i => (f i.as).hom

/-- Monoid of operators. -/
def Op (G : Grid) (P : Probe.{u}) : Type (u+1) := (model G P).Op
instance : Monoid (Op G P) := (model G P).monoid

/-- Elements at pre-germ level. -/
def Pre (X : Obj G P) : Type (u+1) := (model G P).El X.diag
instance : AddCommGroup (Pre X) := (model G P).group X.diag
instance : DistribMulAction (Op G P) (Pre X) := (model G P).action X.diag

def Raw.run (f : Raw X Y) : Pre X →+ Pre Y := (model G P).ap f.nt

def Pack.body (S : Pack X) : Set (Pre X) := (model G P).holds (X := X.diag) S.atCell

namespace Raw

@[ext] theorem ext {f g : Raw X Y} (h : ∀ i, f i = g i) : f = g := by
  cases f; cases g; exact congrArg Raw.mk (funext h)

def id (X : Obj G P) : Raw X X := ⟨fun _ => 𝟙 _⟩

/-- First f, then g. -/
def comp (f : Raw X Y) (g : Raw Y Z) : Raw X Z := ⟨fun i => f i ≫ g i⟩

instance : Zero (Raw X Y) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Raw X Y) := ⟨fun f g => ⟨fun i => f i + g i⟩⟩
instance : Sub (Raw X Y) := ⟨fun f g => ⟨fun i => f i - g i⟩⟩

@[simp] theorem id_apply (X : Obj G P) (i) : id X i = 𝟙 _ := rfl
@[simp] theorem comp_apply (f : Raw X Y) (g : Raw Y Z) (i) :
    f.comp g i = f i ≫ g i := rfl
@[simp] theorem zero_apply (i) : (0 : Raw X Y) i = 0 := rfl
@[simp] theorem add_apply (f g : Raw X Y) (i) : (f+g) i = f i + g i := rfl
@[simp] theorem sub_apply (f g : Raw X Y) (i) : (f-g) i = f i - g i := rfl

@[simp] theorem id_run (x : Pre X) : (id X).run x = x := (model G P).ap_id (X := X.diag) x
@[simp] theorem comp_run (f : Raw X Y) (g : Raw Y Z) (x) :
    (f.comp g).run x = g.run (f.run x) := (model G P).ap_comp f.nt g.nt x
@[simp] theorem zero_run (x : Pre X) : (0 : Raw X Y).run x = 0 :=
  (model G P).ap_zero (X := X.diag) (Y := Y.diag) x
@[simp] theorem add_run (f g : Raw X Y) (x) :
    (f+g).run x = f.run x + g.run x := (model G P).ap_add f.nt g.nt x
@[simp] theorem sub_run (f g : Raw X Y) (x) :
    (f-g).run x = f.run x - g.run x := by
  have e : f-g+g = f := by ext; simp
  rw [eq_sub_iff_add_eq, ← add_run, e]

@[simp] theorem run_op (f : Raw X Y) (a : Op G P) (x) :
    f.run (a • x) = a • f.run x := (model G P).ap_smul f.nt a x

end Raw

namespace Pack

variable {S T : Pack X} {x : Pre X}

@[ext] theorem ext (e : ∀ i, S i = T i) : S = T := by
  cases S; cases T; exact congrArg Pack.mk (funext e)

theorem body_subset :
    S.body ⊆ T.body ↔ Grid.Small (fun i => h (S i) (T i)) :=
  ((model G P).rel_iff (X := X.diag) S.atCell T.atCell).symm

theorem body_mono' (he : ∀ᶠ i in G.F, S i ≤ T i) : S.body ⊆ T.body :=
  body_subset.mpr (Grid.Small.zero.mono (he.mono fun _ hi => (h_eq_zero.mpr hi).le))

theorem body_mono (he : ∀ i, S i ≤ T i) : S.body ⊆ T.body :=
  body_mono' (Eventually.of_forall he)

instance : Zero (Pack X) := ⟨⟨fun _ => 0⟩⟩
instance : Top (Pack X) := ⟨⟨fun _ => ⊤⟩⟩
instance : Min (Pack X) := ⟨fun S T => ⟨fun i => S i ⊓ T i⟩⟩

def image (S : Pack X) (f : Raw X Y) : Pack Y :=
  ⟨fun i => (S i).image (f i).hom⟩
def preimage (T : Pack Y) (f : Raw X Y) : Pack X :=
  ⟨fun i => (T i).preimage (f i).hom⟩

@[simp] theorem zero_apply (i) : (0 : Pack X) i = 0 := rfl
@[simp] theorem top_apply (i) : (⊤ : Pack X) i = ⊤ := rfl
@[simp] theorem inf_apply (i) : (S ⊓ T) i = S i ⊓ T i := rfl
@[simp] theorem image_apply (f : Raw X Y) (i) :
    S.image f i = (S i).image (f i).hom := rfl
@[simp] theorem preimage_apply (U : Pack Y) (f : Raw X Y) (i) :
    U.preimage f i = (U i).preimage (f i).hom := rfl

@[simp] theorem top_body : (⊤ : Pack X).body = Set.univ :=
  Set.eq_univ_of_forall fun x => (model G P).mem_top (X := X.diag) x

@[simp] theorem inf_body : (S ⊓ T).body = S.body ∩ T.body :=
  Set.ext fun x => (model G P).mem_meet (X := X.diag) S.atCell T.atCell x

@[simp] theorem image_body (f : Raw X Y) : (S.image f).body = f.run '' S.body :=
  Set.ext fun x => (model G P).mem_push f.nt S.atCell x

@[simp] theorem preimage_body (U : Pack Y) (f : Raw X Y) :
    (U.preimage f).body = f.run ⁻¹' U.body :=
  Set.ext fun x => (model G P).mem_pull f.nt U.atCell x

theorem mem_preimage {U : Pack Y} {f : Raw X Y} :
    x ∈ (U.preimage f).body ↔ f.run x ∈ U.body := by simp

theorem run_mem (f : Raw X Y) (hx : x ∈ S.body) :
    f.run x ∈ (S.image f).body := by rw [image_body]; exact Set.mem_image_of_mem _ hx

@[simp] theorem zero_body : (0 : Pack X).body = {0} := by
  have e : (0 : Pack X) = image ⊤ (0 : Raw X X) := by
    ext i : 1
    exact le_antisymm bot_le (RAb.Part.image_le_iff_le_preimage.mpr fun _ _ _ => rfl)
  rw [e,image_body,top_body]
  ext
  simp

@[simp] theorem zero_mem (S : Pack X) : 0 ∈ S.body :=
  body_mono (S := 0) (fun _ => bot_le) (by simp)


theorem generic (S : Pack X) : ∃ x, S.body = MulAction.orbit (Op G P) x := by
  obtain ⟨x,h⟩ := (model G P).generic_pred (X := X.diag) S.atCell
  exact ⟨x,Set.ext fun y => h y⟩

theorem exists_orbit (x : Pre X) : ∃ S : Pack X, S.body = MulAction.orbit (Op G P) x := by
  obtain ⟨S,h⟩ := (model G P).pred_generic (X := X.diag) x
  exact ⟨⟨S⟩,Set.ext fun y => h y⟩

theorem op_mem (a : Op G P) (hx : x ∈ S.body) : a • x ∈ S.body := by
  obtain ⟨y,h⟩ := S.generic
  rw [h] at hx ⊢
  obtain ⟨b,rfl⟩ := hx
  exact ⟨a*b,mul_smul ..⟩

def orbit (x : Pre X) : Pack X := (exists_orbit x).choose

theorem orbit_body (x : Pre X) :
    (orbit x).body = MulAction.orbit (Op G P) x := (exists_orbit x).choose_spec

theorem self_orbit (x : Pre X) : x ∈ (orbit x).body :=
  (orbit_body x).symm ▸ MulAction.mem_orbit_self x

theorem orbit_subset : (orbit x).body ⊆ S.body ↔ x ∈ S.body :=
  ⟨fun h => h (self_orbit x), fun h _ hy => by
    rw [orbit_body] at hy
    obtain ⟨a,rfl⟩ := hy
    exact op_mem a h⟩


/-- An internal orbit cannot need more than a single member
of a covering by bodies. -/
theorem generic_cover {ι : Sort*} (T : ι → Pack X)
    (h : ∀ x ∈ S.body, ∃ i, x ∈ (T i).body) : ∃ i, S.body ⊆ (T i).body := by
  obtain ⟨x,hx⟩ := S.generic
  rw [hx] at h ⊢
  obtain ⟨i,hi⟩ := h x (MulAction.mem_orbit_self x)
  refine ⟨i,?_⟩
  rintro _ ⟨a,rfl⟩
  exact op_mem a hi

/-- Diagonalizing internal memberships. -/
theorem diagonal {T : ℕ → Pack X} (h : ∀ n, x ∈ (T n).body) :
    ∃ k, Tendsto k G.F atTop ∧ x ∈ (Pack.mk fun i => T (k i) i).body := by
  obtain ⟨k,hk,s⟩ := Grid.diagonal (fun n => body_subset.mp (orbit_subset.mpr (h n)))
  exact ⟨k,hk, orbit_subset.mp (body_subset.mpr s)⟩

end Pack


/-! ## Products -/

@[instance_reducible]
def Obj.prod (X Y : Obj G P) : Obj G P :=
  ⟨fun i => (X i).prod (Y i)⟩

@[simp] theorem Obj.prod_apply (X Y : Obj G P) (i) :
    X.prod Y i = (X i).prod (Y i) := rfl

namespace Raw
variable {U V : Obj G P}

def p1 : Raw (X.prod Y) X := ⟨fun _ => Ban.fst _ _⟩
def p2 : Raw (X.prod Y) Y := ⟨fun _ => Ban.snd _ _⟩
def i1 : Raw X (X.prod Y) := ⟨fun _ => Ban.inl _ _⟩
def i2 : Raw Y (X.prod Y) := ⟨fun _ => Ban.inr _ _⟩
def lift (f : Raw X U) (g : Raw X V) : Raw X (U.prod V) :=
  ⟨fun i => Ban.lift (f i) (g i)⟩
def prod (f : Raw X U) (g : Raw Y V) : Raw (X.prod Y) (U.prod V) :=
  lift (p1.comp f) (p2.comp g)

@[simp] theorem p1_apply (i) : (p1 : Raw (X.prod Y) X) i = Ban.fst _ _ := rfl
@[simp] theorem p2_apply (i) : (p2 : Raw (X.prod Y) Y) i = Ban.snd _ _ := rfl
@[simp] theorem i1_apply (i) : (i1 : Raw X (X.prod Y)) i = Ban.inl _ _ := rfl
@[simp] theorem i2_apply (i) : (i2 : Raw Y (X.prod Y)) i = Ban.inr _ _ := rfl
@[simp] theorem lift_apply (f : Raw X U) (g : Raw X V) (i) :
    f.lift g i = Ban.lift (f i) (g i) := rfl
@[simp] theorem prod_apply (f : Raw X U) (g : Raw Y V) (i) :
    f.prod g i = Ban.prodMap (f i) (g i) := rfl

@[simp] theorem i1_p1 : (i1 (Y := Y)).comp p1 = id X := rfl
@[simp] theorem i1_p2 : i1.comp p2 = (0 : Raw X Y) := rfl
@[simp] theorem i2_p1 : i2.comp p1 = (0 : Raw Y X) := rfl
@[simp] theorem i2_p2 : (i2 (X := X)).comp p2 = id Y := rfl
@[simp] theorem lift_p1 (f : Raw X U) (g : Raw X V) : (f.lift g).comp p1 = f := rfl
@[simp] theorem lift_p2 (f : Raw X U) (g : Raw X V) : (f.lift g).comp p2 = g := rfl

theorem total (X Y : Obj G P) : p1.comp i1 + p2.comp i2 = id (X.prod Y) :=
  ext fun _ => Ban.prod_total ..

end Raw

open Raw

namespace Pre

def pair (x : Pre X) (y : Pre Y) : Pre (X.prod Y) :=
  i1.run x + i2.run y

@[simp] theorem p1_pair (x : Pre X) (y : Pre Y) : p1.run (x.pair y) = x := by
  simp [pair, ← comp_run]
@[simp] theorem p2_pair (x : Pre X) (y : Pre Y) : p2.run (x.pair y) = y := by
  simp [pair, ← comp_run]

@[simp] theorem eta (x : Pre (X.prod Y)) : pair (p1.run x) (p2.run x) = x := by
  rw [pair, ← comp_run, ← comp_run, ← add_run, total, id_run]

theorem prod_ext {x y : Pre (X.prod Y)}
    (h : p1.run x = p1.run y) (k : p2.run x = p2.run y) : x = y := by
  rw [← eta x, h,k,eta]

@[simp] theorem op_pair (x : Pre X) (y : Pre Y) (a : Op G P) :
    a • x.pair y = (a • x).pair (a • y) := by
  apply prod_ext <;> simp

@[simp] theorem add_pair (x x' : Pre X) (y y' : Pre Y) :
    x.pair y + x'.pair y' = (x+x').pair (y+y') := by
  apply prod_ext <;> simp

@[simp] theorem zero_pair : (0 : Pre X).pair (0 : Pre Y) = 0 := by
  apply prod_ext <;> simp

end Pre

namespace Raw
variable {U V : Obj G P}

@[simp] theorem lift_run (f : Raw X U) (g : Raw X V) (x) :
    (f.lift g).run x = (f.run x).pair (g.run x) := by
  apply Pre.prod_ext <;> simp [← comp_run]

@[simp] theorem prod_run (f : Raw X U) (g : Raw Y V) (x) :
    (f.prod g).run x = (f.run (p1.run x)).pair (g.run (p2.run x)) := by
  simp [prod]

@[simp] theorem i1_run (x : Pre X) : i1.run x = x.pair (0 : Pre Y) := by
  apply Pre.prod_ext <;> simp [← comp_run]
@[simp] theorem i2_run (y : Pre Y) : i2.run y = (0 : Pre X).pair y := by
  apply Pre.prod_ext <;> simp [← comp_run]

end Raw


namespace Pack

def prod (S : Pack X) (T : Pack Y) : Pack (X.prod Y) :=
  S.preimage p1 ⊓ T.preimage p2

@[simp] theorem mem_prod {S : Pack X} {T : Pack Y} {x} :
    x ∈ (S.prod T).body ↔ p1.run x ∈ S.body ∧ p2.run x ∈ T.body := by
  simp [prod]

instance : Add (Pack X) := ⟨fun S T => ⟨fun i => S i + T i⟩⟩
instance : Neg (Pack X) := ⟨fun S => ⟨fun i => -S i⟩⟩

@[simp] theorem add_apply (S T : Pack X) (i) : (S+T) i = S i + T i := rfl
@[simp] theorem neg_apply (S : Pack X) (i) : (-S) i = -S i := rfl

open scoped Pointwise

@[simp] theorem add_body (S T : Pack X) : (S+T).body = S.body + T.body := by
  have e : S+T = (S.prod T).image (p1+p2) := by
    refine Pack.ext fun i => le_antisymm (RAb.Part.add_le_iff.mpr ?_)
      (RAb.Part.image_le_iff_le_preimage.mpr ?_)
    · intro U x y hx hy
      exact RAb.Part.mem_image (X := (X.prod X i).obj) (U := U) (x := (x,y)) _ ⟨hx,hy⟩
    · rintro U ⟨x,y⟩ ⟨hx,hy⟩
      exact RAb.Part.mem_add hx hy
  rw [e,image_body]
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    rw [add_run]; exact Set.add_mem_add (mem_prod.mp hw).1 (mem_prod.mp hw).2
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨x.pair y, by simp [hx,hy], by simp⟩

@[simp] theorem neg_body (S : Pack X) : (-S).body = -S.body := by
  have e : -S = S.preimage (0 - Raw.id _) := by
    ext i : 1
    simp
  rw [e,preimage_body]
  ext
  simp

end Pack

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
