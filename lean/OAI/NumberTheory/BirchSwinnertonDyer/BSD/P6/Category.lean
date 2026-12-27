module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.DepthBridge

/-!
# The category PCat

Category of analytic propagators (PM version) with support and families.
Every arrow has some delay lower bound. `Del a f` for a given bound follows
the additive filtered category interface of `SharedCat`. For the subcategory
of forward arrows, see `Forward`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

namespace PMatrix

variable {x y z u : I → RList} {F : PMatrix (End (Formal.of W)) y x}
  {G : PMatrix (End (Formal.of W)) z y}
  {H : PMatrix (End (Formal.of W)) u z}

theorem Good.canMul (hg : G.Good b) (hf : F.Good b) : G.CanMul F := by
  exact hg.canMul_impl hf

theorem Good.assoc (hh : H.Good b) (hg : G.Good b) (hf : F.Good b) :
    (H * G) * F = H * (G * F) := by
  exact hh.assoc_impl hg hf

theorem Delay.mul {s a : ℝ} (hg : G.Delay b s) (hf : F.Delay b a)
    (hy : PFormat b.u y) :
    (G * F).Delay b (a + s) := by
  exact hg.mul_impl hf hy

theorem Decay.mul_dropF (hg : G.Decay b 0 dropF) (hf : F.Decay b 0 dropF)
    (hy : PFormat b.u y) :
    (G * F).Decay b 0 dropF := by
  exact hg.mul_dropF_impl hf hy

omit [CostLinear ℝ C] in
theorem Delay.decay_dropF {a : ℝ} (hf : F.Delay b a) (ha : 0 < a) :
    F.Decay b 0 dropF := by
  exact hf.decay_dropF_impl ha

theorem Good.mul (hg : G.Good b) (hf : F.Good b) :
    (G * F).Good b := by
  obtain ⟨a,ha⟩ := hf.bounded
  obtain ⟨s,hs⟩ := hg.bounded
  exact ⟨hf.source, hg.target, hg.supported.mul hf.supported, a+s,
    hs.mul ha hf.target⟩

end PMatrix

namespace PCat

variable {X Y Z : PCat b}

/-- Constructor using `Good`. -/
def Hom.of (F : PMatrix (End (Formal.of W)) Y.l X.l)
    (hg : F.Good b) (hs : F * X.e.const = F) (ht : Y.e.const * F = F) : Hom X Y :=
  ⟨F, hg.supported, hg.bounded, hs, ht⟩

omit [CostLinear ℝ C] in
theorem raw_ext {f g : Hom X Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

def Hom.comp' (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  .of (g.mat * f.mat) (g.good.mul f.good)
    (by rw [g.good.assoc f.good X.good_const, f.mat_e])
    (by rw [← Z.good_const.assoc g.good f.good, g.e_mat])

instance : Category (PCat b) where
  Hom := Hom
  id X := .of _ X.good_const X.idem_const X.idem_const
  comp := Hom.comp'
  id_comp f := raw_ext f.mat_e
  comp_id f := raw_ext f.e_mat
  assoc f g h := raw_ext (h.good.assoc g.good f.good).symm

@[ext] theorem Hom.ext {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g := raw_ext h

theorem mat_injective : Function.Injective (fun f : X ⟶ Y => f.mat) :=
  fun _ _ => Hom.ext

@[simp] theorem mat_id (X : PCat b) : Hom.mat (𝟙 X) = X.e.const := rfl
@[simp] theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := rfl
attribute [simp] Hom.mat_e Hom.e_mat

theorem Hom.canMul (g : Y ⟶ Z) (f : X ⟶ Y) : g.mat.CanMul f.mat :=
  g.good.canMul f.good

/-- Replace the underlying matrix by a propositionally equal one. -/
def Hom.copy (f : X ⟶ Y) (F : PMatrix (End (Formal.of W)) Y.l X.l)
    (h : F = f.mat) : X ⟶ Y :=
  Hom.of F (h.symm ▸ f.good) (by rw [h, f.mat_e]) (by rw [h, f.e_mat])

def Hom.smul' (r : ℝ) (f : X ⟶ Y) : X ⟶ Y :=
  Hom.of (r • f.mat) (f.good.smul _)
    (by rw [(f.good.canMul X.good_const).smul_mul, f.mat_e])
    (by rw [(Y.good_const.canMul f.good).mul_smul, f.e_mat])

section
local instance instGroup : AddCommGroup (X ⟶ Y) := by
  letI : Zero (X ⟶ Y) :=
    ⟨Hom.of 0 (.zero X.format Y.format) (by simp) (by simp)⟩
  letI : Add (X ⟶ Y) :=
    ⟨fun f g => Hom.of (f.mat + g.mat) (f.good.add g.good)
      (by rw [(f.good.canMul X.good_const).add_mul (g.good.canMul X.good_const)]; simp)
      (by rw [(Y.good_const.canMul f.good).mul_add (Y.good_const.canMul g.good)]; simp)⟩
  letI : Neg (X ⟶ Y) :=
    ⟨fun f => Hom.of (-f.mat) f.good.neg (by simp) (by simp)⟩
  letI : Sub (X ⟶ Y) :=
    ⟨fun f g => Hom.copy (f + -g) (f.mat - g.mat) (sub_eq_add_neg ..)⟩
  letI : SMul ℕ (X ⟶ Y) :=
    ⟨fun n f => Hom.copy (Hom.smul' n f) (n • f.mat) (Nat.cast_smul_eq_nsmul ℝ n _).symm⟩
  letI : SMul ℤ (X ⟶ Y) :=
    ⟨fun n f => Hom.copy (Hom.smul' n f) (n • f.mat) (Int.cast_smul_eq_zsmul ℝ n _).symm⟩
  exact mat_injective.addCommGroup (fun f => f.mat)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (PCat b) where
  homGroup _ _ := instGroup
  add_comp _ _ _ f f' g := Hom.ext ((g.canMul f).mul_add (g.canMul f'))
  comp_add _ _ _ f g g' := Hom.ext ((g.canMul f).add_mul (g'.canMul f))
end

def matAddHom : (X ⟶ Y) →+ PMatrix (End (Formal.of W)) Y.l X.l :=
  ⟨⟨fun f => f.mat, rfl⟩, fun _ _ => rfl⟩

@[instance_reducible] def modStructure : Module ℝ (X ⟶ Y) :=
  letI : SMul ℝ (X ⟶ Y) := ⟨Hom.smul'⟩
  Function.Injective.module ℝ matAddHom mat_injective (fun _ _ => rfl)

instance : Linear ℝ (PCat b) where
  homModule _ _ := modStructure
  smul_comp _ _ _ r f g := Hom.ext ((g.canMul f).mul_smul r)
  comp_smul _ _ _ f r g := Hom.ext ((g.canMul f).smul_mul r)

@[simp] theorem mat_zero : (0 : X ⟶ Y).mat = 0 := rfl
@[simp] theorem mat_add (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl
@[simp] theorem mat_neg (f : X ⟶ Y) : (-f).mat = -f.mat := rfl
@[simp] theorem mat_sub (f g : X ⟶ Y) : (f - g).mat = f.mat - g.mat := rfl
@[simp] theorem mat_smul (f : X ⟶ Y) (r : ℝ) : (r • f).mat = r • f.mat := rfl
@[simp] theorem mat_nsmul (f : X ⟶ Y) (n : ℕ) : (n • f).mat = n • f.mat := rfl
@[simp] theorem mat_zsmul (f : X ⟶ Y) (n : ℤ) : (n • f).mat = n • f.mat := rfl
@[simp] theorem mat_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    (∑ j ∈ s, f j).mat = ∑ j ∈ s, (f j).mat :=
  map_sum matAddHom f s

instance : FDel (PCat b) where
  del a f := f.mat.Delay b a
  mono := PMatrix.Delay.mono
  zero := PMatrix.Delay.zero
  neg := PMatrix.Delay.neg
  add := PMatrix.Delay.add
  id X := X.delay_const
  comp {_ Y _ _ _ _ _} hf hg := hg.mul hf Y.format
  exists_del f := f.bounded

theorem del_def {a : ℝ} {f : X ⟶ Y} : Del a f ↔ f.mat.Delay b a := Iff.rfl

theorem del_smul {a : ℝ} {f : X ⟶ Y} (hf : Del a f) (r : ℝ) : Del a (r • f) :=
  (del_def.mp hf).smul r

end PCat

variable {X Y Z : PCat b}

/-- Forward arrow: PM decay proportional to input depth whenever
output depth is strictly less. With support interval in nonnegative times.
This class is particularly suited to taking depth cuts. -/
def Forward (f : X ⟶ Y) : Prop :=
  f.mat.Decay b 0 PMatrix.dropF

namespace Forward

variable {f f' : X ⟶ Y}

theorem decay (hf : Forward f) : f.mat.Decay b 0 PMatrix.dropF := hf

theorem del (hf : Forward f) : Del 0 f := hf.decay.delay_of_dropF

theorem of_del {a : ℝ} (ha : 0 < a) (hf : Del a f) : Forward f :=
  (PCat.del_def.mp hf).decay_dropF ha

@[simp] theorem id (X : PCat b) : Forward (𝟙 X) := X.decay_const

@[simp] theorem eqToHom (h : X = Y) : Forward (eqToHom h) := by subst h; simp

@[simp] theorem zero : Forward (0 : X ⟶ Y) := PMatrix.Decay.zero

theorem neg (hf : Forward f) : Forward (-f) := hf.decay.neg

theorem add (hf : Forward f) (hf' : Forward f') : Forward (f + f') :=
  hf.decay.add hf'.decay PMatrix.dropF_nonneg

theorem sub (hf : Forward f) (hf' : Forward f') : Forward (f - f') := by
  rw [sub_eq_add_neg]
  exact hf.add hf'.neg

theorem smul (hf : Forward f) (r : ℝ) : Forward (r • f) := hf.decay.smul _

theorem comp {g : Y ⟶ Z} (hf : Forward f) (hg : Forward g) : Forward (f ≫ g) :=
  hg.decay.mul_dropF hf.decay Y.format

theorem sum {J : Type*} {s : Finset J} {g : J → (X ⟶ Y)} (hg : ∀ j ∈ s, Forward (g j)) :
    Forward (∑ j ∈ s, g j) :=
  Finset.sum_induction g _ (fun _ _ => add) zero hg

end Forward

/-- Wide subcategory of forward arrows. -/
@[ext] structure FCat (b : PBase W I) where
  of ::
  obj : PCat b

namespace FCat

variable {A B D : FCat b}

@[ext] structure Hom (A B : FCat b) where
  hom : A.obj ⟶ B.obj
  forward : Forward hom

instance : Category (FCat b) where
  Hom := Hom
  id _ := ⟨𝟙 _, .id _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.forward.comp g.forward⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[simp] theorem hom_id (A : FCat b) : Hom.hom (𝟙 A) = 𝟙 A.obj := rfl
@[simp] theorem hom_comp (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

theorem hom_injective : Function.Injective (fun f : A ⟶ B => f.hom) := fun _ _ => Hom.ext

section
local instance instGroup : AddCommGroup (A ⟶ B) := by
  letI : Zero (A ⟶ B) := ⟨⟨0, .zero⟩⟩
  letI : Add (A ⟶ B) := ⟨fun f g => ⟨_, f.forward.add g.forward⟩⟩
  letI : Neg (A ⟶ B) := ⟨fun f => ⟨_, f.forward.neg⟩⟩
  letI : Sub (A ⟶ B) := ⟨fun f g => ⟨_, f.forward.sub g.forward⟩⟩
  letI : SMul ℕ (A ⟶ B) :=
    ⟨fun n f => ⟨n • f.hom, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact f.forward.smul _⟩⟩
  letI : SMul ℤ (A ⟶ B) :=
    ⟨fun n f => ⟨n • f.hom, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact f.forward.smul _⟩⟩
  exact hom_injective.addCommGroup (fun f => f.hom)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (FCat b) where
  homGroup _ _ := instGroup
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add ..)

end

instance : FDel (FCat b) where
  del a f := Del a f.hom
  mono := Del.mono
  zero := Del.zero
  neg := Del.neg
  add := Del.add
  id _ := Del.id _
  comp := Del.comp
  exists_del f := exists_del f.hom

def forget (b : PBase W I) : FCat b ⥤ PCat b where
  obj A := A.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget b).Faithful where map_injective := Hom.ext
instance : (forget b).Additive where map_add := rfl
instance : PreservesDel (forget b) where map_del h := h

@[simp] theorem hom_zero : (0 : A ⟶ B).hom = 0 := rfl
@[simp] theorem hom_add (f g : A ⟶ B) : (f + g).hom = f.hom + g.hom := rfl
@[simp] theorem hom_neg (f : A ⟶ B) : (-f).hom = -f.hom := rfl
@[simp] theorem hom_sub (f g : A ⟶ B) : (f - g).hom = f.hom - g.hom := rfl
@[simp] theorem hom_sum {J : Type*} (s : Finset J) (f : J → (A ⟶ B)) :
    (∑ j ∈ s, f j).hom = ∑ j ∈ s, (f j).hom :=
  (forget b).map_sum ..

@[simp] theorem forget_obj (A : FCat b) : (forget b).obj A = A.obj := rfl
@[simp] theorem forget_map (f : A ⟶ B) : (forget b).map f = f.hom := rfl

theorem del_def {a : ℝ} {f : A ⟶ B} : Del a f ↔ Del a f.hom := Iff.rfl

end FCat

section
variable {J : Type*} {c : PBase W J}

class PreservesForward (F : PCat b ⥤ PCat c) : Prop where
  map_forward {X Y : PCat b} {f : X ⟶ Y} : Forward f → Forward (F.map f)

theorem Forward.map {f : X ⟶ Y} (F : PCat b ⥤ PCat c) [PreservesForward F]
    (hf : Forward f) : Forward (F.map f) :=
  PreservesForward.map_forward hf

namespace FCat

variable (F : PCat b ⥤ PCat c) [PreservesForward F]

def map : FCat b ⥤ FCat c where
  obj A := .of (F.obj A.obj)
  map f := ⟨_, f.forward.map F⟩
  map_id _ := Hom.ext (F.map_id _)
  map_comp _ _ := Hom.ext (F.map_comp ..)

@[simp] theorem map_obj (A : FCat b) : ((map F).obj A).obj = F.obj A.obj := rfl
@[simp] theorem map_map {A B : FCat b} (f : A ⟶ B) :
    ((map F).map f).hom = F.map f.hom := rfl

instance [F.Additive] : (map F).Additive where map_add := Hom.ext (F.map_add ..)
instance [PreservesDel F] : PreservesDel (map F) where
  map_del h := Del.map F h

end FCat
end

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
