module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.TameSys

variable {C : Type u₀} [Category.{v} C] [Preadditive C]

/-! ## The category of single tame objects -/

/-- A tame object. -/
structure Dot (T : TameSys C) where
  obj : C
  good : T.GoodObj (fun _ : Unit => 0) (fun _ => obj)

namespace Dot
variable {T : TameSys C} [T.Law]

@[ext]
structure Hom (X Y : T.Dot) where
  hom : X.obj ⟶ Y.obj
  good : T.GoodMap (fun _ : Unit => 0) (fun _ => hom)

instance : Category T.Dot where
  Hom := Hom
  id X := ⟨𝟙 _,X.good.id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.good.comp g.good⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

variable {X Y Z : T.Dot}

@[ext]
theorem ext {f g : X ⟶ Y} : f.hom = g.hom → f = g := Hom.ext

@[simp]
theorem hom_id (X : T.Dot) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

local instance : Add (X ⟶ Y) := ⟨fun f g => ⟨_, f.good.add g.good⟩⟩
local instance : Zero (X ⟶ Y) := ⟨⟨_, .zero⟩⟩
local instance : Neg (X ⟶ Y) := ⟨fun f => ⟨_, f.good.neg⟩⟩

instance : Preadditive T.Dot where
  homGroup _ _ := {
    sub f g := ⟨_, f.good.sub g.good⟩
    add_assoc _ _ _ := Hom.ext (add_assoc ..)
    zero_add _ := Hom.ext (zero_add _)
    add_zero _ := Hom.ext (add_zero _)
    sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg ..)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel _ := Hom.ext (neg_add_cancel _)
    add_comm _ _ := Hom.ext (add_comm ..)
  }
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add ..)

@[simp] theorem hom_zero : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] theorem hom_add (f g : X ⟶ Y) : (f+g).hom = f.hom+g.hom := rfl
@[simp] theorem hom_neg (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] theorem hom_sub (f g : X ⟶ Y) : (f-g).hom = f.hom-g.hom := rfl

end Dot

@[instance_reducible] def forgetDot (T : TameSys C) [T.Law] : T.Dot ⥤ C where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {T : TameSys C} [T.Law]

instance : T.forgetDot.Additive where
  map_add := by intros; rfl

instance : T.forgetDot.Faithful where
  map_injective := Dot.ext

namespace Dot

variable {X Y : T.Dot}

@[simp] theorem hom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  T.forgetDot.map_sum f s

@[simp] theorem hom_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  T.forgetDot.map_nsmul (f:=f)

@[simp] theorem hom_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  T.forgetDot.map_zsmul (f:=f)

section

variable {I : Type} (u : I → ℝ)

theorem obj_const (X : T.Dot) : T.GoodObj u (fun _ => X.obj) :=
  (X.good.reindex (fun _ => ())).mono (.const ..)

theorem hom_const (f : X ⟶ Y) : T.GoodMap u (fun _ => f.hom) :=
  (f.good.reindex (fun _ => ())).mono (.const ..)

variable [Finite I]

theorem obj_finite (A : I → T.Dot) : T.GoodObj u (fun i => (A i).obj) :=
  Depth.finite_cover (fun a => T.GoodObj (u ∘ a) (fun j => (A (a j)).obj))
    (fun h => h.reindex) .empty (fun p g k => .glue p g k)
    (fun i (_ : Unit) => i) (fun i => (A i).obj_const _) (fun _ => ⟨_,(),rfl⟩)

theorem hom_finite {A B : I → T.Dot} (f : ∀ i, A i ⟶ B i) :
    T.GoodMap u (fun i => (f i).hom) :=
  Depth.finite_cover (fun a => T.GoodMap (u ∘ a) (fun j => (f (a j)).hom))
    (fun h => h.reindex) (Law.zero.congr fun j => isEmptyElim j)
    (fun p g k => .glue p g k)
    (fun i (_ : Unit) => i) (fun i => hom_const _ (f i)) (fun _ => ⟨_,(),rfl⟩)

end

variable (P : Pack C) [T.Packs P]

/-- Lift the chosen operations. -/
@[instance_reducible] def pack : Pack T.Dot where
  sum A := ⟨_, Packs.sum (P:=P) (X:=fun (_ : Unit) i => (A i).obj)
    (.const ..) (obj_finite _ (fun p : Σ _ : Unit, _ => A p.2))⟩
  ι A i := ⟨_, (Packs.ι (P:=P) (u:=fun _ => 0) (X:=fun (_ : Unit) i => (A i).obj)
    (.const ..) (obj_finite _ (fun p : Σ _ : Unit, _ => A p.2))).reindex (fun x => ⟨x,i⟩)⟩
  π A i := ⟨_, (Packs.π (P:=P) (u:=fun _ => 0) (X:=fun (_ : Unit) i => (A i).obj)
    (.const ..) (obj_finite _ (fun p : Σ _ : Unit, _ => A p.2))).reindex (fun x => ⟨x,i⟩)⟩
  ι_π_self _ _ := ext (P.ι_π_self ..)
  ι_π_ne _ _ _ h := ext (P.ι_π_ne _ h)
  total A := by apply ext; rw [hom_sum]; exact P.total _
  im {Z} e h := ⟨_, Packs.im (P:=P) (fun _ => congrArg Hom.hom h) Z.good e.good⟩
  incl {Z} e h := ⟨_, Packs.incl (P:=P) (fun _ => congrArg Hom.hom h) Z.good e.good⟩
  proj {Z} e h := ⟨_, Packs.proj (P:=P) (fun _ => congrArg Hom.hom h) Z.good e.good⟩
  proj_incl _ _ := ext (P.proj_incl ..)
  incl_proj _ _ := ext (P.incl_proj ..)

end Dot

end BSD.TameSys

namespace BSD.Pack

open Limits Preadditive

variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  (P : Pack C) {I : Type} [Finite I]

@[instance_reducible] def bicone (A : I → C) : Bicone A where
  pt := P.sum A
  ι := P.ι A
  π := P.π A
  ι_π i j := by
    split
    · subst j; exact P.ι_π_self ..
    · exact P.ι_π_ne _ ‹_›

def isBilimit (A : I → C) : (P.bicone A).IsBilimit :=
  letI := Fintype.ofFinite I
  isBilimitOfTotal _ (P.total A)

include P in
theorem hasFiniteBiproducts : HasFiniteBiproducts C :=
  ⟨fun _ => ⟨fun A => ⟨⟨⟨_, P.isBilimit A⟩⟩⟩⟩⟩

end BSD.Pack

namespace BSD.Depth.RCat

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]

/-- Inclusion of the singleton category at depth zero. -/
@[instance_reducible] def dot (T : TameSys C) [T.Law] [T.RankComplete]
    (r : Regime) : T.Dot ⥤ RCat T r where
  obj X := coreObj X.obj X.good
  map {X Y} f := ⟨.core f.hom, ⟨Label.basic, .core X.good Y.good f.good⟩⟩
  map_id X := MatSystem.hom_ext (Mat.ext (by
    rintro ⟨⟩ ⟨⟩; exact (Mat.id_self (X:=.core X.obj) ()).symm))
  map_comp f g := MatSystem.hom_ext (Mat.comp_single 0 0 0 f.hom g.hom).symm

variable {T : TameSys C} [T.Law] [T.RankComplete] {r : Regime} {X Y : RCat T r}

instance : (dot T r).Additive where
  map_add := by intros; rfl

@[instance_reducible] def coordDot (X : RCat T r) (x : X.ι) : T.Dot :=
  ⟨X.obj x,X.rseq.get (fun _ => x) (.const ..)⟩

@[instance_reducible] def dotEntry (f : X ⟶ Y) (y x) : X.coordDot x ⟶ Y.coordDot y :=
  ⟨f y x, (f.rbound.choose_spec.entries.reindex (fun _ => ⟨(),x,y⟩)).mono (.const ..)⟩

@[reassoc] theorem sandwich_dot (x) (f : X ⟶ Y) (y) :
    X.ιCore x ≫ f ≫ Y.πCore y = (dot T r).map (dotEntry f y x) :=
  hom_ext' (by rintro ⟨⟩ ⟨⟩; exact sandwich_apply ..)

def dotFullyFaithful : (dot T r).FullyFaithful where
  preimage f := dotEntry f () ()
  preimage_map _ := rfl
  map_preimage _ := hom_ext' (by rintro ⟨⟩ ⟨⟩; rfl)

instance : (dot T r).Full := dotFullyFaithful.full
instance : (dot T r).Faithful := dotFullyFaithful.faithful

/-- An additive realization which is faithful on the core
is faithful. -/
theorem faithful_of_dot {D : Type*} [Category* D] (F : RCat T r ⥤ D)
    [(dot T r ⋙ F).Faithful] : F.Faithful where
  map_injective {X Y f g} h := by
    refine hom_ext' fun y x => congrArg TameSys.Dot.Hom.hom
      (show dotEntry f y x = dotEntry g y x from (dot T r ⋙ F).map_injective ?_)
    simp only [Functor.comp_map, ← sandwich_dot, Functor.map_comp, h]

end BSD.Depth.RCat

namespace BSD.P3.Vol.Lat

open Depth SharedCat


variable (P : Probe.{u₀}) [P.Saturated]

abbrev JSource := RCat (sys P false) .G

variable {P} in
@[instance_reducible] def coreJ (A : Lat P) : JSource P :=
  RCat.coreObj A trivial

theorem exists_evalJ :
    ∃ F : JSource P ⥤ Ind (QForm P), F.Additive ∧ F.Faithful ∧
      ∃ e : ∀ A : Lat P, F.obj (coreJ A) ≅ Ind.yoneda.obj A.toQ,
        ∀ A B (f : coreJ A ⟶ coreJ B),
          F.map f ≫ (e B).hom = (e A).hom ≫ Ind.yoneda.map (f () ()).toQ := by
  have : Limits.HasFiniteBiproducts (sys P false).Dot := (TameSys.Dot.pack (T:=sys P false) (pack P)).hasFiniteBiproducts
  have : Limits.HasBinaryBiproducts (sys P false).Dot :=
    Limits.hasBinaryBiproducts_of_finite_biproducts _
  let i := RCat.dot (sys P false) .G
  let G := (sys P false).forgetDot ⋙ toQFunctor P
  obtain ⟨F,h,⟨e⟩⟩ := extend_additive i G
  have : (RCat.dot (sys P false) .G ⋙ F).Faithful := .of_iso e
  let D (A : Lat P) : (sys P false).Dot := ⟨A,trivial⟩
  refine ⟨F,h,RCat.faithful_of_dot F,fun A => e.symm.app (D A),fun A B f => ?_⟩
  let g : D A ⟶ D B := RCat.dotEntry f () ()
  have eq : i.map g = f := RCat.hom_ext' (by rintro ⟨⟩ ⟨⟩; rfl)
  rw [← eq]
  exact e.inv.naturality g

/-- Extended rational realization. -/
def evalJ : JSource P ⥤ Ind (QForm P) :=
  (exists_evalJ P).choose

instance : (evalJ P).Additive := (exists_evalJ P).choose_spec.1
instance : (evalJ P).Faithful := (exists_evalJ P).choose_spec.2.1

variable {P}

/-- Agreement on a lattice embedded as a single core. -/
def evalJCoreIso (A : Lat P) :
    (evalJ P).obj (coreJ A) ≅ Ind.yoneda.obj A.toQ :=
  (exists_evalJ P).choose_spec.2.2.choose A

@[reassoc]
theorem evalJ_core {A B : Lat P} (f : coreJ A ⟶ coreJ B) :
    (evalJ P).map f ≫ (evalJCoreIso B).hom =
      (evalJCoreIso A).hom ≫ Ind.yoneda.map (f () ()).toQ :=
  (exists_evalJ P).choose_spec.2.2.choose_spec A B f

/-! ### Restrictions -/

section

variable (P) (r : Regime)

@[instance_reducible]
def tameJ : RCat (tameSys P) r ⥤ JSource P where
  obj X := RCat.of X.seq ⟨X.rseq.format,trivial⟩
  map {X Y} f := ⟨f.mat, by
    obtain ⟨l,h⟩ := f.rbound
    exact ⟨l,RWt.relax (T:=sys P false)
      ⟨⟨X.rseq.format,trivial⟩,⟨Y.rseq.format,trivial⟩,h.entries,h.charge⟩ (Regime.le_G r)⟩⟩

instance : (tameJ P r).Additive where
  map_add := by intros; rfl

instance : (tameJ P r).Faithful where
  map_injective h := by
    have k := congrArg MatSystem.Hom.mat h
    exact MatSystem.hom_ext k

end

section

open Log

variable (W : Lat P) (r : Regime)

@[instance_reducible]
def fromΛJ : RCat W.tameΛ r ⥤ JSource P :=
  RCat.up W.tameΛ (Regime.le_G r) ⋙
    (W.eval_iembed (b:=false) (by simp)).functor .G

instance : (W.fromΛJ r).Additive := by unfold fromΛJ; infer_instance
instance : (W.fromΛJ r).Faithful := by unfold fromΛJ; infer_instance

/-- The restriction of extended realization to matrices over Λ. -/
@[instance_reducible]
def evalJΛ : RCat W.tameΛ r ⥤ Ind (QForm P) :=
  W.fromΛJ r ⋙ evalJ P

instance : (W.evalJΛ r).Additive := by unfold evalJΛ; infer_instance
instance : (W.evalJΛ r).Faithful := by unfold evalJΛ; infer_instance

@[instance_reducible]
def evalJΛCoreIso (A : Raw W.Λ) :
    (W.evalJΛ r).obj ((RCat.core W.tameΛ r).obj A) ≅
      Ind.yoneda.obj (W.eval.obj A).toQ :=
  evalJCoreIso (W.eval.obj A)

@[reassoc] theorem evalJΛ_core {A B : Raw W.Λ} (f : A ⟶ B) :
    (W.evalJΛ r).map ((RCat.core W.tameΛ r).map f) ≫ (W.evalJΛCoreIso r B).hom =
      (W.evalJΛCoreIso r A).hom ≫ Ind.yoneda.map (W.eval.map f).toQ :=
  evalJ_core (A:=W.eval.obj A) (B:=W.eval.obj B)
    ((W.fromΛJ r).map ((RCat.core W.tameΛ r).map f))

@[instance_reducible]
def evalJΛCoreNatIso :
    RCat.core W.tameΛ r ⋙ W.evalJΛ r ≅ W.eval ⋙ toQFunctor P ⋙ Ind.yoneda :=
  NatIso.ofComponents (W.evalJΛCoreIso r) (W.evalJΛ_core r)

end

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
