module
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Topological families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open _root_.Topology Topology Function

variable {B C D : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

namespace TopFam

/-- A topology on the total space of a given family, with continuous
projection and inducing the given fiber topologies. -/
structure Model (F : B → TopCat.{0}) where
  topology : TopologicalSpace (Σ b, F b)
  proj_cont : Continuous[topology, _] Sigma.fst
  induces (b : B) : @IsEmbedding _ _ _ topology (Sigma.mk b)

namespace Model

variable {F : B → TopCat.{0}}

def Total (_ : Model F) : Type := Σ b, F b
instance (M : Model F) : TopologicalSpace M.Total := M.topology

def proj (M : Model F) (x : M.Total) : B := x.1

lemma continuous_proj (M : Model F) : Continuous M.proj := M.proj_cont

lemma isEmbedding_mk (M : Model F) (b : B) :
    IsEmbedding (Y := M.Total) (Sigma.mk b) :=
  M.induces b

def back (M : Model F) (g : C → B) (N : Model (F ∘ g)) (x : N.Total) : M.Total :=
  ⟨g x.1, x.2⟩

/-- Compatibility of models along a base map. -/
def PB (M : Model F) (g : C → B) (N : Model (F ∘ g)) : Prop :=
  TopPB (M.back g N) N.proj M.proj g

lemma PB.topPB {M : Model F} {g : C → B} {N : Model (F ∘ g)} (h : M.PB g N) :
    TopPB (M.back g N) N.proj M.proj g :=
  h

lemma pb_mk {M : Model F} {g : C → B} {N : Model (F ∘ g)}
    (hg : Continuous g)
    (hc : Continuous (M.back g N))
    (hi : ∀ {S : Type} [TopologicalSpace S] {u : S → N.Total},
      Continuous (M.back g N ∘ u) → Continuous (N.proj ∘ u) → Continuous u) :
    M.PB g N where
  continuous_fst := hc
  continuous_snd := N.continuous_proj
  continuous_right := M.continuous_proj
  continuous_bottom := hg
  w _ := rfl
  exists_lift := by
    rintro ⟨b, x⟩ c (e : b = _)
    subst b
    exact ⟨⟨c, x⟩, rfl, rfl⟩
  ext := by
    rintro ⟨c, x⟩ ⟨d, y⟩ h (e : c = d)
    subst d
    exact congrArg (Sigma.mk c) ((M.isEmbedding_mk _).injective h)
  continuous := hi

section Induced
variable {A : Type} [TopologicalSpace A]
  (f : (Σ b, F b) → A)
  (hp : Continuous[TopologicalSpace.induced f inferInstance, _] Sigma.fst)
  (hi : ∀ b : B, IsEmbedding (f ∘ Sigma.mk b))

def induced : Model F where
  topology := .induced f inferInstance
  proj_cont := hp
  induces b :=
    @IsEmbedding.of_comp _ _ _ _ _ _ (_ : TopologicalSpace _) _
      (continuous_induced_rng.mpr (hi b).continuous) continuous_induced_dom (hi b)

lemma isInducing_induced : IsInducing (X := (induced f hp hi).Total) f :=
  .induced f

end Induced

section Over
variable {A : Type} [TopologicalSpace A]
  (f : (Σ b, F b) → A)
  (p : A → B) (hp : Continuous p) (hw : ∀ x, p (f x) = x.1)
  (hi : ∀ b : B, IsEmbedding (f ∘ Sigma.mk b))

def inducedOver : Model F :=
  induced f (by
    have : Sigma.fst = p ∘ f := funext (fun x => (hw x).symm)
    rw [this]
    exact @Continuous.comp _ _ _ (_ : TopologicalSpace _) _ _ _ _ hp continuous_induced_dom) hi

lemma isInducing_inducedOver :
    IsInducing (X := (inducedOver f p hp hw hi).Total) f :=
  .induced f

end Over

/-- Standard pulled topology. -/
def pull (M : Model F) (g : C → B) : Model (F ∘ g) :=
  inducedOver (A := M.Total × C)
    (fun x => ((⟨g x.1, x.2⟩ : M.Total), x.1))
    Prod.snd continuous_snd (fun _ => rfl)
    (fun _ => .of_comp
      ((M.isEmbedding_mk _).continuous.prodMk continuous_const)
      continuous_fst (M.isEmbedding_mk _))

lemma pb_pull (M : Model F) (g : C → B) (hg : Continuous g) :
    M.PB g (M.pull g) := by
  have h : IsInducing (fun x => (M.back g (M.pull g) x, (M.pull g).proj x)) := .induced _
  exact pb_mk hg h.continuous.fst (fun ha hb => h.continuous_iff.mpr (ha.prodMk hb))

end Model

/- Wrapping propositions for defeq performance (especially BC).
When constructing a structure, can use `memo _` or `@memo _` for proof fields. -/

abbrev Hold (P : Prop) : Prop := P
lemma memo (P : Prop) (h : P) : Hold P := h

end TopFam

/-- A space over `B`, with specified fibers, transport across equalities,
and pullbacks. These choices allow strictness through compositions and
(strictly for some families) other kinds of base change. -/
structure TopFam (B : Type) [TopologicalSpace B] where
  eval : B → TopCat.{0}
  shift {b c : B} : b = c → (eval b ⟶ eval c)
  here : TopFam.Model eval
  there {C : Type} [TopologicalSpace C] (g : C → B) (hg : Continuous g) :
    TopFam.Model (eval ∘ g)
  shift_id (b : B) : shift (rfl : b = b) = 𝟙 (eval b)
  pb {C : Type} [TopologicalSpace C] (g : C → B) (hg : Continuous g) :
    here.PB g (there g hg)

namespace TopFam

variable (X : TopFam B)

/-- Explicit `shift`, default choice of pulled topologies. -/
@[instance_reducible]
def ofShift (F : B → TopCat.{0}) (M : Model F)
    (s : ∀ {b c : B}, b = c → (F b ⟶ F c)) (hs : ∀ b : B, s rfl = 𝟙 (F b)) :
    TopFam B where
  eval := F
  shift := s
  here := M
  there g _ := M.pull g
  shift_id := hs
  pb := M.pb_pull

@[instance_reducible]
def ofModel (F : B → TopCat.{0}) (M : Model F) : TopFam B :=
  ofShift F M (fun e => eqToHom (congrArg F e)) (fun _ => rfl)

@[instance_reducible]
def of (F : B → TopCat.{0}) (t : TopologicalSpace (Σ b, F b))
    (hp : Continuous[t, _] Sigma.fst)
    (hi : ∀ b : B, @IsEmbedding _ _ _ t (Sigma.mk b)) :
    TopFam B :=
  ofModel F ⟨t, hp, hi⟩

attribute [simp] shift_id

@[reassoc]
lemma shift_comp {a b c : B} (e : a = b) (e' : b = c) :
    X.shift e ≫ X.shift e' = X.shift (e.trans e') := by
  subst e e'
  simp

/-- Total space. Definitionally a sigma type, but not the sigma topology. -/
abbrev Total : Type := X.here.Total

abbrev total : TopCat.{0} := TopCat.of X.Total

def proj : X.Total → B := Sigma.fst

@[fun_prop]
lemma continuous_proj : Continuous X.proj := X.here.continuous_proj

@[instance_reducible]
def incl (b : B) : X.eval b ⟶ X.total :=
  TopCat.ofHom ⟨_, (X.here.isEmbedding_mk b).continuous⟩

@[simp] lemma proj_incl (b : B) (x : X.eval b) :
    X.proj (X.incl b x) = b := rfl

lemma isEmbedding_incl (b : B) : IsEmbedding (X.incl b) :=
  X.here.isEmbedding_mk b

lemma range_incl (b : B) : Set.range (X.incl b) = X.proj ⁻¹' {b} := by
  ext ⟨c, x⟩
  constructor
  · rintro ⟨y, hy⟩; rw [← hy]; rfl
  · rintro rfl; exact ⟨x, rfl⟩

lemma incl_shift_snd (x : X.Total) {b : B} (e : X.proj x = b) :
    X.incl b (X.shift e x.2) = x := by
  subst b
  rw [shift_id]
  rfl

def inclHomeo (b : B) : (X.eval b) ≃ₜ X.proj ⁻¹' {b} where
  toFun x := ⟨X.incl b x, rfl⟩
  invFun x := X.shift x.2 x.1.2
  left_inv _ := (X.isEmbedding_incl b).injective (X.incl_shift_snd _ _)
  right_inv _ := Subtype.ext (X.incl_shift_snd _ _)
  continuous_toFun := (X.isEmbedding_incl b).continuous.subtype_mk _
  continuous_invFun := (X.isEmbedding_incl b).continuous_iff.mpr
    (continuous_subtype_val.congr fun _ => (X.incl_shift_snd _ _).symm)

section Pull

variable (g : C → B) (hg : Continuous g)

@[instance_reducible]
def pullShift {c c' : C} (e : c = c') : X.eval (g c) ⟶ X.eval (g c') :=
  X.shift (congrArg g e)

@[instance_reducible]
def pullThere {D : Type} [TopologicalSpace D] (i : D → C) (hi : Continuous i) : Model ((X.eval ∘ g) ∘ i) :=
  X.there (g ∘ i) (hg.comp hi)

@[instance_reducible]
def pull : TopFam C where
  eval := X.eval ∘ g
  shift := @pullShift _ _ _ X g
  here := X.there g hg
  there := @pullThere _ _ _ _ X g hg
  shift_id := memo _ (fun _ => X.shift_id _)
  pb := @memo _ <| by
    intro D _ i hi
    exact TopPB.of_right (a := X.here.back g (X.there g hg))
      (X.pb (g ∘ i) (hg.comp hi)) (X.pb g hg) hi (fun _ => rfl)

@[instance_reducible]
def back : (X.pull g hg).total ⟶ X.total :=
  TopCat.ofHom ⟨_, (X.pb g hg).topPB.continuous_fst⟩

lemma topPB_back : TopPB (X.back g hg) (X.pull g hg).proj X.proj g :=
  X.pb g hg

@[simp]
lemma proj_back (x) : X.proj (X.back g hg x) = g ((X.pull g hg).proj x) := rfl

lemma pull_pull (i : D → C) (hi : Continuous i) :
    (X.pull g hg).pull i hi = X.pull (g ∘ i) (hg.comp hi) := rfl

end Pull

/-- Pulling along the identity may change the model definitionally. -/
abbrev reset := X.pull id continuous_id

/-- Fiberwise function, jointly continuous. -/
structure Hom (X Y : TopFam B) where
  app (b : B) : X.eval b → Y.eval b
  continuous_total : Continuous (Y := Y.Total) (fun x : X.Total => ⟨x.1, app x.1 x.2⟩)

instance : Category (TopFam B) where
  Hom := Hom
  id _ := ⟨fun _ => id, continuous_id⟩
  comp f g := ⟨fun b => g.app b ∘ f.app b, g.continuous_total.comp f.continuous_total⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Hom

variable {X} {Y Z : TopFam B} (f : X ⟶ Y) (g : Y ⟶ Z)

@[ext]
lemma ext {f g : X ⟶ Y} (e : ∀ b x, f.app b x = g.app b x) : f = g := by
  cases f; cases g
  congr
  exact funext fun b => funext (e b)

@[instance_reducible]
def total : X.total ⟶ Y.total := TopCat.ofHom ⟨_, f.continuous_total⟩

lemma continuous_app (b : B) : Continuous (f.app b) :=
  (Y.isEmbedding_incl b).continuous_iff.mpr
    (f.continuous_total.comp (X.isEmbedding_incl b).continuous)

@[instance_reducible]
def eval (b : B) : X.eval b ⟶ Y.eval b :=
  TopCat.ofHom ⟨_, f.continuous_app b⟩

lemma eval_apply (b : B) (x : X.eval b) : f.eval b x = f.app b x := rfl

lemma total_apply (x : X.total) : f.total x = ⟨x.1, f.app x.1 x.2⟩ := rfl

@[simp] lemma proj_total (x : X.total) : Y.proj (f.total x) = X.proj x := rfl

@[simp] lemma id_app (b : B) (x : X.eval b) : app (𝟙 X) b x = x := rfl

@[simp] lemma comp_app (b : B) (x : X.eval b) :
    (f ≫ g).app b x = g.app b (f.app b x) := rfl

@[reassoc] lemma incl_total (b : B) :
    X.incl b ≫ f.total = f.eval b ≫ Y.incl b := rfl

@[reassoc] lemma shift_eval {b c : B} (e : b = c) :
    X.shift e ≫ f.eval c = f.eval b ≫ Y.shift e := by
  subst c
  simp

@[instance_reducible]
def pullApp (i : C → B) (c : C) : X.eval (i c) → Y.eval (i c) := f.app (i c)

@[instance_reducible]
def pull (i : C → B) (hi : Continuous i) : X.pull i hi ⟶ Y.pull i hi where
  app := f.pullApp i
  continuous_total := memo _ <| (Y.topPB_back i hi).continuous
    (f.continuous_total.comp (X.topPB_back i hi).continuous_fst) (X.pull i hi).continuous_proj

@[reassoc]
lemma pull_total_back (i : C → B) (hi : Continuous i) :
    (f.pull i hi).total ≫ Y.back i hi = X.back i hi ≫ f.total := rfl

lemma topPB_back (i : C → B) (hi : Continuous i) :
    TopPB (X.back i hi) (f.pull i hi).total f.total (Y.back i hi) :=
  TopPB.of_bot (b := (Y.pull i hi).proj) (p := Y.proj)
    (X.topPB_back i hi) (Y.topPB_back i hi) f.continuous_total (fun _ => rfl)

/-- Constructor from a map of total spaces over the base. -/
def ofOver (g : X.Total → Y.Total) (hc : Continuous g)
    (hw : ∀ x, Y.proj (g x) = X.proj x) :
    X ⟶ Y where
  app b x := Y.shift (hw (X.incl b x)) (g (X.incl b x)).2
  continuous_total := hc.congr (fun _ => (Y.incl_shift_snd _ _).symm)

lemma total_ofOver (g : X.Total → Y.Total) (hc : Continuous g)
    (hw : ∀ x, Y.proj (g x) = X.proj x) (x : X.Total) :
    (ofOver g hc hw).total x = g x :=
  Y.incl_shift_snd _ _

end Hom

@[instance_reducible]
def evalFunctor (b : B) : TopFam B ⥤ TopCat.{0} where
  obj X := X.eval b
  map f := f.eval b
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def totalFunctor (B : Type) [TopologicalSpace B] : TopFam B ⥤ TopCat.{0} where
  obj X := X.total
  map f := f.total
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def pullFunctor (g : C → B) (hg : Continuous g) : TopFam B ⥤ TopFam C where
  obj X := X.pull g hg
  map f := f.pull g hg
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def inclNat (b : B) : evalFunctor b ⟶ totalFunctor B where
  app X := X.incl b
  naturality _ _ _ := rfl

@[instance_reducible]
def shiftIso {b c : B} (e : b = c) : evalFunctor b ≅ evalFunctor c where
  hom := ⟨fun X => X.shift e, fun _ _ f => (Hom.shift_eval f _).symm⟩
  inv := ⟨fun X => X.shift e.symm, fun _ _ f => (Hom.shift_eval f _).symm⟩
  hom_inv_id := NatTrans.ext (funext fun X => (X.shift_comp _ _).trans (X.shift_id _))
  inv_hom_id := NatTrans.ext (funext fun X => (X.shift_comp _ _).trans (X.shift_id _))

@[instance_reducible]
def backNat (g : C → B) (hg : Continuous g) :
    pullFunctor g hg ⋙ totalFunctor C ⟶ totalFunctor B where
  app X := X.back g hg
  naturality _ _ _ := rfl

/-- Unit for pulling. -/
@[instance_reducible]
def resetIso (B : Type) [TopologicalSpace B] :
    pullFunctor id continuous_id ≅ 𝟭 (TopFam B) where
  hom :=
    { app := fun X => ⟨fun _ => id, (X.topPB_back id continuous_id).continuous_fst⟩
      naturality := by intros; rfl }
  inv :=
    { app := fun X => ⟨fun _ => id,
        (X.topPB_back id continuous_id).continuous continuous_id X.continuous_proj⟩
      naturality := by intros; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma back_shift {g g' : C → B} (hg : Continuous g) (hg' : Continuous g')
    (e : ∀ c, g c = g' c) (x : (X.pull g hg).total) :
    X.back g' hg' ⟨x.1, X.shift (e _) x.2⟩ = X.back g hg x :=
  X.incl_shift_snd (X.back g hg x) (e _)

@[instance_reducible]
def pullShiftHom {g g' : C → B} (hg : Continuous g) (hg' : Continuous g')
    (e : ∀ c, g c = g' c) :
    pullFunctor g hg ⟶ pullFunctor g' hg' where
  app X :=
    ⟨fun c => X.shift (e c),
      (X.topPB_back g' hg').continuous
        ((X.topPB_back g hg).continuous_fst.congr fun _ => (X.back_shift _ _ e _).symm)
        (X.pull g hg).continuous_proj⟩
  naturality _ _ f := Hom.ext (fun _ x => ConcreteCategory.congr_hom (f.shift_eval _).symm x)

@[instance_reducible]
def pullShiftIso {g g' : C → B} (hg : Continuous g) (hg' : Continuous g')
    (e : ∀ c, g c = g' c) :
    pullFunctor g hg ≅ pullFunctor g' hg' where
  hom := pullShiftHom hg hg' e
  inv := pullShiftHom hg' hg fun c => (e c).symm
  hom_inv_id := NatTrans.ext (funext fun X => Hom.ext fun _ x =>
    ConcreteCategory.congr_hom ((X.shift_comp _ _).trans (X.shift_id _)) x)
  inv_hom_id := NatTrans.ext (funext fun X => Hom.ext fun _ x =>
    ConcreteCategory.congr_hom ((X.shift_comp _ _).trans (X.shift_id _)) x)

variable {X} {Y : TopFam B}

lemma Hom.ext_total {f g : X ⟶ Y} (h : ∀ x, f.total x = g.total x) : f = g :=
  ext (fun b x => (Y.isEmbedding_incl b).injective (h (X.incl b x)))

instance : (totalFunctor B).Faithful where
  map_injective e := Hom.ext_total (ConcreteCategory.congr_hom e)

lemma Hom.isHomeomorph_total (f : X ⟶ Y) [IsIso f] : IsHomeomorph f.total :=
  (TopCat.isIso_iff_isHomeomorph ((totalFunctor B).map f)).mp inferInstance

lemma Hom.isIso_iff (f : X ⟶ Y) : IsIso f ↔ IsHomeomorph f.total := by
  refine ⟨fun _ => f.isHomeomorph_total, fun h => ?_⟩
  let e := h.homeomorph f.total
  have hw : ∀ y, X.proj (e.symm y) = Y.proj y :=
    fun y => congrArg Y.proj (e.apply_symm_apply y)
  refine ⟨.ofOver e.symm e.symm.continuous hw, ?_, ?_⟩
  · exact ext_total (fun x => (total_ofOver _ e.symm.continuous hw (e x)).trans (e.symm_apply_apply x))
  · exact ext_total (fun y => (congrArg e (total_ofOver _ e.symm.continuous hw y)).trans (e.apply_symm_apply y))

instance : (totalFunctor B).ReflectsIsomorphisms where
  reflects f h := f.isIso_iff.mpr ((TopCat.isIso_iff_isHomeomorph _).mp h)

end TopFam
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
