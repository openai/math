module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TopFam
public import OAI.NumberTheory.BirchSwinnertonDyer.Trivial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdTop

/-!
# Operations on topological families and bundle properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false


open _root_.Topology Topology TopologicalSpace

namespace TopFam

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

section OfMap

variable {A : Type} [TopologicalSpace A] (p : A → B) (hp : Continuous p)

@[instance_reducible]
def ofMap : TopFam B :=
  ofShift (fun b => TopCat.of (p ⁻¹' {b}))
    (.inducedOver (fun x => x.2.1) p hp (fun x => x.2.2) (fun _ => .subtypeVal))
    (fun e => TopCat.ofHom ⟨fun x => ⟨x.1, x.2.trans e⟩, continuous_subtype_val.subtype_mk _⟩)
    (fun _ => rfl)

/-- Identification of total space, forward map forgets witness of fiber
and backwards goes into the fiber of the point. -/
def ofMapHomeo : (ofMap p hp).Total ≃ₜ A := by
  have h : IsInducing (fun x : (ofMap p hp).Total => x.2.1) := .induced _
  exact {
    toFun := fun x => x.2.1
    invFun := fun x => ⟨p x, x, rfl⟩
    left_inv := by rintro ⟨b, x, rfl⟩; rfl
    right_inv := fun _ => rfl
    continuous_toFun := h.continuous
    continuous_invFun := h.continuous_iff.mpr continuous_id
  }

end OfMap

section Constant

variable (B) (T : TopCat.{0})

def constModel : Model (fun _ : B => T) :=
  .inducedOver (fun x => (x.1, x.2)) Prod.fst continuous_fst (fun _ => rfl)
    (fun _ => .of_comp (continuous_const.prodMk continuous_id) continuous_snd .id)

lemma constInducing :
    IsInducing (fun x : (constModel B T).Total => (x.1, x.2)) := .induced _

@[instance_reducible]
def const : TopFam B where
  eval _ := T
  shift _ := 𝟙 T
  here := constModel B T
  there _ _ := constModel _ T
  shift_id _ := rfl
  pb _ hg := Model.pb_mk hg
    ((constInducing B T).continuous_iff.mpr
      ((hg.comp (constInducing _ T).continuous.fst).prodMk
        (constInducing _ T).continuous.snd))
    (fun h₁ h₂ => (constInducing _ T).continuous_iff.mpr
      (h₂.prodMk ((constInducing B T).continuous.snd.comp h₁)))

def constHomeo : (const B T).Total ≃ₜ B × T where
  toFun x := (x.1, x.2)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (constInducing B T).continuous
  continuous_invFun := (constInducing B T).continuous_iff.mpr continuous_id

@[instance_reducible]
def constForget : (const B T).total ⟶ T :=
  TopCat.ofHom ⟨_, (constHomeo B T).continuous.snd⟩

/-- Adjunction with total space. -/
@[instance_reducible]
def toConst {B : Type} [TopologicalSpace B] {X : TopFam B} {T : TopCat.{0}}
    (f : X.total ⟶ T) :
    X ⟶ const B T where
  app b := X.incl b ≫ f
  continuous_total := (constInducing B T).continuous_iff.mpr
    (X.continuous_proj.prodMk f.hom.continuous)

@[instance_reducible]
def constFunctor : TopCat.{0} ⥤ TopFam B where
  obj := const B
  map f := toConst (constForget B _ ≫ f)
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def constForgetNat : constFunctor B ⋙ totalFunctor B ⟶ 𝟭 TopCat.{0} where
  app := constForget B
  naturality _ _ _ := rfl

lemma pull_const (g : C → B) (hg : Continuous g) :
    (const B T).pull g hg = const C T := rfl

end Constant

section Product

namespace Model

variable {F G : B → TopCat.{0}} (M : Model F) (N : Model G)

@[instance_reducible]
def prod : Model (fun b => F b ×ᶜ G b) :=
  .inducedOver (A := M.Total × N.Total)
    (fun x => (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩))
    (M.proj ∘ Prod.fst) (M.continuous_proj.comp continuous_fst) (fun _ => rfl)
    (fun b => (M.isEmbedding_mk b).prodMap (N.isEmbedding_mk b))

def fst (x : (M.prod N).Total) : M.Total := ⟨x.1, x.2.1⟩
def snd (x : (M.prod N).Total) : N.Total := ⟨x.1, x.2.2⟩

lemma topPB_prod : TopPB (M.fst N) (M.snd N) M.proj N.proj := by
  have h : IsInducing (fun x => (M.fst N x, M.snd N x)) := .induced _
  refine ⟨h.continuous.fst, h.continuous.snd, M.continuous_proj,
    N.continuous_proj, fun _ => rfl, ?_, ?_,
    fun h₁ h₂ => h.continuous_iff.mpr (h₁.prodMk h₂)⟩
  · rintro ⟨b, x⟩ ⟨c, y⟩ (e : b = c)
    subst c; exact ⟨⟨b, x, y⟩, rfl, rfl⟩
  · rintro ⟨b, x⟩ ⟨c, y⟩ h k
    obtain rfl : b = c := congrArg M.proj h
    exact congrArg _ (Prod.ext ((M.isEmbedding_mk _).injective h)
      ((N.isEmbedding_mk _).injective k))

lemma PB.prod {M : Model F} {N : Model G} {g : C → B}
    {M' : Model (F ∘ g)} {N' : Model (G ∘ g)}
    (h : M.PB g M') (k : N.PB g N') :
    (M.prod N).PB g (M'.prod N') := by
  have p := M.topPB_prod N
  have q := M'.topPB_prod N'
  exact pb_mk h.topPB.continuous_bottom
    (p.continuous (h.topPB.continuous_fst.comp q.continuous_fst)
      (k.topPB.continuous_fst.comp q.continuous_snd))
    (fun a b => q.continuous
      (h.topPB.continuous (p.continuous_fst.comp a) b)
      (k.topPB.continuous (p.continuous_snd.comp a) b))

end Model

variable (X Y : TopFam B)

@[instance_reducible]
def prod : TopFam B where
  eval b := X.eval b ×ᶜ Y.eval b
  shift e := ProdCat.pm (X.shift e) (Y.shift e)
  here := X.here.prod Y.here
  there g hg := (X.there g hg).prod (Y.there g hg)
  shift_id _ := by simp
  pb _ _ := .prod (X.pb _ _) (Y.pb _ _)

@[instance_reducible]
def fst : X.prod Y ⟶ X :=
  ⟨fun _ => Prod.fst, (X.here.topPB_prod Y.here).continuous_fst⟩

@[instance_reducible]
def snd : X.prod Y ⟶ Y :=
  ⟨fun _ => Prod.snd, (X.here.topPB_prod Y.here).continuous_snd⟩

lemma topPB_prod : TopPB (X.fst Y).total (X.snd Y).total X.proj Y.proj :=
  X.here.topPB_prod Y.here

lemma pull_prod (g : C → B) (hg : Continuous g) :
    (X.prod Y).pull g hg = (X.pull g hg).prod (Y.pull g hg) := rfl

variable {X Y} {Z : TopFam B}

@[instance_reducible]
def fork (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ X.prod Y :=
  ⟨fun b z => (f.app b z, g.app b z),
    (X.topPB_prod Y).continuous f.continuous_total g.continuous_total⟩

instance : ProdCat (TopFam B) where
  prod := prod
  fst := fst
  snd := snd
  fork := fork
  fork_fst _ _ := rfl
  fork_snd _ _ := rfl
  ext h k := Hom.ext fun b z =>
    Prod.ext (congrArg (fun u => u.app b z) h) (congrArg (fun u => u.app b z) k)

lemma isIso_fork (f : Z ⟶ X) (g : Z ⟶ Y) (h : TopPB f.total g.total X.proj Y.proj) :
    IsIso (fork f g) :=
  (fork f g).isIso_iff.mpr (h.factor_isHomeomorph (X.topPB_prod Y)
    (fun _ => rfl) (fun _ => rfl))

lemma preserves_eval (b : B) : ProdCat.Preserves (evalFunctor b) := by
  intro X Y
  exact (inferInstance : IsIso (𝟙 (X.eval b ×ᶜ Y.eval b)))

lemma preserves_pull (g : C → B) (hg : Continuous g) :
    ProdCat.Preserves (pullFunctor g hg) := by
  intro X Y
  exact (inferInstance : IsIso (𝟙 (X.pull g hg ×ᶜ Y.pull g hg)))

lemma preserves_const (B : Type) [TopologicalSpace B] :
    ProdCat.Preserves (constFunctor B) := by
  intro X Y
  exact ⟨toConst (ProdCat.fork
    ((fst _ _).total ≫ constForget B X)
    ((snd _ _).total ≫ constForget B Y)), rfl, rfl⟩

end Product

variable (X Y : TopFam B)

/-- Locally a product family. -/
abbrev Fibered : Prop := IsBundle X.proj

/-- Locally a product family after pullback to contractible metrizable spaces. -/
@[instance_reducible]
def Threaded : Prop :=
  ∀ ⦃A : Type⦄ [TopologicalSpace A] [MetrizableSpace A] [ContractibleSpace A]
    (g : A → B) (hg : Continuous g), (X.pull g hg).Fibered

variable {X Y}

lemma Fibered.pull (h : X.Fibered) (g : C → B) (hg : Continuous g) :
    (X.pull g hg).Fibered :=
  IsBundle.pull h (X.topPB_back g hg)

lemma Threaded.pull (h : X.Threaded) (g : C → B) (hg : Continuous g) :
    (X.pull g hg).Threaded :=
  fun _ _ _ _ f hf => h (g ∘ f) (hg.comp hf)

lemma Fibered.threaded (h : X.Fibered) : X.Threaded :=
  fun _ _ _ _ _ _ => h.pull _ _

lemma Fibered.of_iso (h : Y.Fibered) (e : X ≅ Y) : X.Fibered :=
  IsBundle.pull h (.of_isHomeomorph Y.continuous_proj e.hom.isHomeomorph_total .id (fun _ => rfl))

lemma Threaded.of_iso (h : Y.Threaded) (e : X ≅ Y) : X.Threaded :=
  fun _ _ _ _ g hg => (h g hg).of_iso ((pullFunctor g hg).mapIso e)

lemma Fibered.local
    (h : ∀ b : B, ∃ s ∈ 𝓝 b, (X.pull ((↑) : s → B) continuous_subtype_val).Fibered) :
    X.Fibered := by
  apply IsBundle.local X.continuous_proj
  intro b
  obtain ⟨s, hs, k⟩ := h b
  obtain ⟨_, hp, _⟩ := (TopPB.restrictPreimage X.continuous_proj s).factor
    (X.topPB_back _ continuous_subtype_val) continuous_id (fun _ => rfl)
  exact ⟨s, hs, IsBundle.pull k hp⟩

lemma Threaded.fibered_of_contractible [MetrizableSpace B] [ContractibleSpace B]
    (h : X.Threaded) : X.Fibered :=
  (h id continuous_id).of_iso ((resetIso B).app X).symm

lemma Threaded.fibered [MetrizableSpace B] [OpenLC B] (h : X.Threaded) : X.Fibered :=
  .local fun b =>
    let ⟨s, hb, hs, _⟩ := (OpenLC.basis b).ex_mem
    ⟨s, hs.mem_nhds hb, h _ continuous_subtype_val⟩

lemma fibered_const (B : Type) [TopologicalSpace B] (T : TopCat.{0}) :
    (const B T).Fibered :=
  IsProduct.isBundle (.of_topPB (TopPB.prodMk (b := constForget B T)
    (constHomeo B T).isHomeomorph))

lemma fibered_ofMap {p : C → B} (h : IsBundle p) : (ofMap p h.continuous).Fibered :=
  h.pull (.of_isHomeomorph h.continuous (ofMapHomeo p h.continuous).isHomeomorph .id
    fun x => x.2.2)

lemma Fibered.prod (hx : X.Fibered) (hy : Y.Fibered) : (X.prod Y).Fibered := by
  have e := (X.topPB_prod Y).embedding
  refine (hx.prodMap hy).pull (f := fun b => (b, b)) {
    continuous_fst := e.continuous
    continuous_snd := (X.prod Y).continuous_proj
    continuous_right := (hx.prodMap hy).continuous
    continuous_bottom := continuous_id.prodMk continuous_id
    w _ := rfl
    exists_lift := ?_
    ext := fun h _ => e.injective h
    continuous := fun h _ => e.continuous_iff.mpr h
  }
  rintro ⟨⟨a, x⟩, ⟨c, y⟩⟩ b (h : (a, c) = (b, b))
  cases congrArg Prod.fst h
  cases congrArg Prod.snd h
  exact ⟨⟨_, x, y⟩, rfl, rfl⟩

lemma Threaded.prod (hx : X.Threaded) (hy : Y.Threaded) : (X.prod Y).Threaded :=
  fun _ _ _ _ g hg => (hx g hg).prod (hy g hg)

section Trivialize

variable [MetrizableSpace B] [ContractibleSpace B]

lemma Threaded.trivialize (h : X.Threaded) (b : B) :
    ∃ e : X.Total ≃ₜ B × X.eval b, (∀ x, (e x).1 = X.proj x) ∧ ∀ y, e ⟨b, y⟩ = (b, y) := by
  obtain ⟨e, he, w⟩ := h.fibered_of_contractible.isProduct.exists_trivialization b
  let i := X.inclHomeo b
  refine ⟨e.trans (.prodCongr (.refl _) i.symm), he, fun y => ?_⟩
  change ((e (i y)).1, i.symm (e (i y)).2) = _
  rw [w]
  exact Prod.ext rfl (i.symm_apply_apply y)

lemma Threaded.iso_const (h : X.Threaded) (b : B) :
    ∃ e : X ≅ const B (X.eval b), ∀ y, e.hom.app b y = y := by
  obtain ⟨e, w, he⟩ := h.trivialize b
  let f : X ⟶ const B (X.eval b) :=
    toConst (TopCat.ofHom ⟨_, e.continuous.snd⟩)
  have : IsIso f := by
    rw [f.isIso_iff]
    have hf : ⇑(ConcreteCategory.hom f.total) = e.trans (constHomeo B _).symm :=
      funext fun x =>
        congrArg (constHomeo B (X.eval b)).symm
          (show (X.proj x, (e x).2) = e x from Prod.ext (w x).symm rfl)
    rw [hf]
    exact Homeomorph.isHomeomorph _
  exact ⟨asIso f, fun y => congrArg Prod.snd (he y)⟩

end Trivialize

end TopFam
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
