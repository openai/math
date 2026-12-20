module

public import OAI.NumberTheory.BSD.C12.BLex.XPDefs
public import OAI.NumberTheory.BSD.C12.BLex.Basic
public import OAI.NumberTheory.BSD.C03.Nary
public import OAI.NumberTheory.BSD.C06.XP.Basic
public import OAI.NumberTheory.BSD.C06.XP.Base

/-!
# Bundle-valued external products: basic operations

Wrappers for the API in `OAI.NumberTheory.BSD.C06.XP.{Basic,Via,Base}`.
Includes naturality, `IsMap`, `Balanced` as bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open AG AC

variable {T : LexChart} {A : AC} [A.Tensor]

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' F'' : ∀ i, BLex (S i) A}
variable {G G' G'' : BLex T A}
variable (x : XP p F G)
variable (y : XP p F' G')
variable (z : XP p F'' G'')
variable (f : ∀ i, (F i).Hom (F' i)) (g : G.Hom G')

theorem naturality (U V : ∀ i, (S i).Obj)
    (a : ∀ i, (U i).vb ⟶ᵥ (V i).vb) :
    (x.iso V).hom ∘ᵦ G.hom (VB.Hom.prodTensor fun i => (a i).pull (p i)) =
      (Bundle.Hom.tensor fun i => (F i).map (U i) (V i) (a i)) ∘ᵦ (x.iso U).hom :=
  Bundle.Hom.ext (x.over.naturality U V a)

section

variable (d : ∀ (U : ∀ i, (S i).Obj),
    G.on (VB.prodTensor fun i => (U i).vb.pull (p i)) ≅ᵦ
      Bundle.tensor fun i => (F i).obj (U i))
variable (nat : ∀ (U V : ∀ i, (S i).Obj)
    (a : ∀ i, (U i).vb ⟶ᵥ (V i).vb),
    (d V).hom ∘ᵦ G.hom (VB.Hom.prodTensor fun i => (a i).pull (p i)) =
      (Bundle.Hom.tensor fun i => (F i).map (U i) (V i) (a i)) ∘ᵦ (d U).hom)

/-- Bundle-level constructor. -/
def ofIso : XP p F G where
  over := {
    iso U := (d U).obj
    naturality U V a := congrArg Bundle.Hom.obj (nat U V a)
  }
  gen := {
    iso U := (d U).fiber
    naturality U V a := congrArg Bundle.Hom.fiber (nat U V a)
  }
  comm U := (d U).comm

@[simp] theorem ofIso_iso (U : ∀ i, (S i).Obj) :
    (ofIso d nat).iso U = d U := rfl

end

section via

variable (U : ∀ i, (S i).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ VB.prodTensor fun i => (U i).vb.pull (p i))

def via : G.obj V ≅ᵦ Bundle.tensor fun i => (F i).obj (U i) :=
  (G.mapIso V (.ofVB _) e).trans (x.iso U)

@[simp] theorem via_obj : (x.via U V e).obj = x.over.via U V e := rfl
@[simp] theorem via_fiber : (x.via U V e).fiber = x.gen.via U V e := rfl

theorem via_hom :
    (x.via U V e).hom = (x.iso U).hom ∘ᵦ G.map V (.ofVB _) e.hom := rfl

theorem via_refl : x.via U (.ofVB _) (.refl _) = x.iso U :=
  Bundle.Iso.ext (x.over.via_refl U)

theorem via_trans (W : T.Obj) (d : W.vb ≃ᵥ V.vb) :
    x.via U W (d.trans e) = (G.mapIso W V d).trans (x.via U V e) :=
  Bundle.Iso.ext (x.over.via_trans U V e W d)

theorem via_naturality (U' : ∀ i, (S i).Obj) (V' : T.Obj)
    (e' : V'.vb ≃ᵥ VB.prodTensor fun i => (U' i).vb.pull (p i))
    (a : ∀ i, (U i).vb ⟶ᵥ (U' i).vb) (b : V.vb ⟶ᵥ V'.vb)
    (comm : e'.hom.comp b = (VB.Hom.prodTensor fun i => (a i).pull (p i)).comp e.hom) :
    (x.via U' V' e').hom ∘ᵦ G.map V V' b =
      (Bundle.Hom.tensor fun i => (F i).map (U i) (U' i) (a i)) ∘ᵦ (x.via U V e).hom :=
  Bundle.Hom.ext (x.over.via_naturality U V e U' V' e' a b comm)

variable {x y f g}

theorem IsMap.via (h : x.IsMap y f g) :
    (y.via U V e).hom ∘ᵦ g.app V =
      (Bundle.Hom.tensor fun i => (f i).app (U i)) ∘ᵦ (x.via U V e).hom :=
  Bundle.Hom.ext (h.over.via U V e)

end via

def base : G.base ≅ᵦ Bundle.tensor fun i => (F i).base :=
  x.via (fun i => (S i).baseObj) T.baseObj (Line.basePartsFrame p).iso

@[simp] theorem base_obj : x.base.obj = x.over.base := rfl
@[simp] theorem base_fiber : x.base.fiber = x.gen.base := rfl

theorem base_eq_via
    (e : T.baseObj.vb ≃ᵥ VB.prodTensor fun i => (S i).baseObj.vb.pull (p i))
    (he : e.IsPerm) :
    x.base = x.via (fun i => (S i).baseObj) T.baseObj e :=
  Bundle.Iso.ext (x.over.base_eq_via e he)

/-- External product of maps evaluated at split inputs. -/
def mapApp (U : ∀ i, (S i).Obj) :
    G.on (LexMod.splitVB p (fun i => (U i).vb)) ⟶ᵦ
      G'.on (LexMod.splitVB p (fun i => (U i).vb)) :=
  (y.iso U).symm.hom ∘ᵦ (Bundle.Hom.tensor fun i => (f i).app (U i)) ∘ᵦ (x.iso U).hom

@[simp] theorem mapApp_obj (U : ∀ i, (S i).Obj) :
    (x.mapApp y f U).obj = x.over.mapApp y.over (fun i => (f i).over) U := rfl
@[simp] theorem mapApp_fiber (U : ∀ i, (S i).Obj) :
    (x.mapApp y f U).fiber = x.gen.mapApp y.gen (fun i => (f i).gen) U := rfl

theorem mapApp_iso (U : ∀ i, (S i).Obj) :
    (y.iso U).hom ∘ᵦ x.mapApp y f U =
      (Bundle.Hom.tensor fun i => (f i).app (U i)) ∘ᵦ (x.iso U).hom :=
  Bundle.Hom.ext (x.over.mapApp_sq y.over (fun i => (f i).over) U).w

theorem mapApp_naturality (U V : ∀ i, (S i).Obj)
    (a : ∀ i, (U i).vb ⟶ᵥ (V i).vb) :
    x.mapApp y f V ∘ᵦ G.hom (LexMod.splitHom p a) =
      G'.hom (LexMod.splitHom p a) ∘ᵦ x.mapApp y f U :=
  Bundle.Hom.ext (x.over.mapApp_naturality y.over (fun i => (f i).over) U V a).w

theorem isMap_iff :
    x.IsMap y f g ↔ ∀ U, g.on _ = x.mapApp y f U := by
  constructor
  · exact fun h U => Bundle.Hom.ext (h.over.app U)
  · exact fun h => (x.over.isMap_iff y.over _ g.over).mpr
      fun U => congrArg Bundle.Hom.obj (h U)

theorem isMap_iff_iso :
    x.IsMap y f g ↔
      ∀ U, (y.iso U).hom ∘ᵦ g.on _ =
        (Bundle.Hom.tensor fun i => (f i).app (U i)) ∘ᵦ (x.iso U).hom :=
  ⟨fun h U => Bundle.Hom.ext (h U),
    fun h U => congrArg Bundle.Hom.obj (h U)⟩

theorem isMap_iff_gen :
    x.IsMap y f g ↔ x.gen.IsMap y.gen (fun i => (f i).gen) g.gen := by
  rw [isMap_iff_iso]
  exact ⟨fun h U => congrArg Bundle.Hom.fiber (h U),
    fun h U => Bundle.Hom.ext_fiber (h U)⟩

theorem isMap_id : x.IsMap x (fun i => (F i).id) G.id :=
  x.over.isMap_id

theorem isMap_id_iff {x y : XP p F G} :
    x.IsMap y (fun i => (F i).id) G.id ↔ x = y :=
  ⟨fun h => ext (LexMod.XP.isMap_id_iff.mp h), fun e => e ▸ y.isMap_id⟩

section

variable {x y z f g}

theorem IsMap.gen (h : x.IsMap y f g) :
    x.gen.IsMap y.gen (fun i => (f i).gen) g.gen :=
  (isMap_iff_gen ..).mp h

theorem IsMap.app (h : x.IsMap y f g) (U : ∀ i, (S i).Obj) :
    g.on _ = x.mapApp y f U :=
  (isMap_iff ..).mp h U

theorem IsMap.iso (h : x.IsMap y f g) (U : ∀ i, (S i).Obj) :
    (y.iso U).hom ∘ᵦ g.on _ =
      (Bundle.Hom.tensor fun i => (f i).app (U i)) ∘ᵦ (x.iso U).hom :=
  (isMap_iff_iso ..).mp h U

theorem IsMap.base (h : x.IsMap y f g) :
    y.base.hom ∘ᵦ g.base = (Bundle.Hom.tensor fun i => (f i).base) ∘ᵦ x.base.hom :=
  h.via ..

theorem IsMap.comp {f' : ∀ i, (F' i).Hom (F'' i)} {g' : G'.Hom G''}
    (h' : y.IsMap z f' g') (h : x.IsMap y f g) :
    x.IsMap z (fun i => (f' i).comp (f i)) (g'.comp g) :=
  h'.over.comp h.over

theorem IsMap.symm {e : ∀ i, (F i).Iso (F' i)} {d : G.Iso G'}
    (h : x.IsMap y (fun i => (e i).hom) d.hom) :
    y.IsMap x (fun i => (e i).symm.hom) d.symm.hom :=
  LexMod.XP.IsMap.symm (e := (fun i => (e i).over)) (h := d.over) h

end

variable (e : ∀ i, (F i).Iso (F' i)) (d : G.Iso G')

/-- Transport along input and output isomorphisms. -/
def congr : XP p F' G' where
  over := x.over.congr (fun i => (e i).over) d.over
  gen := x.gen.congr (fun i => (e i).gen) d.gen
  comm :=
    fun U =>
      ((d.on _).symm.trans ((x.iso U).trans (Bundle.Iso.tensor fun i => (e i).app (U i)))).comm

@[simp] theorem congr_over : (x.congr e d).over = x.over.congr (fun i => (e i).over) d.over := rfl
@[simp] theorem congr_gen : (x.congr e d).gen = x.gen.congr (fun i => (e i).gen) d.gen := rfl

theorem congr_iso (U : ∀ i, (S i).Obj) :
    (x.congr e d).iso U =
      (d.on _).symm.trans ((x.iso U).trans (Bundle.Iso.tensor fun i => (e i).app (U i))) := rfl

theorem isMap_congr :
    x.IsMap (x.congr e d) (fun i => (e i).hom) d.hom :=
  x.over.isMap_congr (fun i => (e i).over) d.over

theorem congr_eq_iff :
    x.congr e d = y ↔ x.IsMap y (fun i => (e i).hom) d.hom :=
  ⟨fun h => h ▸ x.isMap_congr e d,
    fun h => ext ((x.over.congr_eq_iff y.over (fun i => (e i).over) d.over).mpr h)⟩

end XP

namespace XP₂

variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' F₁'' : BLex S₁ A} {F₂ F₂' F₂'' : BLex S₂ A}
variable {G G' G'' : BLex T A}
variable (x : XP₂ p₁ p₂ F₁ F₂ G)
variable (y : XP₂ p₁ p₂ F₁' F₂' G')
variable (z : XP₂ p₁ p₂ F₁'' F₂'' G'')
variable (f₁ : F₁.Hom F₁') (f₂ : F₂.Hom F₂') (g : G.Hom G')

theorem naturality (U₁ V₁ : S₁.Obj) (U₂ V₂ : S₂.Obj)
    (a₁ : U₁.vb ⟶ᵥ V₁.vb) (a₂ : U₂.vb ⟶ᵥ V₂.vb) :
    (x.iso V₁ V₂).hom ∘ᵦ G.hom ((a₁.pull p₁).tensor (a₂.pull p₂)) =
      (F₁.map U₁ V₁ a₁ ⊗ₕᵦ F₂.map U₂ V₂ a₂) ∘ᵦ (x.iso U₁ U₂).hom :=
  Bundle.Hom.ext (x.over.naturality U₁ V₁ U₂ V₂ a₁ a₂)

section

variable (d : ∀ (U₁ : S₁.Obj) (U₂ : S₂.Obj),
    G.on ((U₁.vb.pull p₁).tensor (U₂.vb.pull p₂)) ≅ᵦ
      F₁.obj U₁ ⊗ᵦ F₂.obj U₂)
variable (nat : ∀ (U₁ V₁ : S₁.Obj) (U₂ V₂ : S₂.Obj)
    (a₁ : U₁.vb ⟶ᵥ V₁.vb) (a₂ : U₂.vb ⟶ᵥ V₂.vb),
    (d V₁ V₂).hom ∘ᵦ G.hom ((a₁.pull p₁).tensor (a₂.pull p₂)) =
      (F₁.map U₁ V₁ a₁ ⊗ₕᵦ F₂.map U₂ V₂ a₂) ∘ᵦ (d U₁ U₂).hom)

/-- Bundle-level constructor. -/
def ofIso : XP₂ p₁ p₂ F₁ F₂ G where
  over := {
    iso U₁ U₂ := (d U₁ U₂).obj
    naturality U₁ V₁ U₂ V₂ a₁ a₂ := congrArg Bundle.Hom.obj (nat U₁ V₁ U₂ V₂ a₁ a₂)
  }
  gen := {
    iso U₁ U₂ := (d U₁ U₂).fiber
    naturality U₁ V₁ U₂ V₂ a₁ a₂ := congrArg Bundle.Hom.fiber (nat U₁ V₁ U₂ V₂ a₁ a₂)
  }
  comm U₁ U₂ := (d U₁ U₂).comm

@[simp] theorem ofIso_iso (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (ofIso d nat).iso U₁ U₂ = d U₁ U₂ := rfl

end

section via

variable (U₁ : S₁.Obj) (U₂ : S₂.Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ (U₁.vb.pull p₁).tensor (U₂.vb.pull p₂))

def via : G.obj V ≅ᵦ F₁.obj U₁ ⊗ᵦ F₂.obj U₂ :=
  (G.mapIso V (.ofVB _) e).trans (x.iso U₁ U₂)

@[simp] theorem via_obj : (x.via U₁ U₂ V e).obj = x.over.via U₁ U₂ V e := rfl
@[simp] theorem via_fiber : (x.via U₁ U₂ V e).fiber = x.gen.via U₁ U₂ V e := rfl

theorem via_hom :
    (x.via U₁ U₂ V e).hom = (x.iso U₁ U₂).hom ∘ᵦ G.map V (.ofVB _) e.hom := rfl

theorem via_refl : x.via U₁ U₂ (.ofVB _) (.refl _) = x.iso U₁ U₂ :=
  Bundle.Iso.ext (x.over.via_refl U₁ U₂)

theorem via_trans (W : T.Obj) (d : W.vb ≃ᵥ V.vb) :
    x.via U₁ U₂ W (d.trans e) = (G.mapIso W V d).trans (x.via U₁ U₂ V e) :=
  Bundle.Iso.ext (x.over.via_trans U₁ U₂ V e W d)

theorem via_naturality (U₁' : S₁.Obj) (U₂' : S₂.Obj) (V' : T.Obj)
    (e' : V'.vb ≃ᵥ (U₁'.vb.pull p₁).tensor (U₂'.vb.pull p₂))
    (a₁ : U₁.vb ⟶ᵥ U₁'.vb) (a₂ : U₂.vb ⟶ᵥ U₂'.vb) (b : V.vb ⟶ᵥ V'.vb)
    (comm : e'.hom.comp b = ((a₁.pull p₁).tensor (a₂.pull p₂)).comp e.hom) :
    (x.via U₁' U₂' V' e').hom ∘ᵦ G.map V V' b =
      (F₁.map U₁ U₁' a₁ ⊗ₕᵦ F₂.map U₂ U₂' a₂) ∘ᵦ (x.via U₁ U₂ V e).hom :=
  Bundle.Hom.ext (x.over.via_naturality U₁ U₂ V e U₁' U₂' V' e' a₁ a₂ b comm)

variable {x y f₁ f₂ g}

theorem IsMap.via (h : x.IsMap y f₁ f₂ g) :
    (y.via U₁ U₂ V e).hom ∘ᵦ g.app V =
      (f₁.app U₁ ⊗ₕᵦ f₂.app U₂) ∘ᵦ (x.via U₁ U₂ V e).hom :=
  Bundle.Hom.ext (h.over.via U₁ U₂ V e)

end via

def base : G.base ≅ᵦ F₁.base ⊗ᵦ F₂.base :=
  x.via S₁.baseObj S₂.baseObj T.baseObj (Line.basePartsFrame₂ p₁ p₂).iso

@[simp] theorem base_obj : x.base.obj = x.over.base := rfl
@[simp] theorem base_fiber : x.base.fiber = x.gen.base := rfl

theorem base_eq_via
    (e : T.baseObj.vb ≃ᵥ (S₁.baseObj.vb.pull p₁).tensor (S₂.baseObj.vb.pull p₂))
    (he : e.IsPerm) :
    x.base = x.via S₁.baseObj S₂.baseObj T.baseObj e :=
  Bundle.Iso.ext (x.over.base_eq_via e he)

/-- External product of maps evaluated at split inputs. -/
def mapApp (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    G.on (LexMod.splitVB₂ p₁ p₂ U₁.vb U₂.vb) ⟶ᵦ
      G'.on (LexMod.splitVB₂ p₁ p₂ U₁.vb U₂.vb) :=
  (y.iso U₁ U₂).symm.hom ∘ᵦ (f₁.app U₁ ⊗ₕᵦ f₂.app U₂) ∘ᵦ (x.iso U₁ U₂).hom

@[simp] theorem mapApp_obj (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (x.mapApp y f₁ f₂ U₁ U₂).obj = x.over.mapApp y.over f₁.over f₂.over U₁ U₂ := rfl
@[simp] theorem mapApp_fiber (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (x.mapApp y f₁ f₂ U₁ U₂).fiber = x.gen.mapApp y.gen f₁.gen f₂.gen U₁ U₂ := rfl

theorem mapApp_iso (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (y.iso U₁ U₂).hom ∘ᵦ x.mapApp y f₁ f₂ U₁ U₂ =
      (f₁.app U₁ ⊗ₕᵦ f₂.app U₂) ∘ᵦ (x.iso U₁ U₂).hom :=
  Bundle.Hom.ext (x.over.mapApp_sq y.over f₁.over f₂.over U₁ U₂).w

theorem mapApp_naturality (U₁ V₁ : S₁.Obj) (U₂ V₂ : S₂.Obj)
    (a₁ : U₁.vb ⟶ᵥ V₁.vb) (a₂ : U₂.vb ⟶ᵥ V₂.vb) :
    x.mapApp y f₁ f₂ V₁ V₂ ∘ᵦ G.hom (LexMod.splitHom₂ p₁ p₂ a₁ a₂) =
      G'.hom (LexMod.splitHom₂ p₁ p₂ a₁ a₂) ∘ᵦ x.mapApp y f₁ f₂ U₁ U₂ :=
  Bundle.Hom.ext (x.over.mapApp_naturality y.over f₁.over f₂.over U₁ V₁ U₂ V₂ a₁ a₂).w

theorem isMap_iff :
    x.IsMap y f₁ f₂ g ↔ ∀ U₁ U₂, g.on _ = x.mapApp y f₁ f₂ U₁ U₂ := by
  constructor
  · exact fun h U₁ U₂ => Bundle.Hom.ext (h.over.app U₁ U₂)
  · exact fun h => (x.over.isMap_iff y.over _ _ g.over).mpr
      fun U₁ U₂ => congrArg Bundle.Hom.obj (h U₁ U₂)

theorem isMap_iff_iso :
    x.IsMap y f₁ f₂ g ↔
      ∀ U₁ U₂, (y.iso U₁ U₂).hom ∘ᵦ g.on _ =
        (f₁.app U₁ ⊗ₕᵦ f₂.app U₂) ∘ᵦ (x.iso U₁ U₂).hom :=
  ⟨fun h U₁ U₂ => Bundle.Hom.ext (h U₁ U₂),
    fun h U₁ U₂ => congrArg Bundle.Hom.obj (h U₁ U₂)⟩

theorem isMap_iff_gen :
    x.IsMap y f₁ f₂ g ↔ x.gen.IsMap y.gen f₁.gen f₂.gen g.gen := by
  rw [isMap_iff_iso]
  exact ⟨fun h U₁ U₂ => congrArg Bundle.Hom.fiber (h U₁ U₂),
    fun h U₁ U₂ => Bundle.Hom.ext_fiber (h U₁ U₂)⟩

theorem isMap_id : x.IsMap x F₁.id F₂.id G.id :=
  x.over.isMap_id

theorem isMap_id_iff {x y : XP₂ p₁ p₂ F₁ F₂ G} :
    x.IsMap y F₁.id F₂.id G.id ↔ x = y :=
  ⟨fun h => ext (LexMod.XP₂.isMap_id_iff.mp h), fun e => e ▸ y.isMap_id⟩

section

variable {x y z f₁ f₂ g}

theorem IsMap.gen (h : x.IsMap y f₁ f₂ g) :
    x.gen.IsMap y.gen f₁.gen f₂.gen g.gen :=
  (isMap_iff_gen ..).mp h

theorem IsMap.app (h : x.IsMap y f₁ f₂ g) (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    g.on _ = x.mapApp y f₁ f₂ U₁ U₂ :=
  (isMap_iff ..).mp h U₁ U₂

theorem IsMap.iso (h : x.IsMap y f₁ f₂ g) (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (y.iso U₁ U₂).hom ∘ᵦ g.on _ =
      (f₁.app U₁ ⊗ₕᵦ f₂.app U₂) ∘ᵦ (x.iso U₁ U₂).hom :=
  (isMap_iff_iso ..).mp h U₁ U₂

theorem IsMap.base (h : x.IsMap y f₁ f₂ g) :
    y.base.hom ∘ᵦ g.base = (f₁.base ⊗ₕᵦ f₂.base) ∘ᵦ x.base.hom :=
  h.via ..

theorem IsMap.comp {f₁' : F₁'.Hom F₁''} {f₂' : F₂'.Hom F₂''} {g' : G'.Hom G''}
    (h' : y.IsMap z f₁' f₂' g') (h : x.IsMap y f₁ f₂ g) :
    x.IsMap z (f₁'.comp f₁) (f₂'.comp f₂) (g'.comp g) :=
  h'.over.comp h.over

theorem IsMap.symm {e₁ : F₁.Iso F₁'} {e₂ : F₂.Iso F₂'} {d : G.Iso G'}
    (h : x.IsMap y e₁.hom e₂.hom d.hom) :
    y.IsMap x e₁.symm.hom e₂.symm.hom d.symm.hom :=
  LexMod.XP₂.IsMap.symm (e := e₁.over) (d := e₂.over) (h := d.over) h

end

variable (e₁ : F₁.Iso F₁') (e₂ : F₂.Iso F₂') (d : G.Iso G')

/-- Transport along input and output isomorphisms. -/
def congr : XP₂ p₁ p₂ F₁' F₂' G' where
  over := x.over.congr e₁.over e₂.over d.over
  gen := x.gen.congr e₁.gen e₂.gen d.gen
  comm :=
    fun U₁ U₂ =>
      ((d.on _).symm.trans ((x.iso U₁ U₂).trans ((e₁.app U₁).tens (e₂.app U₂)))).comm

@[simp] theorem congr_over : (x.congr e₁ e₂ d).over = x.over.congr e₁.over e₂.over d.over := rfl
@[simp] theorem congr_gen : (x.congr e₁ e₂ d).gen = x.gen.congr e₁.gen e₂.gen d.gen := rfl

theorem congr_iso (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (x.congr e₁ e₂ d).iso U₁ U₂ =
      (d.on _).symm.trans ((x.iso U₁ U₂).trans ((e₁.app U₁).tens (e₂.app U₂))) := rfl

theorem isMap_congr :
    x.IsMap (x.congr e₁ e₂ d) e₁.hom e₂.hom d.hom :=
  x.over.isMap_congr e₁.over e₂.over d.over

theorem congr_eq_iff :
    x.congr e₁ e₂ d = y ↔ x.IsMap y e₁.hom e₂.hom d.hom :=
  ⟨fun h => h ▸ x.isMap_congr e₁ e₂ d,
    fun h => ext ((x.over.congr_eq_iff y.over e₁.over e₂.over d.over).mpr h)⟩

end XP₂

section

variable {S : LexChart} (K : Type) [CommRing K] [Over K S.X] [Over K T.X]
variable (F : BLex S A) (G : BLex T A)

theorem balanced_iff :
    Balanced K F G ↔ ∀ (U : S.Obj) (V : T.Obj) (r : K),
      F.map U U (r • U.vb.id) ⊗ₕᵦ (G.obj V).id =
        (F.obj U).id ⊗ₕᵦ G.map V V (r • V.vb.id) :=
  ⟨fun h U V r => Bundle.Hom.ext (h U V r),
    fun h U V r => congrArg Bundle.Hom.obj (h U V r)⟩

theorem balanced_iff_gen : Balanced K F G ↔ LexMod.Balanced K F.gen G.gen := by
  rw [balanced_iff]
  exact ⟨fun h U V r => congrArg Bundle.Hom.fiber (h U V r),
    fun h U V r => Bundle.Hom.ext_fiber (h U V r)⟩

variable {K F G}

theorem Balanced.over (h : Balanced K F G) :
    LexMod.Balanced K F.over G.over := h

theorem Balanced.gen (h : Balanced K F G) :
    LexMod.Balanced K F.gen G.gen :=
  (balanced_iff_gen ..).mp h

theorem Balanced.map (h : Balanced K F G) (U : S.Obj) (V : T.Obj) (r : K) :
    F.map U U (r • U.vb.id) ⊗ₕᵦ (G.obj V).id =
      (F.obj U).id ⊗ₕᵦ G.map V V (r • V.vb.id) :=
  (balanced_iff ..).mp h U V r

end
end OAI.NumberTheory.BSD.BLex
