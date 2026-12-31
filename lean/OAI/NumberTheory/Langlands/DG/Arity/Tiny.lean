module

public import OAI.NumberTheory.Langlands.DG.Arity.Closed.Closure
public import OAI.NumberTheory.Langlands.DG.DGCat.TR
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


open scoped ZeroObject

variable {C : DGCat} {P Q : C.Obj → Prop} {X Y Z W : C.Obj}

def Through (Q : C.Obj → Prop) (f : X ⟶ Y) : Prop :=
  ∃ T, ∃ a : X ⟶ T, ∃ b : T ⟶ Y, Q T ∧ a ≫ b = f

def Tiny (P Q : C.Obj → Prop) (Y : C.Obj) : Prop :=
  ∀ ⦃X⦄, P X → ∀ f : X ⟶ Y, Through Q f

theorem Through.post {f : X ⟶ Y} (h : Through Q f) (g : Y ⟶ Z) : Through Q (f ≫ g) := by
  obtain ⟨T,a,b,hT,rfl⟩ := h
  exact ⟨T,a,b ≫ g,hT,(Category.assoc ..).symm⟩

theorem Through.pre {f : X ⟶ Y} (h : Through Q f) (g : Z ⟶ X) : Through Q (g ≫ f) := by
  obtain ⟨T,a,b,hT,rfl⟩ := h
  exact ⟨T,g ≫ a,b,hT,Category.assoc ..⟩

variable [Stable C]

theorem Through.cancel (s : C.triCat.Stable Q)
    {i : X ⟶ Y} {j : Y ⟶ Z} (t : C.triCat.tri i j) (hz : Q Z)
    {f : Y ⟶ W} (h : Through Q (i ≫ f)) : Through Q f := by
  obtain ⟨T,a,b,hT,e⟩ := h
  obtain ⟨U,u,t₁⟩ := C.triCat.fiber a
  obtain ⟨V,v,t₂⟩ := C.triCat.cone (u ≫ i)
  obtain ⟨d,rfl⟩ := t₂.desc (k := f) (by
    rw [Category.assoc,← e,← Category.assoc,t₁.comp,zero_comp])
  exact ⟨V,v,d,s.mid (t₁.oct_ext t t₂) hT hz,rfl⟩

theorem Through.add (s : C.triCat.Stable Q)
    {f g : X ⟶ Y} (h : Through Q f) (k : Through Q g) : Through Q (f + g) := by
  obtain ⟨T,a,b,hT,rfl⟩ := h
  obtain ⟨U,u,t⟩ := C.triCat.fiber a
  apply cancel s t hT
  rw [Preadditive.comp_add,← Category.assoc,t.comp,zero_comp,zero_add]
  exact k.pre _

theorem Tiny.mid (p : C.triCat.Stable P) (s : C.triCat.Stable Q) (le : ∀ X, Q X → P X)
    (e : C.triCat.ext X Y Z) (x : Tiny P Q X) (z : Tiny P Q Z) : Tiny P Q Y := by
  obtain ⟨i,j,t⟩ := e
  intro W h f
  obtain ⟨T,a,b,hT,e⟩ := z h (f ≫ j)
  obtain ⟨U,u,k⟩ := C.triCat.fiber a
  apply Through.cancel s k hT
  obtain ⟨g,d⟩ := t.lift (k := u ≫ f) (by
    rw [Category.assoc,← e,← Category.assoc,k.comp,zero_comp])
  rw [← d]
  exact (x (p.left k.ext h (le T hT)) g).post _

theorem Tiny.susp (p : C.triCat.Stable P) (s : C.triCat.Stable Q)
    (h : Tiny P Q Y) : Tiny P Q (C.S.obj Y) := by
  intro X x f
  obtain ⟨X',⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := C.S) X
  obtain ⟨g,d⟩ := C.S.map_surjective (e.hom ≫ f)
  obtain ⟨T,a,b,hT,rfl⟩ := h
    ((p.susp (C.susp_S X')).mp (p.via_iso e.symm x)) g
  refine ⟨_, e.inv ≫ C.S.map a,C.S.map b, (s.susp (C.susp_S T)).mpr hT,?_⟩
  rw [Category.assoc,← C.S.map_comp,d,Iso.inv_hom_id_assoc]

theorem tiny_closed (p : C.triCat.Stable P) (s : C.triCat.Stable Q) (le : ∀ X, Q X → P X)
    (c : ∀ X, P X → FinSupp X) : Closed (Tiny P Q) where
  sums u h _ x := c _ x u (Through Q)
    ⟨0,0,0,s.zero,zero_comp⟩
    (fun _ _ => Through.add s)
    (fun i f => (h i x f).post _)
  cone t a b := Tiny.mid p s le (t.rot (C.susp_S _)) b (a.susp p s)

end Arity
end OAI.NumberTheory.Langlands.DG
