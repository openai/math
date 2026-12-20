module

public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.C11.Script.QColumn

/-!
# Exact families represented in degree charts

A `Rep` on a Lex family assigns chart windows to the values. Validity asks
for an exact family in the sense of the graph rules: integrality on all
maps, and strictness plus injectivity/surjectivity on injections/surjections
(as always, in the vector bundle sense). The chart is a parameter, so e.g.
we can ask validity simultaneously at many probes.

```
A : F.Rep R               -- R : P.Domain
A.obj V; A.on V; A.sec L; A.base
A.Valid D                 -- D : Chart R.palette
A.QValid T                -- T : QChart ι R.palette
```
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage AG

variable {S : LexChart} {G : Stage} {P : Palette G}

namespace LexMod

structure Rep (F : LexMod S G) (R : P.Domain) where
  obj (V : S.Obj) : R.Win (F.obj V)

namespace Rep

variable {F : LexMod S G} {R : P.Domain} (A : F.Rep R)

abbrev «on» (V : VB S.X) : R.Win (F.on V) :=
  A.obj (.ofVB V)

abbrev sec (L : Line S.X) : R.Win (F.sec L) :=
  A.on L.vb

abbrev base : R.Win F.base := A.sec 0

variable [G.Full]

structure Valid (D : Chart R.palette) : Prop where
  integral (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    D.Integral (A.obj U).expr (A.obj V).expr (F.map U V f)
  satMono (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj) :
    D.SatMono (A.obj U).expr (A.obj V).expr (F.map U V f)
  strictEpi (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Surj) :
    D.StrictEpi (A.obj U).expr (A.obj V).expr (F.map U V f)

def QValid {ι : Type} [Fintype ι] (D : QChart ι R.palette) : Prop :=
  ∀ z, A.Valid (D.probe z)

namespace Valid

variable {A} {D : Chart R.palette} (h : A.Valid D) {U V W : VB S.X}
include h

lemma integral_hom (f : U ⟶ᵥ V) :
    D.Integral (A.on U).expr (A.on V).expr (F.hom f) :=
  h.integral (.ofVB U) (.ofVB V) f

lemma satMono_hom {f : U ⟶ᵥ V} (hf : f.Inj) :
    D.SatMono (A.on U).expr (A.on V).expr (F.hom f) :=
  h.satMono (.ofVB U) (.ofVB V) hf

lemma strictEpi_hom {f : U ⟶ᵥ V} (hf : f.Surj) :
    D.StrictEpi (A.on U).expr (A.on V).expr (F.hom f) :=
  h.strictEpi (.ofVB U) (.ofVB V) hf

lemma exact : F.Exact := by
  intro V
  constructor
  intro _ _ f g he
  exact ⟨(F.hom_ses he).1, (F.hom_ses he).2, (h.strictEpi_hom he.surj).surjective⟩

lemma d_ses {f : U ⟶ᵥ V} {g : V ⟶ᵥ W} (he : VB.SES f g) :
    (D.d (A.on V).expr).d ⊤ = (D.d (A.on U).expr).d ⊤ + (D.d (A.on W).expr).d ⊤ := by
  have heq : (F.hom f).range = (F.hom g).ker := (F.hom_ses he).2
  rw [(h.strictEpi_hom he.surj).d_eq, (h.satMono_hom he.inj).d_eq, heq]

lemma isom_mapIso (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    D.Isom (A.obj U).expr (A.obj V).expr (F.mapIso U V e) where
  hom := h.integral U V e.hom
  symm_hom := by rw [mapIso_symm_hom]; exact h.integral V U e.inv

lemma isom_homIso (e : U ≃ᵥ V) :
    D.Isom (A.on U).expr (A.on V).expr (F.homIso e) :=
  h.isom_mapIso (.ofVB U) (.ofVB V) e

lemma isom_toVB (V : S.Obj) :
    D.Isom (A.obj V).expr (A.on V.vb).expr (F.toVB V) :=
  h.isom_mapIso V (.ofVB _) (.refl _)

end Valid
end Rep
end LexMod

variable [G.Full] {ι : Type} [Fintype ι]

namespace QChart

variable {D : QChart ι P} {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}

lemma satMono_eq (hf : ∀ z, (D.probe z).SatMono x y f) :
    (D.d x).extd ⊤ = (D.d y).extd f.range :=
  QHerm.bot_ext fun z => by
    rw [← QDegree.extd_probe, ← QDegree.extd_probe]
    exact (hf z).eq

lemma satMono_scalar (hf : ∀ z, (D.probe z).SatMono x y f) (t ht) :
    (D.scalar t ht).SatMono x y f where
  integral := (show D.Integral x y f from fun z => (hf z).integral).scalar t ht
  injective := (hf 0).injective
  eq := by simp only [d_scalar, QDegree.extd_scalar, satMono_eq hf]

lemma strictEpi_eq (hf : ∀ z, (D.probe z).StrictEpi x y f) :
    (D.d x).extd ⊤ = (D.d x).extd f.ker + (D.d y).extd ⊤ :=
  QHerm.bot_ext fun z => by
    simp only [map_add, ← QDegree.extd_probe]
    exact (hf z).eq

lemma strictEpi_scalar (hf : ∀ z, (D.probe z).StrictEpi x y f) (t ht) :
    (D.scalar t ht).StrictEpi x y f where
  integral := (show D.Integral x y f from fun z => (hf z).integral).scalar t ht
  surjective := (hf 0).surjective
  eq := by simp only [d_scalar, QDegree.extd_scalar, strictEpi_eq hf, map_add]

lemma isom_scalar {e : P.obj x ≅ₒ P.obj y}
    (he : ∀ z, (D.probe z).Isom x y e) (t ht) :
    (D.scalar t ht).Isom x y e :=
  (satMono_scalar (fun z => (he z).satMono) t ht).isom

end QChart

namespace LexMod.Rep.QValid

variable {F : LexMod S G} {R : P.Domain} {A : F.Rep R}
  {D : QChart ι R.palette} (h : A.QValid D)
include h

lemma scalar (t ht) : A.Valid (D.scalar t ht) where
  integral U V f := QChart.Integral.scalar (fun z => (h z).integral U V f) t ht
  satMono U V _ hf := QChart.satMono_scalar (fun z => (h z).satMono U V hf) t ht
  strictEpi U V _ hf := QChart.strictEpi_scalar (fun z => (h z).strictEpi U V hf) t ht

lemma exact : F.Exact := (h 0).exact

lemma integral (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    D.Integral (A.obj U).expr (A.obj V).expr (F.map U V f) :=
  fun z => (h z).integral U V f

variable {U V W : VB S.X}

lemma integral_hom (f : U ⟶ᵥ V) :
    D.Integral (A.on U).expr (A.on V).expr (F.hom f) :=
  fun z => (h z).integral_hom f

lemma d_ses {f : U ⟶ᵥ V} {g : V ⟶ᵥ W} (he : VB.SES f g) :
    (D.d (A.on V).expr).d ⊤ = (D.d (A.on U).expr).d ⊤ + (D.d (A.on W).expr).d ⊤ :=
  QHerm.ext_eval fun z => by
    simp only [QHerm.eval_add, ← QDegree.d_probe]
    exact (h z).d_ses he

end LexMod.Rep.QValid
end OAI.NumberTheory.BSD
