module

public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
public import OAI.NumberTheory.BSD.C06.Lex.Biprod
public import OAI.NumberTheory.BSD.C09.Chart.PiDefs
import OAI.NumberTheory.BSD.Cat.Form.ChartOps
import OAI.NumberTheory.BSD.C09.Chart.Pi

/-! Exact families on finite products. -/

set_option autoImplicit false
public section
namespace OAI.NumberTheory.BSD.LexMod.Rep.Valid
open ShaFiniteness Stage Obj AG

variable {C : Stage} [C.Full] {S : LexChart}
  {F : LexMod S C} {P : Palette C} {R : P.Domain}
  {A : F.Rep R} {D : Chart R.palette} (h : A.Valid D)
  {ι : Type} [Fintype ι] [d : DecidableEq ι]
include h

lemma isPiObj (U : ι → S.Obj) :
    D.IsPi (A.on (VB.pi (fun i => (U i).vb))).expr (fun i => (A.obj (U i)).expr)
      (F.piObjIso U) where
  eval i := h.integral (.ofVB _) (U i) (VB.proj (fun j => (U j).vb) i)
  single := by
    intro d' i
    have he : d' = d := Subsingleton.elim _ _
    subst d'
    convert h.integral (U i) (.ofVB _) (VB.single (fun j => (U j).vb) i) using 1
    apply Obj.Hom.ext
    intro x
    rw [Obj.Hom.comp_apply, Obj.Iso.hom_apply, piObjIso_symm_apply,
      Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [hj]

lemma isPi (U : ι → VB S.X) :
    D.IsPi (A.on (VB.pi U)).expr (fun i => (A.on (U i)).expr) (F.piIso U) :=
  h.isPiObj (fun i => .ofVB (U i))

variable {x : R.palette.Expr}

section
variable (U : ι → S.Obj) (V : S.Obj) {e : R.palette.obj x ≅ₒ C.pi fun i => F.obj (U i)}

lemma satMono_map_lift (hx : D.IsPi x (fun i => (A.obj (U i)).expr) e)
    {f : ∀ i, V.vb ⟶ᵥ (U i).vb} (hf : (VB.Hom.pi f).Inj) :
    D.SatMono (A.obj V).expr x
      (e.symm.hom.comp (Obj.Hom.pi (fun i => F.map V (U i) (f i)))) := by
  rw [← F.piObjIso_comp_map_pi U V f]
  exact ((h.isPiObj U).unique hx).satMono.comp (h.satMono V (.ofVB _) hf)

lemma strictEpi_map_desc (hx : D.IsPi x (fun i => (A.obj (U i)).expr) e)
    {f : ∀ i, (U i).vb ⟶ᵥ V.vb} (hf : (VB.Hom.copi f).Surj) :
    D.StrictEpi x (A.obj V).expr
      ((Obj.Hom.descPi (fun i => F.map (U i) V (f i))).comp e.hom) := by
  convert (h.strictEpi (.ofVB _) V hf).comp (hx.unique (h.isPiObj U)).strictEpi using 1
  rw [F.map_copi U V f]
  apply Obj.Hom.ext
  intro v
  simp [Obj.Iso.hom_apply]

end

variable {U : ι → VB S.X} {V : VB S.X} {e : R.palette.obj x ≅ₒ C.pi fun i => F.on (U i)}

lemma isom_pi (hx : D.IsPi x (fun i => (A.on (U i)).expr) e) :
    D.Isom (A.on (VB.pi U)).expr x ((F.piIso U).trans e.symm) :=
  (h.isPi U).unique hx

lemma satMono_lift (hx : D.IsPi x (fun i => (A.on (U i)).expr) e)
    {f : ∀ i, V ⟶ᵥ U i} (hf : (VB.Hom.pi f).Inj) :
    D.SatMono (A.on V).expr x (e.symm.hom.comp (Obj.Hom.pi (fun i => F.hom (f i)))) :=
  h.satMono_map_lift (fun i => .ofVB (U i)) (.ofVB V) hx hf

lemma strictEpi_desc (hx : D.IsPi x (fun i => (A.on (U i)).expr) e)
    {f : ∀ i, U i ⟶ᵥ V} (hf : (VB.Hom.copi f).Surj) :
    D.StrictEpi x (A.on V).expr ((Obj.Hom.descPi (fun i => F.hom (f i))).comp e.hom) :=
  h.strictEpi_map_desc (fun i => .ofVB (U i)) (.ofVB V) hx hf

end OAI.NumberTheory.BSD.LexMod.Rep.Valid
