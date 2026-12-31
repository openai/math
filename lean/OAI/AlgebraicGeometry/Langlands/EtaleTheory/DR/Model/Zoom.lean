module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Submit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot.Capture
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Cubic

/-! Criterion for cubes. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model

open CategoryTheory NumberTheory.Langlands.AG Space QC


variable {X : Spc} (a : Plot X) {R : Type} [CommRing R]

def mark (φ : a.A →+* R) : X.obj (aff R) := a.x.app (ofRingMap φ)

lemma mark_bij : Function.Bijective (mark a (R:=R)) := by
  constructor
  · intro φ ψ h
    exact congrArg (fun f => f.hom.toRingHom) (app_injective a.x h)
  · intro x
    refine ⟨((inv a.x).app x).hom.toRingHom,?_⟩
    exact congrArg (·.app x) (IsIso.inv_hom_id a.x)

lemma app_mark (φ : a.A →+* R) {Z : Spc} (f : X ⟶ Z) :
    f.app (mark a φ) = Z.map (ofRingMap φ) (f.app a.pt) :=
  (a.x ≫ f).naturality (ofRingMap (A:=aff a.A) (B:=aff R) φ) (𝟙 _)

variable {K : Type} [Field K] {d : ℕ} (u : X ⟶ spec K)

def coords (f : X ⟶ Y K d) : Fin d → a.A :=
  (f.app a.pt).2

lemma fst_app (φ : a.A →+* R) (f : X ⟶ Y K d)
    (e : f ≫ base K d = u) :
    (f.app (mark a φ)).1 = ofRingMap (φ.comp (a.base u)) := by
  subst u; rw [app_mark]; rfl

lemma snd_app (φ : a.A →+* R) (f : X ⟶ Y K d) (l) :
    (f.app (mark a φ)).2 l = φ (coords a f l) := by
  rw [app_mark]; rfl

lemma cube (f : X ⟶ Y K d) (e : f ≫ base K d = u) (U : Set (Fin d))
    (mono : ∀ A, Function.Injective (f.app (A:=A)))
    (range : ∀ A (y : (Y K d).obj A),
      (∃ x, f.app x = y) ↔ ∀ l ∈ U, IsUnit (y.2 l)) :
    Forms.Cubic (a.base u) (coords a f) U where
  unit := (range _ _).mp ⟨a.pt,rfl⟩
  lift {R} _ g y hy := by
    obtain ⟨x,h⟩ := (range (aff R) (ofRingMap g,y)).mpr hy
    obtain ⟨φ,rfl⟩ := (mark_bij a).2 x
    have t := congrArg Prod.fst h
    rw [fst_app a u _ f e] at t
    exact ⟨φ,fun r => congrArg (fun i => i.hom r) t,
      fun l => ((snd_app ..).symm.trans (congrArg (fun z => z.2 l) h))⟩
  ext φ ψ hf hx := (mark_bij a).1 (mono _ (Prod.ext
    (by rw [fst_app a u _ _ e,fst_app a u _ _ e,RingHom.ext (f:=φ.comp _) (g:=ψ.comp _) hf])
    (funext fun l => by rw [snd_app,snd_app,hx])))

variable {Z : Spc} (b : Plot Z)

lemma coords_res (f : X ⟶ Y K d) (g : Z ⟶ X) (l) :
    a.ringMap b g (coords a f l) = coords b (g ≫ f) l :=
  a.capture_map b g
    (Gm.Func.pull f { eval := fun x => x.2 l
                      naturality := by rintro _ _ _ _ _ rfl; rfl })

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
