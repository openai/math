module

public import OAI.NumberTheory.Langlands.DG.Product

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Gr

def homWt (G H : Gr) : Module.End ℚ (G →ₗ[ℚ] H) :=
  LinearMap.compRight ℚ H.wt - LinearMap.lcomp ℚ H G.wt


variable {G H : Gr}

theorem homWt_eq_iff (f : G →ₗ[ℚ] H) (n : ℤ) :
    homWt G H f = (n:ℚ) • f ↔ OfDeg n f := by
  rw [ofDeg_iff,LinearMap.ext_iff]
  exact forall_congr' fun _ => sub_eq_iff_eq_add

/-- Graded inner Hom. -/
def hom (G H : Gr) : Gr := weigh (homWt G H)

def app : hom G H →ₗ[ℚ] G →ₗ[ℚ] H := (semisimple _).subtype

theorem hom_ext {f g : hom G H} (h : ∀ x, app f x = app g x) : f = g :=
  Subtype.ext (LinearMap.ext h)

theorem deg_hom_iff {f : hom G H} {n} :
    Deg n f ↔ OfDeg n (app f) :=
  by
    rw [←homWt_eq_iff]
    exact Subtype.ext_iff

def mkHom (f : G →ₗ[ℚ] H) (n : ℤ) (h : OfDeg n f) : hom G H :=
  ⟨f,semisimple_mem n ((homWt_eq_iff f n).mpr h)⟩

@[simp] theorem app_mkHom (f : G →ₗ[ℚ] H) (n : ℤ) (h) :
    app (mkHom f n h) = f := rfl

theorem deg_mkHom (f : G →ₗ[ℚ] H) (n : ℤ) (h) :
    Deg n (mkHom f n h) := deg_hom_iff.mpr h

def curry {A : Gr} (f : A →ₗ[ℚ] G →ₗ[ℚ] H) (n : ℤ)
    (h : ∀ m x, Deg m x → OfDeg (n+m) (f x)) :
    A →ₗ[ℚ] hom G H :=
  f.codRestrict _ (by
    intro x
    induction x using induction with
    | pure m x hx =>
      exact semisimple_mem _ ((homWt_eq_iff _ _).mpr (h _ _ hx))
    | add _ _ h k =>
      rw [map_add]
      exact add_mem h k)

@[simp] theorem app_curry {A : Gr} (f : A →ₗ[ℚ] G →ₗ[ℚ] H) n h x :
    app (curry f n h x) = f x := rfl

end Gr

theorem Deg.app {G H : Gr} {i j} {f : Gr.hom G H} (hf : Deg i f)
    {x : G} (hx : Deg j x) : Deg (i+j) (Gr.app f x) :=
  (Gr.deg_hom_iff.mp hf) hx

namespace Ch

open Gr (app)

def rawHomD (A B : Ch) : Gr.hom A B →ₗ[ℚ] A →ₗ[ℚ] B :=
  LinearMap.compRight ℚ B.d ∘ₗ app -
    LinearMap.lcomp ℚ B A.d ∘ₗ app ∘ₗ (Gr.hom A B).signs 1

theorem rawHomD_apply (A B : Ch) {m} {f : Gr.hom A B} (hf : Deg m f) (x : A) :
    rawHomD A B f x = B.d (app f x) - sign m • app f (A.d x) := by
  change _ - app ((Gr.hom A B).signs 1 f) _ = _
  rw [Gr.signs_apply _ hf,one_mul,map_smul]
  rfl

theorem rawHomD_deg (A B : Ch) (m) (f : Gr.hom A B) (hf : Deg m f) :
    OfDeg (1+m) (rawHomD A B f) := by
  intro i x hx
  rw [rawHomD_apply A B hf]
  apply Deg.sub
  · rw [show 1+m+i=m+i+1 by omega]
    exact (hf.app hx).d
  · rw [show 1+m+i=m+(i+1) by omega]
    exact (hf.app hx.d).smul _

@[reducible] def homD (A B : Ch) := Gr.curry (rawHomD A B) 1 (rawHomD_deg A B)

theorem app_homD (A B : Ch) {m} {f : Gr.hom A B} (hf : Deg m f) (x : A) :
    app (homD A B f) x = B.d (app f x) - sign m • app f (A.d x) :=
  rawHomD_apply A B hf x

theorem homD_deg (A B : Ch) {m} {f : Gr.hom A B} (hf : Deg m f) : Deg (m+1) (homD A B f) := by
  rw [add_comm]
  exact Gr.deg_hom_iff.mpr (rawHomD_deg A B _ _ hf)

@[reducible] def hom (A B : Ch) : Ch where
  toGr := Gr.hom A B
  d := homD A B
  d_deg := homD_deg A B
  dd f := by
    induction f using Gr.induction with
    | pure m f hf =>
      apply Gr.hom_ext
      intro x
      rw [app_homD A B (homD_deg A B hf),app_homD _ _ hf,app_homD _ _ hf]
      simp [sign_add]
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]

theorem app_d (A B : Ch) {m} {f : A.hom B} (hf : Deg m f) (x : A) :
    app ((A.hom B).d f) x = B.d (app f x) - sign m • app f (A.d x) :=
  app_homD A B hf x

end Ch
end OAI.NumberTheory.Langlands.DG
