module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide

universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {V I K : Type}


structure Residual (X : Wide V C) where
  p : Bool → V
  diff : p false ≠ p true
  s : Bool → ℝ
  nonneg (i) : 0 ≤ s i
  J : Bool → (X ⟶ X)
  fits (i) : (J i).Fits (Fee.shift (Finsupp.single (p i) (s i)))
  comp (i j) : J i ≫ J j = J j

attribute [reassoc] Residual.comp

section Point
variable {X Y Z : Wide V C}

namespace Residual

variable (r : Residual X)

include r in
lemma nontrivial : Nontrivial V := ⟨⟨_, _, r.diff⟩⟩

lemma exists_ne (v : V) : ∃ i, v ≠ r.p i := by
  by_cases h : v = r.p false
  · exact ⟨true, h ▸ r.diff⟩
  · exact ⟨false, h⟩

abbrev pole (i : Bool) : Pole V := Finsupp.single (r.p i) (r.s i)
abbrev fee (i : Bool) : Fee V := Fee.shift (r.pole i)

lemma pole_nonneg (i) : 0 ≤ r.pole i := Finsupp.single_nonneg.mpr (r.nonneg _)

lemma fee_away {i v} (hne : v ≠ r.p i) : r.fee i v = 1 := by
  simp [fee, pole, Finsupp.single_eq_of_ne hne]

lemma fits_away {i v} (hne : v ≠ r.p i) : ((r.J i).localMap v).Fits 1 :=
  r.fee_away hne ▸ r.fits i v

def Absorbs (f : X ⟶ Y) : Prop := ∀ i, r.J i ≫ f = f

def Descends (s : Residual Y) (f : X ⟶ Y) : Prop :=
  ∀ j, r.Absorbs (f ≫ s.J j)

variable {r} {s : Residual Y} {t : Residual Z} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Absorbs.mk {i} (h : r.J i ≫ f = f) : r.Absorbs f :=
  fun _ => by rw [← h, comp_assoc]

lemma Absorbs.comp (h : r.Absorbs f) (g : Y ⟶ Z) : r.Absorbs (f ≫ g) :=
  fun i => by rw [← Category.assoc, h i]

lemma Descends.mk {i j} (h : r.J i ≫ f ≫ s.J j = f ≫ s.J j) : r.Descends s f :=
  fun k => by simpa [Category.assoc, s.comp] using (Absorbs.mk h).comp (s.J k)

lemma Descends.of_comm {i j} (h : r.J i ≫ f = f ≫ s.J j) : r.Descends s f := by
  apply Descends.mk (i:=i) (j:=j)
  rw [← Category.assoc, h, Category.assoc, s.comp]

lemma Descends.id (r : Residual X) : r.Descends r (𝟙 X) :=
  .of_comm (i:=false) (j:=false) (by simp)

lemma Descends.absorbs (h : r.Descends s f) (k : s.Absorbs g) : r.Absorbs (f ≫ g) := by
  simpa [Category.assoc, k false] using (h false).comp g

lemma Descends.comp (h : r.Descends s f) (k : s.Descends t g) : r.Descends t (f ≫ g) :=
  fun i => by rw [Category.assoc]; exact h.absorbs (k i)

end Residual

structure Endpoint (r : Residual X) where
  obj : Wide V C
  frame : obj.Frame
  proj : X ⟶ obj
  epic : Epic proj
  incl : Bool → (obj ⟶ X)
  incl_fits (i) : (incl i).Fits (r.fee i)
  proj_incl (i) : proj ≫ incl i = r.J i
  incl_proj (i) : incl i ≫ proj = 𝟙 _

namespace Endpoint

attribute [reassoc] proj_incl incl_proj

open Hom

variable {r : Residual X} {s : Residual Y} {t : Residual Z}
variable (A : Endpoint r) (B : Endpoint s) (D : Endpoint t)

instance : Epi A.proj := letI := r.nontrivial; A.epic.epi

lemma proj_fits : A.proj.Fits 1 := A.epic.fits

lemma incl_fits_away {i v} (hne : v ≠ r.p i) : ((A.incl i).localMap v).Fits 1 :=
  r.fee_away hne ▸ A.incl_fits i v

@[reassoc]
lemma J_proj (i) : r.J i ≫ A.proj = A.proj := by
  rw [← A.proj_incl, Category.assoc, incl_proj, Category.comp_id]

lemma absorbs_proj : r.Absorbs A.proj := A.J_proj

def desc (f : X ⟶ Y) : A.obj ⟶ Y := A.incl false ≫ f

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma local_allows_iff (f : A.obj ⟶ Y) {v k l} :
    (localMap (A.proj ≫ f) v).Allows k l ↔ (f.localMap v).Allows k l := by
  refine ⟨fun h => ?_, fun h => ((A.proj_fits v).refl k).comp h⟩
  obtain ⟨i,hi⟩ := r.exists_ne v
  rw [← A.incl_proj_assoc i f, localMap_comp]
  exact ((A.incl_fits_away hi).refl k).comp h

lemma allows_iff (f : A.obj ⟶ Y) {a b} :
    Allows (A.proj ≫ f) a b ↔ f.Allows a b :=
  forall_congr' fun _ => A.local_allows_iff f

lemma fits_iff (f : A.obj ⟶ Y) {μ} :
    Fits (A.proj ≫ f) μ ↔ f.Fits μ :=
  forall_congr' fun _ => forall_congr' fun _ => A.local_allows_iff f

@[reassoc]
lemma proj_desc (h : r.Absorbs f) : A.proj ≫ A.desc f = f := by
  rw [desc, proj_incl_assoc, h false]

def induce (f : X ⟶ Y) : A.obj ⟶ B.obj := A.desc (f ≫ B.proj)

@[reassoc]
lemma proj_induce (h : r.Descends s f) : A.proj ≫ A.induce B f = f ≫ B.proj :=
  A.proj_desc (h.absorbs B.absorbs_proj)

lemma descends_iff : r.Descends s f ↔ A.proj ≫ A.induce B f = f ≫ B.proj := by
  refine ⟨A.proj_induce B, fun h i j => ?_⟩
  rw [← B.proj_incl, ← Category.assoc f, ← h, Category.assoc A.proj, J_proj_assoc]

@[reassoc]
lemma induce_incl {i j} (h : r.J i ≫ f = f ≫ s.J j) : A.induce B f ≫ B.incl j = A.incl i ≫ f := by
  rw [← cancel_epi A.proj, proj_induce_assoc _ _ (.of_comm h), proj_incl_assoc, h,
    proj_incl]

lemma induce_local_allows (h : r.Descends s f) {v k l}
    (hf : (f.localMap v).Allows k l) : ((A.induce B f).localMap v).Allows k l := by
  rw [← A.local_allows_iff, proj_induce _ _ h]
  exact hf.comp ((B.proj_fits v).refl l)

lemma induce_allows (h : r.Descends s f) {a b}
    (hf : f.Allows a b) : (A.induce B f).Allows a b :=
  fun _ => A.induce_local_allows B h (hf _)

lemma induce_fits (h : r.Descends s f) {μ}
    (hf : f.Fits μ) : (A.induce B f).Fits μ :=
  fun _ _ => A.induce_local_allows B h (hf _ _)

@[simp]
lemma induce_id : A.induce A (𝟙 X) = 𝟙 _ := by
  simp [induce, desc, incl_proj]

@[reassoc]
lemma induce_comp (f : X ⟶ Y) (hg : s.Descends t g) :
    A.induce D (f ≫ g) = A.induce B f ≫ B.induce D g := by
  change A.incl false ≫ _ = (A.incl false ≫ f ≫ B.proj) ≫ B.induce D g
  simp only [Category.assoc, proj_induce _ _ hg]

variable [Nonempty V]

@[simp] lemma induce_zero : A.induce B 0 = 0 := by simp [induce, desc]
@[reassoc]
lemma induce_add (f g : X ⟶ Y) : A.induce B (f + g) = A.induce B f + A.induce B g := by
  simp [induce, desc, Preadditive.add_comp, Preadditive.comp_add]

end Endpoint
end Point

variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)
variable {X Y : I → Wide V C}

structure Residual.Tame (r : ∀ i, Residual (X i)) : Prop where
  p (j : Bool) : Moderate u (fun i => h ((r i).p j))
  s (j : Bool) : Moderate u (fun i => (r i).s j)
  J (j : Bool) : MapTame T h u (fun i => (r i).J j)

variable {r : ∀ i, Residual (X i)} {s : ∀ i, Residual (Y i)}

structure Endpoint.Tame (A : ∀ i, Endpoint (r i)) : Prop where
  residual : Residual.Tame T h u r
  frame : Frame.Tame T h u (fun i => (A i).frame)
  proj : MapTame T h u (fun i => (A i).proj)
  epic : Epic.Tame T h u (fun i => (A i).epic)
  incl (j : Bool) : MapTame T h u (fun i => (A i).incl j)

variable {T h u}

namespace Residual.Tame

variable (hr : Residual.Tame T h u r)
include hr

theorem pole (j) : SmallPole h u (fun i => (r i).pole j) := .single (hr.p _) (hr.s _)
theorem fee (j) : Fee.Tame h u (fun i => (r i).fee j) := .shift (hr.pole j)

theorem reindex (e : K → I) : Residual.Tame T h (fun k => u (e k)) (fun k => r (e k)) :=
  ⟨fun j => (hr.p j).comp e, fun j => (hr.s j).comp e, fun j => (hr.J j).reindex e⟩

theorem mono {w} (e : Poly w u) : Residual.Tame T h w r :=
  ⟨fun j => (hr.p j).mono e, fun j => (hr.s j).mono e, fun j => (hr.J j).mono e⟩

end Residual.Tame

namespace Endpoint.Tame

variable {A : ∀ i, Endpoint (r i)} {B : ∀ i, Endpoint (s i)}
variable (hA : Endpoint.Tame T h u A)
include hA

theorem reindex (e : K → I) : Endpoint.Tame T h (fun k => u (e k)) (fun k => A (e k)) :=
  ⟨hA.residual.reindex e, hA.frame.reindex e, hA.proj.reindex e, hA.epic.reindex e,
    fun j => (hA.incl j).reindex e⟩

theorem mono {w} (e : Poly w u) : Endpoint.Tame T h w A :=
  ⟨hA.residual.mono e, hA.frame.mono e, hA.proj.mono e, hA.epic.mono e, fun j => (hA.incl j).mono e⟩

variable [Nontrivial V] [T.Law] {f : ∀ i, X i ⟶ Y i}
variable {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {μ : I → Fee V}

theorem desc (hf : MapTame T h u f) (hG : Frame.Tame T h u G)
    (m : Fee.Tame h u μ) (ef : ∀ i, (f i).Fits (μ i)) :
    MapTame T h u (fun i => (A i).desc (f i)) :=
  (hA.incl false).comp hf hA.frame hG (hA.residual.fee _) m (fun i => (A i).incl_fits false) ef

theorem induce (hB : Endpoint.Tame T h u B)
    (hf : MapTame T h u f) (hF : Frame.Tame T h u F)
    (m : Fee.Tame h u μ) (ef : ∀ i, (f i).Fits (μ i)) :
    MapTame T h u (fun i => (A i).induce (B i) (f i)) :=
  hA.desc (hf.comp hB.proj hF hB.frame m (.one ..) ef (fun i => (B i).proj_fits)) hB.frame m
    (fun i => (ef i).comp (B i).proj_fits)

end Endpoint.Tame

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
