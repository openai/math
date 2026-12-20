module
public import OAI.NumberTheory.BSD.AG.Rel.Shape
public import OAI.NumberTheory.BSD.AG.Nary.Product
import OAI.NumberTheory.BSD.AG.Space.Over

/-!
# Products over k

Bundles of projections, including block coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


variable {ι κ : Type}

namespace Shape
variable {S : Space}

/-- Extract a map to the absolute model. -/
@[implicit_reducible] def strip (f : Hom S X.sp) : Hom S X.bare :=
  (Hom.snd _ _).comp f

variable [Over k S]

/-- Give an absolute map the specified base coordinate. -/
@[implicit_reducible] def build (f : Hom S X.bare) : Hom S X.sp :=
  (base k S).pair f

theorem over_build (f : Hom S X.bare) : (build f).IsOver k := fun _ => rfl

@[simp] theorem strip_build (f : Hom S X.bare) : strip (build f) = f := rfl

theorem build_strip (f : Hom S X.sp) (hf : f.IsOver k) : build (strip f) = f := by
  rw [build,← (isOver_iff ..).mp hf]
  rfl

theorem ext_strip {f g : Hom S X.sp} (hf : f.IsOver k) (hg : g.IsOver k)
    (e : strip f = strip g) : f = g := by
  rw [← build_strip f hf,← build_strip g hg,e]

end Shape

open Shape

theorem isProd (X Y : Shape) :
    IsProd k (Map.fst (X := X) (Y := Y)).hom Map.snd.hom where
  left := Map.isOver _
  right := Map.isOver _
  lifts u v hu hv := by
    let w := build (X := X ×ₛ Y) ((strip u).pair (strip v))
    refine ⟨w, ⟨over_build _, build_strip u hu, build_strip v hv⟩, ?_⟩
    rintro z ⟨hz,e,d⟩
    dsimp only [w]
    rw [← e,← d]
    exact (build_strip z hz).symm

theorem isPi_pow (ι : Type) :
    IsPi k (fun i : ι => (Map.proj i).hom) where
  «over» _ := Map.isOver _
  lifts u hu := by
    refine ⟨build (X := pow ι) (.pi (fun i => strip (u i))),
      ⟨over_build _,fun i => build_strip (u i) (hu i)⟩,?_⟩
    rintro z ⟨hz,e⟩
    rw [← funext e]
    exact (build_strip z hz).symm

namespace Map

/-- Select coordinates. -/
@[implicit_reducible] def select (σ : κ → ι) : Map (pow ι) (pow κ) :=
  pi (proj ∘ σ)

@[simp] theorem proj_select (σ : κ → ι) (i) :
    (proj i).comp (select σ) = proj (σ i) := rfl

@[simp] theorem select_apply (σ : κ → ι) (x : (pow ι).K) (i) :
    select σ x i = x (σ i) := rfl

protected theorem Acts.select (σ : κ → ι) : (select σ).Acts (· ∘ σ) := fun _ => rfl

end Map

open Map (proj select)

/-- Partition of coordinates. -/
theorem isPi_select {J : κ → Type} (σ : ∀ j, J j → ι)
    (h : Function.Bijective (fun z : Sigma J => σ z.1 z.2)) :
    IsPi k (fun j => (select (σ j)).hom) where
  «over» _ := Map.isOver _
  lifts {T} _ u hu := by
    let e := Equiv.ofBijective _ h
    let d (z : Sigma J) := (proj z.2).hom.comp (u z.1)
    obtain ⟨w,⟨hw,he⟩,-⟩ := (isPi_pow ι).lifts (fun i => d (e.symm i))
      (fun _ => (Map.isOver _).comp (hu _))
    have hwu (j) : (select (σ j)).hom.comp w = u j :=
      (isPi_pow _).hom_ext ((Map.isOver _).comp hw) (hu j)
        (fun a => (he (e ⟨j,a⟩)).trans (congrArg d (e.symm_apply_apply ⟨j,a⟩)))
    refine ⟨w,⟨hw,hwu⟩,?_⟩
    rintro v ⟨hv,hvu⟩
    apply (isPi_pow ι).hom_ext hv hw
    intro i
    obtain ⟨⟨j,a⟩,rfl⟩ := h.2 i
    exact congrArg (proj a).hom.comp ((hvu j).trans (hwu j).symm)

theorem isPi_rows (ι κ : Type) :
    IsPi k (fun i : ι => (select (fun j : κ => (i,j))).hom) :=
  isPi_select _ (Equiv.sigmaEquivProd ι κ).bijective

theorem isPi_cols (ι κ : Type) :
    IsPi k (fun j : κ => (select (fun i : ι => (i,j))).hom) :=
  isPi_select _ ((Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm κ ι)).bijective

theorem isProd_select {μ : Type} (u : ι → μ) (v : κ → μ)
    (h : Function.Bijective (Sum.elim u v)) :
    IsProd k (select u).hom (select v).hom := by
  let J (b : Bool) := bif b then κ else ι
  let σ (b : Bool) (x : J b) := Sum.elim u v ((Equiv.sumEquivSigmaBool ι κ).symm ⟨b,x⟩)
  have hp := isPi_select σ (h.comp (Equiv.sumEquivSigmaBool ι κ).symm.bijective)
  exact (isPi_bool_iff _).mp hp

theorem isProd_sum (ι κ : Type) :
    IsProd k (select (Sum.inl : ι → ι ⊕ κ)).hom (select Sum.inr).hom :=
  isProd_select _ _ (by simpa using Function.bijective_id (α := ι ⊕ κ))

theorem isProd_surf :
    IsProd k (proj (0 : Fin 2)).hom (proj 1).hom where
  left := Map.isOver _
  right := Map.isOver _
  lifts u v hu hv := by
    obtain ⟨w,⟨hw,he⟩,uniq⟩ := (isPi_pow (Fin 2)).lifts ![u,v]
      (fun i => by fin_cases i; exact hu; exact hv)
    refine ⟨w, ⟨hw,he 0,he 1⟩, ?_⟩
    rintro z ⟨hz,h0,h1⟩
    exact uniq z ⟨hz,fun i => by fin_cases i; exact h0; exact h1⟩

end OAI.NumberTheory.BSD.C11.AuxGeom
