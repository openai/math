module

public import OAI.NumberTheory.Langlands.AG.FlagBBasic
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
public import OAI.NumberTheory.Langlands.FlagPoint.Grades

/-! # Bundles on flag varieties -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.FlagB
open CategoryTheory Submodule

variable {k : Type} [CommRing k] {X : Space k} (M : QC X) {m : ℕ} (w : Fin m → ℕ)
variable (v : Fin (m+1))

def project : FlagB M w ⟶ Grass M (Fin.partialSum w v) where
  app u := ⟨u.1, FlagPoint.project u.2 v⟩
  naturality _ _ := rfl

def F : QC (FlagB M w) :=
  (QC.pull (project M w v)).obj (Grass.K _ _)

lemma hasRank_F : (F M w v).HasRank (FlagShape.rem w v) :=
  fun _ u => FlagPoint.hasRank_F u.2 v

def ι : F M w v ⟶ (QC.pull (π M w)).obj M :=
  (QC.pull (project M w v)).map (Grass.ι _ _)

lemma injective_ι {A : CommAlgCat.{0} k} (u : FlagB M w A) :
    Function.Injective ((ι M w v).app u) :=
  Subtype.val_injective

variable (i : Fin m)

def step : F M w i.succ ⟶ F M w i.castSucc :=
  QC.Hom.mk' (fun u => inclusion (FlagPoint.step u.2 i))
    (fun _ _ _ => Subtype.ext rfl)

lemma step_ι : step M w i ≫ ι M w i.castSucc = ι M w i.succ := rfl

lemma map_grade {R S : Type} [CommRing R] [CommRing S]
    {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']
    {σ : R →+* S} {L : N →ₛₗ[σ] N'} (h : IsBC L) (x : FlagPoint R N w) :
    spanMap (spanMapRestrict L (x.F i.castSucc)) (x.grade i).kernel =
      ((FlagPoint.map h x).grade i).kernel := by
  let y := FlagPoint.map h x
  change spanMap _ _ = (y.grade i).kernel
  apply map_injective_of_injective (y.F i.castSucc).injective_subtype
  change _ = ((y.F i.succ).comap _).map _
  erw [map_comap_subtype, inf_eq_right.mpr (y.step i), ← spanMap_eq_map,
    ← spanMap_comp]
  change spanMap (L.comp (x.F i.castSucc).subtype)
    ((x.F i.succ).comap _) = _
  rw [spanMap_comp, spanMap_eq_map (f := Submodule.subtype _),
    map_comap_subtype, inf_eq_right.mpr (x.step i)]
  rfl

def grade : FlagB M w ⟶ Grass (F M w i.castSucc) (w i) where
  app u := ⟨u, FlagPoint.grade u.2 i⟩
  naturality φ u := by
    symm
    refine Grass.map_eq_iff.mpr ⟨rfl, QuotientPoint.ext ?_⟩
    exact map_grade w i (M.isBC φ rfl) u.2

def Gr : QC (FlagB M w) :=
  (QC.pull (grade M w i)).obj (Grass.Q _ _)

lemma hasRank_Gr : (Gr M w i).HasRank (w i) :=
  fun _ u => (FlagPoint.grade u.2 i).hasRank

def q : F M w i.castSucc ⟶ Gr M w i :=
  (QC.pull (grade M w i)).map (Grass.q _ _)

variable {A : CommAlgCat.{0} k} (u : FlagB M w A)

lemma surjective_q : Function.Surjective ((q M w i).app u) :=
  (FlagPoint.grade u.2 i).kernel.mkQ_surjective

lemma injective_step : Function.Injective ((step M w i).app u) := by
  intro x y h
  have := congrArg Subtype.val h
  exact Subtype.ext this

lemma exact_step_q : Function.Exact ((step M w i).app u) ((q M w i).app u) := by
  intro x
  change (FlagPoint.grade u.2 i).kernel.mkQ x = 0 ↔ _
  erw [← LinearMap.mem_ker, ker_mkQ]
  constructor
  · intro h
    exact ⟨⟨x.val, h⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

end OAI.NumberTheory.Langlands.AG.FlagB
