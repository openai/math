module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face

/-!
# Big span, shifted horizon and front evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category
namespace BSD.P4
open P3.Stars Rope

lemma Guarded.rim {S} (h : Guarded S) : Spaced (200 * T₀) S :=
  h.spaced.mono (by nlinarith [T₀_large])

namespace Basin
variable (B : Basin)

abbrev rim : Aster ℝ Unit → Prop := B.stars.Short (200 * T₀)

abbrev Rim := Slice.Test B.rim

lemma rim_domain : Domain B.stars B.rim := .short _ (by linarith [T₀_pos])

lemma short_rim : B.stars.Short (5 * P₀.T) ≤ B.rim :=
  fun _ h => ⟨h.1,fun i hi => (h.2 i hi).mono (by rw [P₀.T_eq]; linarith [T₀_pos])⟩

@[instance_reducible] def inlet : Renaming (short P₀) B.rim :=
  B.route B.short_rim

/-- Rim singleton. -/
@[instance_reducible] def cape (n : ℕ) : B.Rim :=
  ⟨.single (B.axis n), by
    constructor
    · apply (B.stars_valid _).mpr
      intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      exact B.live n
    · rintro i ⟨hi,ne⟩
      exact (ne (Finset.mem_singleton.mp hi)).elim⟩

@[instance_reducible] def capeCell : B.Rim :=
  B.inlet.star (P₀.cell 0 1 first)

lemma cape_le (n) {s : B.Rim} (h : {B.axis n} ⊆ s.face) : B.cape n ≤ s := by
  refine ⟨h, fun _ hb => ⟨fun i hi => hb.1 i (h hi), ?_⟩⟩
  rintro i ⟨hi,ne⟩
  exact (ne (Finset.mem_singleton.mp hi)).elim

lemma capeCell_face : B.capeCell.face = {B.axis 0} := rfl

def capeChange : B.cape 0 ⟶ B.capeCell := homOfLE (B.cape_le 0 B.capeCell_face.ge)

open SharedCat
variable {C : Type*} [Category* C]
variable {X Y : B.Rim ⥤ C} (F : FaceLimit X) (G : FaceLimit Y)

def point (n : ℕ) : F.diagram.obj {B.axis n} ⟶ X.obj (B.cape n) :=
  F.proj _ (by rfl)

@[reassoc] lemma point_map (n) {s : B.Rim} (h : {B.axis n} ⊆ s.face) :
    B.point F n ≫ X.map (homOfLE (B.cape_le n h)) = F.proj s h :=
  F.proj_map _ _

instance (n) : IsIso (B.point F n) := by
  obtain ⟨l,e⟩ := F.liftExists (s := {B.axis n})
    (fun _ h => X.map (homOfLE (B.cape_le n h.ge))) (by intros; rw [← X.map_comp]; rfl)
  refine ⟨l,F.hom_ext (fun s h => ?_), (e _ rfl).trans (X.map_id _)⟩
  rw [assoc,e s h,point_map,id_comp]

variable [Abelian C] [HasLimitsOfSize.{0,0} C]

/-- Projection on a front singleton. -/
def lip (n : ℕ) : (B.reel.obj F.diagram).X 1 ⟶ X.obj (B.cape n) :=
  B.ray F.diagram n ≫ B.point F n

@[reassoc] lemma map_lip (f : X ⟶ Y) (n) :
    (B.reel.map (F.map G f)).f 1 ≫ B.lip G n =
      B.lip F n ≫ f.app (B.cape n) := by
  rw [lip, map_ray_assoc, point, FaceLimit.map_app_proj]
  exact (assoc ..).symm

lemma lip_ext {A : C} {f g : A ⟶ (B.reel.obj F.diagram).X 1}
    (h : ∀ n, f ≫ B.lip F n = g ≫ B.lip F n) : f = g := by
  refine B.ray_ext _ fun n => (cancel_mono (B.point F n)).mp ?_
  simpa only [lip, assoc] using h n

def edge {A : C} (g : ∀ n, A ⟶ X.obj (B.cape n)) :
    A ⟶ (B.reel.obj F.diagram).X 1 :=
  B.reelOne _ fun n => g n ≫ inv (B.point F n)

@[reassoc] lemma edge_lip {A : C} (g : ∀ n, A ⟶ X.obj (B.cape n)) (n) :
    B.edge F g ≫ B.lip F n = g n := by simp [edge,lip,reelOne_ray_assoc]

/-- A horizontal section on stars. -/
structure Shoreline (X : B.Rim ⥤ C) (A : C) where
  go (s : B.Rim) : A ⟶ X.obj s
  across {s t} (h : s ≤ t) : go s ≫ X.map (homOfLE h) = go t

namespace Shoreline
variable {B} {A : C} (g : B.Shoreline X A)

def row (F : FaceLimit X) : A ⟶ (B.reel.obj F.diagram).X 1 :=
  B.edge F fun _ => g.go _

@[reassoc] lemma row_lip (n) :
    g.row F ≫ B.lip F n = g.go (B.cape n) := B.edge_lip ..

@[reassoc] lemma row_proj (n) (s : B.Rim) (h : {B.axis n} ⊆ s.face) :
    g.row F ≫ B.ray F.diagram n ≫ F.proj s h = g.go s := by
  rw [← B.point_map, ← assoc (B.ray ..)]
  exact (g.row_lip_assoc F n _).trans (g.across _)

lemma row_cycle :
    g.row F ≫ (B.reel.obj F.diagram).d 1 2 = 0 := by
  refine B.reelOne_cycle _ _ (fun n m _ i j => F.hom_ext fun s h => ?_)
  simp only [assoc]
  rw [Subsingleton.elim i (homOfLE i.le), Subsingleton.elim j (homOfLE j.le)]
  rw [F.map_proj i.le, F.map_proj j.le, ← B.point_map F n, ← B.point_map F m,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, g.across, g.across]

end Shoreline
end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
