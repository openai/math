module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wake

/-!
# Making degree-one bundled cochains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect
open scoped BSD.P4.Rect.TopWeight

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

section
variable {X Y : B.Rim ⥤ IP C}
variable (F : FaceLimit (X ⋙ Pro.const)) (G : FaceLimit (Y ⋙ Pro.const))
variable {U : IP C}

/-- Degree-one cochain from columns to singletons. -/
def surf (x : ∀ n, U ⟶ X.obj (B.cape n)) :
    Pro.const.obj U ⟶ (B.reel.obj F.diagram).X 1 :=
  B.edge F fun n => Pro.const.map (x n)

@[reassoc] lemma surf_lip (x : ∀ n, U ⟶ X.obj (B.cape n)) (n) :
    B.surf F x ≫ B.lip F n = Pro.const.map (x n) :=
  B.edge_lip ..

lemma surf_cycle (x : B.Shoreline X U) :
    B.surf F (fun n => x.go (B.cape n)) ≫ (B.reel.obj F.diagram).d 1 2 = 0 := by
  let y : B.Shoreline (X ⋙ Pro.const) (Pro.const.obj U) :=
    ⟨fun s => Pro.const.map (x.go s), fun h => by erw [Functor.comp_map,← Functor.map_comp,x.across]⟩
  exact y.row_cycle F

lemma surf_map (x : ∀ n, U ⟶ X.obj (B.cape n)) (f : X ⟶ Y) :
    B.surf F x ≫ (B.reel.map (F.map G (Functor.whiskerRight f Pro.const))).f 1 =
      B.surf G (fun n => x n ≫ f.app _) := by
  refine B.lip_ext G fun n => ?_
  rw [assoc,map_lip,surf_lip_assoc,surf_lip,Pro.const.map_comp]
  rfl

end


variable {U : IP C}

lemma surf_i (x : ∀ n, U ⟶ (B.rimX J y).obj (B.cape n)) :
    B.surf (B.foamX J y) x ≫ (B.bundle J y).i.f 1 =
      B.surf (B.foamB J y) (fun n => x n ≫ (B.rimI J y).app _) :=
  B.surf_map (B.foamX J y) (B.foamB J y) x (B.rimI J y)

lemma surf_j (x : ∀ n, U ⟶ (B.rimX J y).obj (B.cape n)) :
    B.surf (B.foamX J y) x ≫ (B.bundle J y).j.f 1 =
      B.surf (B.foamN J y) (fun n => x n ≫ (B.rimJ J y).app _) :=
  B.surf_map (B.foamX J y) (B.foamN J y) x (B.rimJ J y)

lemma surf_X (x : ∀ n, U ⟶ (B.rimX J y).obj (B.cape n)) (f : Y ⟶ Z) :
    B.surf (B.foamX J y) x ≫ (B.bundleMap J y z f).X.f 1 =
      B.surf (B.foamX J z) (fun n => x n ≫ (B.rimXMap J y z f).app _) :=
  B.surf_map (B.foamX J y) (B.foamX J z) x (B.rimXMap J y z f)

lemma surf_B (x : ∀ n, U ⟶ (B.rimB J y).obj (B.cape n)) (f : Y ⟶ Z) :
    B.surf (B.foamB J y) x ≫ (B.bundleMap J y z f).B.f 1 =
      B.surf (B.foamB J z) (fun n => x n ≫ (B.rimBMap J y z f).app _) :=
  B.surf_map (B.foamB J y) (B.foamB J z) x (B.rimBMap J y z f)

lemma surf_N (x : ∀ n, U ⟶ (B.rimN J y).obj (B.cape n)) (f : Y ⟶ Z) :
    B.surf (B.foamN J y) x ≫ (B.bundleMap J y z f).N.f 1 =
      B.surf (B.foamN J z) (fun n => x n ≫ (B.rimNMap J y z f).app _) :=
  B.surf_map (B.foamN J y) (B.foamN J z) x (B.rimNMap J y z f)


lemma surf_k_zero (x : ∀ n, U ⟶ (B.rimX J y).obj (B.cape n))
    (h : ∀ n I, p.cfg.floor ≤ I.lo → x n ≫ (B.ghost J y).see (B.cape n) I = 0) :
    B.surf (B.foamX J y) x ≫ (B.bundle J y).k.f 1 = 0 := by
  refine B.ray_ext (B.wake J y).R fun n => (B.raw J y).viaSingle _ ?_
  have ht : x n ≫ (B.ghost J y).tail (B.cape n) p.cfg.floor = 0 :=
    ((B.raw J y).E _).ext fun i => by rw [assoc,LiveBeamer.tail_get,zero_comp,h _ _ i]
  let s := B.cape n
  let r := (B.raw J y).probe (i := {B.axis n}) (B.play p s) (by rfl) _ (p.cfg.clear (B.axis n))
  change ((_ ≫ (B.reel.map (B.wake J y).k).f 1) ≫ _) ≫ r = _
  unfold r
  erw [zero_comp, zero_comp, assoc, assoc, map_ray_assoc,
    wake_probe, ← assoc (B.ray ..)]
  change _ ≫ B.lip (B.foamX J y) n ≫ _ = _
  erw [surf_lip_assoc, ← Pro.const.map_comp,ht,Functor.map_zero]

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
