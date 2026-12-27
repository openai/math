module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Stages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.CompactKernel
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES

/-!
# Simultaneous stages and short exact sequences

For row exactness of compact residues we use their presentation
on tableaux. There the SES is immediate for the plate part;
for the step part and tail part it follows by rich-diagram
exactness since we have it on short stars. To apply the
reel API we also check naturality of the stage projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat P3.Stars
open scoped QuickProLimit

universe v

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance_reducible] Tunnel.id IP.const PIP.const

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X Y Z : Raw p C} (x : Valid X) (y : Valid Y)

namespace Valid

variable (m : X ⟶ Y)

def bEhom (s a) : x.bE s a ⟶ y.bE s a where
  app j := (x.hom y m).EvMap (p.hand j) a
  naturality _ _ f := (x.hom y m).EvMap_go (((p.crew s).elem f).flow le_rfl)

def bStephom (s I) : x.bStep s I ⟶ y.bStep s I where
  app j := (x.hom y m).herePIP (markStep (p.hand j) I)
  naturality _ _ f := (x.hom y m).herePIP_square
    (Frame.Edge.eyeEdge (Eye.Edge.turn (((p.crew s).elem f).pass le_rfl)))

@[reassoc]
lemma wES_hom (s) {a} {I : Slab} (h : a ≤ I.lo) :
    limMap (x.bEhom y m s a) ≫ y.wES s h =
      x.wES s h ≫ limMap (x.bStephom y m s I) := by
  refine limit.hom_ext fun j ↦ ?_
  unfold wES
  rw [assoc, assoc, limMap_π, limMap_π, limMap_π_assoc, limMap_π_assoc]
  exact _ ≫= (x.hom y m).EvMap_get (p.hand j) h

variable [fl : Flooring p]

@[reassoc]
lemma wProbe_hom {i} (s : Scene) (hs : i ⊆ s.face) (a c) :
    (x.Rhom y m).app i ≫ y.wProbe s hs a c =
      x.wProbe s hs a c ≫ limMap (x.bEhom y m s a) := by
  refine limit.hom_ext fun j ↦ ?_
  rw [assoc, assoc, limMap_π, y.wProbe_π, x.wProbe_π_assoc]
  exact (x.hom y m).RMap_probe ..

def Pchom {i} (d : Tableau p i) : x.Pc d ⟶ y.Pc d :=
  biprod.map
    (biprod.map ((x.hom y m).herePIP (markPlate d.D)) (limMap (x.bStephom y m d.u d.mid)))
    (limMap (x.bEhom y m d.s d.y))

lemma pc_hom {i} (d : Tableau p i) :
    (x.Rhom y m).app i ≫ y.pc d = x.pc d ≫ x.Pchom y m d := by
  unfold pc Pchom
  refine biprod.hom_ext _ _ (biprod.hom_ext _ _ ?_ ?_) ?_
  all_goals simp only [assoc, biprod.map_fst, biprod.map_snd,
    biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  · unfold Rhom
    rw [(x.hom y m).RMap_RA_assoc, (x.hom y m).AMap_cell]
    rfl
  · rw [x.wProbe_hom_assoc, x.wES_hom]
  · exact x.wProbe_hom ..

end Valid

namespace RawSeq

variable {x y} {z : Valid Z} (w : RawSeq x y z)

lemma herePIP (j) : IsSES (w.a.herePIP j) (w.b.herePIP j) := by
  unfold a b
  rw [Valid.hom_herePIP, Valid.hom_herePIP]
  exact (w.exact j).map _

variable [fl : Flooring p]

lemma Pc_ses {i} (d : Tableau p i) :
    IsSES (x.Pchom y w.f d) (y.Pchom z w.g d) :=
  .biprod_map (.biprod_map (w.herePIP _) <|
    (x.bStep_rich _ _).ses (y.bStep_rich ..) (z.bStep_rich ..) _ _
      (fun j ↦ w.herePIP (markStep (p.hand j) _))) <|
    (x.bE_rich _ _).ses (y.bE_rich ..) (z.bE_rich ..) _ _
      (fun j ↦ w.EvMap (p.hand j) _)

lemma stage_R : IsSES (x.Rhom y w.f) (y.Rhom z w.g) :=
  .of_app fun i ↦ (x.pc_reel i).ses (y.pc_reel i) (z.pc_reel i) _ _
    w.Pc_ses (x.pc_hom y w.f) (y.pc_hom z w.g)

end RawSeq
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
