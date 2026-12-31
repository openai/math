module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ObsFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.TieShelf
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! Melting snow — the observation motor and its rank law. -/
public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open CategoryTheory.Langlands
open Spindle Filter
open scoped Ac Topology

variable {I : Type} {c : Clock I} [Serre.Available.{0}]
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable (J : Ribbon C) (h : Tempered J)

@[expose] def meltJug (h : Tempered J) (v : Jug (marks c (kit C))) : Watch c C :=
  (watchPlan c C).obj (fun i ↦ J.hold (v.val i) (v.energy i)) (by
    obtain ⟨_, r, _, hv⟩ := size_iff.mp v.ok.1
    refine ⟨r, hv.mono fun i hi ↦ ?_⟩
    change len C (v.val i ⊗ₒ _) ≤ r
    rw [TensorMeasured.len_tObj, h _]
    exact hi.2)

variable [QLinear C]


def meltTie (X : Arbor c (kit C)) (i : I) :
    J.Tie (X.obj i) (X.energy i) ((mark (Frame.obs c J h) (meltJug J h) X).rep i) :=
  Node.ind (motive := fun X ↦
      J.Tie (X.obj i) (X.energy i) ((mark (Frame.obs c J h) (meltJug J h) X).rep i))
    (.unit J)
    (fun a ↦ tieShelf J a i)
    (fun v ↦ .refl J (v.val i) (v.energy i))
    (fun _ _ a b ↦ a.pair b) X

def melt : Motor (kit C) (Frame.obs c J h) where
  vert := meltJug J h
  send X Y f := (watchPlan c C).map _ _
    (fun i ↦ (meltTie J h X i).nor (meltTie J h Y i) (f i))


theorem melt_law : (melt (c := c) J h).Law where
  cong {X Y f g} _ e :=
    (watchPlan c C).map_congr_ae _ _ (e.mono fun i hi ↦
      congrArg ((meltTie J h X i).nor (meltTie J h Y i)) hi)
  add {X Y f g} _ _ := by
    simp only [melt]
    erw [← ULPlan.map_add]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_add ..
  id X := by
    simp only [melt]
    refine Eq.trans ?_ ((watchPlan c C).map_aid _)
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_aid ..
  seq {X Y Z f g} hf _ := by
    simp only [melt]
    rw [← ULPlan.map_seq]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_seq _ _ _ (.inl (congrFun hf.1 i)) _ _
  tensor {X Y Z P f g} hf _ := by
    simp only [melt]
    erw [← ULPlan.map_tensor]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_pair (meltTie J h X i) (meltTie J h Z i)
      (meltTie J h Y i) (meltTie J h P i) (.inl (congrFun hf.1 i)) _ _

  assoc X Y Z := by
    erw [← (watchPlan c C).map_tAssoc_hom]
    simp only [melt]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_assoc (meltTie J h X i) (meltTie J h Y i) (meltTie J h Z i)
  braid X Y := by
    erw [← (watchPlan c C).map_tBraid_hom]
    simp only [melt]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_braid (meltTie J h X i) (meltTie J h Y i)
  lunit X := by
    erw [← (watchPlan c C).map_tLUnit_hom]
    simp only [melt]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_lunit (meltTie J h X i)
  runit X := by
    erw [← (watchPlan c C).map_tRUnit_hom]
    simp only [melt]
    apply ULPlan.map_congr
    intro i
    exact Ribbon.Tie.nor_runit (meltTie J h X i)
  fuse a b := by
    simp only [melt]
    apply ULPlan.map_congr
    intro i
    exact shelf_nor_fuse ..
  matrix a b _ m := by
    simp only [melt]
    apply ULPlan.map_congr
    intro i
    exact shelf_nor_mat J a b i (m i)


include h
omit [Serre.Available] [QLinear C] in
private theorem tie_rk {a b} {X Y A B : C}
    (t : J.Tie X a A) (s : J.Tie Y b B) (he : a = b) (f : Mor X Y) :
    (len C).rk (t.nor s f) = (len C).rk f * Real.exp (-a) := by
  subst b
  rw [Ribbon.Tie.nor, Length.rk_epic_seq _ t.iso.hom_epic, Length.rk_seq_monic _ _ s.iso.inv_monic]
  rw [Ribbon.holdMap, rk_tensor_map, J.change_self, Length.rk_aid, h _]

theorem melt_rk
    (X Y : Arbor c (kit C)) (he : X.energy = Y.energy) (f : Arr X.obj Y.obj) :
    Tendsto (fun i ↦ (len C).rk (f i) * Real.exp (-X.energy i)) c.timer.fl
      (𝓝 ((len _).rk ((melt J h).send X Y f))) := by
  have q := (c.U.ranked_transfers (fun _ ↦ C)).rk ((melt J h).obj X) ((melt J h).obj Y)
    (fun i ↦ (meltTie J h X i).nor (meltTie J h Y i) (f i))
  exact q.congr fun i ↦ tie_rk J h _ _ (congrFun he i) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
