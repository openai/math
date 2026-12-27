module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Steady
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Stabilization for the pane

The limit pane has the same low cohomology as a single long pane.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open SharedCat P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C}

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Cfg
variable (p : Cfg)

lemma Long.of_le {I K : Slab} (l : I ≤ K) (b : p.Long K) : p.Long I :=
  b.trans_le (sub_le_sub (Real.exp_le_exp.mpr l.2) (Real.exp_le_exp.mpr l.1))

lemma exists_long (a : ℝ) : ∃ U, p.Long U ∧ U.lo = a := by
  refine ⟨⟨a,p.T + Real.exp a⟩, ?_, rfl⟩
  change p.T < Real.exp _ - Real.exp a
  linarith [Real.add_one_le_exp (p.T + Real.exp a)]

variable [fl : Flooring p]

lemma exists_prefix : ∃ b, p.Broad (p.paneSlab b) := by
  obtain ⟨U,u,e⟩ := p.exists_long p.cap
  exact ⟨U.hi,fun i ↦ Long.of_le p ⟨(p.level_le i).trans e.ge,le_rfl⟩ u⟩

lemma exists_broad : ∃ U, p.Broad U ∧ p.level ≤ U.lo := by
  obtain ⟨b,u⟩ := p.exists_prefix
  exact ⟨_,u,le_rfl⟩

end Cfg

namespace Valid

open _root_.HomologicalComplex HomologicalComplex

variable (x : Valid X)
  {I J : Finset ℝ} {U V : Slabs}

def paneD (J : Finset ℝ) (U : Slabs) := x.sight.pane J U ⋙ PIP.const

def paneπ [fl : Flooring p] (J) (a : p.level ≤ U.lo) :
    faceIncl J ⋙ x.A ⟶ x.paneD J U where
  app s := x.cell (U.plate s.val s.property.2) (fun i _ => a i) le_rfl
  naturality _ _ f := (x.A_cell (homOfLE f.le) ..).trans (x.cell_act ..).symm

@[instance_reducible] def pnCo (J : Finset ℝ) (U : Slabs) :=
  (simplex J).cochain (x.paneD J U)

def pnπ [fl : Flooring p] (J) (a : p.level ≤ U.lo) : (co J).obj x.A ⟶ x.pnCo J U :=
  (simplex J).cochainMap (x.paneπ J a)

def pnNarrow (J) (h : U ≤ V) : x.paneD J U ⟶ x.paneD J V :=
  Functor.whiskerRight (x.sight.narrow J h) PIP.const

def pnRes (l : I ⊆ J) (h : U ≤ V) : x.pnCo J U ⟶ x.pnCo I V :=
  (simplexFaceMap l).resWith (X := x.paneD J U) (x.pnNarrow I h)

lemma pnπ_res [fl : Flooring p] (l : I ⊆ J) (h : U ≤ V) (a : p.level ≤ U.lo) (b : p.level ≤ V.lo) :
    x.pnπ J a ≫ x.pnRes l h = (faceRes 0 l).app x.A ≫ x.pnπ I b := by
  change _ = (simplexFaceMap l).res (faceIncl J ⋙ x.A) ≫ _
  rw [← Cell.FaceMap.resWith_id]
  refine (simplexFaceMap l).resWith_naturality (X := faceIncl J ⋙ x.A) (X' := x.paneD J U)
    (𝟙 _) (x.pnNarrow I h) (x.paneπ J a) (x.paneπ I b) ?_
  intro s
  exact (x.cell_act
    (show U.plate s.val s.property.2 ≤ V.plate s.val s.property.2 from ⟨le_rfl,fun i _ => h i⟩)
    (fun i _ => a i) (fun i _ => b i) le_rfl).trans
      (id_comp _).symm

def pnIso (J : Finset ℝ) (U) :
    (PIP.const.mapHomologicalComplex _).obj ((simplex J).cochain (x.sight.pane J U))
      ≅ x.pnCo J U :=
  (simplex J).cochainIso PIP.const _

lemma pn_const (J U) (n) : Pro.const.essImage ((x.pnCo J U).homology n) :=
  ⟨IP.const.obj _, ⟨(mapHomologyIso _ PIP.const n).symm ≪≫
    (homologyFunctor _ _ n).mapIso (x.pnIso J U)⟩⟩

lemma pnIso_res (l : I ⊆ J) (h : U ≤ V) :
    (PIP.const.mapHomologicalComplex _).map (x.sight.paneRes l h) ≫ (x.pnIso I V).hom =
      (x.pnIso J U).hom ≫ x.pnRes l h :=
  (simplexFaceMap l).compare_resWith PIP.const (X := x.sight.pane J U) (x.sight.narrow I h)

variable {r : Rate p}

lemma pn_exact (s : StableOn X r ↑J) (u : p.Broad U) {n : ℤ} (ne : n ≠ 1) (hn : n < J.card) :
    (x.pnCo J U).ExactAt n :=
  by
    refine ExactAt.of_iso ?_ (x.pnIso J U)
    exact (s.pane_exact le_rfl u n ne hn).map PIP.const

lemma pn_res_quasi (s : StableOn X r ↑J) (l : I ⊆ J) (m : 3 ≤ I.card)
    (h : U ≤ V) (u : p.Broad U) (v : p.Broad V) {n : ℤ} (hn : n < I.card) :
    QuasiIsoAt (x.pnRes l h) n := by
  obtain rfl|ne := eq_or_ne n 1
  · have : QuasiIsoAt (x.sight.paneRes l h) 1 := s.pane_quasi le_rfl l m u v h
    rw [← quasiIsoAt_iff_comp_left (x.pnIso J U).hom,
      ← pnIso_res, quasiIsoAt_iff_comp_right]
    infer_instance
  · rw [quasiIsoAt_iff_exactAt _ _ (x.pn_exact s u ne (by
      have := Finset.card_le_card l
      omega))]
    exact x.pn_exact (s.mono (Finset.coe_subset.mpr l)) v ne hn

variable [fl : Flooring p]

def pnTower (J : Finset ℝ) : ℝᵒᵖ ⥤ Faces J ⥤ PIP C where
  obj b := x.paneD J (p.paneSlab b.unop)
  map f := x.pnNarrow J (fun _ ↦ ⟨le_rfl, f.unop.le⟩)
  map_id _ := by
    apply NatTrans.ext; funext s
    exact (congrArg PIP.const.map (x.sight.act_id _)).trans (PIP.const.map_id _)
  map_comp _ _ := by
    apply NatTrans.ext; funext s
    exact ((PIP.const.map_comp ..).symm.trans (congrArg PIP.const.map (x.sight.act_act ..))).symm

@[instance_reducible] def pnCone (J) : Cone (x.pnTower J) where
  pt := faceIncl J ⋙ x.A
  π := {
    app := fun _ => x.paneπ J le_rfl
    naturality := by
      intro b c f
      apply NatTrans.ext; funext s
      exact (id_comp _).trans ((x.paneCone s.property.2).w f).symm
  }

def pnLimit (J) : IsLimit (x.pnCone J) :=
  evaluationJointlyReflectsLimits _ fun s => x.paneLimit s.property.2

lemma co_map (J) {a b} (f : a ⟶ b) :
    (simplex J).cochainFunctor.map ((x.pnTower J).map f) =
      x.pnRes (le_refl J) (U := p.paneSlab a.unop) (V := p.paneSlab b.unop) (fun _ ↦ ⟨le_rfl, f.unop.le⟩) :=
  (Cell.FaceMap.id_resWith ((x.pnTower J).map f)).symm

lemma pn_prefix (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    {n : ℤ} (hn : n < J.card) {b} (hb : p.Broad (p.paneSlab b)) :
    QuasiIsoAt (x.pnπ J (U := p.paneSlab b) le_rfl) n := by
  let H := homologyFunctor (PIP C) (.up ℤ) n
  have : PreservesLimitsOfShape ℝᵒᵖ H := HomologyLimit.preserves_of_exact n
  let T := (simplex J).cochainFunctor ⋙ H
  have c : (x.pnTower J ⋙ T).IsEventuallyConstantTo (op b) := by
    intro a f
    have ha : p.Broad (p.paneSlab a.unop) := fun i ↦ (hb i).trans_le
      (sub_le_sub (Real.exp_le_exp.mpr f.unop.le) le_rfl)
    change IsIso (H.map ((simplex J).cochainFunctor.map ((x.pnTower J).map f)))
    rw [x.co_map J f]
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (x.pn_res_quasi s le_rfl m _ ha hb hn)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact c.isIso_π_of_isLimit (isLimitOfPreserves T (x.pnLimit J))

lemma pn_quasi (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    {n : ℤ} (hn : n < J.card) (u : p.Broad U) (a : p.level ≤ U.lo) :
    QuasiIsoAt (x.pnπ J a) n := by
  have narrow {V W : Slabs} (v : p.Broad V) (w : p.Broad W)
      (av : p.level ≤ V.lo) (aw : p.level ≤ W.lo) (l : V ≤ W) :
      QuasiIsoAt (x.pnπ J av) n ↔ QuasiIsoAt (x.pnπ J aw) n := by
    have := x.pn_res_quasi s le_rfl m l v w hn
    have eqn := x.pnπ_res (le_refl J) l av aw
    rw [faceRes_id, NatTrans.id_app, id_comp] at eqn
    rw [← eqn, quasiIsoAt_iff_comp_right]
  obtain ⟨b,k⟩ := p.exists_prefix
  let V := U ⊓ p.paneSlab b
  have v : p.Broad V := fun i ↦ Cfg.Long.of_le p inf_le_left (u i)
  have av : p.level ≤ V.lo := fun i ↦ le_min (a i) le_rfl
  exact (narrow v u av a inf_le_left).mp
    ((narrow v k av le_rfl inf_le_right).mpr (x.pn_prefix s m hn k))

lemma A_exact (s : StableOn X r ↑J) (m : 3 ≤ J.card)
    {n : ℤ} (ne : n ≠ 1) (hn : n < J.card) :
    ((co J).obj x.A).ExactAt n := by
  obtain ⟨U,u,a⟩ := p.exists_broad
  have := x.pn_quasi s m hn u a
  exact (exactAt_iff_of_quasiIsoAt (x.pnπ J a) n).mpr (x.pn_exact s u ne hn)

lemma A_steady (s : StableOn X r ↑J) (l : I ⊆ J) (m : 3 ≤ I.card)
    {n : ℤ} (hn : n < I.card) :
    Steady l n x.A := by
  obtain ⟨U,u,a⟩ := p.exists_broad
  have := Finset.card_le_card l
  have := x.pn_quasi s (by omega) (n := n) (by omega) u a
  have := x.pn_quasi (s.mono (Finset.coe_subset.mpr l)) m hn u a
  have := x.pn_res_quasi s l m le_rfl u u hn
  have e : Holds (homologyMap (x.pnRes l (le_refl U)) n) :=
    Holds.via_const_iso (x.pn_const ..) _
  change Holds (homologyMap ((faceRes 0 l).app x.A) n)
  exact Holds.from' e _ _ (homologyMap_square (x.pnπ_res l le_rfl a a).symm n)

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
