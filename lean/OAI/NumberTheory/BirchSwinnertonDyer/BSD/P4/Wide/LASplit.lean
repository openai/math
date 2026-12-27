module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.BandSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Expand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}


/-! ## Split exactness for Laurent arrays -/

variable [Nontrivial V]

section Point

variable {X Y Z : Wide V C} {f : X ⟶ Y} {g : Y ⟶ Z}
namespace Epic
variable (e : Epic g) (G : Y.Frame) (H : Z.Frame) (d : Y.Coords) (p : Z.Coords)
    (v : V) (s : Finset V)

def straight : Band.StraightEpic (g.localMap v) where
  straight := e.fits v
  split _ _ := e.band H v _ _

def laurent :
    SplitEpi ((g.localMap v).laurent (d.band v) (p.band v)) :=
  (e.straight H v).laurent (Frame.band G v) (Frame.band H v) _ _

theorem laurent_drop : (e.laurent G H d p v).section_.Drop 0 :=
  (e.straight H v).laurent_drop ..

def LA : SplitEpi (g.LA d p s) where
  section_ := sigmaMap (fun v : s => (e.laurent G H d p v).section_)
  id := by simp [Hom.LA,sigmaMap_comp]

theorem LA_drop : (e.LA G H d p s).section_.Drop 0 :=
  DSeq.Hom.Drop.sigmaMap fun _ => e.laurent_drop ..

end Epic

def Splitting.sigmaMap {I : Type} [Finite I] {A B D : I → DSeq C}
    {i : ∀ j, A j ⟶ B j} {p : ∀ j, B j ⟶ D j}
    (e : ∀ j, Splitting (i j) (p j)) :
    Splitting (sigmaMap i) (sigmaMap p) where
  r := DSeq.sigmaMap (fun j => (e j).r)
  s := DSeq.sigmaMap (fun j => (e j).s)
  zero := by simp [sigmaMap_comp, show ∀ j, _ from fun j => (e j).zero]
  i_r := by simp [sigmaMap_comp,Splitting.i_r]
  s_p := by simp [sigmaMap_comp,Splitting.s_p]
  total := by simp [sigmaMap_comp,← sigmaMap_add,Splitting.total]

namespace ESES
variable (e : ESES f g) (F : X.Frame) (G : Y.Frame) (H : Z.Frame)
    (c : X.Coords) (d : Y.Coords) (p : Z.Coords)
    (v : V) (s : Finset V)

def straight : Band.StraightSES (f.localMap v) (g.localMap v) where
  first := e.first v
  second := e.second v
  split _ _ := e.band F G H v _ _

def laurent :
    Splitting ((f.localMap v).laurent (c.band v) (d.band v))
      ((g.localMap v).laurent (d.band v) (p.band v)) :=
  (e.straight F G H v).laurent (Frame.band F v) (Frame.band G v) (Frame.band H v) _ _ _

theorem laurent_s :
    (e.laurent F G H c d p v).s = (e.epic.laurent G H d p v).section_ := by rfl

theorem laurent_s_drop : (e.laurent F G H c d p v).s.Drop 0 :=
  e.epic.laurent_drop G H d p v

theorem laurent_r_drop : (e.laurent F G H c d p v).r.Drop 0 :=
  (e.straight F G H v).laurent_r_drop ..

def LA : Splitting (f.LA c d s) (g.LA d p s) :=
  .sigmaMap fun v : s => e.laurent F G H c d p v

theorem LA_s : (e.LA F G H c d p s).s = (e.epic.LA G H d p s).section_ := by rfl

theorem LA_s_drop : (e.LA F G H c d p s).s.Drop 0 :=
  DSeq.Hom.Drop.sigmaMap fun _ => e.laurent_s_drop ..

theorem LA_r_drop : (e.LA F G H c d p s).r.Drop 0 :=
  DSeq.Hom.Drop.sigmaMap fun _ => e.laurent_r_drop ..

end ESES

theorem Hom.Fits.LA_drop {V : Type} [Nontrivial V] {X Y : Wide V C} {f : X ⟶ Y}
    (h : f.Fits 1) {c : X.Coords} {d : Y.Coords} {s : Finset V} :
    (f.LA c d s).Drop 0 :=
  DSeq.Hom.Drop.sigmaMap fun _ => (h _).laurent_drop ..

end Point

variable {T : TameSys C} [T.Law] {h : V → ℝ} {I : Type} {u : I → ℝ}
  {X Y Z : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
  {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {H : ∀ i, (Z i).Frame}
  {c : ∀ i, (X i).Coords} {d : ∀ i, (Y i).Coords} {p : ∀ i, (Z i).Coords}
  {s : I → Finset V} {v : I → V}

namespace Epic.Tame
variable {e : ∀ i, Epic (g i)} (he : Epic.Tame T h u e)
  (hG : Frame.Tame T h u G) (hH : Frame.Tame T h u H)
  (hd : Coords.Tame T h u d) (hp : Coords.Tame T h u p) (hg : MapTame T h u g)
include he hG hH hd hp hg

theorem laurent (mv : Moderate u fun i => h (v i)) :
    DSeq.Tame T u (fun i => ((e i).laurent (G i) (H i) (d i) (p i) (v i)).section_) :=
  Band.StraightEpic.laurent_tame (fun i => (e i).straight (H i) (v i))
    (hG.band mv) (hH.band mv) (hg.localMap mv)
    (fun _ _ r hr _ _ mk ml => ((he.reindex r).mono hr).band
      (hd.test r hr).obj ((hH.reindex r).mono hr) ((mv.comp r).mono hr) mk ml)
    (hd.band mv) (hp.band mv)

theorem LA (ms : SmallSet h u s) :
    DSeq.Tame T u (fun i => ((e i).LA (G i) (H i) (d i) (p i) (s i)).section_) :=
  .sigmaMap ms.natCard ((he.reindex Sigma.fst).laurent
    (hG.reindex _) (hH.reindex _) (hd.reindex _) (hp.reindex _) (hg.reindex _) ms.joint)

end Epic.Tame

namespace ESES.Tame
variable {e : ∀ i, ESES (f i) (g i)} (he : ESES.Tame T h u e)
  (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G) (hH : Frame.Tame T h u H)
  (hc : Coords.Tame T h u c) (hd : Coords.Tame T h u d) (hp : Coords.Tame T h u p)
  (hf : MapTame T h u f) (hg : MapTame T h u g)
include he hF hG hH hc hd hp hf hg

theorem laurent (mv : Moderate u fun i => h (v i)) :
    Splitting.HasLiteral T u
      (fun i => (e i).laurent (F i) (G i) (H i) (c i) (d i) (p i) (v i)) :=
  Band.StraightSES.laurent_tame (fun i => (e i).straight (F i) (G i) (H i) (v i))
    (hF.band mv) (hG.band mv) (hH.band mv) (hf.localMap mv) (hg.localMap mv)
    (fun _ _ r hr _ _ mk ml => ((he.reindex r).mono hr).band
      ((hF.reindex r).mono hr) ((hG.reindex r).mono hr) ((hH.reindex r).mono hr)
      ((hg.reindex r).mono hr) ((mv.comp r).mono hr) mk ml)
    (hc.band mv) (hd.band mv) (hp.band mv)

theorem LA (ms : SmallSet h u s) :
    Splitting.HasLiteral T u
      (fun i => (e i).LA (F i) (G i) (H i) (c i) (d i) (p i) (s i)) :=
  have a := (he.reindex Sigma.fst).laurent
    (hF.reindex _) (hG.reindex _) (hH.reindex _)
    (hc.reindex _) (hd.reindex _) (hp.reindex _) (hf.reindex _) (hg.reindex _) ms.joint
  ⟨.sigmaMap ms.natCard a.r,.sigmaMap ms.natCard a.s⟩

end ESES.Tame

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
