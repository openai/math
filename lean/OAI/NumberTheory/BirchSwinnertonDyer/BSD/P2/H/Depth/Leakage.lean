module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-! Calculus of leakage on reduction. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2.H.Depth
open SharedCat

variable {A : Arith} {X X' Y Z : A.C} (d : Depth A) {S U V : Cut X} (f : X ⟶ Y)

def thru (S : Cut X) : Subobject (d.red Y) := (sat S).push (f ≫ d.π Y)

lemma leak_eq (S : Cut X) : d.leak f S = size (d.thru f S) := rfl

lemma leak_nonneg (S : Cut X) : 0 ≤ d.leak f S := size_nonneg (d.thru f S)

lemma thru_spec (S : Cut X) : d.thru f S = (d.spec S).push (d.redMap f) := by
  rw [spec, ← Subobject.push_comp,π_redMap]; rfl

lemma thru_le_spec (hs : Rational S) : d.thru f S ≤ d.spec (pushCut f S) := by
  rw [thru_spec]; exact d.spec_push_le hs f

lemma thru_comp (g : Y ⟶ Z) (S : Cut X) :
    d.thru (f ≫ g) S = (d.thru f S).push (d.redMap g) := by
  rw [thru_spec,thru_spec,redMap_comp,Subobject.push_comp]

lemma thru_as_image (S : Cut X) :
    d.thru f S = imageSubobject (d.redMap ((sat S).arrow ≫ f)) := by
  rw [thru_spec,redMap_comp,Subobject.image_comp,image_redMap_arrow]; rfl

lemma thru_mono (hu : Rational U) (h : S ≤ U) : d.thru f S ≤ d.thru f U :=
  Subobject.push_mono _ (hu.le_sat_iff.mpr ((liftCut_sat_le S).trans h))

lemma thru_sup [Neutral X] (hu : Clear U) (hv : Clear V) :
    d.thru f (U ⊔ V) = d.thru f U ⊔ d.thru f V := by
  rw [thru,hu.sat_sup hv,Subobject.push_sup]
  rfl

lemma thru_killed [Bundle Y] (hs : Rational S) (h : pushCut f S ≤ ⊥) : d.thru f S = ⊥ := by
  have hh := d.thru_le_spec f hs
  rw [le_bot_iff.mp h, spec_bot] at hh
  exact le_bot_iff.mp hh

lemma thru_split [Bundle Y] [Neutral X] (hu : Clear U) (hv : Clear V)
    (h : S ≤ U ⊔ V) (killed : pushCut f U ≤ ⊥) :
    d.thru f S ≤ d.thru f V := by
  refine (d.thru_mono f (hu.sup hv).rational h).trans ?_
  rw [thru_sup _ _ hu hv, thru_killed _ _ hu.rational killed, bot_sup_eq]

lemma thru_face (S : Cut X) (V : Cut Y) :
    d.leak (f ≫ faceπ V) S = dirDist (d.thru f S) (d.spec V) := by
  rw [leak_eq, thru_comp, ← dirDist_bot,Torsion.dirDist_push,
    Subobject.pull_bot,kernel_redMap_faceπ]

lemma leak_comp (S : Cut X) (g : Y ⟶ Z) :
    d.leak (f ≫ g) S ≤ d.leak f S := by
  rw [leak_eq,leak_eq,thru_comp]
  simpa using Torsion.dirDist_push_le (d.redMap g) (d.thru f S) ⊥

lemma leak_comp_mono (S : Cut X) (g : Y ⟶ Z) [Mono (d.redMap g)] :
    d.leak (f ≫ g) S = d.leak f S := by
  rw [leak_eq,leak_eq,thru_comp]
  simpa using Torsion.dirDist_push_mono (d.redMap g) (d.thru f S) ⊥

lemma thru_square {g : X' ⟶ Z} {V : Cut X'} {a : X ⟶ X'} {b : Y ⟶ Z}
    (eq : f ≫ b = a ≫ g) (hv : Rational V) (h : pushCut a U ≤ V) :
    (d.thru f U).push (d.redMap b) ≤ d.thru g V := by
  rw [← thru_comp,eq,thru,Category.assoc,Subobject.push_comp]
  exact Subobject.push_mono _ (hv.push_sat_le_sat h)

lemma leak_depth [Bundle Y] {d e : Depth A} (h : d ≤ e) (U : Cut X) :
    e.leak f U ≤ d.leak f U + mass Y * (e.cost - d.cost) := by
  have k : colen (d.thru f U) ≤ colen (e.thru f U) := by
    rw [thru,← π_proj h,← Category.assoc,Subobject.push_comp,colen_push]
    exact colen_anti le_sup_right
  rw [colen_eq',colen_eq',deg_red,deg_red] at k
  rw [leak_eq,leak_eq]
  linarith only [k]

lemma leak_zero {K : Cut X} [Bundle Y] (hk : Rational K) (ker : pullCut f ⊥ = K)
    (h : d.spec S ≤ d.spec K) :
    d.leak f S = 0 := by
  have hn : d.thru f S ≤ d.thru f K := by
    rw [thru_spec,thru_spec]; exact Subobject.push_mono _ h
  rw [d.thru_killed f hk (pushCut_le_iff.mpr ker.ge)] at hn
  rw [leak_eq,le_bot_iff.mp hn,size_bot]

lemma colen_cost [Bundle Y] (S : Cut X) :
    colen (d.thru f S) = mass Y * d.cost - d.leak f S := by
  rw [leak_eq,colen_eq',deg_red]

lemma thru_eq_bot (S : Cut X) :
    d.thru f S = ⊥ ↔ (sat S).push f ≤ d.down Y := by
  rw [thru,Subobject.push_comp,← le_bot_iff,Subobject.push_le_iff_le_pull,
    Subobject.pull_bot,kernel_π]

end BSD.P2.H.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
