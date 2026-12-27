module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Calibrate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LatForm
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Vol
namespace Lat

variable {P : Probe.{0}} [P.Saturated] {X Y : Lat P}

def invoke (f : X.form ⟶ Y.form) : X ⟶ Y :=
  Lat.ofDisc X Y (Ban.homOf (Form.tgtMap f)) (Form.srcMap f) (Form.comm f).symm

end Lat
end BSD.P3.Vol

namespace BSD.P2.Realization

open Probe Stone Privacy P3 P3.Vol Subobject


variable (R : Realization) {S T : R.B.Privacy} {D E F : R.Rect}

def jZ (E : R.Rect) : (Form.srcFunctor _).obj (R.V E).form ⟶ R.q.up.W ℤ := R.embed E EW.Z
def jR (E : R.Rect) : (Form.tgtFunctor _).obj (R.V E).form ⟶ R.q.up.WR := R.archEmbed E

instance : Mono (R.jZ E) := inferInstanceAs (Mono (R.embed E EW.Z))
instance : Mono (R.jR E) := inferInstanceAs (Mono (R.archEmbed E))

lemma subfield (k : R.q ≤ S) (h : S ≤ R.rect E) :
    ∃ A : Subobject (R.V E).form,
      (A.fmap (Form.srcFunctor _)).push (R.jZ E) = S.up.group R.q.up ℤ ∧
      (A.fmap (Form.tgtFunctor _)).push (R.jR E) = S.lab R.q := by
  obtain ⟨_,s⟩ := (R.rect_width E).exists_of_le h
  let X := S.up.lattice (up_mono k) (quantized_up k s)
  let f : X.form ⟶ (R.V E).form :=
    Form.homMk _ _ (incl_natural R.q.up (up_mono h)).symm
  refine ⟨imageSubobject f, ?_,?_⟩
  · rw [fmap_image]
    exact push_ofLE (group_mono (up_mono h))
  · rw [fmap_image]
    exact push_ofLE (RGroup_mono (up_mono h))
where
  push_ofLE {X : R.sat.RAb} {A B : Subobject X} (e : A ≤ B) :
      (imageSubobject (ofLE A B e)).push B.arrow = A := by
    rw [← Subobject.image_comp,ofLE_arrow,← push_top,push_arrow_top]

lemma realApart (s : S ≤ R.rect E) (t : T ≤ R.rect E) (e : S ⊓ T = R.q) :
    S.lab R.q ⊓ T.lab R.q = ⊥ := by
  have qt := e.ge.trans inf_le_right
  obtain ⟨A,hA,kA⟩ := R.subfield (e.ge.trans inf_le_left) s
  obtain ⟨B,hB,kB⟩ := R.subfield qt t
  have w : A ⊓ B = ⊥ := by
    apply fmap_injective (Form.srcFunctor _)
    apply push_injective (R.jZ E)
    rw [fmap_inf,push_inf,hA,hB,fmap_bot,push_bot]
    rw [← group_inf (up_mono qt),← up_inf,e,group_self]
  rw [← kA,← kB]
  rw [← push_inf,← fmap_inf,w,fmap_bot,push_bot]

lemma realTest (k : R.q ≤ S) (s : S ≤ R.rect E) (f : (R.V D).form ⟶ (R.V E).form)
    (h : imageSubobject ((Form.srcFunctor _).map f ≫ R.jZ E) ≤ S.up.group R.q.up ℤ) :
    imageSubobject ((Form.tgtFunctor _).map f ≫ R.jR E) ≤ S.lab R.q := by
  obtain ⟨A,hA,kA⟩ := R.subfield k s
  rw [← hA,Subobject.image_comp,push_le_push_iff,← fmap_image,fmap_le_fmap_iff] at h
  rw [← kA,Subobject.image_comp,push_le_push_iff,← fmap_image]
  exact fmap_mono _ h

def archOut (f : R.V D ⟶ R.V E) := f.arch.hom ≫ R.archEmbed E

structure Branch (g : R.V D ⟶ R.V F) (f : R.V D ⟶ R.V E)
    (S T : R.B.Privacy) : Prop where
  apart : S ⊓ T = R.q
  left : S ≤ R.rect E
  right : T ≤ R.rect F
  first : imageSubobject (R.archOut f) ≤ S.lab R.q
  second : imageSubobject (R.archOut g - R.archOut f) ≤ T.lab R.q

variable {R} {g : R.V D ⟶ R.V F} {f : R.V D ⟶ R.V E}
open Real

lemma Branch.cost (w : R.Branch g f S T) (t u : ℝ) :
    ocost f.arch (t+u) ≤ ocost g.arch t +
      ENNReal.ofReal (R.vol E * log (1 + exp (-u))) := by
  obtain ⟨d,hs⟩ := (R.rect_width E).exists_of_le w.left
  have apart := R.realApart (w.left.trans (R.rect_mono le_sup_left))
    (w.right.trans (R.rect_mono le_sup_right)) w.apart
  rw [Ban.ocost_preimage,Ban.ocost_preimage]
  refine le_trans (h_triangle ..) (add_le_add le_rfl ?_)
  rw [R.V_ball,R.V_ball,← RAb.Part.preimage_comp,← RAb.Part.preimage_comp]
  refine (h_pre_split apart _ _ w.first w.second _ _).trans
    ((realPrice (w.apart.ge.trans inf_le_left) (w.apart.ge.trans inf_le_right) hs
      (exp_pos t).le (exp_pos (t+u))).trans ?_)
  rw [← exp_sub,show t-(t+u)= -u by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (hs.mono (R.rect_width _) w.left) (log_nonneg (le_add_of_nonneg_right (exp_pos _).le)))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
