module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sail.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathTrace

/-!
# Sailing with cargo
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath QP
open scoped Common.Analytic

variable {R k V : Type} [CommRing R] [Field k]


private lemma Cord.Duel.pre_bij {G : Mesh} {X Y Z : Cord G} {f g}
    (h : X.Duel Y f) (hg : Z.Hom Y g) (hb : ∀ v, Function.Bijective (g v)) :
    X.Duel Z (fun v => (f v).compl₂ (g v)) :=
  h.over (a := fun v => LinearEquiv.ofBijective (g v) (hb v)) hg

namespace Sail

variable (a : k →+* R) (ha : a.Smooth) [(spec a ha).AffCurve]
variable (b : V → k →+* Qbar) (d : ℕ)
variable (x y z : (Sch.spec a).pt (.id k))


private lemma over_path {Y : QP R} (T : Bar.Reader (trivial R) Y)
    (i : R →+* k) [(Y.bc i).AffCurve] {X : QP k} [X.AffCurve]
    (e : X ≅ Y.bc i) {s u : X.Seat}
    (hs : s ≫ e.hom = T.a.bc i) (hu : u ≫ e.hom = T.z.bc i) :
    ((T.W d).cordFiber i b).Duel (X.path b d s u)
      (fun v => (T.trace (fiberArch i (b v)) d ℚ).compl₂
        (mapTo (e.hom.pt (arch (b v))).hom (e.hom.tip_eq hs _) (e.hom.tip_eq hu _))) :=
  (T.duel_fiber i b d).pre_bij (e.hom.path b d hs hu)
    (fun v => (tPathEquiv e hs hu d (arch (b v))).bijective)

lemma duel :
    ((boat a ha x d).cordFiber y.1 b).Duel (specPath a ha b d x y)
      (fun v => test a ha x y (arch (b v)) d ℚ) := by
  have : ((curve a ha).bc y.1).AffCurve :=
    inferInstanceAs ((spec a ha).bc (y.1.comp a)).AffCurve
  exact over_path b d (reader a ha x) y.1 (atPt a ha y)
    (atPt_a a ha x y) (atPt_z a ha x y)

variable (D : Dia (QP R))

abbrev cargo := (boat a ha x d).tensor D

def unpack (v : V) :
    ((cargo a ha d x D).cordFiber y.1 b) v ≃ₗ[ℚ]
      ((specPath a ha b d x y) v →ₗ[ℚ] (D.cordFiber y.1 b) v) :=
  ((boat a ha x d).cupQTensor D (fiberArch y.1 (b v))).symm ≪≫ₗ
    (duel a ha b d x y).tensorHom (D.cordFiber y.1 b) v


lemma pair_unpack :
    ((cargo a ha d x D).cordFiber y.1 b).Pair (specPath a ha b d x y)
      (D.cordFiber y.1 b) (fun v => (unpack a ha b d x y D v).toLinearMap) :=
  (((boat a ha x d).cordFiber_cupQTensor D y.1 b).symm.trans
    ((duel a ha b d x y).over_tensorHom (D.cordFiber y.1 b))).uncurry

variable (v : V)

lemma unpack_cup (r s p) :
    unpack a ha b d x y D v
      ((boat a ha x d).ptCup D (fiberArch y.1 (b v)) ℚ r s) p =
        test a ha x y (arch (b v)) d ℚ r p • s := by
  rw [unpack, LinearEquiv.trans_apply, ← Dia.cupQTensor_tmul,
    LinearEquiv.symm_apply_apply, Cord.Duel.tensorHom_tmul]
  rfl

variable (t : D.Threaded (.spec a (arch (b v))))

lemma unpack_step (q : PathQ (specTip a b v y) (specTip a b v z))
    (w : (((boat a ha x d).tensor D).pt (fiberArch y.1 (b v))).B ℚ) (p) :
    unpack a ha b d x z D v (((thread a ha x _ d).tensor t).step q w) (append q p) =
      t.step q (unpack a ha b d x y D v w p) := by
  induction w using Dia.cupQ_induction with
  | add _ _ ih ig => rw [map_add, map_add, LinearMap.add_apply, ih, ig, map_add,
      LinearMap.add_apply, map_add]
  | cup r s =>
    erw [Dia.Threaded.step_cup _ t q r s, unpack_cup a ha b d x z, unpack_cup, map_smul]
    congr 1
    exact test_motion a ha x y _ d z ℚ q r p


end Sail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
