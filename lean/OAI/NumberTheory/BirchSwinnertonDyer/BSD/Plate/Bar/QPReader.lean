module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Bouquet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology

/-!
# Algebraic readers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

/-! ## Algebraic readers and endpoints -/

section
open Common
open scoped Common.Analytic

variable {R R' : Type} [CommRing R] [CommRing R']
variable {k : Type} [Field k]



namespace Bar

lemma rose (X : QP k) [X.space.IsAffineCurve] (e : k →+* ℂ) : Rose (X.pt e) where
  metrizable := X.space.metrizableSpace_pt e
  bouquet := curve_isBouquet X.space e
  connected := TruncPath.curve_pathConnected X.space e

lemma dot_trivial (e : R →+* ℂ) : IsDot ((QP.trivial R).pt e) :=
  ⟨⟨()⟩, ⟨fun _ _ => rfl⟩⟩

namespace Reader
variable {B X : QP R}

@[instance_reducible] def bc (S : Reader B X) (i : R →+* R') :
    Reader (B.bc i) (X.bc i) := S.map _ (QP.preserves_baseChange i)

@[instance_reducible] def pt (S : Reader B X) (e : R →+* ℂ) :
    Reader (B.pt e) (X.pt e) := S.map _ (QP.preserves_ptFunctor e)

lemma pt_bc (S : Reader B X) (i : R →+* R') (e : R' →+* ℂ) :
    (S.bc i).pt e = S.pt (e.comp i) := rfl

lemma ends (S : Reader (QP.trivial R) X) (e : R →+* ℂ) :
    (S.pt e).Ends (S.a.tip e) (S.z.tip e) := ⟨dot_trivial e, fun _ => rfl, fun _ => rfl⟩

end Reader
end Bar

end

/-! ## Pairing for algebraic readers -/

section
open Common TruncPath
open scoped Common.Analytic

variable {R : Type} [CommRing R]


namespace Bar.Reader

variable {X Y : QP R} (S : Reader (QP.trivial R) X)

/-- Pairing in a reader. -/
@[instance_reducible] def trace (e : R →+* ℂ) (d : ℕ)
    (K : Type) [CommRing K] :
    ((S.W d).pt e).B K →ₗ[K] P K d (S.a.tip e) (S.z.tip e) →ₗ[K] K :=
  (S.ends e).pair d K


@[instance_reducible] def side (T : Reader (QP.trivial R) Y) (f : X ⟶ Y)
    (ha : S.a ≫ f = T.a) (hz : S.z ≫ f = T.z) : S.Link T :=
  ⟨𝟙 _, f, by rw [ha,Category.id_comp], by rw [hz,Category.id_comp]⟩

lemma trace_side (T : Reader (QP.trivial R) Y) (f : X ⟶ Y)
    (ha : S.a ≫ f = T.a) (hz : S.z ≫ f = T.z)
    (e : R →+* ℂ) (d : ℕ) {K : Type} [CommRing K]
    (v : ((T.W d).pt e).B K) (p) :
    S.trace e d K ((((S.side T f ha hz).w d).pt e).B K v) p =
      T.trace e d K v (mapTo (f.pt e).hom (f.tip_eq ha e) (f.tip_eq hz e) p) := by
  let L := S.side T f ha hz
  have le : ((S.side T f ha hz).w d).pt e =
      (L.map _ (QP.preserves_ptFunctor e)).w d := L.map_w d _ _
  rw [le]
  exact (S.ends e).pair_link (T.ends e) _ _ rfl _ _ v p

lemma trace_i (e : R →+* ℂ) (d : ℕ) {K : Type} [CommRing K]
    (v : ((S.W d).pt e).B K) (p) :
    S.trace e (d+1) K ((((S.i d).pt e)).B K v) p =
      S.trace e d K v (trunc (Nat.le_succ d) p) :=
  (S.ends e).pair_i v p

variable {k : Type} [Field k] {X : QP k} [X.AffCurve] (S : Reader (QP.trivial k) X)
    (e : k →+* ℂ) (d : ℕ) (K : Type) [Field K]

open Function

lemma trace_left : Bijective (S.trace e d K) :=
  (S.ends e).left K (rose X e) d

lemma trace_right : Bijective (S.trace e d K).flip :=
  (S.ends e).right K (rose X e) d

end Bar.Reader

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
