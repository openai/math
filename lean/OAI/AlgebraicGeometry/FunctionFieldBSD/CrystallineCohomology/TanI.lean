module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
/-!
# Tangent sequence of a vector extension
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open DualNumber

namespace OAI.NumberTheory.Transcendence.AGp.UVBase

variable {S : Scheme.{0}} {A : AGp S} {R : Type} [CommRing R]
  (U : A.UVBase)

@[simp] lemma redDual_i (s : S.pt R) (v : Fin U.n → R[ε]) :
    U.E.redDual s (U.i (thick s) v) = U.i s (fun i => (v i).fst) :=
  U.map_i ..

@[simp] lemma liftDual_i (s : S.pt R) (v : Fin U.n → R) :
    U.E.liftDual s (U.i s v) = U.i (thick s) (fun i => algebraMap R _ (v i)) :=
  U.map_i ..

def tanI (s : S.pt R) : (Fin U.n → R) →ₗ[R] U.E.Tan s where
  toFun v := Tan.mk (U.i (thick s) fun i => .inr (v i)) (by
    rw [redDual_i]
    exact map_zero _)
  map_add' v w := by
    apply Tan.ext
    simp only [Tan.pt_mk, Tan.pt_add, ← map_add]
    congr 1; ext <;> simp
  map_smul' r v := by
    apply Tan.ext
    simp only [Tan.pt_mk, Tan.pt_smul, map_i]
    rfl

@[simp] lemma pt_tanI (s : S.pt R) (v : Fin U.n → R) :
    (U.tanI s v).pt = U.i (thick s) (fun i => .inr (v i)) := rfl

@[simp] lemma tanMap_tanI {R' : Type} [CommRing R'] {s : S.pt R} {s' : S.pt R'}
    (φ : R →+* R') (h : s.map φ = s') (v : Fin U.n → R) :
    U.E.tanMap φ h (U.tanI s v) = U.tanI s' (fun i => φ (v i)) := by
  apply Tan.ext
  rw [pt_tanMap, pt_tanI, pt_tanI, map_i]
  congr 1; ext <;> simp

lemma tanI_injective (s : S.pt R) : Injective (U.tanI s) := by
  intro v w e
  have := U.inj _ (show U.i _ _ = U.i _ _ from congrArg Tan.pt e)
  funext i
  exact congrArg TrivSqZeroExt.snd (congrFun this i)

@[simp] lemma tan_tanI (s : S.pt R) (v : Fin U.n → R) :
    U.p.tanPt s (U.tanI s v) = 0 :=
  Tan.ext (U.p_i ..)

@[simp] lemma tanLog_i (s : S.pt R) (v : Fin U.n → R[ε]) :
    U.E.tanLog s (U.i _ v) = U.tanI s (fun i => (v i).snd) := by
  apply Tan.ext
  rw [pt_tanLog, redDual_i, liftDual_i, ← map_sub, pt_tanI]
  congr 1; ext <;> simp

lemma tan_exact (s : S.pt R) : Exact (U.tanI s) (U.p.tanPt s) := by
  intro v
  constructor
  · intro h
    obtain ⟨w,e⟩ := (U.exact _ v.pt).mp (congrArg Tan.pt h)
    rw [← tanLog_pt v, ← e, tanLog_i]
    exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩
    apply tan_tanI

lemma tan_surjective (s : S.pt R) : Surjective (U.p.tanPt s) := by
  intro v
  obtain ⟨e,h⟩ := U.surj _ v.pt
  exact ⟨U.E.tanLog s e, by rw [← Hom.tanLog_pt,h,tanLog_pt]⟩

end OAI.NumberTheory.Transcendence.AGp.UVBase
