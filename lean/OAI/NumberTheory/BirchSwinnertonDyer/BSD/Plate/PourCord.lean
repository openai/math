module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Crossings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.PourGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.ZipPour

/-!
# Push on cords
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k]
variable {X E : QP k} {f : X ⟶ E} {t : ℕ}

variable {V : Type} (b : V → k →+* Qbar)

/-- Push is compatible with cords. -/
theorem cord_pour {e : ∀ v, E.space.pt (arch (b v))}
    (h : ∀ v, (X.scene (arch (b v))).Feeds (E.scene (arch (b v))) t
      (e v) (f.pt (arch (b v))))
    (proj : E.Proj) (e₀ : E.space.pt (.id k))
    (he : ∀ v, E.space.map (arch (b v)) rfl e₀ = e v) :
    ((X.cord b).twist t).Hom (E.cord b) (fun v => (h v).pourL ℚ) := by
  have aux (v x) :
      inflate (E.pt (arch (b v))) ℂ (((h v).pourL ℚ).baseChange ℂ x) =
      (h v).pourL ℂ (inflate (X.pt (arch (b v))) ℂ x) := (h v).inflate_pourL ..
  refine ⟨fun {v w} (a : Mesh.Arrow b v w) x => ?_⟩
  apply inflate_injective
  rw [Cord.twist_fly, zpow_natCast, map_smul, map_smul]
  have left := (aux w _).trans (congrArg ((h w).pourL ℂ) (X.inflate_fly b a x))
  have right := (E.inflate_fly b a _).trans
    (congrArg ((a.act.zip a.h.eq).abs E ()) (aux v x))
  refine (congrArg (fun y => a.wave.val ^ t • y) left).trans (Eq.trans ?_ right.symm)
  exact ((h v).zip_pour (h w) proj e₀ (he v) (he w)
    (a.act.zip a.h.eq) a.wave (by simpa using a.act.zip_good a.h.eq)
    (a.act.zip_auto a.h.eq) _).symm

private lemma twFeed {G : Mesh} {X Y : Cord G} {f : ∀ v, X v →ₗ[ℚ] Y v}
    {t n m : ℤ} (e : n = m + t)
    (h : (X.twist t).Hom Y f) : (X.twist n).Hom (Y.twist m) f :=
  (h.twist m).comp (X.over_twist_twist t m n (by omega)).symm

private lemma projHom :
    (E.cord b).Hom (E.cordN b 1) (fun v =>
      (Betti (E.space.pt (arch (b v))) ℚ).sliceProjLinear ℚ 1) :=
  (E.cordKit b).proj 1

theorem cord_pourOne {e : ∀ v, E.space.pt (arch (b v))}
    (h : ∀ v, (X.scene (arch (b v))).Feeds (E.scene (arch (b v))) t
      (e v) (f.pt (arch (b v))))
    (proj : E.Proj) (e₀ : E.space.pt (.id k))
    (he : ∀ v, E.space.map (arch (b v)) rfl e₀ = e v)
    {n m : ℤ} (eqn : n = m + t) :
    ((X.cord b).twist n).Hom ((E.cordN b 1).twist m) (fun v => (h v).pourOne ℚ) := by
  simp only [Scene.Feeds.pourOne_eq]
  exact twFeed eqn ((projHom b).comp (cord_pour b h proj e₀ he))

theorem Scene.Feeds.cordQ_pourOne {X E : QP ℚ} {f : X ⟶ E}
    {e : E.space.pt (arch (placeQ ()))}
    (h : (X.scene (arch (placeQ ()))).Feeds (E.scene (arch (placeQ ()))) t
      e (f.pt (arch (placeQ ()))))
    (proj : E.Proj) (e₀ : E.space.pt (.id ℚ))
    (he : E.space.map (arch (placeQ ())) rfl e₀ = e)
    {n m : ℤ} (eqn : n = m + t) :
    (X.cordQ.twist n).HomQ (E.cordOne.twist m) (h.pourOne ℚ) :=
  cord_pourOne placeQ (fun _ => h) proj e₀ (fun _ => he) eqn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
