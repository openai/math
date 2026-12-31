module

public import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
public import OAI.NumberTheory.Langlands.AG.ZariskiBase
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.InvSystem.System
import OAI.NumberTheory.Langlands.AG.InvSystem.Spec

/-! # Perfections of schemes -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable (X : Space k)

namespace Space

/-- Iterated transition in the Frobenius tower. -/
def rootMap {i j : ℕ} (h : i ≤ j) : X.rootStage p j ⟶ X.rootStage p i :=
  Nat.leRec (𝟙 _) (fun {n} _ ih ↦ X.rootStep p n ≫ ih) h

@[simp] lemma rootMap_refl (i) : X.rootMap p (le_refl i) = 𝟙 _ :=
  Nat.leRec_self ..

lemma rootMap_step {i j} (h : i ≤ j) :
    X.rootMap p (Nat.le.step h) = X.rootStep p j ≫ X.rootMap p h :=
  Nat.leRec_succ _ _ h

lemma rootMap_trans {i j l} (h : i ≤ j) (h' : j ≤ l) :
    X.rootMap p h' ≫ X.rootMap p h = X.rootMap p (h.trans h') := by
  induction h' with
  | refl => simp
  | step h' ih =>
    rw [rootMap_step _ _ h', Category.assoc, ih, ← rootMap_step]

/-- The Frobenius tower. -/
def rootSystem : InvSystem k ℕ where
  obj := X.rootStage p
  map := X.rootMap p
  map_refl := X.rootMap_refl p
  map_trans := X.rootMap_trans p

lemma perfection.isLimit : (X.rootSystem p).IsLimit (perfection.π p X) where
  uniq _ _ h := RootSeq.ext (funext h)
  comm h := by
    change _ ≫ X.rootMap p h = _
    induction h with
    | refl => simp
    | step h ih =>
      rw [rootMap_step _ _ h, ← Category.assoc, perfection.π_step, ih]
  lift x h := by
    refine ⟨⟨x, ?_⟩, fun _ ↦ rfl⟩
    intro n
    have : (X.rootMap p (Nat.le_succ n)).app (x n.succ) = x n := h (Nat.le_succ n)
    rw [rootMap_step _ _ le_rfl, rootMap_refl, Category.comp_id] at this
    exact this

instance [Zariski X] (n) : Zariski (X.rootStage p n) := by
  induction n with
  | zero => assumption
  | succ n ih => rw [rootStage]; infer_instance

instance [Zariski X] : ZariskiSep (X.perfection p) where
  eq_of_locEq h := RootSeq.ext (funext fun n ↦ (h.app (perfection.π p X n)).eq)

instance [Zariski X] : Zariski (X.perfection p) := by
  refine Zariski.mk' fun {A} S h f ↦ ?_
  choose x hx using fun n ↦ Zariski.exists_glue S h (f ≫ perfection.π p X n)
  refine ⟨⟨x, ?_⟩, fun _ φ hφ ↦ RootSeq.ext (funext fun n ↦ hx n φ hφ)⟩
  intro n
  apply LocEq.eq
  refine h.mono fun φ hφ ↦ ?_
  rw [← Hom.naturality, hx _ φ hφ, hx _ φ hφ]
  exact (f.app ⟨φ,hφ⟩).step n

end Space

variable {X}

/-- Base-changing an affine along inverse Frobenius. -/
def rootSpec (A : CommAlgCat.{0} k) :
    (Spec A).baseChange (rootTwist p) ≅ Spec (restrictAlg (pfrob k p) A) where
  hom := {
    app := fun {B} φ ↦ ConcreteCategory.ofHom (C := CommAlgCat k) {
      toRingHom := φ.hom.toRingHom
      commutes' r := (φ.hom.commutes ((pfrobEquiv k p) r)).trans <|
        congrArg (algebraMap k B) ((pfrobEquiv k p).symm_apply_apply r)
    }
    naturality := fun _ _ ↦ rfl
  }
  inv := {
    app := fun {_} φ ↦ ConcreteCategory.ofHom (C := CommAlgCat k) {
      toRingHom := φ.hom.toRingHom
      commutes' r :=
        (congrArg (fun t ↦ φ.hom (algebraMap k A t))
          ((pfrobEquiv k p).apply_symm_apply r).symm).trans
          (φ.hom.commutes ((pfrobEquiv k p).symm r))
    }
    naturality := fun _ _ ↦ rfl
  }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma IsAffine.rootStage (h : IsAffine X) (n) : IsAffine (X.rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨A, ⟨e⟩⟩ := ih
    exact ⟨_, ⟨(rootSpec p A).symm ≪≫ (baseChangeFunctor _).mapIso e⟩⟩

lemma IsAffine.perfection (h : IsAffine X) : IsAffine (X.perfection p) :=
  (perfection.isLimit p X).isAffine (h.rootStage p)

instance [IsScheme X] : IsScheme (X.perfection p) where
  small := small_of_injective (PerfectEquiv.proj p X).isHomeomorph.injective
  exists_chart z := by
    obtain ⟨c, hc⟩ := Chart.cover (ptMap (perfection.proj p X) z)
    rw [← c.range_ptMap] at hc
    have : z ∈ Set.range (ptMap (c.ι.perfection p)) := by
      rw [(c.openImm.cartesian p).range_ptMap]
      exact hc
    obtain ⟨y, rfl⟩ := this
    obtain ⟨A, ⟨e⟩⟩ := (IsAffine.spec c.A).perfection p
    let f := e.hom ≫ c.ι.perfection p
    have ef : ofPoint (f.app (𝟙 _)) = f := ext_spec (ofPoint_id _)
    refine ⟨A, f.app (𝟙 _), ?_, ?_⟩
    · rw [IsChart, ef]
      exact (OpenImm.of_isIso _).comp (c.openImm.perfection p)
    · rw [← range_ptMap_ofPoint, ef]
      exact ⟨ptMap e.inv y, (ptMap_comp ..).trans (congrArg _ (ptMap_hom_inv ..))⟩

variable {A : CommAlgCat.{0} k}

lemma perfectRing_away [PerfectRing A p] (s : A) :
    PerfectRing (AwayAlg s) p :=
  (isPerfect_spec p _).mp ((openImm_toAway s).isPerfect p)

lemma core.isUnit_of_proj {s : core p A} (h : IsUnit (proj p A s)) : IsUnit s := by
  obtain ⟨ψ, e⟩ := exists_liftAway s (proj p A) h
  have := perfectRing_away p s
  have e' : toAway s ≫ lift p ψ = 𝟙 _ := ext p (by simp [e])
  have q := isUnit_comp_toAway s (lift p ψ)
  rw [e'] at q
  exact q

lemma Near.coreMap {q : PrimeSpectrum A}
    {P : ∀ {B}, (core p A ⟶ B) → Prop}
    (h : Near (primeMap (core.proj p A) q) P) :
    Near q (fun φ ↦ P (core.map p φ)) := by
  obtain ⟨s, hs, t⟩ := h
  refine ⟨core.proj p A s, hs, fun B φ hφ ↦ t _ (core.isUnit_of_proj p ?_)⟩
  change IsUnit ((core.map p φ ≫ core.proj p B) s)
  rw [core.map_proj]
  exact hφ

lemma Chart.perfectRing [IsPerfect p X] (c : Chart X) :
    PerfectRing c.A p :=
  (isPerfect_spec p _).mp (c.openImm.isPerfect p)

instance (priority := 100) [IsScheme X] [IsPerfect p X] : PerfectLocal p X := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro A x y e q
    change X (core p A) at x y
    rw [coreProj_app, coreProj_app] at e
    obtain ⟨c, hc⟩ := Chart.cover (point (X.map (core.proj p A) x) q)
    rw [← c.range_ptMap] at hc
    have hc' := hc
    rw [e, point_map] at hc'
    rw [point_map] at hc
    refine (Near.coreMap p ((c.openImm.near hc).and (c.openImm.near hc'))).mono ?_
    rintro B φ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    change X.map _ x = X.map _ y
    rw [← hu, ← hv]
    congr 1
    have := c.perfectRing p
    have := c.openImm.mono
    apply core.ext p
    apply app_injective c.ι
    change c.ι.app ((Spec c.A).map _ u) = c.ι.app ((Spec c.A).map _ v)
    rw [Hom.naturality, Hom.naturality, hu, hv, ← map_comp, ← map_comp,
      core.map_proj, map_comp, map_comp, e]
  · intro A x q
    obtain ⟨c, hc⟩ := Chart.cover (point x q)
    rw [← c.range_ptMap] at hc
    refine (c.openImm.near hc).mono ?_
    rintro B φ ⟨u, hu⟩
    have := c.perfectRing p
    refine ⟨c.ι.app (core.lift p u), ?_⟩
    erw [coreProj_app, ← Hom.naturality, Spec_map, core.lift_proj, hu]

end OAI.NumberTheory.Langlands.AG
