module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Local

/-!
# Restricting raw functions to opens

Equality criteria and extension lemmas.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix

variable {X Y : Scheme.{0}} {i j : Type}

namespace R0

lemma pull_eq_iff (f : Y ⟶ X) [Etale f] (a b) :
    f.r0 a = f.r0 b ↔ ∀ p : X.GeomPt, p.center ∈ Set.range f → p.r0 a = p.r0 b := by
  constructor
  · intro e p hp
    obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
    exact (cart f q a b).mp (congrArg q.r0 e)
  · exact fun e ↦ ext fun q ↦ (cart f q a b).mpr (e _ ⟨_,(q.center_push f).symm⟩)

lemma restrict_eq_iff (U : X.Opens) (a b) :
    U.ι.r0 a = U.ι.r0 b ↔ ∀ p : X.GeomPt, p.center ∈ U → p.r0 a = p.r0 b := by
  rw [pull_eq_iff, U.range_ι]
  rfl

end R0

namespace R1

lemma pull_eq_iff (f : Y ⟶ X) [Etale f] (a b) :
    f.r1 a = f.r1 b ↔ ∀ p : X.GeomPt, p.center ∈ Set.range f → p.r1 a = p.r1 b := by
  constructor
  · intro e p hp
    obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
    exact (cart f q a b).mp (congrArg q.r1 e)
  · exact fun e ↦ ext fun q ↦ (cart f q a b).mpr (e _ ⟨_,(q.center_push f).symm⟩)

lemma restrict_eq_iff (U : X.Opens) (a b) :
    U.ι.r1 a = U.ι.r1 b ↔ ∀ p : X.GeomPt, p.center ∈ U → p.r1 a = p.r1 b := by
  rw [pull_eq_iff, U.range_ι]
  rfl

end R1

namespace R2

lemma pull_eq_iff (f : Y ⟶ X) [Etale f] (a b) :
    f.r2 a = f.r2 b ↔ ∀ p : X.GeomPt, p.center ∈ Set.range f → p.r2 a = p.r2 b := by
  constructor
  · intro e p hp
    obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
    exact (cart f q a b).mp (congrArg q.r2 e)
  · exact fun e ↦ ext fun q ↦ (cart f q a b).mpr (e _ ⟨_,(q.center_push f).symm⟩)

lemma restrict_eq_iff (U : X.Opens) (a b) :
    U.ι.r2 a = U.ι.r2 b ↔ ∀ p : X.GeomPt, p.center ∈ U → p.r2 a = p.r2 b := by
  rw [pull_eq_iff, U.range_ι]
  rfl

end R2

lemma R0.pull_vec_eq_iff (f : Y ⟶ X) [Etale f] (s t : i → X.R0) :
    f.r0 ∘ s = f.r0 ∘ t ↔
      ∀ p : X.GeomPt, p.center ∈ Set.range f → p.r0 ∘ s = p.r0 ∘ t := by
  simp only [funext_iff, Function.comp_apply, R0.pull_eq_iff]
  exact ⟨fun h p hp a ↦ h a p hp, fun h a p hp ↦ h p hp a⟩

lemma R0.restrict_vec_eq_iff (U : X.Opens) (s t : i → X.R0) :
    U.ι.r0 ∘ s = U.ι.r0 ∘ t ↔
      ∀ p : X.GeomPt, p.center ∈ U → p.r0 ∘ s = p.r0 ∘ t := by
  rw [R0.pull_vec_eq_iff, U.range_ι]
  rfl

lemma R1.pull_vec_eq_iff (f : Y ⟶ X) [Etale f] (s t : i → X.R1) :
    f.r1 ∘ s = f.r1 ∘ t ↔
      ∀ p : X.GeomPt, p.center ∈ Set.range f → p.r1 ∘ s = p.r1 ∘ t := by
  simp only [funext_iff, Function.comp_apply, R1.pull_eq_iff]
  exact ⟨fun h p hp a ↦ h a p hp, fun h a p hp ↦ h p hp a⟩

lemma R1.restrict_vec_eq_iff (U : X.Opens) (s t : i → X.R1) :
    U.ι.r1 ∘ s = U.ι.r1 ∘ t ↔
      ∀ p : X.GeomPt, p.center ∈ U → p.r1 ∘ s = p.r1 ∘ t := by
  rw [R1.pull_vec_eq_iff, U.range_ι]
  rfl

lemma Hom.geom_push_injective_mono (f : Y ⟶ X) [Mono f] :
    Injective (fun q : Y.GeomPt ↦ q.push f) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ e
  obtain rfl : i = j := congrArg OverPoint.idx e
  exact congrArg (OverPoint.mk _) ((cancel_mono f).mp (eq_of_heq (OverPoint.mk.inj e).2))

lemma R0.lift_open (f : Y ⟶ X) [IsOpenImmersion f] (b : Y.R0) (a : X.R0) :
    ∃ c, f.r0 c = b ∧
      ∀ p : X.GeomPt, p.center ∉ Set.range f → p.r0 c = p.r0 a := by
  choose t ht using fun q : Y.GeomPt ↦
    ((q.bijective_mapO f).2.comp (surjective_eval (q.push f))) (q.r0 b)
  let v := extend (fun q : Y.GeomPt ↦ q.push f) t (fun _ ↦ a)
  refine ⟨mk (fun p ↦ p.r0 (v p)), ext fun q ↦ ?_, fun p h ↦ ?_⟩
  · rw [eval_r0, r0_mk]
    dsimp only [v]
    rw [f.geom_push_injective_mono.extend_apply]
    exact ht q
  · rw [r0_mk]
    have e : ¬ ∃ q : Y.GeomPt, q.push f = p := by
      rintro ⟨q,rfl⟩
      exact h ⟨_,(q.center_push f).symm⟩
    simp only [v, Function.extend, dite_eq_right e]

lemma Hom.r0_surjective_open (f : Y ⟶ X) [IsOpenImmersion f] : Function.Surjective f.r0 :=
  fun b ↦ (R0.lift_open f b 0).imp fun _ ↦ And.left

lemma R0.lift_vec_open (f : Y ⟶ X) [IsOpenImmersion f] (s : i → Y.R0) :
    ∃ t, f.r0 ∘ t = s := by
  choose t ht using fun a ↦ f.r0_surjective_open (s a)
  exact ⟨t,funext ht⟩

lemma R0.lift_isEquiv_open [Fintype i] (f : Y ⟶ X) [IsOpenImmersion f]
    {F : Matrix i i Y.R0} (h : F.IsEquiv) :
    ∃ G : Matrix i i X.R0, G.IsEquiv ∧ G.map f.r0 = F := by
  classical
  choose g eg hg using fun a b ↦ lift_open f (F a b) ((1 : Matrix i i X.R0) a b)
  have e : (of g).map f.r0 = F := Matrix.ext eg
  refine ⟨_, isEquiv_iff.mpr (fun p ↦ ?_), e⟩
  by_cases hp : p.center ∈ Set.range f
  · obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
    rw [← isEquiv_map_bijective_iff (q.bijective_mapO f), ← rmap_sq (eval_r0 q f), e]
    exact h.map _
  · rw [show (of g).map p.r0 = (1 : Matrix i i X.R0).map p.r0
      from Matrix.ext fun _ _ ↦ hg _ _ p hp, rmap_one]
    exact isEquiv_square.mpr isUnit_one

end AlgebraicGeometry.Scheme
