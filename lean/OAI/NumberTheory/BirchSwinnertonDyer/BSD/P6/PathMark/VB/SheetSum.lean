module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Vector

/-!
# Summing sheets on K
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.VB

universe u
variable {C : Type 1} [Category.{0} C] {A : Aces C}
variable {X : QP ℚ} {F G : C ⥤ VB X}

private theorem pair_ok (hF : A.OK (aces X) F) (hG : A.OK (aces X) G) :
    A.OK (aces X) (F.prod' G ⋙ prodF X) := by
  intro a b c f g h
  have h₁ : Short (F.map f) (F.map g) := hF h
  have h₂ : Short (G.map f) (G.map g) := hG h
  refine ⟨fun x ↦ Function.Injective.prodMap (h₁.inj x) (h₂.inj x),
    fun x ↦ Function.Surjective.prodMap (h₁.surj x) (h₂.surj x), ?_⟩
  intro x y
  constructor
  · intro e
    obtain ⟨v,hv⟩ := (h₁.exact x y.1).mp (congrArg Prod.fst e)
    obtain ⟨w,hw⟩ := (h₂.exact x y.2).mp (congrArg Prod.snd e)
    exact ⟨(v,w),Prod.ext hv hw⟩
  · rintro ⟨v,rfl⟩
    exact Prod.ext ((h₁.exact x _).mpr ⟨v.1,rfl⟩) ((h₂.exact x _).mpr ⟨v.2,rfl⟩)

private def pairing {E : C ⥤ VB X} (p : E ⟶ F) (q : E ⟶ G) :
    E ⟶ F.prod' G ⋙ prodF X where
  app a := prodLift (p.app a) (q.app a)
  naturality _ _ f := congrArg₂ prodLift (p.naturality f) (q.naturality f)

variable {ι : Type} {d : ℤ} {D : ι → C ⥤ VB X}

private theorem accumulate (h : ∀ i, A.OK (aces X) (D i)) (p : ∀ i, F ⟶ D i)
    (σ : A.K d) (s : Finset ι) :
    ∃ (E : C ⥤ VB X) (k : A.OK (aces X) E) (q : F ⟶ E),
      k.map σ = ∑ i ∈ s, (h i).map σ ∧
      ∀ a x, (E.obj a).rank x = ∑ i ∈ s, ((D i).obj a).rank x ∧
        ∀ v, (q.app a).atPt x v = 0 → ∀ i ∈ s, ((p i).app a).atPt x v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let E := (Functor.const C).obj (nil X)
    have hs : Short (𝟙 (nil X)) (𝟙 _) := short_zero_left (isZero_nil _)
    have k : A.OK (aces X) E := fun _ _ _ _ _ _ => hs
    refine ⟨E,k,⟨fun _ => 0,fun _ _ _ => by rw [Limits.comp_zero,Limits.zero_comp]⟩, ?_,
      fun a x => ⟨?_,fun _ _ i hi => by simp at hi⟩⟩
    · rw [Finset.sum_empty]
      exact add_left_cancel ((Aces.additivity (null X) k k k (𝟙 _) (𝟙 _) (fun _ => hs) σ).symm.trans
        (add_zero _).symm)
    · rw [Finset.sum_empty]
      exact isZero_iff.mp (isZero_nil X) x
  | @insert i s hi ih =>
    obtain ⟨E,k,q,hk,hE⟩ := ih
    refine ⟨_,pair_ok (h i) k,pairing (p i) q, ?_,fun a x => ⟨?_,fun v e j hj => ?_⟩⟩
    · rw [Finset.sum_insert hi,←hk]
      exact Aces.additivity (null X) _ _ _
        (Functor.whiskerLeft ((D i).prod' E) (inlNat X))
        (Functor.whiskerLeft ((D i).prod' E) (sndNat X))
        (fun _ => short_prod _ _) σ
    · rw [Finset.sum_insert hi,←(hE a x).1]
      exact rank_prod _ _ _
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · exact congrArg Prod.fst e
      · exact (hE a x).2 v (congrArg Prod.snd e) j hj

/-- If projection arrows identify a diagram as a finite sum
on fibers, additivity on K. -/
theorem sum_maps [Fintype ι] (f : A.OK (aces X) F) (h : ∀ i, A.OK (aces X) (D i))
    (p : ∀ i, F ⟶ D i)
    (b : ∀ a x, Function.Bijective (LinearMap.pi (fun i => ((p i).app a).atPt x)))
    (σ : A.K d) :
    f.map σ = ∑ i, (h i).map σ := by
  obtain ⟨E,k,q,hk,hE⟩ := accumulate h p σ Finset.univ
  have : ∀ a, IsIso (q.app a) := by
    intro a
    refine isIso_of_bijective fun x => ?_
    have he : (F.obj a).rank x = (E.obj a).rank x := by
      rw [(hE a x).1]
      exact (LinearEquiv.ofBijective _ (b a x)).finrank_eq.trans (Module.finrank_pi_fintype _)
    rw [Function.Bijective, ←LinearMap.injective_iff_surjective_of_finrank_eq_finrank he, and_self]
    refine (injective_iff_map_eq_zero _).mpr (fun v e => (b a x).1 ?_)
    rw [map_zero]
    exact funext (fun i => (hE a x).2 v e i (Finset.mem_univ i))
  have := NatIso.isIso_of_isIso_app q
  rw [f.iso k (asIso q)]
  exact hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
