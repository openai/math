module

public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.ValuativeDefs
import OAI.NumberTheory.Langlands.AG.ValuativeBasic
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Ultralim.Patch

/-!
## Spreading valuative existence (hence properness), by ultralimits

Given a morphism of finite presentation and a limiting base scheme where it
satisfies valuative existence, the same must hold over sufficiently late stages.
If not, take a family of lifting problems indexed by a cofinal set of stages.
Pass to an ultralimit valuation diagram, which lies over the limiting base.
Solve, and spread the solution back down by finite presentation.
-/

namespace OAI.NumberTheory.Langlands.AG.Ultralim

open Langlands

open _root_.CategoryTheory Space Filter

variable {k : Type} [CommRing k] {I : Type} {u : Ultrafilter I}
  {A B : I → CommAlgCat.{0} k}
  {X Y : Space k} {f : X ⟶ Y}

lemma res_patch (a : ∀ t, A t ⟶ B t) {i j : Idx u} (e : i ≤ j) :
    patchMap a i ≫ res B e = res A e ≫ patchMap a j := rfl

lemma patch_ev (a : ∀ t, A t ⟶ B t) {i : Idx u} (t : ind i) :
    patchMap a i ≫ ev B i t = ev A i t ≫ a t := rfl

variable [AffineLimitLaw]

lemma approx (u : Ultrafilter I) (A : I → CommAlgCat.{0} k)
    (hf : FinitePresentation f) :
    (InvSystem.spec (index u A)).Approx (fun i => Spec.map (push A i)) f := by
  refine (InvSystem.IsAffineLimit.law ?_).approx_lfp hf.locallyFinitePresentation
  exact {
    toIsLimit := InvSystem.spec_isLimit (Limits.colimit.isColimit _)
    stage := fun _ => {
      toIsScheme := (IsAffine.spec _).scheme
      compact := (IsAffine.spec _).isQuasiCompact.compact
      quasiSeparated := ((IsAffine.spec _).affine .pt _).separated.quasiSeparated }
    transition := fun _ => (IsAffine.spec _).affine (.spec _) _ }

lemma lift (hf : FinitePresentation f) (i : Idx u) (y : Y (patch A i))
    (x : X (atU u A)) (hx : f.app x = Y.map (push A i) y) :
    ∃ (j : Idx u) (e : i ≤ j) (z : X (patch A j)), X.map (push A j) z = x ∧
      f.app z = Y.map (res A e) y := by
  obtain ⟨j,e,w,hw,hw'⟩ := (approx u A hf).lift (i := i) (ofPoint x) (ofPoint y)
    (by rw [ofPoint_comp, hx, ofPoint_map]; rfl)
  change Spec (patch A j) ⟶ X at w
  refine ⟨j,e,w.app (𝟙 _),?_,?_⟩
  · apply (pointEquiv ..).injective
    rw [pointEquiv_apply, ofPoint_map, ofPoint_app_id]
    exact hw
  · apply (pointEquiv ..).injective
    rw [pointEquiv_apply, ← ofPoint_comp, ofPoint_app_id, pointEquiv_apply, ofPoint_map]
    exact hw'

lemma lift_eq (hf : FinitePresentation f) (i : Idx u) (x x' : X (patch A i))
    (hf' : f.app x = f.app x') (he : X.map (push A i) x = X.map (push A i) x') :
    ∃ t : ind i, X.map (ev A i t) x = X.map (ev A i t) x' := by
  obtain ⟨j,e,h⟩ := (approx u A hf).uniq (i := i) (ofPoint x) (ofPoint x')
    (by
      change ofPoint x ≫ f = ofPoint x' ≫ f
      rw [ofPoint_comp, ofPoint_comp, hf']) (by
      change Spec.map (push A i) ≫ ofPoint x = Spec.map (push A i) ≫ ofPoint x'
      rw [← ofPoint_map, ← ofPoint_map, he])
  obtain ⟨t,ht⟩ := Filter.nonempty_of_mem j.2
  exact ⟨⟨t,e ht⟩, congrArg (·.app (ev A j ⟨t,ht⟩)) h⟩

lemma descend (hf : FinitePresentation f) (a : ∀ t, A t ⟶ B t)
    (i : Idx u) (x : X (patch B i)) (y : Y (patch A i))
    (he : f.app x = Y.map (patchMap a i) y) (z : X (atU u A))
    (hx : X.map (map u a) z = X.map (push B i) x)
    (hy : f.app z = Y.map (push A i) y) :
    ∃ (t : ind i) (w : X (A t)), X.map (a t) w = X.map (ev B i t) x ∧
      f.app w = Y.map (ev A i t) y := by
  obtain ⟨j,e,z',rfl,hz⟩ := lift hf i y z hy
  obtain ⟨t,ht⟩ := lift_eq hf j (X.map (patchMap a j) z') (X.map (res B e) x)
    (by rw [f.naturality, hz, f.naturality, he, ← Y.map_comp, ← Y.map_comp, res_patch])
    (by rw [← X.map_comp, ← push_map, ← X.map_comp (res B e), res_push, X.map_comp, hx])
  rw [← X.map_comp, patch_ev, ← X.map_comp, res_ev, X.map_comp] at ht
  refine ⟨⟨t,e t.2⟩, _, ht, ?_⟩
  rw [f.naturality, hz, ← Y.map_comp, res_ev]

omit [AffineLimitLaw] in
lemma solve [∀ t, IsDomain (A t)] [∀ t, ValuationRing (A t)]
    {L Z : Space k} {a : Z ⟶ X} {g : Z ⟶ L} {p : L ⟶ Y}
    (sq : IsPullback a g f p) (hg : ValuativeExistence g) :
    let B := fun t => fracAlg (A t)
    let b : ∀ t, A t ⟶ B t := fun t => toFrac (A t)
    ∀ (x : X (atU u B)) (y : L (atU u A)),
    f.app x = Y.map (map u b) (p.app y) →
    ∃ z : X (atU u A), X.map (map u b) z = x ∧ f.app z = p.app y := by
  intro B b x y he
  let := (map u b).hom.toRingHom.toAlgebra
  have : IsScalarTower k (atU u A) (atU u B) :=
    .of_algebraMap_eq fun t => ((map u b).hom.commutes t).symm
  have : IsFractionRing (atU u A) (atU u B) := fra u A
  rw [← p.naturality] at he
  obtain ⟨v,rfl,hv⟩ := sq.exists_app _ _ he
  obtain ⟨w,h1,h2⟩ := hg.exists_lift v y hv
  exact ⟨a.app w, (a.naturality _ _).symm.trans (congrArg _ h1), by rw [sq.w_app, h2]⟩

variable {ι : Type} [Preorder ι] {s : InvSystem k ι}
  {L Z : Space k} {π : (i : ι) → L ⟶ s.obj i}

lemma solve_some [∀ t, IsDomain (A t)] [∀ t, ValuationRing (A t)]
    (hs : s.IsAffineLimit π) {i : ι} {f : X ⟶ s.obj i} (hf : FinitePresentation f)
    {a : Z ⟶ X} {g : Z ⟶ L} (sq : IsPullback a g f (π i)) (hg : ValuativeExistence g)
    (stage : I → ι) (hi : ∀ t, i ≤ stage t) (hu : ∀ j, ∀ᶠ t in u, j ≤ stage t)
    (x : ∀ t, X (fracAlg (A t))) (y : ∀ t, s.obj (stage t) (A t))
    (he : ∀ t, f.app (x t) = (s.obj i).map (toFrac (A t)) ((s.map (hi t)).app (y t))) :
    ∃ (t : I) (z : X (A t)), X.map (toFrac (A t)) z = x t ∧
      f.app z = (s.map (hi t)).app (y t) := by
  obtain ⟨w,hw⟩ := assemble_limit hs stage hu y
  obtain ⟨j,q,hq,hy⟩ := hw i
  let B := fun t => fracAlg (A t)
  let b : ∀ t, A t ⟶ B t := fun _ => toFrac _
  have : ∀ t, IsLocalRing (B t) :=
    fun t => inferInstanceAs (IsLocalRing (FractionRing (A t)))
  obtain ⟨l,e,p,hp,hx⟩ := assemble_over hf.locallyFinitePresentation.representable
    hf.quasiCompact j (fun t => x t) ((s.obj i).map (patchMap b j) q)
    (fun t => by rw [← Space.map_comp, patch_ev, Space.map_comp, hy t (hi _)]; exact he _)
  rw [← Space.map_comp, res_patch, Space.map_comp] at hp
  obtain ⟨z,hz,hz'⟩ := solve sq hg (X.map (push B l) p) w (by
    rw [f.naturality, hp, ← Space.map_comp, ← push_map, ← hq, ← res_push A e]
    rw [Space.map_comp, Space.map_comp])
  obtain ⟨t,v,hv,hv'⟩ := descend hf b l p _ hp z hz
    (by rw [← Space.map_comp, res_push, hq, hz'])
  exact ⟨t,v,hv.trans (hx t), by rw [hv', ← Space.map_comp, res_ev, hy _ (hi _)]⟩

public theorem spreads : InvSystem.Spreads k ValuativeExistence := by
  intro ι _ _ _ s L π hs i X f hf Z a g sq hg
  by_contra hn
  rw [Filter.eventually_atTop] at hn
  unfold ValuativeExistence at hn
  push Not at hn
  choose stage le hi Y b r sq' V d v x y he nh using hn
  let u : Ultrafilter ι := Ultrafilter.of atTop
  have hu (j : ι) : ∀ᶠ t in u, j ≤ stage t :=
    ((eventually_ge_atTop j).mono (fun t h => h.trans (le t))).filter_mono (Ultrafilter.of_le _)
  obtain ⟨t,z,hz,hz'⟩ := solve_some (A := V) hs hf sq hg stage hi hu
    (fun t => (b t).app (x t)) y (fun t => by rw [(sq' t).w_app, he, Hom.naturality])
  obtain ⟨w,rfl,hw⟩ := (sq' t).exists_app _ _ hz'
  exact nh t w ((sq' t).app_ext (by rw [Hom.naturality, hz])
    (by rw [Hom.naturality, hw, he])) hw

end OAI.NumberTheory.Langlands.AG.Ultralim
