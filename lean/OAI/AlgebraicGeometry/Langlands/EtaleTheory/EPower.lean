module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EProduct
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Leray
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Elementary
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Closed
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerSpan

/-! # Power basis criterion on rational fibres -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable {K : Type} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]

namespace Adic

open Site

variable [Concrete] {Y : Spc} {A : Adic ℓ etale Y}

lemma Good.leap {y : Y ⟶ spec K} (hy : LocallyFiniteType y)
    (h : A.Good) (p : etale.Pt Y) :
    ∃ t : spec K ⟶ Y, t ≫ y = 𝟙 _ ∧
      ∃ j : (A.pt ((originK K).map t)).Hom (A.pt p),
        j.Bijective ∧ j.comp (A.gammaPt _) = A.gammaPt p := by
  have := hy.locNoetherian
  obtain ⟨R,_,_,i,hi,hp,g⟩ := h.stratified.through p.loc
  obtain ⟨q,rfl⟩ := (Pt.hit_immersion hi).mpr hp
  obtain ⟨s,hs⟩ := has_rational ((lft_immersion hi).comp hy) ⟨q.loc⟩
  obtain ⟨a⟩ := (etale.pathBase _).journey ((originK K).map s) q
  have b : (A.pull i).Lisse := g (𝟙 _)
  refine ⟨s ≫ i, hs, b.via a,b.via_bijective a, ?_⟩
  exact congrArg (fun u => Tower.Hom.comp u (A.gammaPull i)) (b.via_gamma a)

end Adic

namespace GAlg

variable {R : Type} [Field R] {A B : GAlg R} {d : ℕ}

abbrev Ix (d : ℕ) := ULift.{1} (Fin d)
abbrev deg (d : ℕ) (i : Ix d) := 2 * i.down.val
abbrev powers (B : GAlg R) (d) (t : B 2) (i : Ix d) : B (deg d i) := B.pow t i.down.val

lemma powerBasis_lift {f : A.Hom B} {t : B 2}
    (h : BasisOver f (deg d) (powers B d t)) : PowerBasis f d t := by
  intro k
  let e : PSlot d k ≃ Slot (deg d) k :=
    ⟨fun s => ⟨⟨s.i⟩,_,s.eq⟩, fun s => ⟨s.i.down,_,s.eq⟩, fun _ => rfl, fun _ => rfl⟩
  let a : (∀ s : PSlot d k, A s.j) ≃ (∀ s : Slot (deg d) k, A s.j) :=
    ⟨fun x s => x (e.symm s),fun x s => x (e s), fun _ => rfl, fun _ => rfl⟩
  convert (h k).comp a.bijective using 1
  funext x
  rw [comp_apply,expand_apply,expand_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma fiber_unique {k : ℕ} (i j : Fiber (deg d) k) : i = j :=
  Subtype.ext (ULift.ext _ _ (Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (i.2.trans j.2.symm))))

lemma fiber_bijective {t : B 2} (h : Tower d t) (k) [Fintype (Fiber (deg d) k)] :
    Bijective (fun c : Fiber (deg d) k → R =>
      ∑ i, c i • atFiber B (powers B d t) i) := by
  let v (k) := atFiber B (powers B d t) (n := k)
  let M : (Fiber (deg d) k → R) →ₗ[R] B k :=
    { toFun := fun c => ∑ i, c i • v k i
      map_add' := by simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by simp [mul_smul,Finset.smul_sum] }
  have eval c i : M c = c i • v k i :=
    Fintype.sum_eq_single i (fun j g => (g (fiber_unique j i)).elim)
  change Bijective M
  constructor
  · intro c c' hc
    funext i
    rw [eval _ i,eval _ i] at hc
    apply smul_left_injective R _ hc
    obtain ⟨⟨i⟩,rfl⟩ := i
    exact h.nonzero i.isLt
  · have g := h.span (fun k => Submodule.span R (Set.range (v k))) (fun i hi =>
      Submodule.subset_span ⟨⟨⟨⟨i,hi⟩⟩,rfl⟩,rfl⟩)
    have a : Submodule.span R (Set.range (v k)) ≤ LinearMap.range M :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i,rfl⟩
        exact ⟨fun _ => 1, (eval _ i).trans (one_smul ..)⟩)
    exact fun y => a (g k y)

end GAlg

namespace RAdic

variable [ProperBC] {X Y W : Spc} {f : X ⟶ Y}

set_option backward.isDefEq.respectTransparency.types false in
lemma ray [IsScheme Y] (hf : Proper f) (inv : InvertibleOn (spec K) ℓ)
    {a : W ⟶ X} {b : W ⟶ spec K} {t : spec K ⟶ Y} (sq : IsPullback a b f t) (k) :
    ∃ e : (view ℓ f ((originK K).map t) k).Q ≃ₗ[ℚ_[ℓ]] alg etale ℓ W k,
      ∀ x, e (edge ℓ f _ k x) = pull etale ℓ a k x := by
  let A := U etale ℓ X
  let v := (A.base f t a b sq.w k).pt (originK K)
  have hv : v.Bijective := fun n => ProperBC.base hf (A.killed n) sq inv k _
  let r := (A.pull a).edgeAt b (originK K) k
  let j := LinearEquiv.ofBijective r.Q
    ((A.pull a).edgeAt_split b _ originK_split k).Q
  refine ⟨(LinearEquiv.ofBijective v.Q hv.Q).trans j.symm, fun x => j.symm_apply_eq.mpr ?_⟩
  have e : v.comp (intEdge ℓ f ((originK K).map t) k) =
      r.comp (intPull etale ℓ a k) :=
    congrArg (fun u => ((((A.pull a).image b k).gammaPt (originK K)).comp u))
      (A.base_edge f t a b sq.w k)
  have ee := congrArg Tower.Hom.Q e
  rw [Tower.Hom.comp_Q,Tower.Hom.comp_Q] at ee
  exact DFunLike.congr_fun ee x

open GAlg HTheory

public theorem powerBasis [Concrete] [ProperAdic]
    (inv : InvertibleOn (spec K) ℓ)
    {X Y : Over (spec K)} (hy : Proper Y.hom)
    {f : X ⟶ Y} (hf : Proper f.left) {d : ℕ} {x : alg etale ℓ X.left 2}
    (fiber : ∀ {W} (a : W ⟶ X) (y : basePt K ⟶ Y),
      IsPullback a.left W.hom f.left y.left →
      PowerBasis (pull etale ℓ W.hom) d (pull etale ℓ a.left 2 x)) :
    PowerBasis (pull etale ℓ f.left) d x := by
  have := hy.finiteType.noetherian
  apply powerBasis_lift
  have t := ProperAdic.push hf (inv.pull Y.hom)
  refine leray ?_ t (ProperAdic.push hy inv) _ originK_split
  intro p k _
  let A := U etale ℓ X.left
  have g : (A.image f.left k).Good := t.good (Adic.good_unit _ _ _) k
  obtain ⟨u,hu,j,hj,ej⟩ := g.leap hy.finiteType.locallyFiniteType p
  let W : Over (spec K) := Over.mk (pb.snd f.left u)
  have sq := pb.isPullback f.left u
  let a : W ⟶ X := Over.homMk (pb.fst f.left u)
    (by
      change pb.fst f.left u ≫ X.hom = pb.snd _ _
      rw [← Over.w f, sq.w_assoc, hu, Category.comp_id])
  have h : GAlg.Tower d (pull etale ℓ a.left 2 x) :=
    PowerBasis.tower (fiber a (Over.homMk u hu) sq) (point ℓ _ originK_split)
  obtain ⟨e,he⟩ := ray hf inv sq k
  let l := LinearEquiv.ofBijective j.Q hj.Q
  let m : (view ℓ f.left p k).Q ≃ₗ[ℚ_[ℓ]] alg etale ℓ W.left k :=
    l.symm.trans e
  have hm z : m (edge ℓ f.left p k z) = pull etale ℓ a.left k z := by
    have d : j.comp (intEdge ℓ f.left _ k) = intEdge ℓ f.left p k :=
      congrArg (fun u => Tower.Hom.comp u (A.edge f.left k)) ej
    have d' := congrArg Tower.Hom.Q d
    rw [Tower.Hom.comp_Q] at d'
    have d'' : l (edge ℓ f.left _ k z) = edge ℓ f.left p k z := DFunLike.congr_fun d' z
    change e (l.symm _) = _
    rw [← d'',l.symm_apply_apply]
    exact he z
  apply (Bijective.of_comp_iff' m.bijective _).mp
  convert fiber_bijective h k using 1
  funext c
  rw [comp_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,hm]
  congr 1
  obtain ⟨i,rfl⟩ := i
  exact (pull etale ℓ a.left).map_pow x _

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
