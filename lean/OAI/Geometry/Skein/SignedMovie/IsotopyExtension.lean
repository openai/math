import OAI.Geometry.Skein.Projection.PositiveMatrixPaths

/-!
A smooth orientation-preserving embedding near a compact convex set in three-space extends locally
to a compactly supported ambient isotopy.
-/

namespace OAI.Geometry.Skein.SignedMovie.IsotopyExtension

noncomputable section
open Projection
open Function Set Filter
open Lee.Diagram
open scoped _root_.Topology ContDiff Classical

section
open Matrix.SpecialLinearGroup Matrix
open scoped BigOperators

variable {ι : Type} [Fintype ι][DecidableEq ι]
local notation "tr" => Matrix.SpecialLinearGroup.transvection

/-- GL⁺(V) smooth arc. -/
def HasPositivePath (f : Space→L[ℝ]Space) : Prop := ∃A : ℝ→Space→L[ℝ]Space, ContDiff ℝ ∞ A ∧
    A 0 = 1 ∧ A 1 = f ∧ ∀t ∈ unitSegment, 0 < (A t).det

variable {A B : Space→L[ℝ]Space}

lemma HasPositivePath.mul(a : HasPositivePath A) (b : HasPositivePath B) :
    HasPositivePath (A ∘L B) := by
 obtain ⟨f, y, h, z, k⟩ := a;obtain ⟨g, u, t, m, p⟩ := b
 refine ⟨_, y.clm_comp u, by rw[h, t];rfl, by rw[z, m], fun s e => ?_⟩
 show 0 < LinearMap.det ((f s).toLinearMap.comp (g s).toLinearMap)
 rw [LinearMap.det_comp]; exact mul_pos (k s e) (p s e)

open LinearMap

lemma hasPositivePath_specialLinear (b : Module.Basis ι ℝ Space)[Nontrivial ι]
    (M : SpecialLinearGroup ι ℝ) :
   HasPositivePath (toContinuousLinearMap (Matrix.toLinAlgEquiv b M.val)) := by
 let L := Matrix.toLinAlgEquiv b
 let Q(m : Matrix ι ι ℝ) := toContinuousLinearMap (L m)
 let w(g : SpecialLinearGroup ι ℝ) := HasPositivePath (Q g.val)
 have u(f g) : w f→w g→w (f*g) := by
    simp only [w, Q, coe_mul, map_mul];exact HasPositivePath.mul
 have h(i j : ι)(z : i ≠ j)(r : ℝ) : w (tr z r) := by
    let E := Q (single i j r)
    have v(t : ℝ) : 1+t • E = Q (tr z (t*r)).val := by
      show 1+t • toContinuousLinearMap (L _) = toContinuousLinearMap (L _)
      rw [transvection_coe]

      rw [show single i j (t*r)= t • single i j r by ext; simp;grind,
         map_add, map_smul, map_one]
      rfl
    refine ⟨fun t => 1+t • E, by fun_prop, by simp, by simpa using v 1, fun t _ => ?_⟩
    dsimp only;rw[v t]
    show 0 < LinearMap.det (L _)
    rw[←det_toMatrix b, show toMatrix b b (L (tr z (t*r)).val) =
        (tr z (t*r)).val from L.symm_apply_apply _,
       (tr z (t*r)).property]
    norm_num
 refine diagonal_transvection_induction' w _ ?_ h u
 intro i j p r e
 rw[MatrixPaths.diagonal_factorization p e]
 exact u _ _ (u _ _ (u _ _ (h ..) (h ..)) (h ..)) (h ..)

end

lemma hasPositivePath_of_det_pos {A : Space→L[ℝ]Space} (p : 0 < A.det) : HasPositivePath A := by
 let d := (A.det ^ ((3 : ℝ)⁻¹))
 have j : 0 < d := Real.rpow_pos_of_pos p _
 let B := d⁻¹ • A
 classical
 have dim:Module.finrank ℝ Space=3:=by simp [Space,TransversePlane]
 let b := Module.finBasisOfFinrankEq ℝ Space dim

 have h : LinearMap.det B.toLinearMap = 1 := by
   change LinearMap.det (d⁻¹ • A.toLinearMap) = _
   rw [LinearMap.det_smul, dim, inv_pow, show d^3 = A.det from ?_]
   · exact inv_mul_cancel₀ p.ne'
   · exact_mod_cast Real.rpow_inv_natCast_pow p.le (n := 3) (by norm_num)
 have k : HasPositivePath B := by
   have l := hasPositivePath_specialLinear b ⟨_, (LinearMap.det_toMatrix b _).trans h⟩
   change HasPositivePath (LinearMap.toContinuousLinearMap ((Matrix.toLinAlgEquiv b)
         ((Matrix.toLinAlgEquiv b).symm _))) at l
   rw [AlgEquiv.apply_symm_apply] at l
   exact l
 have i : HasPositivePath (d • (1 : Space→L[ℝ]Space)) := by

    refine ⟨fun t => (1-t+t*d) • 1, by fun_prop, by simp, by simp, fun t e => ?_⟩
    show 0 < LinearMap.det ((1-t+t*d) • (1 : Module.End ℝ Space))
    rw [LinearMap.det_smul, map_one, mul_one]
    apply pow_pos
    rcases e.1.eq_or_lt with E|E; · rw [←E];norm_num
    nlinarith [e.2, mul_pos E j]
 have E : (d • (1 : Space→L[ℝ]Space)) ∘L B = A := by
   apply ContinuousLinearMap.ext;intro x;exact smul_inv_smul₀ j.ne' _
 exact E ▸ i.mul k

def CompactlyIsotopicToId (g : Space≃ₜSpace) :=
   ∃s : ℝ→Space→Space, DiffeomorphismFamily s ∧ s 0 = id ∧ s 1 = g ∧
      ∃C : Set Space, IsCompact C ∧ ∀p x, x ∉ C → s p x = x

variable {g h : Space≃ₜSpace}

lemma CompactlyIsotopicToId.mul (u : CompactlyIsotopicToId g) (v : CompactlyIsotopicToId h) :
    CompactlyIsotopicToId (g*h) := by
  obtain ⟨s, d, z, e, C, k, i⟩ := u
  obtain ⟨r, t, y, w, B, l, j⟩ := v
  refine ⟨fun p => s p ∘ r p,
   ⟨fun p => (d.invertible p).mul (t.invertible p), d.smooth.comp (contDiff_fst.prodMk t.smooth)⟩,
   by dsimp;rw [z,y];rfl, by dsimp;rw [e,w];rfl,C∪B,k.union l,?_⟩
  simp only [comp_apply]
  intro p x n
  rw [j p x (fun y => n (Or.inr y)), i p x (fun y => n (Or.inl y))]

lemma CompactlyIsotopicToId.symm (u : CompactlyIsotopicToId g) : CompactlyIsotopicToId g.symm := by
  obtain ⟨s, d, z, e, C, k, i⟩ := u
  refine ⟨d.inv, d.back, funext fun x => ?_,
    funext fun x => ?_, C, k, fun p x h => (d.invertible p).bijective.1 (((d.invertible p).right_inv x).trans (i _ _ h).symm)⟩
  · exact (d.invertible 0).bijective.1 (((d.invertible 0).right_inv x).trans (congrFun z _).symm)
  exact (d.invertible 1).bijective.1 (((d.invertible 1).right_inv x).trans
      (by rw[e, g.apply_symm_apply]))

open Projection.LocallyInvertible

lemma locallyInvertible_prod {f : Space→Space} {x : Space} (n : LocallyInvertible f x) (t : ℝ) :
  LocallyInvertible (fun y : ℝ×Space => (y.1, f y.2)) (t, x) := by
 refine ⟨(smoothNear_comp (f := Prod.snd) n.smoothNear
       (Eventually.of_forall fun _ => contDiffAt_snd)).mono fun _ y =>
      contDiffAt_fst.prodMk y, ?_⟩
 erw [(hasFDerivAt_fst.prodMk ((n.smoothNear.self_of_nhds.differentiableAt
         (by simp)).hasFDerivAt.comp (f := Prod.snd) (t, x) hasFDerivAt_snd)).fderiv]
 rintro ⟨u, v⟩;obtain ⟨w, p⟩ := n.surjective_deriv v
 exact ⟨(u, w), Prod.ext rfl p⟩

open scoped Function
open Projection.IsotopyExtension

variable {ι : Type}

private def compactConstraints (K : Set Space) (h : IsCompact K) : Constraints ι ℝ Space where
 compactSets _ := ({0} : Set ℝ) ×ˢ K
 compact _ := isCompact_singleton.prod h
 region := univ
 isOpen := isOpen_univ
 directions _:=⊤

lemma extend_family [Fintype ι] {K : Set Space} (k : IsCompact K)
   {f : ℝ→ι→Space→Space}
   (j : ∀t ∈ unitSegment, ∀i x, x ∈ K→ SmoothNear (fun z : ℝ×Space => f z.1 i z.2) (t, x))
   (n : ∀t ∈ unitSegment, ∀i x, x ∈ K→ LocallyInvertible (f t i) x)
   (e : ∀t ∈ unitSegment, ∀i, InjOn (f t i) K)
   (p : ∀t ∈ unitSegment, Pairwise (Disjoint on fun i => f t i '' K)) :
   ∃g : Space≃ₜSpace, CompactlyIsotopicToId g ∧ ∀i, g ∘ f 0 i =ᶠ[𝓝ˢ K] f 1 i := by
 let C := fun t (i : ι) (_ : ℝ) => f t i
 let r : Constraints ι ℝ Space := compactConstraints K k
 have v(t)(u : t ∈ unitSegment) : LocalIsotopy r C t := by
   refine ⟨⟨fun i x a => locallyInvertible_prod (n _ u _ _ a.2) _, ?_, fun _ => subset_univ _, ?_⟩,
     fun i x a => LocallyInvertible.smoothNear_comp (x := (t, x)) (f := fun z : ℝ×(ℝ×Space) => (z.1, z.2.2)) (j t u i x.2 a.2)
        (Eventually.of_forall fun _ => contDiffAt_fst.prodMk contDiffAt_snd.snd),
     fun _ _ _ => Eventually.of_forall fun _ => Submodule.mem_top⟩
   · intro i x hx y hy m
     exact Prod.ext (show (DiffeomorphismFamily.act (C t i) x).1 =
         (DiffeomorphismFamily.act (C t i) y).1 from congrArg Prod.fst m)
       (e _ u i hx.2 hy.2 (congrArg Prod.snd m))

   intro i j h
   apply Set.disjoint_left.mpr
   rintro _ ⟨x, a, rfl⟩ ⟨y, b, m⟩
   exact Set.disjoint_left.mp (p _ u h)
     ⟨_, a.2, rfl⟩ ⟨_, b.2, congrArg Prod.snd m⟩
 obtain ⟨g, ⟨Y, w, _, z, h, _⟩, l⟩ :=
   connect isPreconnected_Icc v (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
 refine ⟨(h.invertible 0).homeomorph, ?_, ?_⟩
 · obtain ⟨a, b⟩ := (w.image continuous_fst).bddAbove
   let p := fun t : ℝ => (1-t)*(a+1)
   refine ⟨fun t => g (p t), ⟨fun t => h.invertible _,
     h.smooth.comp (f:=fun (x:ℝ×Space)=>(p x.1,x.2)) (by unfold p;fun_prop)⟩,
     funext fun x=>z (p 0,x) ?_, by dsimp; rw [show p 1=0 by dsimp[p];ring];rfl,
     Prod.snd '' Y, w.image continuous_snd, fun _ x n => z (_, x) fun j => n ⟨_, j, rfl⟩⟩
   exact fun j => (not_lt_of_ge (b (mem_image_of_mem Prod.fst j)))
     (show a < p 0 by dsimp[p];linarith)
 intro i;apply eventually_nhdsSet_iff.mpr
 intro x j
 exact (continuousAt_const.prodMk continuousAt_id).eventually (eventually_nhdsSet_iff.mp (l i)
     (0, x) ⟨rfl, j⟩)

lemma extend_germ {f : Space→Space} (n : LocallyInvertible f 0) (j : 0 < (fderiv ℝ f 0).det) :
    ∃ g : Space≃ₜSpace, CompactlyIsotopicToId g ∧ g=ᶠ[𝓝 0]f := by
 obtain ⟨A, u, i, e, v⟩ := hasPositivePath_of_det_pos j
 let M := fderiv ℝ f 0
 let L (t : ℝ) (x : Space) := A t x + t • (f x - M x)
 have m (t : ℝ) : SmoothNear (uncurry L) (t, 0) := by
   filter_upwards [(continuousAt_snd (p := (t, (0 : Space)))).eventually
       (p := fun q => ContDiffAt ℝ ∞ f q) n.smoothNear] with x h
   change ContDiffAt ℝ ∞ (fun y : ℝ×Space => A y.1 y.2 + y.1 • (f y.2 - M y.2)) x
   exact ((u.contDiffAt.comp x contDiffAt_fst).clm_apply contDiffAt_snd).add
     (contDiffAt_fst.smul ((h.comp x contDiffAt_snd).sub (M.contDiff.contDiffAt.comp x contDiffAt_snd)))
 have p (t : ℝ) (h : t ∈ unitSegment) : LocallyInvertible (L t) 0 := by
   have d : HasFDerivAt (L t) (A t) 0 := by
     convert! ((A t).hasFDerivAt).add (((n.smoothNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub M.hasFDerivAt).const_smul t)
       using 1
     simp [M]
   refine ⟨smoothNear_comp (x := 0) (f := fun x : Space => (t, x))
    (m t) (Eventually.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id), ?_⟩
   rw [d.fderiv];exact (LocallyInvertible.det_ne_zero_iff_surjective _).mp (v _ h).ne'
 obtain ⟨g, b, a⟩ := extend_family (ι := Unit) (K := {0}) isCompact_singleton
   (f := fun t _ => L t)
   (fun t _ _ _ y => (mem_singleton_iff.mp y).symm ▸ m t)
   (fun t ht _ _ y => (mem_singleton_iff.mp y).symm ▸ p t ht)
   (fun _ _ _ => injOn_singleton _ _)
   (fun _ _ _ _ k => False.elim (k (Subsingleton.elim ..)))
 refine ⟨g, b, (eventually_nhdsSet_iff.mp (a ()) 0 rfl).mono fun x y => ?_⟩
 rw [comp_apply] at y
 dsimp only [L] at y
 rw [e, i, zero_smul, one_smul, add_zero] at y
 exact y.trans (by dsimp only [M]; abel)

lemma locallyInvertible_comp {f g : Space→Space} {x : Space} (h : LocallyInvertible f (g x))
    (j : SmoothInvertible g) :
    LocallyInvertible (f ∘ g) x :=
  ⟨LocallyInvertible.smoothNear_comp h.smoothNear (.of_forall fun _ => j.smooth.contDiffAt), by
   rw [fderiv_comp x (h.smoothNear.self_of_nhds.differentiableAt (by simp))
        (j.smooth.differentiable (by simp) x)]
   exact h.surjective_deriv.comp (j.surjective_fderiv x)⟩

lemma invertible_smul {r : ℝ} (n : r ≠ 0) : SmoothInvertible (fun x : Space => r • x) := by
  refine ⟨by fun_prop, ⟨(smul_right_injective _ n), fun x => ⟨_, smul_inv_smul₀ n x⟩⟩, ?_⟩
  intro x y
  refine ⟨r⁻¹ • y, ?_⟩
  rw [show fderiv ℝ (fun y : Space => r • y) x = r • ContinuousLinearMap.id ℝ Space from
    ((hasFDerivAt_id _).const_smul r).fderiv]
  exact smul_inv_smul₀ n _

variable {K : Set Space}

lemma extend_shrinking {f : Space→Space} (s : IsCompact K) (a : ∀r ∈ unitSegment, ∀x ∈ K, r • x ∈ K)
   (n : ∀x ∈ K, LocallyInvertible f x)
   (w : Set.InjOn f K)
   {r : ℝ}(e : r ∈ Ioc 0 1) :
      ∃g : Space≃ₜSpace, CompactlyIsotopicToId g ∧ ∀ᶠ x in 𝓝ˢ K, g (f x) = f (r • x) := by

   let R := fun t => t*r+(1-t)
   have o(t)(i : t ∈ unitSegment) : R t ∈ Ioc (0 : ℝ) 1 := by
     unfold R
     refine ⟨?_, by nlinarith [mul_nonneg i.1 (sub_nonneg.mpr e.2)]⟩
     rcases i.1.eq_or_lt with y|y
     · rw[←y]; norm_num
     nlinarith [i.2, mul_pos y e.1]
   have c(t)(u : t ∈ unitSegment) : MapsTo (R t • ·) K K :=
     fun x hx => a _ ⟨(o _ u).1.le, (o _ u).2⟩ _ hx
   obtain ⟨g, h, b⟩ := extend_family (f := fun t (_ : Unit) x => f (R t • x)) s
      (fun t u _ x z => LocallyInvertible.smoothNear_comp (f := fun y : ℝ×Space => R y.1 • y.2) (x := (t, x)) (n _ (c t u z)).smoothNear
         (Eventually.of_forall fun _=> by dsimp [R];fun_prop))
      (fun t u _ x z => locallyInvertible_comp (n _ (c t u z)) (invertible_smul (o _ u).1.ne'))
      (fun t u _ => w.comp ((invertible_smul (o _ u).1.ne').bijective.1.injOn) (c t u))

      (fun _ _ _ _ y => (y (Subsingleton.elim ..)).elim)
   exact ⟨_, h, (b ()).mono fun x e => by simpa [R] using e⟩

lemma extend_on_convex {f : Space→Space} (z : (0 : Space) ∈ K) (s : IsCompact K) (a : Convex ℝ K)
 (n : ∀x ∈ K, LocallyInvertible f x)(p : 0 < (fderiv ℝ f 0).det)
 (inj : InjOn f K) :
 ∃g : Space≃ₜSpace, CompactlyIsotopicToId g ∧ (g : Space→Space) =ᶠ[𝓝ˢ K]f := by
 obtain ⟨g, v, e⟩ := extend_germ (n _ z) p
 have h(t)(i : t ∈ unitSegment) : ∀x ∈ K, t • x ∈ K := fun _ y => by
    simpa using a z y (sub_nonneg.mpr i.2) i.1 (sub_add_cancel _ _)
 have j : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ x in 𝓝ˢ K, g (t • x) = f (t • x) := by
   obtain ⟨_, u, _, w, r⟩ :=
     exists_product_neighborhood (P := fun y => g (y.1 • y.2) = f (y.1 • y.2))
     (isCompact_singleton (x := (0 : ℝ))) s
     (by intro t y x _;rw[mem_singleton_iff.mp y]
         exact (((continuousAt_fst.smul (continuousAt_snd (p:=(0,x))) : Tendsto (fun z:ℝ×Space=>z.1 • z.2) _ _)).eventually (p:=fun y=>g y=f y)) (show ∀ᶠ y in 𝓝 ((0:ℝ) • x),_ by rwa [zero_smul]))
   exact (eventually_nhdsSet_iff.mp u 0 rfl).mono fun t i => Eventually.mono w fun _ y => r _ i _ y
 obtain ⟨d, t, m⟩ := ((j.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT zero_lt_one : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1)).exists
 obtain ⟨b, w, j⟩ := extend_shrinking s h n inj (show d ∈ _ from ⟨m.1, m.2.le⟩)

 obtain ⟨l, r, q⟩ := extend_shrinking s h (f := _root_.id) (fun _ _ => ⟨.of_forall fun _ => contDiffAt_id, by rw [fderiv_id];exact surjective_id⟩)
     Function.injective_id.injOn (show d ∈ _ from ⟨m.1, m.2.le⟩)
 refine ⟨b.symm * (g*l), w.symm.mul (v.mul r), ?_⟩
 filter_upwards [t, q, j] with x u y r
 change l x = d • x at y
 rw [Homeomorph.mul_apply, Homeomorph.mul_apply, y, u, ←r, b.symm_apply_apply]

end

end OAI.Geometry.Skein.SignedMovie.IsotopyExtension
