import OAI.Geometry.Manifold.Gluing.CylinderContraction

/-!
Equivalences preserving the face collar germs descend through corner gluing and restrict to
equivalences after splitting a rounded corner.
-/

namespace OAI.Geometry.Manifold.Gluing

open _root_.Topology _root_.Manifold Set Filter Function
open scoped ContDiff
noncomputable section
variable {X X' Y Y' Z Z' M M' N N' W W' K K' : Type}
 [TopologicalSpace X][TopologicalSpace X'][TopologicalSpace Y][TopologicalSpace Y'][TopologicalSpace
     Z][TopologicalSpace Z'][TopologicalSpace M][TopologicalSpace M'][TopologicalSpace
     N][TopologicalSpace N'][TopologicalSpace W][TopologicalSpace W'][TopologicalSpace
     K][TopologicalSpace K']
 {n : ℕ} {B B' : OpenManifold n} {r : CollaredManifold X B} {b : CollaredManifold Y B}
   {c : CollaredManifold Z B}
 {r' : CollaredManifold X' B'} {b' : CollaredManifold Y' B'} {c' : CollaredManifold Z' B'}
 {L : Corner M r b} {L' : Corner M' r' b'} {R : Corner N r c} {R' : Corner N' r' c'}

variable {P : CornerGluing L.toCornerCollars R.toCornerCollars W K}
  {Q : CornerGluing L'.toCornerCollars R'.toCornerCollars W' K'}
namespace Corner

structure PreservesFaceGerms (C : Corner M r b) (D : Corner M' r' b')
   {e : B.atlas.Diffeo B'.atlas} {f : X≃ₜX'} {g : Y≃ₜY'}
   (j : r.PreservesCollarGerm r' e f) (k : b.PreservesCollarGerm b' e g) (p : M≃ₜM') : Prop where
 red_germ : ∀ᶠ t : Half in 𝓝 0, ∀ x, p (C.red.map (x, t)) = D.red.map (f x, t)
 blue_germ : ∀ᶠ t : Half in 𝓝 0, ∀ x, p (C.blue.map (x, t)) = D.blue.map (g x, t)
 exists_innerDiffeo : ∃ s : C.inner.domain.atlas.Diffeo D.inner.domain.atlas,
    ∀ x, D.inner.f (s x) = p (C.inner.f x)

namespace PreservesFaceGerms
variable {p : M≃ₜM'} {e : B.atlas.Diffeo B'.atlas} {f : X≃ₜX'} {g : Y≃ₜY'}
   {j : r.PreservesCollarGerm r' e f} {k : b.PreservesCollarGerm b' e g}
     (x : PreservesFaceGerms L L' j k p)
include x

lemma map_red_boundary (u) : p (L.red.boundary u) = L'.red.boundary (f u) :=
  x.red_germ.self_of_nhds _

lemma symm : PreservesFaceGerms L' L j.symm k.symm p.symm := by
 refine ⟨?_, ?_, ?_⟩
 · filter_upwards [x.red_germ] with t ht a; exact p.symm_apply_eq.mpr (by rw [ht, Homeomorph.apply_symm_apply])
 · filter_upwards [x.blue_germ] with t ht a; exact p.symm_apply_eq.mpr (by rw [ht, Homeomorph.apply_symm_apply])
 obtain ⟨u, h⟩ := x.exists_innerDiffeo
 refine ⟨u.symm, ?_⟩
 intro q; apply p.injective; rw [← h, Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end PreservesFaceGerms
end Corner

namespace GlueMaps
open Corner
variable {e : B.atlas.Diffeo B'.atlas} {f : X≃ₜX'} {g : Y≃ₜY'} {h : Z≃ₜZ'}
   {j : r.PreservesCollarGerm r' e f} {k : b.PreservesCollarGerm b' e g}
     {l : c.PreservesCollarGerm c' e h}
variable {u : M≃ₜM'} {v : N≃ₜN'}
   (P : CornerGluing L.toCornerCollars R.toCornerCollars W K)
     (Q : CornerGluing L'.toCornerCollars R'.toCornerCollars W' K')
   (T : PreservesFaceGerms L L' j k u) (S : PreservesFaceGerms R R' j l v)

abbrev boundaryGluing : CollarGluing b.collar c.collar K := ⟨P.p, P.q, P.boundaryPushout⟩

def boundaryDiffeo : P.boundaryManifold.atlas.Diffeo Q.boundaryManifold.atlas :=
  CollarGluing.glueDiffeo (boundaryGluing P) (boundaryGluing Q) k l
    (boundaryGluing P).smooth_gluedAtlas (boundaryGluing Q).smooth_gluedAtlas

lemma boundaryDiffeo_left (x) : boundaryDiffeo (k := k) (l := l) P Q (P.p x) = Q.p (g x) :=
  CollarGluing.glueDiffeo_left (boundaryGluing P) (boundaryGluing Q) k l
    (boundaryGluing P).smooth_gluedAtlas (boundaryGluing Q).smooth_gluedAtlas _

lemma boundaryDiffeo_right (x) : boundaryDiffeo (k := k) (l := l) P Q (P.q x) = Q.q (h x) :=
  CollarGluing.glueDiffeo_right (boundaryGluing P) (boundaryGluing Q) k l
    (boundaryGluing P).smooth_gluedAtlas (boundaryGluing Q).smooth_gluedAtlas _

include T S in
private lemma compatible (x) : (Q.i ∘ u) (L.red.boundary x) = (Q.j ∘ v) (R.red.boundary x) :=
    (congrArg Q.i (T.map_red_boundary x)).trans ((Q.pushout.commutes _).trans
        (congrArg Q.j (S.map_red_boundary x).symm))

def desc : W → W' := P.pushout.desc (Q.i ∘ u) (Q.j ∘ v)
omit T S in theorem desc_left (x) : desc (u:=u) (v:=v) P Q (P.i x) = Q.i (u x) := P.pushout.desc_left _
include T S in theorem desc_right (x) : desc (u:=u) (v:=v) P Q (P.j x) = Q.j (v x) := P.pushout.desc_right (compatible Q T S) x

include T S
private lemma continuous_desc : Continuous (desc (u := u) (v := v) P Q) := by
 apply P.pushout.continuous_iff.mpr; rw [show desc P Q ∘ P.i = Q.i ∘ u from funext (desc_left P Q), show desc P Q ∘ P.j = Q.j ∘ v from funext (desc_right P Q T S)]
 exact ⟨Q.pushout.closed_left.continuous.comp u.continuous,
     Q.pushout.closed_right.continuous.comp v.continuous⟩

def homeomorph : W≃ₜW' where
 toFun := desc (u := u) (v := v) P Q
 invFun := desc (u := u.symm) (v := v.symm) Q P
 left_inv x := by rcases P.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
                  exacts [by rw [desc_left, desc_left, Homeomorph.symm_apply_apply], by rw [desc_right P Q T S, desc_right Q P T.symm S.symm, Homeomorph.symm_apply_apply]]
 right_inv x := by rcases Q.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
                   exacts [by rw [desc_left, desc_left, Homeomorph.apply_symm_apply], by rw [desc_right Q P T.symm S.symm, desc_right P Q T S, Homeomorph.apply_symm_apply]]
 continuous_toFun := continuous_desc P Q T S
 continuous_invFun := continuous_desc Q P T.symm S.symm

lemma homeomorph_left (x) : homeomorph P Q T S (P.i x) = Q.i (u x) := desc_left ..

lemma homeomorph_right (x) : homeomorph P Q T S (P.j x) = Q.j (v x) := desc_right P Q T S x

lemma collar_germ : ∀ᶠ t : Half in 𝓝 0, ∀ x : K,
 homeomorph P Q T S (P.gluedManifold.collar.map (x, t)) = Q.gluedManifold.collar.map
   (boundaryDiffeo (k := k) (l := l) P Q x, t) := by
 filter_upwards [T.blue_germ, S.blue_germ] with t ht hs x
 rcases P.boundaryPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
 · rw [boundaryDiffeo_left, show P.gluedManifold.collar.map _ = P.i _ from P.collarMap_left _ _,
       homeomorph_left,
         show Q.gluedManifold.collar.map _ = Q.i _ from Q.collarMap_left _ _, ht]
 rw [boundaryDiffeo_right, show P.gluedManifold.collar.map _ = P.j _ from P.collarMap_right _ _,
     homeomorph_right,
         show Q.gluedManifold.collar.map _ = Q.j _ from Q.collarMap_right _ _, hs]

private lemma mem_interior_iff {x : W} :
    x ∈ P.interiorSet ↔ homeomorph P Q T S x ∈ Q.interiorSet := by
  have g :
      range Q.gluedManifold.collar.boundary = homeomorph P Q T S '' range
        P.gluedManifold.collar.boundary := by
    rw [← (((boundaryDiffeo (k := k) (l := l) P Q).toEquiv.surjective).range_comp)]
    rw [← range_comp]; exact congrArg range (funext fun x => (collar_germ P Q T S).self_of_nhds x |>.symm)
  change _ ∉ range _ ↔ _ ∉ range Q.gluedManifold.collar.boundary; rw [g, (homeomorph P Q T S).injective.mem_set_image]; rfl

def innerMap (x : P.gluedManifold.inner.domain.X) : Q.gluedManifold.inner.domain.X :=
  ⟨_, (mem_interior_iff P Q T S).mp x.2⟩

private lemma innerMap_injective : Injective (innerMap P Q T S) :=
  fun _ _ h => Subtype.ext ((homeomorph P Q T S).injective (congrArg Subtype.val h))

private lemma innerMap_surjective (x : Q.interiorSet) :
   ∃ y : P.interiorSet, innerMap P Q T S y = x := by
   obtain ⟨y, e'⟩ := (homeomorph P Q T S).surjective x.val
   exact ⟨⟨_, (mem_interior_iff P Q T S).mpr (e'.symm ▸ x.2)⟩, Subtype.ext e'⟩

private def absHeight (x : Band) : Half := ⟨|x.val|,abs_nonneg _,abs_lt.mpr x.2⟩

omit T S in
private lemma absHeight_pos (x : Half) : absHeight (Band.pos x) = x :=
  Subtype.ext (abs_of_nonneg x.2.1)

omit T S in
private lemma absHeight_neg (x : Half) : absHeight (Band.neg x) = x :=
  Subtype.ext ((abs_neg x.val).trans (abs_of_nonneg x.2.1))

lemma seam_germ (x : r.inner.domain.X) :
    homeomorph P Q T S ∘ P.seamMap =ᶠ[𝓝 (x, 0)] Q.seamMap ∘ Prod.map j.innerDiffeo id := by
 have v := ((show Continuous (absHeight ∘ (@Prod.snd r.inner.domain.X Band)) from (show Continuous absHeight by unfold absHeight; fun_prop).comp continuous_snd).continuousAt (x := (x, (0 : Band))))
 have h : Tendsto (absHeight ∘ Prod.snd) (𝓝 (x, (0 : Band))) (𝓝 (0 : Half)) := by
    change Tendsto _ _ (𝓝 (absHeight (Band.pos 0))) at v
    rwa [absHeight_pos] at v
 filter_upwards [h.eventually T.red_germ, h.eventually S.red_germ] with z ht hs; rcases z with ⟨z, t⟩
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩ <;> dsimp only [comp_apply] <;> dsimp only [comp, Prod.snd] at ht hs
 · rw [absHeight_pos] at hs; rw [P.seamMap_right, homeomorph_right, hs]; exact (congrArg (fun t₁ => Q.j (R'.red.map (t₁, t))) (j.map_innerDiffeo z).symm).trans (Q.seamMap_right _ t).symm
 rw [absHeight_neg] at ht; rw [P.seamMap_left, homeomorph_left, ht]; exact (congrArg (fun t₁ => Q.i (L'.red.map (t₁, t))) (j.map_innerDiffeo z).symm).trans (Q.seamMap_left _ t).symm

private lemma local_left (x : L.inner.domain.X) :
    P.gluedManifold.inner.domain.atlas.LocalDiffeoAt Q.gluedManifold.inner.domain.atlas
      (innerMap P Q T S) (P.leftPatch.f x) := by
 apply SmoothStructure.LocalDiffeoAt.cancel_right (P.seamAtlas.local_left x)
 erw [show innerMap P Q T S ∘ P.leftPatch.f = Q.leftPatch.f ∘
     T.exists_innerDiffeo.choose from funext fun x => Subtype.ext
      ((homeomorph_left P Q T S _).trans (congrArg Q.i (T.exists_innerDiffeo.choose_spec x).symm))]
 exact SmoothStructure.LocalDiffeo.comp T.exists_innerDiffeo.choose.isLocalDiffeomorph
   Q.seamAtlas.local_left x

private lemma local_right (x : R.inner.domain.X) :
    P.gluedManifold.inner.domain.atlas.LocalDiffeoAt Q.gluedManifold.inner.domain.atlas
      (innerMap P Q T S) (P.rightPatch.f x) := by
 apply SmoothStructure.LocalDiffeoAt.cancel_right (P.seamAtlas.local_right x)
 erw [show innerMap P Q T S ∘ P.rightPatch.f = Q.rightPatch.f ∘
     S.exists_innerDiffeo.choose from funext fun x => Subtype.ext
      ((homeomorph_right P Q T S _).trans (congrArg Q.j (S.exists_innerDiffeo.choose_spec x).symm))]
 exact SmoothStructure.LocalDiffeo.comp S.exists_innerDiffeo.choose.isLocalDiffeomorph
   Q.seamAtlas.local_right x

lemma local_innerMap :
    P.gluedManifold.inner.domain.atlas.LocalDiffeo Q.gluedManifold.inner.domain.atlas
      (innerMap P Q T S) := by
 intro x
 rcases P.seamAtlas.covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
 · exact local_left P Q T S x
 · exact local_right P Q T S x
 rcases band_cases x with ⟨x,rfl⟩|⟨x,rfl⟩|H
 · rw [show P.seamPatch.f (negativeSide x) = P.leftPatch.f (L.innerCollar x) from Subtype.ext ((P.seamMap_left _ _).trans (congrArg P.i (L.map_innerCollar x).symm))]; exact local_left P Q T S _
 · rw [show P.seamPatch.f (positiveSide x) = P.rightPatch.f (R.innerCollar x) from Subtype.ext ((P.seamMap_right _ _).trans (congrArg P.j (R.map_innerCollar x).symm))]; exact local_right P Q T S _
 obtain ⟨x, t⟩ := x
 change t = 0 at H; subst t
 apply SmoothStructure.LocalDiffeoAt.cancel_right (P.seamAtlas.local_middle (x, 0))
 apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (f := Q.seamPatch.f ∘
     Prod.map j.innerDiffeo id) (A := P.seamPatch.domain.atlas)
 · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
       j.innerDiffeo.isLocalDiffeomorph bandAtlas.id_local) Q.seamAtlas.local_middle (x, 0)
 filter_upwards [seam_germ P Q T S x] with x hx
 exact Subtype.ext (show ((Q.seamPatch.f ∘ Prod.map j.innerDiffeo id) x).val =
     ((innerMap P Q T S ∘ P.seamPatch.f) x).val from hx.symm)

lemma preservesGerm :
    P.gluedManifold.PreservesCollarGerm Q.gluedManifold (boundaryDiffeo (k := k) (l := l) P Q)
      (homeomorph P Q T S) :=
 ⟨collar_germ P Q T S, IsLocalDiffeomorph.diffeomorphOfBijective (local_innerMap P Q T S)
     ⟨innerMap_injective P Q T S, innerMap_surjective P Q T S⟩, fun _ => rfl⟩

end GlueMaps
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Filter Function Sum TopologicalSpace _root_.Topology _root_.Manifold
open scoped Filter ContDiff
noncomputable section
variable {A X Y Z T U : Type} [TopologicalSpace A] [TopologicalSpace X]
 [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace T] {n : ℕ}

-- Support lemma for filters over closed `IsPushout`.
namespace ClosedSpan.IsPushout
variable {S : ClosedSpan A X Y} {i : X → Z} {j : Y → Z} (L : S.IsPushout i j)
include L

lemma combine_germ (s : A) {p : Z → Prop} (h : ∀ᶠ x in 𝓝 (S.a s), p (i x))
    (k : ∀ᶠ x in 𝓝 (S.b s), p (j x)) : ∀ᶠ z in 𝓝 (i (S.a s)), p z := by
  obtain ⟨x, hx, X, a⟩ := mem_nhds_iff.mp h
  obtain ⟨y, hy, Y, b⟩ := mem_nhds_iff.mp k
  have z : i (S.a s) ∉ i '' xᶜ := by
    rintro ⟨w, r, e⟩; exact r (L.closed_left.injective e ▸ a)
  have w : i (S.a s) ∉ j '' yᶜ := by
    rintro ⟨w, r, e⟩; exact r (L.closed_right.injective (e.trans (L.commutes s)) ▸ b)
  filter_upwards [(L.closed_left.isClosedMap _ X.isClosed_compl).isOpen_compl.mem_nhds z,
    (L.closed_right.isClosedMap _ Y.isClosed_compl).isOpen_compl.mem_nhds w] with t l r
  rcases L.onto t with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact hx (by by_contra k; exact l ⟨_, k, rfl⟩)
  exact hy (by by_contra k; exact r ⟨_, k, rfl⟩)

end ClosedSpan.IsPushout

end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Function TopologicalSpace _root_.Topology _root_.Manifold Filter
open scoped Filter ContDiff
noncomputable section
namespace Rounding.CornerMap

structure FlatAtAxes (S : CornerMap) : Prop where
 flatL (x : Half) (h : x ≠ 0) : S.map =ᶠ[𝓝 (x, 0)] Prod.map Band.neg id
 flatR (x : Half) (h : x ≠ 0) : S.map =ᶠ[𝓝 (0, x)] Prod.map Band.pos id ∘ Prod.swap

open Real in
lemma standard_flatAtAxes : standard.FlatAtAxes where
 flatL x h := by
  let l := fun z : Half => ((halfEquiv z) : ℝ)
  have c : Continuous l := NNReal.continuous_coe.comp halfEquiv.continuous
  filter_upwards [((c.comp continuous_fst).sub (continuous_const.mul
          (c.comp continuous_snd))).continuousAt (x := (x, (0 : Half)))
      ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (show 0 < l x - exp 1 *
          l 0 by simp [l, halfEquiv_zero, h, (halfEquiv_pos_iff x).2]))] with y hy
  exact roundSquare_left _ _ (le_of_lt (sub_pos.mp hy))
 flatR x h := by
  let l := fun z : Half => ((halfEquiv z) : ℝ)
  have c : Continuous l := NNReal.continuous_coe.comp halfEquiv.continuous
  filter_upwards [((c.comp continuous_snd).sub (continuous_const.mul
          (c.comp continuous_fst))).continuousAt (x := ((0 : Half), x))
      ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (show 0 < l x - exp 1 *
          l 0 by simp [l, halfEquiv_zero, h, (halfEquiv_pos_iff x).2]))] with y hy
  exact roundSquare_right _ _ (le_of_lt (sub_pos.mp hy))

lemma FlatAtAxes.flip {S : CornerMap} (K : S.FlatAtAxes) : S.flip.FlatAtAxes where
 flatL x h := by
  filter_upwards [continuous_swap.continuousAt (x := (x, 0)) (K.flatR x h)] with v hv
  rw [S.flip_apply, show _ = _ from (hv : S.map v.swap = (Band.pos v.1, v.2))]; rfl
 flatR x h := by
  filter_upwards [continuous_swap.continuousAt (x := (0, x)) (K.flatL x h)] with v hv
  rw [S.flip_apply, show _ = _ from (hv : S.map v.swap = (Band.neg v.2, v.1))]
  exact Prod.ext (Band.flip_neg _) rfl

end Rounding.CornerMap
namespace CollarGluing
open Rounding
variable {n : ℕ} {R R' : OpenManifold n}
 {X Y X' Y' Z Z' : Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z] [TopologicalSpace Z']
 {A : CollaredManifold X R} {B : CollaredManifold Y R} {A' : CollaredManifold X' R'}
   {B' : CollaredManifold Y' R'}
 {P : CollarGluing A.collar B.collar Z} {P' : CollarGluing A'.collar B'.collar Z'}
variable (S : CornerMap)

lemma tile_germ_off_boundary [T2Space X] [CompactSpace R.X] (N : S.FlatAtAxes)
    (x : X) (f : x ∉ range A.collar.boundary) : P.tile S =ᶠ[𝓝 (x, 0)] Prod.map P.i id := by
 by_cases k : x ∈ range A.collar.map
 · obtain ⟨⟨q, t⟩, rfl⟩ := k
   have h : t ≠ 0 := (A.collar.mem_boundary_iff).not.1 f
   rw [show (A.collar.map (q, t), (0 : Half)) = cornerTube A.collar (q, t, 0) from rfl,
        ← isOpenEmbedding_cornerTube.map_nhds_eq (q, t, (0 : Half)), EventuallyEq, eventually_map]
   filter_upwards [continuous_snd.continuousAt (x := (q, (t, (0 : Half)))) (N.flatL t h)] with u hu
   change P.tile S (A.collar.map (u.1, u.2.1), u.2.2) = _
   rw [P.tile_collar, show _ = _ from (hu : S.map u.2 = (_, u.2.2))]
   exact Prod.ext (P.tube_neg ..) rfl
 exact P.germ_far S _ k

variable {u : X ≃ₜ X'} {v : Y ≃ₜ Y'} {s : Z ≃ₜ Z'} {e : R.atlas.Diffeo R'.atlas}
variable (P P') (XU : A.PreservesCollarGerm A' e u) (XV : B.PreservesCollarGerm B' e v)
variable (hs : ∀ x, s (P.i x) = P'.i (u x)) (ks : ∀ x, s (P.j x) = P'.j (v x))
include XU XV hs ks
lemma map_tube_germ (x : R.X) : s ∘ P.tube =ᶠ[𝓝 (x, 0)] P'.tube ∘ Prod.map e id := by
  rw [show (x, (0 : Gluing.Band)) = intoL ((halfSpan R.X).a x) from Prod.ext rfl Band.neg_zero.symm]
  refine bandPushout.combine_germ x (p := fun q => s (P.tube q) = (P'.tube ∘ Prod.map e id) q) ?_ ?_
  · filter_upwards [continuous_snd.continuousAt (x := zeroSection x) XU.map_collar_germ] with p a
    change s (P.tube (p.1, Band.neg p.2)) = P'.tube (e p.1, Band.neg p.2)
    rw [P.tube_neg, hs, P'.tube_neg]; exact congrArg P'.i (a p.1)
  filter_upwards [continuous_snd.continuousAt (x := zeroSection x) XV.map_collar_germ] with p a
  change s (P.tube (p.1, Band.pos p.2)) = P'.tube (e p.1, Band.pos p.2)
  rw [P.tube_pos, ks, P'.tube_pos]; exact congrArg P'.j (a p.1)

lemma map_tile_germ [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace R'.X]
    (N : S.FlatAtAxes) (x : X) :
 P'.tile S ∘ Prod.map u id =ᶠ[𝓝 (x, 0)] Prod.map s id ∘ P.tile S := by
 classical
 by_cases k : x ∈ range A.collar.boundary
 · obtain ⟨x, rfl⟩ := k
   have vc : Continuous (fun z : R.X × Square => (z.1, (S.map z.2).1)) :=
     continuous_fst.prodMk (continuous_fst.comp (S.map.continuous.comp continuous_snd))
   have e' : (S.map (0, 0)).1 = 0 := (congrArg Prod.fst (S.map_red 0)).trans Band.neg_zero
   have R : Tendsto (fun z : R.X × Square => (z.1, (S.map z.2).1)) (𝓝 (x, 0, 0)) (𝓝 (x, 0)) := by
     have L := vc.continuousAt (x := (x, 0, 0))
     change Tendsto _ _ (𝓝 (x, (S.map (0, 0)).1)) at L
     rw [e'] at L
     exact L
   rw [show (A.collar.boundary x, (0 : Half)) = cornerTube A.collar (x, 0, 0) from rfl,
        ← isOpenEmbedding_cornerTube.map_nhds_eq (x, 0, (0 : Half)), EventuallyEq, eventually_map]
   filter_upwards [(continuous_fst.comp continuous_snd).continuousAt (x := (x, (0, (0 : Half))))
       XU.map_collar_germ,
     R (map_tube_germ P P' XU XV hs ks x)] with p h k
   change (∀ x, u (A.collar.map (x, p.2.1)) = A'.collar.map (e x, p.2.1)) at h
   change P'.tile S (u (A.collar.map (p.1, p.2.1)), p.2.2) = Prod.map s id
     (P.tile S (A.collar.map (p.1, p.2.1), p.2.2))
   rw [show _ = _ from h p.1, P'.tile_collar, P.tile_collar]
   exact Prod.ext (k : s (P.tube (p.1, (S.map p.2).1)) = P'.tube (e p.1, (S.map p.2).1)).symm rfl
 filter_upwards [tile_germ_off_boundary (P := P) S N x k,
    (u.continuous.prodMap continuous_id).continuousAt (x := (x, (0 : Half)))
      (tile_germ_off_boundary (P := P') S N (u x) (map_not_boundary XU k))] with y h h'
 change P'.tile S (u y.1, y.2) = _
 change P'.tile S (u y.1, y.2) = (P'.i (u y.1), y.2) at h'
 rw [h', comp_apply, h]
 exact Prod.ext (hs ..).symm rfl
where
 map_not_boundary (G : A.PreservesCollarGerm A' e u) {x : X} (k : x ∉ range A.collar.boundary) : u x ∉ range A'.collar.boundary := by
   rintro ⟨y, h⟩; obtain ⟨y, rfl⟩ := e.surjective y; exact k ⟨y, u.injective ((G.map_boundary y).trans h)⟩

end CollarGluing
end

end OAI.Geometry.Manifold.Gluing

/-! Actual smooth structure on its blue face. -/

namespace OAI.Geometry.Manifold.Gluing.CollarGluing

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {n : ℕ} {R T : OpenManifold n} {M M' W W' X X' Z Z' : Type}
 [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X] [TopologicalSpace X']
 [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace Z] [TopologicalSpace Z']
 [T2Space W] [T2Space W'] [T2Space X] [T2Space X']
 [CompactSpace R.X] [CompactSpace T.X]
variable {X0 : CollaredManifold X R} {W0 : CollaredManifold W R}
  {P : CollarGluing X0.collar W0.collar Z}
 {X1 : CollaredManifold X' T} {W1 : CollaredManifold W' T} {Q : CollarGluing X1.collar W1.collar Z'}
 {B : SmoothStructure Z (n+1)} {B' : SmoothStructure Z' (n+1)}
 (D : P.Smooth B) (E : Q.Smooth B')
 {f : X ≃ₜ X'} {φ : R.atlas.Diffeo T.atlas} {F : B.Diffeo B'}
 (Rr : X0.PreservesCollarGerm X1 φ f) (Ai : ∀ x, F (P.i x) = Q.i (f x))
 (Ay : ∀ᶠ t : Band in 𝓝 0, ∀ x : R.X, F (P.tube (x, t)) = Q.tube (φ x, t))
include D E Rr Ai Ay

omit D E Ay in
omit [T2Space W] [T2Space W'] [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace T.X] Ai in
private theorem mem_boundary_iff (_Ai : ∀ x, F (P.i x) = Q.i (f x)) (x : X) :
    f x ∈ range X1.collar.boundary ↔ x ∈ range X0.collar.boundary := by
 constructor
 · rintro ⟨a, H⟩; obtain ⟨a, rfl⟩ := φ.surjective a; exact ⟨_, f.injective ((Rr.map_boundary a).trans H)⟩
 rintro ⟨a, rfl⟩; exact ⟨_, (Rr.map_boundary a).symm⟩

omit D E Ay in
omit [T2Space W] [T2Space W'] [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace T.X] in
private theorem mem_right_iff (z : Z) : z ∈ range P.j ↔ F z ∈ range Q.j := by
 rcases P.pushout.onto z with ⟨x,rfl⟩|u
 · rw [Ai x, Q.pushout.mem_right_iff, P.pushout.mem_right_iff]; exact (mem_boundary_iff Rr Ai x).symm
 constructor
 · intro h
   by_contra e
   obtain ⟨x, xE⟩ := (Q.pushout.onto (F z)).resolve_right e
   obtain ⟨w, rfl⟩ := f.surjective x
   obtain rfl : z = P.i w := F.injective (xE.symm.trans (Ai w).symm)
   rw [Ai] at e
   exact e ((Q.pushout.mem_right_iff (f w)).2 ((mem_boundary_iff Rr Ai w).2
         ((P.pushout.mem_right_iff ..).1 h)))
 exact fun _ => u

omit D E Ay in
def rightHomeomorph : W ≃ₜ W' := P.pushout.closed_right.isEmbedding.toHomeomorph |>.trans <|
  ((F.toHomeomorph.image (range P.j)).trans (Homeomorph.setCongr (show F.toHomeomorph '' range P.j =
          range Q.j from by
    ext x; obtain ⟨v, rfl⟩ := F.toHomeomorph.surjective x; rw [F.toHomeomorph.injective.mem_set_image]; exact mem_right_iff Rr Ai v))).trans Q.pushout.closed_right.isEmbedding.toHomeomorph.symm

omit D E Ay in
omit [T2Space W] [T2Space W'] [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace T.X] in
lemma map_rightHomeomorph (x : W) : F (P.j x) = Q.j (rightHomeomorph Rr Ai x) := by
  exact congrArg Subtype.val (Q.pushout.closed_right.isEmbedding.toHomeomorph.apply_symm_apply
    (⟨F (P.j x), (mem_right_iff Rr Ai (P.j x)).1 (mem_range_self _)⟩ : range Q.j)).symm

omit D E in
omit [T2Space W] [T2Space W'] [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace T.X] in
lemma right_collar_germ :
    ∀ᶠ t : Half in 𝓝 0, ∀ x, (rightHomeomorph Rr Ai) (W0.collar.map (x, t)) =
      W1.collar.map (φ x, t) := by
  filter_upwards [Band.closed_pos.continuous.continuousAt (x := (0 : Half)) Ay] with t h x
  apply Q.pushout.closed_right.injective
  rw [← map_rightHomeomorph, ← P.tube_pos, ← Q.tube_pos]; exact h x

omit D E Ay in
omit [T2Space W] [T2Space W'] [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace T.X] in
private lemma right_inner_mem (x : W0.inner.domain.X) :
    (rightHomeomorph Rr Ai) (W0.inner.f x) ∈ range W1.inner.f := by
 rw [W1.mem_inner_iff]
 rintro ⟨v, H⟩
 have Qx : Q.j ((rightHomeomorph Rr Ai) (W0.inner.f x)) ∈ range Q.i :=
   (Q.pushout.flip.mem_right_iff _).2 ⟨v, H⟩
 obtain ⟨y, e⟩ := Qx
 obtain ⟨y, rfl⟩ := f.surjective y
 rw [← Ai, ← map_rightHomeomorph] at e
 exact W0.inner_not_boundary x ((P.pushout.flip.mem_right_iff _).1 ⟨y, F.injective e⟩)

include D E Ay
omit [T2Space W] [T2Space W'] [T2Space X] [T2Space X'] [CompactSpace R.X] [CompactSpace T.X] in
lemma right_preservesGerm : W0.PreservesCollarGerm W1 φ (rightHomeomorph Rr Ai) := by
 let h := W1.inner.pull (rightHomeomorph Rr Ai ∘ W0.inner.f) (right_inner_mem Rr Ai)
 have i (x) : W1.inner.f (h x) = rightHomeomorph Rr Ai (W0.inner.f x) := W1.inner.map_pull ..
 have l : W0.inner.domain.atlas.LocalDiffeo W1.inner.domain.atlas h := by
   intro x; apply SmoothStructure.cancel_left (E.blue (h x)) (Q.pushout.closed_right.injective.comp W1.inner.open_emb.injective)
   rw [show (Q.j ∘ W1.inner.f) ∘ h = F ∘ (P.j ∘ W0.inner.f) from funext fun x => (congrArg Q.j
         (i x)).trans (map_rightHomeomorph ..).symm]
   exact SmoothStructure.LocalDiffeo.comp D.blue F.isLocalDiffeomorph _
 refine ⟨right_collar_germ Rr Ai Ay, IsLocalDiffeomorph.diffeomorphOfBijective l ⟨?inj, ?surj⟩, i⟩
 · intro a b y
   exact W0.inner.open_emb.injective ((rightHomeomorph Rr Ai).injective
       ((i _).symm.trans ((congrArg W1.inner.f y).trans (i _))))
 intro x
 obtain ⟨z, rflh⟩ := (rightHomeomorph Rr Ai).surjective (W1.inner.f x)
 obtain ⟨z, rfl⟩ := (W0.mem_inner_iff z).2 (show z ∉ range W0.collar.boundary from by
   rintro ⟨v, rfl⟩; exact W1.inner_not_boundary x ⟨_, (show _ = W1.inner.f x from ((right_collar_germ Rr Ai Ay).self_of_nhds v).symm.trans rflh)⟩)
 exact ⟨z, W1.inner.open_emb.injective ((i z).trans rflh)⟩

open Rounding
variable (Ω : CornerMap) (N : Ω.FlatAtAxes)
include Ω N
variable {A : WithBoundary M B} {A' : WithBoundary M' B'} {α : M ≃ₜ M'}
variable (C : A.PreservesCollarGerm A' F α)
include C

lemma split_red_germ (x : X) :
    α ∘ (P.splitCorner Ω A D).red.map =ᶠ[𝓝 (x, 0)] (Q.splitCorner Ω A' E).red.map ∘
      Prod.map f id := by
  have n :=
    P.map_tile_germ Q Ω Rr (right_preservesGerm D E Rr Ai Ay) Ai (s := F.toHomeomorph)
      (map_rightHomeomorph Rr Ai) N x
  have h : Tendsto (Prod.snd ∘ P.tile Ω) (𝓝 (x, (0 : Half))) (𝓝 (0 : Half)) := by
    have l := (continuous_snd.comp (P.isOpenEmbedding_tile Ω).continuous).continuousAt (x := (x, 0))
    have w : (Prod.snd ∘ P.tile Ω) (x, (0 : Half)) = 0 := congrArg Prod.snd (P.tile_zero Ω x)
    unfold ContinuousAt at l; rwa [w] at l
  filter_upwards [n, h.eventually C.map_collar_germ] with y hy hz
  change α (A.collar.map (P.tile Ω y)) = A'.collar.map (Q.tile Ω (f y.1, y.2))
  rw [show Q.tile Ω (f y.1, y.2) = Prod.map F.toHomeomorph id (P.tile Ω y) from hy]
  exact hz (P.tile Ω y).1

lemma split_blue_germ (x : W) :
    α ∘ (P.splitCorner Ω A D).blue.map =ᶠ[𝓝 (x, 0)] (Q.splitCorner Ω A' E).blue.map ∘
      Prod.map (rightHomeomorph Rr Ai) id := by
  have n :=
    P.swap.map_tile_germ Q.swap Ω.flip (right_preservesGerm D E Rr Ai Ay) Rr
      (map_rightHomeomorph Rr Ai) (s := F.toHomeomorph) Ai N.flip x
  have h : Tendsto (Prod.snd ∘ P.swap.tile Ω.flip) (𝓝 (x, (0 : Half))) (𝓝 (0 : Half)) := by
    have l :=
      (continuous_snd.comp (P.swap.isOpenEmbedding_tile Ω.flip).continuous).continuousAt
        (x := (x, 0))
    have w : (Prod.snd ∘ P.swap.tile Ω.flip) (x, (0 : Half)) = 0 :=
      congrArg Prod.snd (P.swap.tile_zero Ω.flip x)
    unfold ContinuousAt at l; rwa [w] at l
  filter_upwards [n, h.eventually C.map_collar_germ] with y hy hz
  change α (A.collar.map (P.swap.tile Ω.flip y)) = A'.collar.map
    (Q.swap.tile Ω.flip (rightHomeomorph Rr Ai y.1, y.2))
  rw [show Q.swap.tile Ω.flip (rightHomeomorph Rr Ai y.1, y.2) = Prod.map F.toHomeomorph id
      (P.swap.tile Ω.flip y) from hy]
  exact hz (P.swap.tile Ω.flip y).1

omit Ω D E Ay Ai N Rr C in
omit [T2Space X] in
private lemma uniform_germ {p : X × Half → Prop} [CompactSpace X]
    (k : ∀ x, ∀ᶠ w in 𝓝 (x, (0 : Half)), p w) :
    ∀ᶠ t : Half in 𝓝 0, ∀ x, p (x, t) := by
  have q : univ ×ˢ {(0:Half)} ⊆ interior {x | p x} := fun w h => by
    rcases w with ⟨x, t⟩; obtain rfl : t = 0 := h.2
    exact mem_interior_iff_mem_nhds.mpr (k x)
  obtain ⟨X,Y,hX,hY,h'X,h'Y,U⟩ := generalized_tube_lemma isCompact_univ (isCompact_singleton (x:=(0:Half))) (isOpen_interior (s:={w | p w})) q
  filter_upwards [hY.mem_nhds (h'Y ((mem_singleton (0 : Half))))] with t ht x
  exact interior_subset (U ⟨h'X (mem_univ _), ht⟩)

theorem split_preservesGerms [CompactSpace X] [CompactSpace W] :
    (P.splitCorner Ω A D).PreservesFaceGerms (Q.splitCorner Ω A' E) Rr
      (right_preservesGerm D E Rr Ai Ay) α :=
  ⟨uniform_germ (split_red_germ D E Rr Ai Ay Ω N C),

   uniform_germ (split_blue_germ D E Rr Ai Ay Ω N C), C.exists_innerDiffeo⟩

end

end OAI.Geometry.Manifold.Gluing.CollarGluing

/-! ## All-height re-registration and transport when supports are aligned exactly -/

namespace OAI.Geometry.Manifold.Gluing.CollarGluing

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {n : ℕ} {R T : OpenManifold n}
  {X X' Y Y' Z Z' M M' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace M] [TopologicalSpace M']
 [T2Space X] [T2Space X'] [T2Space Y] [T2Space Y']
  [TopologicalSpace Z] [TopologicalSpace Z'] {B : SmoothStructure Z (n+1)}
    {B' : SmoothStructure Z' (n+1)}
 [CompactSpace R.X] [CompactSpace T.X]
  {A : CollaredManifold X R} {A' : CollaredManifold X' T} {V : CollaredManifold Y R}
    {V' : CollaredManifold Y' T}
  {P : CollarGluing A.collar V.collar Z} {Q : CollarGluing A'.collar V'.collar Z'}
  {α : R.atlas.Diffeo T.atlas} {f : X ≃ₜ X'} {K : B.Diffeo B'}
  {J : A.PreservesCollar A' α f} (paint : ∀ x, K (P.i x) = Q.i (f x))
  {D : P.Smooth B} {E : Q.Smooth B'}
  {δ : ∀ x t, K (P.tube (x, t)) = Q.tube (α x, t)}

include J D E δ in
omit [T2Space X] [T2Space X'] [T2Space Y] [T2Space Y'] [CompactSpace R.X] [CompactSpace T.X] in
lemma right_preservesCollar : V.PreservesCollar V' α (rightHomeomorph J.preservesGerm paint) := by
  let X := right_preservesGerm D E J.preservesGerm paint (Eventually.of_forall fun t x => δ x t)
  refine ⟨?_, X.exists_innerDiffeo⟩
  intro x t; apply Q.pushout.closed_right.injective
  rw [← map_rightHomeomorph J.preservesGerm paint, ← P.tube_pos, ← Q.tube_pos]; exact δ x _

open Rounding
variable {L : WithBoundary M B} {L' : WithBoundary M' B'} (Ω : CornerMap)
variable {v : M≃ₜM'}
variable {Θ : L.PreservesCollar L' K v}
include J D E δ Θ paint
lemma map_split_red (x t) :
    v ((P.splitCorner Ω L D).red.map (x, t)) = (Q.splitCorner Ω L' E).red.map (f x, t) := by
  change v (L.collar.map _) = L'.collar.map _
  by_cases h : x ∈ range A.collar.map
  · obtain ⟨⟨s, u⟩, rfl⟩ := h
    rw [P.tile_collar, J.map_collar, Q.tile_collar, ← δ, Θ.map_collar]
  rw [P.tile_off Ω x t h, Q.tile_off, ← paint, Θ.map_collar]
  rintro ⟨⟨s, u⟩, Hu⟩; obtain ⟨s, rfl⟩ := α.surjective s
  exact h ⟨_, f.injective ((J.map_collar ..).trans Hu)⟩

lemma map_split_blue (x t) :
    v ((P.splitCorner Ω L D).blue.map (x, t)) = (Q.splitCorner Ω L' E).blue.map
      (rightHomeomorph J.preservesGerm paint x, t) := by
  refine map_split_red (Θ := Θ) (Ω := Ω.flip) (J := right_preservesCollar (D := D) (E := E) (J := J)
      (δ := δ) paint) (E := E.flip) (D := D.flip)
    (δ := ?_) (paint := map_rightHomeomorph J.preservesGerm paint) x t
  intro u w; rw [P.tube_swap, Q.tube_swap, δ]

end

end OAI.Geometry.Manifold.Gluing.CollarGluing

namespace OAI.Geometry.Manifold.Gluing.CollarGluing

open Function Set TopologicalSpace _root_.Topology Filter _root_.Manifold Rounding
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OpenManifold n} {W X Y Z : Type} [TopologicalSpace W] [TopologicalSpace X]
 [TopologicalSpace Y] [TopologicalSpace Z] [T2Space X] [T2Space Y]
 [CompactSpace S.X]
variable {r : CollaredManifold X S} {b : CollaredManifold Y S}
variable (P : CollarGluing r.collar b.collar Z) (Ω : CornerMap) {A : SmoothStructure Z (n+1)}
  (h : P.Smooth A)
variable (B : WithBoundary W A)

lemma round_split_collar (x t) :
    (P.roundCorner Ω (P.splitCorner Ω B h) A h).collar.map (x, t) = B.collar.map (x, t) := by
 change P.rounding Ω _ (x, t) = _
 obtain ⟨v,H⟩|⟨v,H⟩ := P.tiles_cover Ω (x,t)
 exact (congrArg (P.rounding Ω (P.splitCorner Ω B h)) H.symm).trans
   ((P.rounding_red ..).trans (congrArg _ H))
 exact (congrArg (P.rounding Ω (P.splitCorner Ω B h)) H.symm).trans ((P.rounding_blue ..).trans
     (congrArg _ H))

theorem round_split_preservesCollar :
    (P.roundCorner Ω (P.splitCorner Ω B h) A h).PreservesCollar B (Diffeomorph.refl ..)
      (Homeomorph.refl _) :=
  ⟨round_split_collar P Ω h B, Diffeomorph.refl .., fun _ => rfl⟩

theorem split_round_blue (C : Corner W r b) (x t) :
    (P.splitCorner Ω (P.roundCorner Ω C A h) h).blue.map (x, t) = C.blue.map (x, t) :=
  CollarGluing.rounding_blue ..

variable {S' : OpenManifold n} {X' Y' Z' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace Z'] [T2Space X']
 {r' : CollaredManifold X' S'} {b' : CollaredManifold Y' S'}
variable {f : X ≃ₜ X'} (Q : CollarGluing r'.collar b'.collar Z') {e : S.atlas.Diffeo S'.atlas}
 (h146 : r.PreservesCollar r' e f) (g : Z→Z')

include h146 in
omit [T2Space X] [T2Space Y] [CompactSpace S.X] [T2Space X'] in
lemma map_tile (H : ∀ x, g (P.i x) = Q.i (f x)) (K : ∀ a t, g (P.tube (a, t)) = Q.tube (e a, t))
    (x : X×Half) :
     Q.tile Ω (f x.1, x.2) = Prod.map g id (P.tile Ω x) := by
    rcases x with ⟨x, t⟩
    by_cases z : x ∈ range r.collar.map
    · obtain ⟨⟨a, u⟩, rfl⟩ := z; dsimp only; rw [h146.map_collar, Q.tile_collar, P.tile_collar]; exact Prod.ext (K a _).symm rfl
    rw [P.tile_off Ω x t z, Q.tile_off]
    · exact Prod.ext (H x).symm rfl
    rintro ⟨⟨a, u⟩, k⟩; obtain ⟨a, rfl⟩ := e.surjective a; exact z ⟨_, f.injective ((h146.map_collar ..).trans k)⟩

end

end OAI.Geometry.Manifold.Gluing.CollarGluing

namespace OAI.Geometry.Manifold.Gluing.CylinderContraction

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold IsotopyExtension Rounding
open Sum (inl inr)
open scoped ContDiff
noncomputable section
open CollarShift

lemma reparam_west : ∀ᶠ t : Gluing.Band in 𝓝 0, reparam 0 (west t) = west (rightShift t) := by
  filter_upwards [(continuous_subtype_val.continuousAt (x := (0 : Gluing.Band)))
    (Ioo_mem_nhds (by norm_num [leftInner, Band.zero_val]: leftInner < (0:Band).val) (by norm_num [rightInner, Band.zero_val]: (0:Band).val < rightInner))] with t ht
  change t.val ∈ Ioo leftInner rightInner at ht
  apply Subtype.ext
  change expand 0 t.val = CollarShift.η t.val
  rw [eta_affine (ht.2.le.trans (by norm_num [rightInner])), expand,
      CylinderContraction.affine ht.1.le ht.2.le, show CylinderContraction.cutoff 0 =
      0 from Real.smoothTransition.zero_of_nonpos (le_refl _)]
  unfold affineContraction; ring

lemma reparam_east :
    ∀ᶠ t : Gluing.Band in 𝓝 0, reparam 0 (east t) = west (leftShift (Band.reflect t)) := by
  filter_upwards [(continuous_subtype_val.continuousAt (x := (0 : Gluing.Band)))
    (Ioo_mem_nhds (by norm_num [Band.zero_val] : (-(1/4):ℝ) < (0:Band).val) (by norm_num [Band.zero_val]: (0:Band).val < 1/4))] with t ht
  change t.val ∈ Ioo (-(1/4) : ℝ) (1/4) at ht
  apply Subtype.ext
  have k : Band.reflect (Band.reflect t) = t := Band.reflect.left_inv _
  have h : leftShift (Band.reflect t) = Band.reflect (rightShift t) := by unfold leftShift; simp [k]
  rw [h]
  change expand 0 (-t.val-2) = - CollarShift.η _
  rw [eta_affine (le_trans ht.2.le (by norm_num)), expand, CylinderContraction.affine,
      show CylinderContraction.cutoff 0 = 0 from Real.smoothTransition.zero_of_nonpos (le_refl _)]
  · unfold affineContraction; ring
  all_goals dsimp only [leftInner, rightInner]; linarith [ht.1, ht.2]

end

end OAI.Geometry.Manifold.Gluing.CylinderContraction

namespace OAI.Geometry.Manifold.Gluing.CylinderContraction

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold IsotopyExtension Rounding
open Sum (inl inr)
open scoped ContDiff
noncomputable section
open CollarShift
variable {n : ℕ} {S : OpenManifold n} {X X' Z Z' M M' : Type} [TopologicalSpace X]
  [TopologicalSpace X']
 [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace M] [TopologicalSpace M']
 {P : CollaredManifold X (Cylinder.boundary S)} {Q : CollaredManifold X' (Cylinder.boundary S)}
 [CompactSpace S.X] [T2Space S.X] [T2Space X] [T2Space X'] [T2Space Z]
 (G : CollarGluing (Cylinder.manifold S).collar P.collar Z) {D : SmoothStructure Z (n+1)}
   (H : G.Smooth D)

open CollaredCylinder

def boundarySwap : (S.atlas.sum S.atlas).Diffeo (S.atlas.sum S.atlas) :=
  IsLocalDiffeomorph.diffeomorphOfBijective (SmoothStructure.localDiffeo_of_sum S.atlas S.atlas
      (S.atlas.sum S.atlas) (f := Sum.swap)
    (SmoothStructure.localDiffeo_inr _ _) (SmoothStructure.localDiffeo_inl _ _)) (Equiv.sumComm _ _).bijective

variable (e : S.atlas.Diffeo S.atlas)

def reverse := Homeomorph.prodCongr e.toHomeomorph ClosedBand.neg

def reverseBoundary : (Cylinder.boundary S).atlas.Diffeo (Cylinder.boundary S).atlas :=
  (SmoothStructure.sumCongr _ _ e e).trans boundarySwap

omit [CompactSpace S.X] [T2Space S.X] in
lemma reverse_preservesCollar :
    (Cylinder.manifold S).PreservesCollar (Cylinder.manifold S) (reverseBoundary e)
      (reverse e) := by
 refine CollaredManifold.PreservesCollar.certify (g := Prod.map e Band.reflect) ?_ ?_
   (SmoothStructure.LocalDiffeo.prod e.isLocalDiffeomorph reflection.isLocalDiffeomorph)
 · rintro (u|u) t
   · rfl
   exact Prod.ext rfl (ClosedBand.neg.left_inv _)
 exact fun _ => rfl

variable {K : SmoothStructure Z' (n+1)} (Y : CollarGluing (Cylinder.manifold S).collar Q.collar Z')
variable (E : Y.Smooth K) (A : CollaredManifold M (OpenManifold.mk Z D))
  (B : CollaredManifold M' (OpenManifold.mk Z' K))
variable (C : D.Diffeo K)

variable (subeye : ∀ x t, C (G.tube (inl x, rescale (ClosedBand.neg t))) =
    Y.i (e x, ClosedBand.neg t))
variable (north : ∀ᶠ t : Gluing.Band in 𝓝 0, ∀ x, C (G.tube (inl x, rightShift t)) =
    Y.tube (inr (e x), t))
    (south : ∀ᶠ t : Gluing.Band in 𝓝 0, ∀ x, C (G.tube (inl x, leftShift (Band.reflect t))) =
        Y.tube (inl (e x), t))
variable {ψ : M ≃ₜ M'} (W : A.PreservesCollarGerm B C ψ)
include G H Y E subeye north south W
variable [CompactSpace X] [CompactSpace M]

instance [CompactSpace Z] : CompactSpace (OpenManifold.mk Z D).X := inferInstanceAs (CompactSpace Z)

variable [CompactSpace Z] [T2Space M]

def adjustedHomeomorph (r : OpenUnit) := ((isotopy G H).homeomorph r A).trans ψ

def adjustedBoundary := ((ambientDiffeo G H 0).trans C)

omit subeye north south W E Y B in
omit [T2Space S.X] [T2Space X] [CompactSpace X] [CompactSpace M] in
lemma isotopy_preservesGerm (r : OpenUnit) :
    A.PreservesCollarGerm A (ambientDiffeo G H 0) ((isotopy G H).homeomorph r A) :=
  (isotopy G H).preservesGerm r A

omit north south W E in
omit [T2Space S.X] [T2Space X] [T2Space X'] [CompactSpace X] [CompactSpace Z] in
theorem map_boundary (x) : adjustedBoundary G H C (G.i x) = Y.i (reverse e x) := by
  obtain ⟨x, v⟩ := x; change C ((ambientDiffeo G H 0) _) = _
  rw [ambientDiffeo_zero, subeye]; rfl

omit W E subeye in
omit [T2Space S.X] [T2Space X] [T2Space X'] [CompactSpace X] [CompactSpace Z] in
theorem map_tube_germ :
    ∀ᶠ t : Gluing.Band in 𝓝 0, ∀ x, adjustedBoundary G H C (G.tube (x, t)) =
      Y.tube (reverseBoundary e x, t) := by
  filter_upwards [north, south, reparam_west, reparam_east] with t ht hu u v x
  rcases x with x|x
  · change C ((ambientDiffeo G H 0) _) = _
    rw [← tube_west]
    change C (extend G 0 _) = _; rw [extend_on_tube, u, tube_west]; exact ht x
  change C ((ambientDiffeo G H 0) _) = _
  rw [← tube_east]
  change C (extend G 0 _) = _; rw [extend_on_tube, v, tube_west]; exact hu x

omit E subeye north south Y in
omit [T2Space S.X] [T2Space X] [CompactSpace X] [CompactSpace M] in
lemma adjusted_preservesGerm (r : OpenUnit) :
    A.PreservesCollarGerm B (adjustedBoundary G H C) (adjustedHomeomorph G H A (ψ := ψ) r) := by
  let κ := isotopy_preservesGerm G H A r
  refine ⟨?_, κ.innerDiffeo.trans W.innerDiffeo, fun x => ?_⟩
  · filter_upwards [κ.map_collar_germ, W.map_collar_germ] with t ht hu x; exact Eq.trans (congrArg ψ (ht x)) (hu ((ambientDiffeo G H 0) x))
  exact (W.map_innerDiffeo _).trans (congrArg ψ (κ.map_innerDiffeo x))

local instance : CompactSpace (Cylinder.boundary S).X := inferInstanceAs (CompactSpace (S.X⊕S.X))
 omit [CompactSpace M] in
 theorem adjusted_preservesFaceGerms (Ω : CornerMap) (N : Ω.FlatAtAxes) (r : OpenUnit) : let a := map_boundary G H e Y C subeye; let b := map_tube_germ G H e Y C north south; let s := (reverse_preservesCollar e).preservesGerm
      (G.splitCorner Ω A H).PreservesFaceGerms (Y.splitCorner Ω B E) s
        (CollarGluing.right_preservesGerm H E s a b) (adjustedHomeomorph G H A (ψ := ψ) r) :=
    CollarGluing.split_preservesGerms H E (reverse_preservesCollar e).preservesGerm (map_boundary G H e Y C subeye) (map_tube_germ G H e Y C north south) Ω N (adjusted_preservesGerm G H A B C W r)

end

end OAI.Geometry.Manifold.Gluing.CylinderContraction
