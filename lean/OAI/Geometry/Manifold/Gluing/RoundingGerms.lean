import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
Compatible equivalences on the faces and interior of a corner preserve the collar germ after
rounding.
-/

namespace OAI.Geometry.Manifold.Gluing.RoundingGerms

noncomputable section
open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open scoped ContDiff

open Rounding

namespace CornerMap

structure FlatAtAxes (B : Rounding.CornerMap) : Prop where
 lower (t : Half) : t ≠ 0 → ∀ᶠ x : Square in 𝓝 (t, 0), B.map x = (Band.neg x.1, x.2)
 upper (t : Half) : t ≠ 0 → ∀ᶠ x : Square in 𝓝 (0, t), B.map x = (Band.pos x.2, x.1)

lemma FlatAtAxes.flip {B : Rounding.CornerMap} (t : FlatAtAxes B) : FlatAtAxes B.flip where
 lower a h := by
   filter_upwards [continuous_swap.continuousAt (x := (a, (0 : Half))).eventually
       (show ∀ᶠ _ : Square in 𝓝 (Prod.swap (a, (0 : Half))), _ from t.upper a h)] with x hx
   rw [CornerMap.flip_apply, hx]; exact Prod.ext (Band.flip_pos x.1) rfl
 upper a h := by
   filter_upwards [continuous_swap.continuousAt (x := ((0 : Half), a)).eventually
       (show ∀ᶠ _ : Square in 𝓝 (Prod.swap ((0 : Half), a)), _ from t.lower a h)] with x hx
   rw [CornerMap.flip_apply, hx]; exact Prod.ext (Band.flip_neg x.2) rfl

private lemma eventually_dominates (a b : Half) (h : Real.exp 1 * (halfEquiv b : ℝ) < halfEquiv a) :
   ∀ᶠ x : Square in 𝓝 (a, b), Real.exp 1 * (halfEquiv x.2 : ℝ) < halfEquiv x.1 :=
    (isOpen_lt (f := fun x : Square => Real.exp 1 * (halfEquiv x.2 : ℝ))
        (g := fun x => (halfEquiv x.1 : ℝ)) (continuous_const.mul (NNReal.continuous_coe.comp
            (halfEquiv.continuous.comp continuous_snd))) (NNReal.continuous_coe.comp
          (halfEquiv.continuous.comp continuous_fst))).mem_nhds h

theorem standard_flatAtAxes : FlatAtAxes standard where
 lower t h := (eventually_dominates t 0 (by simpa [halfEquiv_zero] using show 0 < (halfEquiv t : ℝ) from (halfEquiv_pos_iff t).mpr h)).mono (fun z w => roundSquare_left z.1 z.2 w.le)
 upper t h :=
    by
     filter_upwards [continuous_swap.continuousAt (x := ((0 : Half), t)).eventually
         (eventually_dominates t 0
           (by simpa [halfEquiv_zero] using show 0 < (halfEquiv t : ℝ) from (halfEquiv_pos_iff t).mpr h))] with x
       hx
     exact roundSquare_right x.1 x.2 hx.le

end CornerMap

open CollarGluing
variable {X Y X' Y' Z M N Z' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
 [TopologicalSpace Y'] [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace M]
   [TopologicalSpace N]
 {n : ℕ} {T T' : OpenManifold n} {R : CollaredManifold X T} {P : CollaredManifold X' T'}
   {B : CollaredManifold Y T} {Q : CollaredManifold Y' T'}
 (S : CollarGluing R.collar B.collar Z) (D : CollarGluing P.collar Q.collar Z')
   {e : T.atlas.Diffeo T'.atlas}
 {f : X ≃ₜ X'} {g : Y ≃ₜ Y'} (A : Rounding.CornerMap)

variable (U : R.PreservesCollarGerm P e f) (V : B.PreservesCollarGerm Q e g)
 {F : Z ≃ₜ Z'} (u : ∀ x, F (S.i x) = D.i (f x)) (v : ∀ y, F (S.j y) = D.j (g y))

private abbrev absHeight (t : Gluing.Band) : Half := ⟨|t.val|, abs_nonneg _, abs_lt.mpr t.2⟩
include U V u v
private theorem tube_germ :
    ∀ᶠ t : Gluing.Band in 𝓝 0, ∀ x, F (S.tube (x, t)) = D.tube (e x, t) := by
 have nt : Tendsto RoundingGerms.absHeight (𝓝 0) (𝓝 0) := by
   rw [← show RoundingGerms.absHeight 0 = 0 from Subtype.ext abs_zero]; exact (show Continuous RoundingGerms.absHeight from by unfold RoundingGerms.absHeight; fun_prop).continuousAt
 filter_upwards [nt.eventually U.map_collar_germ, nt.eventually V.map_collar_germ] with t hu hv x
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · change ∀ y, g (B.collar.map (y, RoundingGerms.absHeight (Band.pos t))) =
     Q.collar.map (e y, RoundingGerms.absHeight (Band.pos t)) at hv
   rw [show RoundingGerms.absHeight (Band.pos t) = t from Subtype.ext
       (abs_of_nonneg t.property.1)] at hv
   rw [S.tube_pos, D.tube_pos, v, hv]
 change ∀ y, f (R.collar.map (y, RoundingGerms.absHeight (Band.neg t))) =
   P.collar.map (e y, RoundingGerms.absHeight (Band.neg t)) at hu
 rw [show RoundingGerms.absHeight (Band.neg t) = t from Subtype.ext
     ((abs_neg t.val).trans (abs_of_nonneg t.property.1))] at hu
 rw [S.tube_neg, D.tube_neg, u, hu]

private theorem tile_germ_at_boundary (x : T.X) :
    Prod.map F id ∘ S.tile A =ᶠ[𝓝 (R.collar.boundary x, (0 : Half))] D.tile A ∘ Prod.map f id := by
 change _ =ᶠ[𝓝 (cornerTube R.collar (x, 0, 0))] _
 rw [← (CollarGluing.isOpenEmbedding_cornerTube (r := R.collar)).map_nhds_eq (x, 0, 0)]
 apply eventually_map.mpr
 let p : T.X × Square → Half := fun z => z.2.1
 let q : T.X × Square → Band := fun z => (A.map z.2).1
 have c : q (x, 0, 0) = 0 := (congrArg Prod.fst (A.map_red 0)).trans Band.neg_zero
 have w : Tendsto q (𝓝 (x,0,0)) (𝓝 0) := by rw [← c]; exact (continuous_fst.comp (A.map.continuous.comp continuous_snd)).continuousAt
 filter_upwards [w.eventually (tube_germ S D U V u v),
     (continuous_fst.comp continuous_snd).continuousAt (x := (x, (0 : Half), (0 : Half))).eventually
     U.map_collar_germ] with ⟨z, t, w⟩ hs ht
 change Prod.map F id (S.tile A (R.collar.map (z, t), w)) = D.tile A (f (R.collar.map (z, t)), w)
 rw [show f (R.collar.map (z, t)) = P.collar.map (e z, t) from ht z, S.tile_collar, D.tile_collar]
 exact Prod.ext (hs z) rfl

variable (c : CornerMap.FlatAtAxes A)
variable [T2Space X] [CompactSpace T.X] [T2Space X'] [CompactSpace T'.X]

omit U V u v [T2Space X'] [CompactSpace T'.X] in
include c in
private lemma tile_germ_off_boundary (x : X) (h : x ∉ range R.collar.boundary) :
    S.tile A =ᶠ[𝓝 (x, (0 : Half))] Prod.map S.i id := by
 by_cases k : x ∈ range R.collar.map
 · obtain ⟨⟨z, t⟩, rfl⟩ := k
   have e : t ≠ 0 := fun i => h ⟨z, congrArg R.collar.map (Prod.ext rfl i.symm)⟩
   change _ =ᶠ[𝓝 (cornerTube R.collar (z, t, 0))] _
   rw [← (CollarGluing.isOpenEmbedding_cornerTube (r := R.collar)).map_nhds_eq (z, t, 0)]
   apply eventually_map.mpr
   filter_upwards [continuous_snd.continuousAt (x := (z, t, (0 : Half))).eventually
       (c.lower t e)] with ⟨z, t, v⟩ hk
   change S.tile A (R.collar.map (z, t), v) = (S.i (R.collar.map (z, t)), v)
   rw [S.tile_collar]; exact (show (S.tube (z, (A.map (t, v)).1), (A.map (t, v)).2) = _ by rw [hk]; exact Prod.ext (S.tube_neg ..) rfl)
 exact S.germ_far A 0 k

include c in
lemma map_tile_germ (x) :
    Prod.map F id ∘ S.tile A =ᶠ[𝓝 (x, (0 : Half))] D.tile A ∘ Prod.map f id := by
 by_cases h : x ∈ range R.collar.boundary
 · obtain ⟨x, rfl⟩ := h; exact tile_germ_at_boundary S D A U V u v x
 have l : f x ∉ range P.collar.boundary := by
   rintro ⟨z, k⟩; obtain ⟨y, rfl⟩ := e.surjective z; exact h ⟨y, f.injective ((U.map_boundary _).trans k)⟩
 filter_upwards [tile_germ_off_boundary S A c x h, (f.continuous.prodMap continuous_id).continuousAt
     (x := (x, (0 : Half))).eventually (tile_germ_off_boundary D A c (f x) l)] with ⟨x, t⟩ H G
 exact (congrArg (Prod.map F (id (α:=↑Half))) H).trans
   ((show Prod.map F (id (α:=↑Half)) (S.i x, t) = (D.i (f x), t) from Prod.ext (u x) rfl).trans
     G.symm)

variable {L : Corner M R B} {K : Corner N P Q} {m : M ≃ₜ N}

omit V u v U [T2Space X] [T2Space X'] [CompactSpace T.X] [CompactSpace T'.X] in
structure CompatibleGerms (L : Corner M R B) (K : Corner N P Q) (f : X ≃ₜ X') (g : Y ≃ₜ Y')
    (m : M ≃ₜ N) :
    Prop where
 red : ∀ᶠ t : Half in 𝓝 0, ∀ x, m (L.red.map (x, t)) = K.red.map (f x, t)
 blue : ∀ᶠ t : Half in 𝓝 0, ∀ x, m (L.blue.map (x, t)) = K.blue.map (g x, t)
 exists_innerDiffeo : ∃ i : L.inner.domain.atlas.Diffeo K.inner.domain.atlas, ∀ x, m (L.inner.f x) = K.inner.f (i x)

variable (cine : CompatibleGerms L K f g m) (snap : CornerMap.FlatAtAxes A)
include cine snap
variable [T2Space Y] [T2Space Y']

private lemma rounding_germ (z : Z) :
    m ∘ S.rounding A L =ᶠ[𝓝 (z, (0 : Half))] D.rounding A K ∘ Prod.map F id := by
 rcases S.pushout.onto z with ⟨z,rfl⟩|⟨z,rfl⟩
 · rw [← S.tile_zero A z, ← (S.isOpenEmbedding_tile A).map_nhds_eq (z, 0)]
   apply eventually_map.mpr
   filter_upwards [map_tile_germ S D A U V u v snap z,
     continuous_snd.continuousAt (x := (z, (0 : Half))).eventually cine.red] with ⟨x, t⟩ h ht
   change m (S.rounding A L (S.tile A (x, t))) = D.rounding A K (Prod.map F id (S.tile A (x, t)))
   rw [S.rounding_red, show Prod.map F id (S.tile A (x, t)) = D.tile A (f x, t) from h, D.rounding_red]; exact ht x
 rw [show (S.j z, (0 : Half)) = S.swap.tile A.flip (z, 0) from (S.swap.tile_zero A.flip z).symm,
     ← (S.swap.isOpenEmbedding_tile A.flip).map_nhds_eq (z, 0)]
 apply eventually_map.mpr
 filter_upwards [map_tile_germ S.swap D.swap A.flip V U v u snap.flip z,
   continuous_snd.continuousAt (x := (z, (0 : Half))).eventually cine.blue] with ⟨x, t⟩ h ht
 change m (S.rounding A L (S.swap.tile A.flip (x, t))) = D.rounding A K
   (Prod.map F id (S.swap.tile A.flip (x, t)))
 rw [S.rounding_blue, show Prod.map F id (S.swap.tile A.flip (x, t)) = D.swap.tile A.flip
     (g x, t) from h, D.rounding_blue]
 exact ht x

lemma uniform_rounding_germ [CompactSpace Z] :
    ∀ᶠ t : Half in 𝓝 0, ∀ z, m (S.rounding A L (z, t)) = D.rounding A K (F z, t) := by
 let r : Set (Z × Half) := {x | m (S.rounding A L x)= D.rounding A K (F x.1,x.2)}
 have H : univ ×ˢ {(0 : Half)} ⊆ interior r := by
  rintro ⟨x, t⟩ ⟨-, hs⟩; cases (show t = 0 from hs)
  exact mem_interior_iff_mem_nhds.mpr (rounding_germ S D A U V u v cine snap x)
 obtain ⟨x, y, P, Q, b, c, t⟩ :=
   generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (0 : Half))) isOpen_interior H
 filter_upwards [Q.mem_nhds (c (mem_singleton _))] with z w zz
 change (zz, z) ∈ r
 exact interior_subset (t ⟨b (mem_univ zz), w⟩)

omit u v in

theorem preservesGerm (α : SmoothStructure Z (n+1)) (β : SmoothStructure Z' (n+1)) (p : S.Smooth α)
    (q : D.Smooth β) [CompactSpace Z] :
  (S.roundCorner A L α p).PreservesCollarGerm (D.roundCorner A K β q) (S.glueDiffeo D U V p q)
    m := by
 refine ⟨?_, ?_⟩
 · exact uniform_rounding_germ S D A U V (F := (S.glueDiffeo D U V p q).toHomeomorph)
     (fun x => S.glueDiffeo_left D U V p q x) (fun y => S.glueDiffeo_right D U V p q y) cine snap
 obtain ⟨e, E⟩ := cine.exists_innerDiffeo; exact ⟨e, fun x => (E x).symm⟩

end

end OAI.Geometry.Manifold.Gluing.RoundingGerms
