module

public import OAI.GeometricTopology.EmbeddedArc.Collar

namespace OAI

@[expose] public section

namespace GeometricTopology

open Set Function Topology TopologicalSpace Metric
open scoped unitInterval

set_option autoImplicit false
-- Keep Hausdorff hypotheses on the brick API even when not needed in the implication.
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [T2Space X] [T2Space Y]
 {U A C E U' C' : Set X} {V B D F : Set Y} {S T L : Set Z} {n m : ℕ}

/-- An (n+1)-ball with boundary split into two n-balls meeting along their common boundary.
It isn't permitted to only specify the one face that one wants to glue along.
-/
structure BallFace (n : ℕ) (U A C E : Set X) : Prop where
  whole : BallPair (n+1) U (A ∪ C)
  face : BallPair n A E
  other : BallPair n C E
  seam : A ∩ C = E

namespace BallPair

omit [T2Space Y] in
/-- Transfer by a suitable restriction of a bond. Include a convenient variant whose matches on
boundaries also holds on possibly additional points. -/
theorem from_part {U' A' : Set X} {V' B' : Set Y} (q : CompactGraph U' V') (h : BallPair n U A')
    (a : U ⊆ U') (b : V ⊆ V') (e : B' ⊆ V) (s : q.Matches U V) (t : q.Matches A' B') :
    BallPair n V B' := BallPair.copy h e (q.restrict a b s h.compact.isClosed) (fun _ _ v => t v.1)

omit [T2Space X] [T2Space Y] in
/-- Boundary-only comparison. -/
theorem exists_boundary_correspondence (u : BallPair n U A) (v : BallPair n V B) :
    ∃ q : CompactGraph U V, q.Matches A B := by
  let p := u.2.choose
  let k := v.2.choose
  exact ⟨p.symm.trans k, p.symm.matchesTrans k (p.matchesSymm u.2.choose_spec) v.2.choose_spec⟩

omit [T2Space X] in
/-- Basic coordinate brick useful for a horizontal face. -/
theorem point (a : X) : BallPair 0 ({a} : Set X) ∅ := by
  let Z := CoordinateSpace 0
  have i : IsCompact (closedUnitBall (CoordinateSpace 0)) := isCompact_closedBall ..
  let p := CompactGraph.ofInjection (f := fun _ : CoordinateSpace 0 => a) i continuous_const.continuousOn
    (show (fun _ => a) '' closedUnitBall (CoordinateSpace 0) = {a} from Set.Nonempty.image_const (by simp [closedUnitBall]) a)
    (fun _ _ _ _ _ => Subsingleton.elim ..)
  refine ⟨empty_subset _, p, fun x y _ => iff_of_false (fun h => ?_) (notMem_empty _)⟩
  rw [show x = 0 from Subsingleton.elim ..] at h
  exact zero_ne_one ((norm_zero (E := CoordinateSpace 0)).symm.trans (mem_sphere_zero_iff_norm.mp h))

omit [T2Space X] [T2Space Y] in
theorem layer (a : BallPair n U A) (b : Y) : BallPair n (U ×ˢ {b}) (A ×ˢ {b}) := by
  simpa using a.prod (point b)

end BallPair

namespace CompactGraph

def prodSingleton (q : IsCompact U) (y : Y) : CompactGraph U (U ×ˢ {y}) :=
  CompactGraph.ofInjection q (fun x => (x, y)) (Continuous.prodMk_left _).continuousOn
    (by ext ⟨x, z⟩; simp [eq_comm]) (isEmbedding_prodMkLeft y).injective.injOn

omit [T2Space X] [T2Space Y] in
theorem ontoLayer_pass (q : IsCompact U) (y : Y) :
    (prodSingleton q y).Matches A (A ×ˢ {y}) := by
  rintro x z h; obtain ⟨-, rfl⟩ := CompactGraph.ofInjection_iff.mp (show (prodSingleton q y).rel _ _ from h); simp

end CompactGraph

namespace BallFace
variable (p : BallFace n U A C E)

include p in
omit [T2Space X] in
theorem swap_faces : BallFace n U C A E := by
  exact ⟨union_comm .. ▸ p.whole, p.other, p.face, (inter_comm ..).trans p.seam⟩

include p in
omit [T2Space X] in
theorem face_sub : A ⊆ U := subset_trans subset_union_left p.whole.1

include p in
/-- Compare faced balls extending any specified comparison of the selected face. -/
theorem chooseFace (q : BallFace n V B D F) (e : CompactGraph A B) (h : e.Matches E F) :
    ∃ r : CompactGraph U V, r.Enlarges e ∧ r.Matches C D ∧ r.Matches E F := by
  let s := e.restrict p.face.1 q.face.1 h p.face.edge_compact.isClosed
  have k : e.Enlarges s := e.enlarges_restrict ..
  obtain ⟨u, v⟩ := p.other.extend q.other s
  have d := e.agrees_compare u s k v (subset_of_eq p.seam) (subset_of_eq q.seam)
  obtain ⟨r, b⟩ := p.whole.extend q.whole (e.glueUnion u d)
  refine ⟨r, b.trans (e.enlarges_left ..), (b.trans (e.enlarges_right ..)).matches, ?_⟩
  exact ((b.trans (e.enlarges_left ..)).trans k).matches

include p in
omit [T2Space Y] in
/-- Push across any comparison. Note the intersection equality is handled internally. -/
theorem copy (q : CompactGraph U V) (b : B ⊆ V) (d : D ⊆ V) (e : F ⊆ V)
    (u : q.Matches A B) (v : q.Matches C D) (w : q.Matches E F) : BallFace n V B D F := by
  have t : B ∩ D = F := by
    ext x; constructor
    · rintro ⟨a, o⟩; obtain ⟨y, r⟩ := q.target_iff.mpr (b a)
      exact (w r).mp (p.seam ▸ ⟨(u r).mpr a, (v r).mpr o⟩)
    intro h; obtain ⟨y, r⟩ := q.target_iff.mpr (e h)
    have z := (w r).mpr h
    exact ⟨(u r).mp (p.face.1 z), (v r).mp (p.other.1 z)⟩
  have ub : F ⊆ B := subset_trans (subset_of_eq t.symm) inter_subset_left
  have ud : F ⊆ D := subset_trans (subset_of_eq t.symm) inter_subset_right
  exact ⟨p.whole.copy (union_subset b d) q (q.matchesUnion u v),
    BallPair.from_part q p.face p.face_sub b ub u w,
    BallPair.from_part q p.other p.swap_faces.face_sub d ud v w, t⟩

include p in
omit [T2Space Y] in
theorem image (f : X → Y) (u : ContinuousOn f U) (k : InjOn f U) :
    BallFace n (f '' U) (f '' A) (f '' C) (f '' E) := by
  let q := CompactGraph.ofInjection p.whole.compact f u rfl k
  have h (D : Set X) (b : D ⊆ U) : q.Matches D (f '' D) := by
    rintro x y r; obtain ⟨s, rfl⟩ := CompactGraph.ofInjection_iff.mp (show q.rel _ _ from r)
    exact (k.mem_image_iff b s).symm
  exact p.copy q (image_mono p.face_sub) (image_mono p.swap_faces.face_sub)
    (image_mono (subset_trans p.face.1 p.face_sub)) (h _ p.face_sub) (h _ p.swap_faces.face_sub)
    (h _ (subset_trans p.face.1 p.face_sub))

omit [T2Space Y] in
theorem prism (p : BallPair n U A) {a b : Y} (q : EmbeddedArc V a b) :
    BallFace n (U ×ˢ V) (U ×ˢ {a}) ((U ×ˢ {b}) ∪ (A ×ˢ V)) (A ×ˢ {a}) := by
  have ne := q.ne
  refine ⟨?_, p.layer a, p.attach_collar q.rev, ?_⟩
  · convert! p.prod q.intervalPair using 1; rw [prod_union]
    exact (union_assoc ..).symm.trans (union_comm ..)
  ext ⟨x, y⟩; constructor
  · rintro ⟨⟨k, h⟩, (⟨-, q'⟩|⟨q',-⟩)⟩
    · exact (ne ((show y = a from h).symm.trans q')).elim
    exact ⟨q', h⟩
  rintro ⟨k, v⟩; obtain rfl : y = a := v
  exact ⟨⟨p.1 k, rfl⟩, Or.inr ⟨k, q.contains_a⟩⟩

include p in
theorem align [T2Space Z] {u v : Z} (q : EmbeddedArc S u v) :
    ∃ r : CompactGraph U (A ×ˢ S), r.Enlarges (CompactGraph.prodSingleton p.face.compact u) ∧
      r.Matches C ((A ×ˢ {v}) ∪ (E ×ˢ S)) ∧ r.Matches E (E ×ˢ {u}) :=
  p.chooseFace (prism p.face q) (CompactGraph.prodSingleton p.face.compact u) (CompactGraph.ontoLayer_pass ..)

omit [T2Space X] in
theorem opposite {A C C' U U' E : Set X}
    (p : BallFace n U A C E) (q : BallFace n U' A C' E) (s : U ∩ U' ⊆ A) :
    U ∩ (C ∪ C') = C := by
  ext x; constructor
  · rintro ⟨a, b|b⟩; exact b
    apply p.other.1
    rw [← q.seam]; exact ⟨s ⟨a, q.swap_faces.face_sub b⟩, b⟩
  exact fun t => ⟨p.swap_faces.face_sub t, Or.inl t⟩

include p in
/-- Pasting two closed cells along a face. The common boundary E does not change. -/
theorem glue (q : BallFace n U' A C' E) (s : U ∩ U' = A) :
    BallFace n (U ∪ U') C C' E := by
  have s' : U' ∩ U ⊆ A := subset_of_eq ((inter_comm ..).trans s)
  let r := EmbeddedArc.unorderedInterval (u := 0) (v := (1 : ℝ)) zero_ne_one
  let t := EmbeddedArc.unorderedInterval (u := 0) (v := (-1 : ℝ)) (by norm_num)
  let z := EmbeddedArc.unorderedInterval (u := (-1 : ℝ)) (v := (1 : ℝ)) (by norm_num)
  let V := uIcc 0 (1 : ℝ)
  let V' := uIcc 0 (-1 : ℝ)
  let VV := uIcc (-1 : ℝ) 1
  have W : V ∪ V' = VV := by
    dsimp only [V, V', VV, uIcc]
    ext; norm_num; grind
  have J : V ∩ V' = {(0 : ℝ)} := by
    dsimp only [V, V', uIcc]; ext; norm_num; grind
  -- paste into the comparison cylinder A×V (nonnegative levels) ∪ A×V' (nonpositive)
  obtain ⟨L, Lr, Lc,-⟩ := p.align r
  obtain ⟨N, Nr, Nc,-⟩ := q.align t
  let A0 := CompactGraph.prodSingleton p.face.compact (0 : ℝ)
  have K : A ×ˢ V ∩ A ×ˢ V' = A ×ˢ {(0 : ℝ)} := by rw [prod_inter_prod, inter_self, J]
  have join := L.agrees_compare N A0 Lr Nr (subset_of_eq s) (subset_of_eq K)
  have c : C ∩ C' = E := by
    ext x; constructor
    · rintro ⟨a, b⟩; rw [← p.seam]; exact ⟨(subset_of_eq s) ⟨p.swap_faces.face_sub a, q.swap_faces.face_sub b⟩, a⟩
    exact fun i => ⟨p.other.1 i, q.other.1 i⟩
  refine ⟨?_, p.other, q.other, c⟩
  let G := (L.glueUnion N join).cast rfl (show A ×ˢ V ∪ A ×ˢ V' = A ×ˢ VV from
    (prod_union ..).symm.trans (by rw [W]))
  apply (p.face.prod z.intervalPair).copy (union_subset_union p.swap_faces.face_sub q.swap_faces.face_sub)
    G.symm (G.matchesSymm ?_)
  let K := (A ×ˢ {(1 : ℝ)}) ∪ E ×ˢ V
  let H := (A ×ˢ {(-1 : ℝ)}) ∪ E ×ˢ V'
  have e : (E ×ˢ VV ∪ A ×ˢ ({-1} ∪ {1})) = K ∪ H := by
    rw [← W, prod_union, prod_union]; dsimp only [K, H]; grind
  have D := prism p.face r
  have D' := prism p.face t
  have yL : U ∩ (C ∪ C') = C := opposite p q (subset_of_eq s)
  have yR : U' ∩ (C ∪ C') = C' := by rw [union_comm]; exact opposite q p s'
  have wL : A ×ˢ V ∩ (K ∪ H) = K := opposite D D' (subset_of_eq (show _ from ?_))
  swap; · rw [prod_inter_prod, inter_self, J]
  have wR : A ×ˢ V' ∩ (K ∪ H) = H := by
    rw [union_comm]; apply opposite D' D
    rw [prod_inter_prod, inter_self, inter_comm V', J]
  change G.Matches _ (E ×ˢ VV ∪ A ×ˢ ({-1} ∪ {1}))
  rw [e]; intro x y v
  rcases v with v|v
  · have u := L.mem_source v; have b := L.mem_target v
    exact ⟨fun w => Or.inl ((Lc v).mp (yL ▸ ⟨u, w⟩)),
      fun w => Or.inl ((Lc v).mpr (subset_of_eq wL ⟨b, w⟩))⟩
  have u := N.mem_source v; have b := N.mem_target v
  exact ⟨fun w => Or.inr ((Nc v).mp (yR ▸ ⟨u, w⟩)),
    fun w => Or.inr ((Nc v).mpr (subset_of_eq wR ⟨b, w⟩))⟩

end BallFace

end
end GeometricTopology

end

end OAI
