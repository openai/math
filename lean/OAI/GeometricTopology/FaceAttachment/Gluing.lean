module

public import OAI.GeometricTopology.CompactGraph.Evaluation
public import OAI.GeometricTopology.RadialCoordinates.Scaling
public import OAI.GeometricTopology.InvarianceOfDomain.ManifoldPoints

namespace OAI

@[expose] public section

/-!
Attaching a ball with a specified face to the boundary of another ball.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
namespace FaceAttachment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
-- The corner pillow

def solidCone (E : Type)[NormedAddCommGroup E] : Set (E×ℝ) :=
 {z|0 ≤ z.2 ∧ ‖z.1‖+z.2 ≤ 1}
def coneGraph (E : Type)[NormedAddCommGroup E] : Set (E×ℝ) :=
 {z|0 ≤ z.2 ∧ ‖z.1‖+z.2 = 1}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma fst_mem_closedUnitBall {x : E×ℝ} (a : x ∈ solidCone E) : x.1 ∈ closedUnitBall E :=
    mem_closedBall_zero_iff.mpr
     (le_trans (le_add_of_nonneg_right a.1) a.2)

lemma ballPair_coneGraph (dim : Module.finrank ℝ E = n) :
    BallPair n (coneGraph E) (unitSphereSet E ×ˢ {0}) := by
 let f (x : E) : E×ℝ := (x, 1-‖x‖)
 have := (BallPair.cube dim).image (f := f) (Continuous.continuousOn (by unfold f; fun_prop))
    (fun x _ y _ e => congrArg Prod.fst e)
 convert! this using 1
 · ext ⟨x, t⟩
   constructor
   · intro h; exact ⟨x, fst_mem_closedUnitBall ⟨h.1, h.2.le⟩, Prod.ext rfl (by have l := h.2; dsimp[f] at *; linarith)⟩
   rintro ⟨y, h, e⟩
   rw [←e]; have v := mem_closedBall_zero_iff.mp h
   exact ⟨by dsimp[f]; linarith, by dsimp[f]; ring⟩
 · ext ⟨x, t⟩; simp [unitSphereSet, f]; grind

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mem_interior_solidCone {x : E×ℝ} : x ∈ interior (solidCone E) ↔ 0<x.2 ∧ ‖x.1‖+x.2 <1 := by
 constructor
 · intro h
   have h0: ∀ᶠ t in 𝓝 x.2, (x.1,t)∈solidCone E :=
     (Continuous.prodMk_right x.1).tendsto _
         (show solidCone E ∈ 𝓝 (Prod.mk x.1 x.2) from mem_interior_iff_mem_nhds.mp h)
   have h1 : x.2 ∈ interior (Icc 0 (1-‖x.1‖)) := mem_interior_iff_mem_nhds.mpr
     (h0.mono fun t a => ⟨a.1, by have v := a.2; dsimp at v; linarith⟩)
   rw[interior_Icc] at h1
   exact ⟨h1.1, by linarith [h1.2]⟩
 intro h
 rw[mem_interior_iff_mem_nhds]
 filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_gt_nhds h.1), (continuous_fst.norm.add continuous_snd).continuousAt.eventually
        (eventually_lt_nhds h.2)] with t a b using ⟨le_of_lt a, le_of_lt b⟩

lemma ballFace_solidCone (dim : Module.finrank ℝ E = n) :
    BallFace n (solidCone E) (closedUnitBall E ×ˢ {0}) (coneGraph E) (unitSphereSet E ×ˢ {0}) := by
 have c : IsClosed (solidCone E) := (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le (continuous_fst.norm.add continuous_snd) continuous_const)
 have e : frontier (solidCone E) = closedUnitBall E ×ˢ {0} ∪ coneGraph E := by
   ext x
   rw [c.frontier_eq, Set.mem_sdiff, mem_interior_solidCone]
   simp only [closedUnitBall, solidCone, coneGraph, mem_closedBall_zero_iff, mem_ofPred, mem_prod, mem_union, mem_singleton_iff]
   grind
 have k : (solidCone E) ⊆ closedUnitBall E ×ˢ Icc 0 1 := fun x i => ⟨fst_mem_closedUnitBall i, i.1, (le_add_of_nonneg_left (norm_nonneg _) |>.trans i.2)⟩
 refine ⟨?_, (BallPair.cube dim).layer 0, ballPair_coneGraph dim, ?_⟩
 · rw[←e]
   apply BallPair.convex (by simp [dim]) _
       (((isCompact_closedBall ..).prod isCompact_Icc).of_isClosed_subset c k)
       ⟨(0, 1/2), mem_interior_solidCone.mpr (by norm_num)⟩
   intro u d v f r t g h _
   constructor
   · exact add_nonneg (smul_nonneg g d.1) (smul_nonneg h f.1)
   · change ‖r • u.1+t • v.1‖+ (r • u.2+t • v.2) ≤ 1

     have p := norm_add_le (r • u.1) (t • v.1)
     rw[norm_smul_of_nonneg g, norm_smul_of_nonneg h] at p
     rw [smul_eq_mul, smul_eq_mul]
     linarith [mul_le_of_le_one_right g d.2, mul_le_of_le_one_right h f.2]
 ext; simp [unitSphereSet, closedUnitBall, coneGraph]; grind

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma face_mem_nhds {D : Set F} (d : Module.finrank ℝ F = Module.finrank ℝ E+1)
    (m : D ⊆ unitSphereSet F) (u : CompactGraph (closedUnitBall E) D)
    {s : RadialCoordinates.Directions F} {x : E} (v : u.rel x s.val) (l :‖x‖<1) :
  ((fun a : RadialCoordinates.Directions F => a.val) ⁻¹' D) ∈ 𝓝 s := by
 let A := ball (0 : E) 1 ×ˢ Ioi (0 : ℝ)
 let f (y : E×ℝ) : F := y.2 • u.extension y.1
 have onf {y : E×ℝ} (t : y ∈ A) :‖f y‖= y.2 :=
    (norm_smul_of_nonneg (le_of_lt t.2) _) |>.trans (by
       rw[mem_sphere_zero_iff_norm.mp (m (u.mapsTo_extension (ball_subset_closedBall t.1))), mul_one])
 have o : IsOpen (f '' A) := InvarianceOfDomain.open_eqdim (by simp[d])
    (continuous_snd.continuousOn.smul (u.run_cont.comp continuous_fst.continuousOn
      (fun _ i => ball_subset_closedBall i.1))) (by
      rintro ⟨x, t⟩ a ⟨y, r⟩ b k
      obtain rfl : t = r := (onf a).symm.trans ((congrArg Norm.norm k).trans (onf b))
      exact Prod.ext (u.run_inj (ball_subset_closedBall a.1) (ball_subset_closedBall b.1)
        (smul_right_injective F (ne_of_gt a.2) k)) rfl)
    (isOpen_ball.prod isOpen_Ioi)

 apply mem_of_superset ((o.preimage continuous_subtype_val).mem_nhds (x := s) ?_)
 · rintro r ⟨y, i, k⟩
   have j : y.2 = 1 := (onf i).symm.trans ((congrArg Norm.norm (show f y = r.val from k)).trans (RadialCoordinates.norm_direction _))
   rw [Set.mem_preimage]
   exact (show f y = r.val from k) ▸ (by simpa[f, j] using u.mapsTo_extension (ball_subset_closedBall i.1) : f y ∈ D)
 exact ⟨(x, 1), ⟨mem_ball_zero_iff.mpr l, (zero_lt_one : (0 : ℝ)<1)⟩, by simp [f, u.extension_eq v]⟩

lemma exists_heightFunction {D : Set F} (d : Module.finrank ℝ F = Module.finrank ℝ E+1)
    (m : D ⊆ unitSphereSet F) (u : CompactGraph (closedUnitBall E) D) :
    ∃ h : RadialCoordinates.Directions F → ℝ, Continuous h ∧ (∀ s, 0 ≤ h s ∧ h s ≤ 1) ∧
     (∀ s, s.val ∉ D → h s = 0) ∧ (∀ (s : RadialCoordinates.Directions F) x, u.rel x s.val → h s = 1-‖x‖) := by
 classical
 have c : IsClosed {s : RadialCoordinates.Directions F|s.val ∈ D} := u.ran_compact.isClosed.preimage continuous_subtype_val
 refine ⟨fun s => if s.val ∈ D then 1-‖u.symm.extension s.val‖ else 0,
   continuous_if ?_ ?_ continuous_const.continuousOn, ?_, by simp_all, ?_⟩
 · intro s h
   have a : s.val ∈ D := c.frontier_subset h
   obtain ⟨x, y⟩ := u.target_iff.mpr a
   have v :‖x‖= 1 := (mem_closedBall_zero_iff.mp (u.mem_source y)).eq_or_lt.resolve_right
      (fun l => h.2 (mem_interior_iff_mem_nhds.mpr (face_mem_nhds d m u y l)))
   simpa [u.symm.extension_eq y] using sub_eq_zero.mpr v.symm
 · rw[c.closure_eq]
   exact continuousOn_const.sub (u.symm.run_cont.comp continuous_subtype_val.continuousOn (fun _ => id)).norm
 · intro s; dsimp only; split_ifs with l
   · have v := mem_closedBall_zero_iff.mp (u.symm.mapsTo_extension l)
     exact ⟨sub_nonneg.mpr v, sub_le_self _ (norm_nonneg _)⟩
   exact ⟨le_rfl, zero_le_one⟩
 exact fun s x b => by dsimp only; rw [ite_eq_left (u.mem_target b), u.symm.extension_eq b]

lemma exists_attached_ball {D J : Set F} (d : Module.finrank ℝ F = n+1)
    (m : D ⊆ unitSphereSet F) (u : BallPair n D J) :
    ∃ (Z T : Set F), BallFace n Z D T J ∧ closedUnitBall F ∩ Z = D ∧
       BallPair (n+1) (closedUnitBall F ∪ Z) ((unitSphereSet F \ D) ∪ T) := by
 let E := CoordinateSpace n
 let b : CompactGraph (closedUnitBall E) D := u.2.choose
 have rim := u.2.choose_spec
 have en : Module.finrank ℝ E = n := by simp [E, CoordinateSpace]
 obtain ⟨h, c, p, r, th⟩ := exists_heightFunction (show _ by rw [d, en]) m b
 let f : E×ℝ → F := fun z => (1+z.2) • b.extension z.1
 have ax {x : E} (a : x ∈ closedUnitBall E) : ‖b.extension x‖= 1 := mem_sphere_zero_iff_norm.mp (m (b.mapsTo_extension a))
 have g (x : E) : f (x, 0) = b.extension x := by simp [f]
 have e {z : E×ℝ} (v : z ∈ solidCone E) :‖f z‖= 1+z.2 := by
    have t := v.1; dsimp only [f]; rw [norm_smul_of_nonneg (by positivity), ax (fst_mem_closedUnitBall v), mul_one]
 have Dg : f '' (closedUnitBall E ×ˢ {0}) = D := by
   ext y
   constructor
   · rintro ⟨⟨x, t⟩, ⟨v, rfl⟩, rfl⟩
     rw[g]; exact b.mapsTo_extension v
   intro t
   obtain ⟨x, a⟩ := b.target_iff.mpr t
   exact ⟨(x, 0), ⟨b.mem_source a, rfl⟩, (g x).trans (b.extension_eq a)⟩

 have Rg : f '' (unitSphereSet E ×ˢ {0}) = J := by
   ext y
   constructor
   · rintro ⟨⟨x, t⟩, ⟨v, rfl⟩, rfl⟩
     rw[g]; exact (rim (b.graph_extension (sphere_subset_closedBall v))).mp v
   intro t
   obtain ⟨x, a⟩ := b.target_iff.mpr (u.1 t)
   exact ⟨(x, 0), ⟨(rim a).mpr t, rfl⟩, (g x).trans (b.extension_eq a)⟩
 let Z := f '' solidCone E
 let T := f '' coneGraph E
 have q : BallFace n Z D T J := Dg ▸ Rg ▸ (ballFace_solidCone en).image f
     ((continuous_const.add continuous_snd).continuousOn.smul
          (b.run_cont.comp continuous_fst.continuousOn (fun _ => fst_mem_closedUnitBall)))
     (by
      rintro ⟨x, t⟩ a ⟨y, z⟩ b' i
      obtain rfl : t = z := add_left_cancel ((e a).symm.trans ((congrArg Norm.norm i).trans (e b')))
      have t0 : 0 ≤ t := a.1
      exact Prod.ext (b.run_inj (fst_mem_closedUnitBall a) (fst_mem_closedUnitBall b')
         (smul_right_injective F (show (1+t) ≠ 0 by positivity) i)) rfl)

 refine ⟨Z, T, q,?_,?_⟩
 · apply Subset.antisymm _ (subset_inter (m.trans sphere_subset_closedBall) q.face_sub)
   rintro _ ⟨a, y, i, rfl⟩
   rw[←Dg]
   have l := mem_closedBall_zero_iff.mp a
   rw [e i] at l
   exact ⟨_, ⟨fst_mem_closedUnitBall i, le_antisymm (by linarith) i.1⟩, rfl⟩
 have xg : RadialCoordinates.PositiveRadii (E := F) (fun _ => 1) (fun _ => 3) := ⟨continuous_const, fun _ => zero_lt_one, fun _ => by norm_num, continuous_const⟩
 have yg : RadialCoordinates.PositiveRadii (fun s => 1+h s) (fun _ => 3) := ⟨continuous_const.add c, fun s =>
     (add_pos_of_pos_of_nonneg zero_lt_one (p s).1), fun s => by linarith [(p s).2], continuous_const⟩
 let L := RadialCoordinates.shift xg yg
 have hb (s:RadialCoordinates.Directions F)(t:ℝ)(g:0≤t): t•s.val∈L '' closedUnitBall F ↔ t≤1+h s:=by
   rw[Homeomorph.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff]
   unfold L; rw[RadialCoordinates.shift_symm, RadialCoordinates.shift_mag yg xg s _ g]
   simpa [RadialCoordinates.radiusAdjustment_apply (1 : ℝ) (yg.pos s) (yg.lt s)] using ((RadialCoordinates.strictMono_adjustment (yg.pos s) (yg.lt s) (xg.pos s)
         (xg.lt s)).le_iff_le (a := t) (b := 1+h s))

 have H (s : RadialCoordinates.Directions F) : L s.val = (1+h s) • s.val := by
   calc _=L ((1:ℝ)•s.val):=by rw [one_smul]
        _ = _ := by unfold L; rw[RadialCoordinates.shift_axis _ _ _ _ zero_le_one, RadialCoordinates.radiusAdjustment_apply _ (xg.pos s) (xg.lt s)]
 convert! (BallPair.cube d).image L.continuous.continuousOn L.injective.injOn using 1
 · apply Subset.antisymm
   · intro y l
     rcases l with k | ⟨x, j, rfl⟩
     · have a := mem_closedBall_zero_iff.mp k
       rcases eq_or_ne y 0 with rfl|n
       · exact ⟨_, k, RadialCoordinates.shift_zero ..⟩
       exact RadialCoordinates.show_dir n ▸ (hb (RadialCoordinates.direction n) ‖y‖ (norm_nonneg _)).mpr
           (le_add_of_le_of_nonneg a (p _).1)
     let s := (⟨_, m (b.mapsTo_extension (fst_mem_closedUnitBall j))⟩ : RadialCoordinates.Directions F)
     refine (hb s (1+x.2) (add_nonneg zero_le_one j.1)).mpr ?_
     rw [th s _ (b.graph_extension (fst_mem_closedUnitBall j))]
     linarith[j.2]

   intro y l
   rcases le_or_gt ‖y‖ 1 with k|k
   · exact Or.inl (mem_closedBall_zero_iff.mpr k)
   have n : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans k)
   let s := RadialCoordinates.direction n
   have B :‖y‖ ≤ 1+h s := (hb s _ (norm_nonneg _)).mp (show ‖y‖ • s.val ∈ _ from mem_of_eq_of_mem (RadialCoordinates.show_dir n).symm l)
   have i : s.val ∈ D := Classical.byContradiction (fun i => k.not_ge (by linarith [r s i]))
   obtain ⟨x, a⟩ := b.target_iff.mpr i
   rw [th s _ a] at B
   refine Or.inr ⟨(x,‖y‖-1), ⟨sub_nonneg.mpr k.le, by dsimp; linarith⟩,?_⟩
   simp only [f, b.extension_eq a, add_sub_cancel]
   exact (RadialCoordinates.show_dir n).symm

 apply Subset.antisymm
 · rintro y (⟨a, i⟩|⟨x, j, rfl⟩)
   · let s : RadialCoordinates.Directions F := ⟨y, a⟩
     exact ⟨_, a, (H s).trans (by rw [r s i, add_zero, one_smul])⟩
   let s : RadialCoordinates.Directions F := ⟨_, m (b.mapsTo_extension (fst_mem_closedUnitBall ⟨j.1, j.2.le⟩))⟩
   exact ⟨_, s.prop, (H s).trans (congrArg (· • s.val)
      (congrArg ((1 : ℝ)+·) ((th s _ (b.graph_extension (fst_mem_closedUnitBall ⟨j.1, j.2.le⟩))).trans (by linarith [j.2]))))⟩
 rintro _ ⟨x, a, rfl⟩
 let s : RadialCoordinates.Directions F := ⟨x, a⟩
 rw [show L x = _ from H s]
 by_cases i : s.val ∈ D
 · obtain ⟨y, t⟩ := b.target_iff.mpr i
   exact Or.inr ⟨(y, h s), ⟨(p s).1, by dsimp; linarith [th s y t]⟩, by simp[f, b.extension_eq t]⟩
 exact Or.inl (by rw [r s i, add_zero, one_smul]; exact ⟨a, i⟩)

end FaceAttachment

/-- For the shelling certificate. Need the ball being added to be faced. On the
other side, just specify the ball and that the attaching polyhedron is precisely
what it touches, in the boundary. -/
theorem BallPair.attach_face {X : Type}[TopologicalSpace X][T2Space X] {U R V A C E : Set X} {n : ℕ}
   (h : BallPair (n+1) U R) (w : BallFace n V A C E) (l : U ∩ V = A) (f : A ⊆ R) :
   BallPair (n+1) (U ∪ V) ((R\A) ∪ C) := by
 let F := CoordinateSpace (n+1)
 let b : CompactGraph U (closedUnitBall F) := h.2.choose.symm
 have r : b.Matches R (unitSphereSet F) := h.2.choose.matchesSymm h.2.choose_spec
 have a := f.trans h.1
 have m := w.face.image (b.run_cont.mono a) (b.run_inj.mono a)
 have H : b.extension '' A ⊆ unitSphereSet F := by
   rintro _ ⟨x, i, rfl⟩
   exact (r (b.graph_extension (a i))).mp (f i)
 obtain ⟨Z, T, k, t, u⟩ := FaceAttachment.exists_attached_ball (by simp [F, CoordinateSpace]) H m
 let d := b.restrict a (H.trans sphere_subset_closedBall) (b.run_matches a) w.face.compact.isClosed
 obtain ⟨p, y, z,-⟩ := w.chooseFace k d (fun _ _ e =>
    b.run_matches (w.face.1.trans a) e.1)

 have e := b.enlarges_restrict a (H.trans sphere_subset_closedBall) (b.run_matches a)
    w.face.compact.isClosed
 have g := b.agrees_compare p d e y l.le t.le
 let L := b.glueUnion p g
 refine u.copy (union_subset_union (sdiff_subset.trans h.1) w.swap_faces.face_sub) L.symm
     (L.matchesSymm (L.matchesUnion ?_ ?_))
 · have b1 := (b.enlarges_left p g).trans (b.enlarges_restrict h.1 sphere_subset_closedBall r h.edge_compact.isClosed)
   have b2 := (b.enlarges_left p g).trans e
   intro x y j; exact and_congr (b1.matches j) (not_congr (b2.matches j))
 exact ((b.enlarges_right p g).trans (p.enlarges_restrict w.swap_faces.face_sub k.swap_faces.face_sub z
      w.other.compact.isClosed)).matches

end GeometricTopology

end

end

end OAI
