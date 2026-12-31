module

public import OAI.Geometry.PlaneColoring.Reflection
public import OAI.Geometry.PlaneColoring.PipesDefinitions
public import OAI.Geometry.PlaneColoring.Pipes.Turn

/-!
# Transforming the cover along with the coordinate frame

Naturalities for the geometric parts of Pipes. We can change frame
for symmetry breaking without changing any finite pipe data (except
as specified by the turn action).
-/

@[expose] public section

noncomputable section

open Filter _root_.Topology Function
open scoped Classical ComplexConjugate

namespace OAI.Geometry.PlaneColoring.Pipes.Frame

variable (f : Frame)

/-! ## Frame actions -/

lemma sgn_surj {α} [InvolutiveNeg α] : Surjective (f.sgn (α := α)) :=
  Involutive.surjective f.sgn_sgn

lemma side_surj : Surjective f.side := Involutive.surjective f.side_side

lemma pal_surj : Surjective f.pal := fun p => ⟨_, f.pal_pal_inv p⟩

lemma pal_pair_colors (a b : Color) : f.pal {a,b} = {f.perm a, f.perm b} := by
  rw [pal_insert, pal_singleton]

lemma pal_subset_iff (p q : Palette) : f.pal p ⊆ f.pal q ↔ p ⊆ q :=
  Finset.image_subset_image_iff f.perm.injective

lemma pal_disjoint_iff (p q : Palette) : Disjoint (f.pal p) (f.pal q) ↔ Disjoint p q := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← pal_inter,
    ← f.pal_empty, pal_inj, Finset.disjoint_iff_inter_eq_empty]

/-- Coordinate transformation of points (forward or backward). -/
def pt (x : ℂ) : ℂ := if f.rev then conj x else x

@[simp] lemma pt_pt (x : ℂ) : f.pt (f.pt x) = x := by
  cases h : f.rev <;> simp [pt,h]

lemma pt_surj : Surjective f.pt := Involutive.surjective f.pt_pt

@[simp] lemma pt_inj (x y : ℂ) : f.pt x = f.pt y ↔ x = y :=
  (Involutive.injective f.pt_pt).eq_iff

lemma pt_add (x y : ℂ) : f.pt (x + y) = f.pt x + f.pt y := by
  cases h : f.rev <;> simp [pt,h]

lemma pt_neg (x : ℂ) : f.pt (-x) = -f.pt x := by
  cases h : f.rev <;> simp [pt,h]

@[simp] lemma dist_pt (x y : ℂ) : dist (f.pt x) (f.pt y) = dist x y := by
  cases h : f.rev <;> simp [pt,h]

lemma continuous_pt : Continuous f.pt :=
  (isometry_iff_dist_eq.mpr f.dist_pt).continuous

lemma pt_ray (t : ℝ) : f.pt (ray t) = ray (f.sgn t) := by
  cases h : f.rev <;> simp [pt,sgn,h,ray_neg]

lemma pt_dir (a : Ang) : f.pt (dir a) = dir (f.sgn a) := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    rw [sgn_coe, dir_coe, dir_coe, pt_ray]

lemma pt_add_dir (x : ℂ) (a : Ang) :
    f.pt (x + dir a) = f.pt x + dir (f.sgn a) := by rw [pt_add, pt_dir]

/-! ## Transformed cover -/

variable (H : Cover)

def cover : Cover := (if f.rev then H.reflect else H).relabel f.perm

instance [H.Good] : (f.cover H).Good := by
  unfold cover
  split <;> infer_instance

@[simp] lemma cover_M (x : ℂ) : (f.cover H).M (f.pt x) = f.pal (H.M x) := by
  cases h : f.rev <;> simp [cover,pt,pal,h]

@[simp] lemma cover_mem (x : ℂ) (a : Color) :
    f.pt x ∈ f.cover H (f.perm a) ↔ x ∈ H a := by simp [← Cover.mem_M]

@[simp] lemma cover_Live (x : ℂ) (p : Palette) :
    (f.cover H).Live (f.pt x) (f.pal p) ↔ H.Live x p := by
  cases h : f.rev <;> simp [cover,pt,pal,h]

@[simp] lemma cover_Edge (x : ℂ) (a b : Color) :
    (f.cover H).Edge (f.pt x) (f.perm a) (f.perm b) ↔ H.Edge x a b := by
  cases h : f.rev <;> simp [cover,pt,h]

@[simp] lemma cover_Reading (x : ℂ) (t : ℝ) (p : Palette) :
    (f.cover H).Reading (f.pt x) (f.sgn t) (f.pal p) ↔ H.Reading x t p := by
  cases h : f.rev <;> simp [cover,pt,sgn,pal,h]

@[simp] lemma cover_Blocker (x : ℂ) (p : Palette) :
    (f.cover H).Blocker (f.pt x) (f.pal p) ↔ H.Blocker x p := by
  cases h : f.rev <;> simp [cover,pt,pal,h]

private lemma comp_map {X Y : Set ℂ} (h : Set.MapsTo f.pt X Y) (x : ℂ) :
    Set.MapsTo f.pt (connectedComponentIn X x) (connectedComponentIn Y (f.pt x)) := by
  intro y hy
  have hx : x ∈ X := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  exact connectedComponentIn_mono _ h.image_subset
    (f.continuous_pt.continuousOn.mapsTo_connectedComponentIn hx hy)

@[simp] lemma cover_component (x y : ℂ) (a : Color) :
    f.pt y ∈ connectedComponentIn (f.cover H (f.perm a)) (f.pt x) ↔
      y ∈ connectedComponentIn (H a) x := by
  constructor
  · have h : Set.MapsTo f.pt (f.cover H (f.perm a)) (H a) := by
      intro z hz
      rwa [← f.cover_mem, pt_pt]
    intro hy
    simpa only [pt_pt] using f.comp_map h _ hy
  · exact fun hy => f.comp_map (fun _ => (f.cover_mem ..).mpr) _ hy

@[simp] lemma cover_Contact (x y : ℂ) (a : Color) :
    (f.cover H).Contact (f.pt x) (f.pt y) (f.perm a) ↔ H.Contact x y a := by
  simp [Cover.Contact]

@[simp] lemma cover_Near (x y : ℂ) (a : Color) :
    (f.cover H).Near (f.pt x) (f.pt y) (f.perm a) ↔ H.Near x y a := by
  unfold Cover.Near
  rw [f.pt_surj.exists]
  simp

lemma map_pt_beam (x : ℂ) (t : ℝ) : map f.pt (beam x t) = beam (f.pt x) (f.sgn t) := by
  unfold pt sgn
  cases f.rev <;> simp [map_conj_beam]

@[simp] lemma cover_ThroughTangent (x : ℂ) (a : Color) (t : ℝ) :
    (f.cover H).ThroughTangent (f.pt x) (f.perm a) (f.sgn t) ↔ H.ThroughTangent x a t := by
  simp [Cover.ThroughTangent, ← map_pt_beam, frequently_map]

@[simp] lemma cover_Solid (x : ℂ) (a : Color) :
    (f.cover H).Solid (f.pt x) (f.perm a) ↔ H.Solid x a := by
  unfold Cover.Solid
  conv_lhs =>
    rw [f.sgn_surj.exists]
    enter [1,t]
    rw [f.sgn_surj.exists]
  simp [← pt_ray, ← pt_neg]

lemma to_cover_ThroughHull {x : ℂ} {a : Color} {t : ℝ} (h : H.ThroughHull x a t) :
    (f.cover H).ThroughHull (f.pt x) (f.perm a) (f.sgn t) := by
  obtain ⟨l,r,hl,hr,lt,tr,short⟩ := h
  rw [← f.cover_ThroughTangent] at hl hr
  cases b : f.rev
  · exact ⟨_,_,hl,hr,by simpa [sgn,b] using lt, by simpa [sgn,b] using tr, by simpa [sgn,b]⟩
  · exact ⟨_,_,hr,hl,by simpa [sgn,b] using tr, by simpa [sgn,b] using lt,
      by simpa [sgn,b] using show -l < -r + 3 by linarith⟩

/-! ## Transformed parity instance -/

instance [H.HasParity] : (f.cover H).HasParity where
  card_le x := by
    obtain ⟨x,rfl⟩ := f.pt_surj x
    simpa using Cover.HasParity.card_le H x
  four_exists x := by
    obtain ⟨x,rfl⟩ := f.pt_surj x
    rw [f.pal_surj.exists]
    simpa using Cover.HasParity.four_exists H x
  four_pair x := by
    obtain ⟨x,rfl⟩ := f.pt_surj x
    rw [f.pal_surj.forall]
    simpa using Cover.HasParity.four_pair H x
  four_matching x h p q := by
    obtain ⟨x,rfl⟩ := f.pt_surj x
    obtain ⟨p,rfl⟩ := f.pal_surj p
    obtain ⟨q,rfl⟩ := f.pal_surj q
    simp only [cover_M,pal_card] at h
    simpa [pal_disjoint_iff] using Cover.HasParity.four_matching H x h p q
  five x h := by
    obtain ⟨x,rfl⟩ := f.pt_surj x
    simp only [cover_M,pal_card] at h
    obtain ⟨a,b,c,d,e,eq,nod,iff,extra⟩ := Cover.HasParity.five H x h
    refine ⟨f.perm a, f.perm b, f.perm c, f.perm d, f.perm e, ?_, ?_, ?_, ?_⟩
    · simp only [cover_M, eq, pal_insert, pal_singleton]
    · exact nod.map f.perm.injective
    · rw [f.pal_surj.forall]
      simpa [← pal_pair_colors] using iff
    · rw [f.perm.surjective.forall]
      simpa [← pal_pair_colors] using extra

/-! ## Crowns and pipe data -/

@[simp] lemma cover_D (x : ℂ) : (f.cover H).D (f.pt x) ↔ H.D x := by
  unfold Cover.D
  conv_lhs =>
    rw [f.pal_surj.exists]
    enter [2,1,p]
    rw [f.pal_surj.exists]
  simp

@[simp] lemma cover_Crown (x : ℂ) : (f.cover H).Crown (f.pt x) ↔ H.Crown x := by
  simp [Cover.Crown]

@[simp] lemma cover_Node (x : ℂ) : (f.cover H).Node (f.pt x) ↔ H.Node x := by
  simp [Cover.Node]

lemma map_sgn_nhds (x : ℝ) : map f.sgn (𝓝 x) = 𝓝 (f.sgn x) := by
  unfold sgn
  cases f.rev
  · exact map_id
  · exact (Homeomorph.neg ℝ).map_nhds_eq x

lemma sgn_eq_sgn {α} [InvolutiveNeg α] (x y : α) :
    f.sgn x = f.sgn y ↔ x = y :=
  (Involutive.injective f.sgn_sgn).eq_iff

@[simp] lemma cover_Pay (x : ℂ) (a : Ang) (p : Palette) :
    (f.cover H).Pay (f.pt x) (f.sgn a) (f.pal p) ↔ H.Pay x a p := by
  unfold Cover.Pay
  rw [f.sgn_surj.exists]
  simp [sgn_eq_sgn, ← sgn_coe, ← map_sgn_nhds, frequently_map]

@[simp] lemma cover_Ice (x y : ℂ) : (f.cover H).Ice (f.pt x) (f.pt y) ↔ H.Ice x y := by
  unfold Cover.Ice
  conv_lhs =>
    rw [f.perm.surjective.exists]
    enter [2,2,1,c]
    rw [f.perm.surjective.exists]
  simp [← pal_pair_colors, ← pal_inter, pal_subset_iff]

@[simp] lemma cover_nearSet (x y : ℂ) :
    (f.cover H).nearSet (f.pt x) (f.pt y) = f.pal (H.nearSet x y) := by
  ext c
  obtain ⟨c,rfl⟩ := f.perm.surjective c
  simp [Cover.nearSet]

@[simp] lemma cover_mark (x : ℂ) :
    (f.cover H).mark (f.pt x) = f.pal (H.mark x) := by
  ext c
  obtain ⟨c,rfl⟩ := f.perm.surjective c
  simp only [Cover.mark, perm_mem_pal, Finset.mem_filter]
  rw [f.pal_surj.exists]
  simp

end OAI.Geometry.PlaneColoring.Pipes.Frame
