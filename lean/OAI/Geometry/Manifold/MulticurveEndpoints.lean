import OAI.Geometry.Skein.FramedCurve.Components

/-!
Components of a multicurve meeting the boundary of an open set determine a pairing of endpoints.
-/

namespace OAI.Geometry.Manifold.PlanarIsotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily Skein.FramedCurve
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

/-- No closed components. -/
def MeetsBoundary {X : Type*} [TopologicalSpace X] (u s : Set X) :=
  ∀ x ∈ s, (connectedComponentIn s x \ u).Nonempty

def PairedEnds {X : Type*} [TopologicalSpace X] (u s : Set X) (x y : X) :=
  x ∈ s \ u ∧ y ∈ connectedComponentIn s x \ u ∧ x ≠ y

variable {n : ℕ}

structure ProperCurve (M : OpenManifold n) (u s : Set M.X) : Prop extends CompactCurve M s where
  ends : endpoints M s = s \ u

/-- Single proper arc, parametric form. -/
structure ProperArc (M : OpenManifold n) (u : Set M.X) (f : ℝ → M.X) : Prop where
  embeddedArc : EmbeddedArc M .edge f
  left : f 0 ∉ u
  right : f 1 ∉ u
  maps : MapsTo f (Ioo 0 1) u

variable {M : OpenManifold n} {u s t : Set M.X} {f : ℝ → M.X}

namespace ProperArc
variable (h : ProperArc M u f)
include h

lemma distinct : f 0 ≠ f 1 := fun e => zero_ne_one (h.embeddedArc.inj seg_zero seg_one e)

lemma flip : ProperArc M u (f ∘ CurveShape.edge.flip) where
 embeddedArc := h.embeddedArc.flip
 left := by simpa only [comp_apply, CurveShape.flip_zero] using h.right
 right := by simpa only [comp_apply, CurveShape.flip_one] using h.left
 maps := by
   rintro x ⟨l, r⟩
   exact h.maps (show 1-x ∈ _ from ⟨by linarith, by linarith⟩)

lemma ends_eq : f '' seg \ u = {f 0, f 1} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, n⟩
    rcases hx.1.eq_or_lt with rfl|l
    · exact Or.inl rfl
    rcases hx.2.eq_or_lt with rfl|r
    · exact Or.inr rfl
    exact (n (h.maps ⟨l, r⟩)).elim
  exact insert_subset ⟨⟨_, seg_zero, rfl⟩, h.left⟩
    (singleton_subset_iff.mpr ⟨⟨_, seg_one, rfl⟩, h.right⟩)

lemma interior_eq : f '' seg ∩ u = f '' Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, m⟩
    exact ⟨_, ⟨hx.1.lt_of_ne (fun e => h.left (e ▸ m)), hx.2.lt_of_ne
       (fun e => h.right (e ▸ m))⟩, rfl⟩
  exact subset_inter (image_mono Ioo_subset_Icc_self) h.maps.image_subset

lemma pairedEnds (sub : f '' seg ⊆ s) : PairedEnds u s (f 0) (f 1) :=
 ⟨⟨sub ⟨_, seg_zero, rfl⟩, h.left⟩,
     ⟨h.embeddedArc.connected.isPreconnected.subset_connectedComponentIn
    ⟨_, seg_zero, rfl⟩ sub ⟨_, seg_one, rfl⟩, h.right⟩, h.distinct⟩

lemma meetsBoundary : MeetsBoundary u (f '' seg) :=
 fun _ hx => ⟨_, h.embeddedArc.connected.isPreconnected.subset_connectedComponentIn
    hx Subset.rfl ⟨_, seg_zero, rfl⟩, h.left⟩

lemma properCurve [T2Space M.X] : ProperCurve M u (f '' seg) where
 toCompactCurve := h.embeddedArc.curveSet
 ends := h.embeddedArc.endpoints_eq.trans
   (show f '' ({0, 1} : Set ℝ) = _ from by rw [image_pair, h.ends_eq])

end ProperArc

variable {x y z : M.X}

namespace ProperCurve
variable (a : ProperCurve M u s)
include a

lemma tip (hx : x ∈ s \ u) : Endpoint M s x :=
 show x ∈ endpoints M s from a.ends ▸ hx

lemma not_tip (hx : x ∈ u) : ¬ Endpoint M s x :=
 fun t => (show x ∈ s \ u from a.ends ▸ (show x ∈ endpoints M s from t)).2 hx

lemma mid (hx : x ∈ s ∩ u) : InteriorPoint M s x :=
 (a.curve x hx.1).resolve_right (a.not_tip hx.2)

lemma component (hx : x ∈ s) : ProperCurve M u (connectedComponentIn s x) := by
 refine ⟨a.toCompactCurve.component hx, ?_⟩
 ext y
 change Endpoint _ _ _ ↔ _
 constructor
 · intro h
   refine ⟨h.mem, fun yu => a.not_tip yu ?_⟩
   refine h.congr ?_
   rw [connectedComponentIn_eq h.mem]
   exact (a.toCompactCurve.component_germ (connectedComponentIn_subset s x h.mem)).symm
 · rintro ⟨m, n⟩
   have ys := connectedComponentIn_subset s x m
   rw [connectedComponentIn_eq m]
   exact (a.tip ⟨ys, n⟩).congr (a.toCompactCurve.component_germ ys)

variable [T2Space M.X]

lemma eq_of_sub (b : ProperCurve M u t) (ne : t.Nonempty) (sub : t ⊆ s)
    (conn : IsPreconnected s) : t = s :=
 b.toCompactCurve.eq_of_sub a.toCompactCurve ne conn sub (by
    rw [b.ends, a.ends]; exact fun _ hx => ⟨sub hx.1, hx.2⟩)

lemma eq_component (b : ProperCurve M u t) (con : IsPreconnected t) (hx : x ∈ t) (sub : t ⊆ s) :
    t = connectedComponentIn s x :=
 (a.component (sub hx)).eq_of_sub b ⟨_, hx⟩
   (con.subset_connectedComponentIn hx sub) isPreconnected_connectedComponentIn

lemma properArc_eq (h : ProperArc M u f) (sub : f '' seg ⊆ s) :
    f '' seg = connectedComponentIn s (f 0) :=
 a.eq_component h.properCurve h.embeddedArc.connected.isPreconnected ⟨_, seg_zero, rfl⟩ sub

lemma properArc_of_edge (c : EmbeddedArc M .edge f) (eq : f '' seg = s) :
    ProperArc M u f := by
 subst s
 have dry := a.ends.symm.trans c.endpoints_eq
 rw [show CurveShape.edge.ends = ({0, 1} : Set ℝ) from rfl, image_pair] at dry
 refine ⟨c, (show f 0 ∈ f '' seg \ u from dry.symm ▸ (show f 0 ∈
         ({f 0, f 1} : Set M.X) from Or.inl rfl)).2,
    (show f 1 ∈ f '' seg \ u from dry.symm ▸ (show f 1 ∈ ({f 0, f 1} : Set M.X) from Or.inr rfl)).2, ?_⟩
 intro x hx
 by_contra n
 have m := Ioo_subset_Icc_self hx
 have k : f x ∈ ({f 0, f 1} : Set M.X) :=
   dry ▸ (show f x ∈ f '' seg \ u from ⟨⟨_, m, rfl⟩, n⟩)
 rcases k with l|r
 · exact hx.1.ne (c.inj seg_zero m l.symm)
 · exact hx.2.ne (c.inj m seg_one r)

lemma properArc_of_conn (con : IsConnected s) (hx : x ∈ s \ u) :
    ∃ f, ProperArc M u f ∧ f 0 = x ∧ f '' seg = s := by
 obtain ⟨j, f, c, e⟩ := a.toCompactCurve.embeddedArc con
 cases j with
 | loop =>
   subst s
   have t : x ∈ endpoints M _ := a.tip hx
   rw [c.endpoints_eq] at t
   obtain ⟨_, p, _⟩ := t
   exact False.elim p
 | edge =>
   have h := a.properArc_of_edge c e
   subst s
   change x ∈ f '' seg \ u at hx
   rw [h.ends_eq] at hx
   rcases hx with l|r
   · exact ⟨_, h, l.symm, rfl⟩
   · exact ⟨_,h.flip,by rw [comp_apply,CurveShape.flip_zero]; exact (show x = f 1 from r).symm,
        flip_image' _⟩

lemma properArc (hx : x ∈ s \ u) :
    ∃ f, ProperArc M u f ∧ f 0 = x ∧ f '' seg = connectedComponentIn s x :=
 (a.component hx.1).properArc_of_conn (isConnected_connectedComponentIn_iff.mpr hx.1)
    ⟨mem_connectedComponentIn hx.1, hx.2⟩

lemma pairedEnds_det (h : ProperArc M u f) (sub : f '' seg ⊆ s)
    (k : PairedEnds u s (f 0) y) : f 1 = y := by
 have m := k.2.1
 rw [← a.properArc_eq h sub, h.ends_eq] at m
 exact (show y = f 1 from m.resolve_left k.2.2.symm).symm

lemma pairedEnds_properArc (k : PairedEnds u s x y) :
    ∃ f, ProperArc M u f ∧ f 0 = x ∧ f 1 = y ∧ f '' seg = connectedComponentIn s x := by
 obtain ⟨f, h, rfl, e⟩ := a.properArc k.1
 exact ⟨_, h, rfl, a.pairedEnds_det h (by rw [e]; exact connectedComponentIn_subset _ _) k, e⟩

lemma meetsBoundary_piece (g : MeetsBoundary u s) (ht : t ∈ connectedComponentIn s '' s) :
    ∃ f, ProperArc M u f ∧ f '' seg = t := by
 obtain ⟨x, hx, rfl⟩ := ht
 obtain ⟨y, m, n⟩ := g x hx
 obtain ⟨f, h, -, e⟩ := a.properArc ⟨connectedComponentIn_subset s x m, n⟩
 exact ⟨_, h, e.trans (connectedComponentIn_eq m).symm⟩

end ProperCurve

section
variable {X : Type*} [TopologicalSpace X] {u s t : Set X} {x y : X}

lemma PairedEnds.symm (k : PairedEnds u s x y) : PairedEnds u s y x :=
 ⟨⟨connectedComponentIn_subset s x k.2.1.1, k.2.1.2⟩, ⟨by
    rw [← connectedComponentIn_eq k.2.1.1]; exact mem_connectedComponentIn k.1.1,
   k.1.2⟩, k.2.2.symm⟩

lemma PairedEnds.mono (k : PairedEnds u s x y) (l : s ⊆ t) : PairedEnds u t x y :=
 ⟨⟨l k.1.1, k.1.2⟩, ⟨connectedComponentIn_mono _ l k.2.1.1, k.2.1.2⟩, k.2.2⟩

variable {Y : Type*} [TopologicalSpace Y] {f : X → Y} {v : Set Y}

lemma goes_component (c : ContinuousOn f s) (hx : x ∈ s) :
    MapsTo f (connectedComponentIn s x) (connectedComponentIn (f '' s) (f x)) :=
 mapsTo_iff_image_subset.mpr ((isPreconnected_connectedComponentIn.image _
   (c.mono (connectedComponentIn_subset s x))).subset_connectedComponentIn
   (mem_image_of_mem _ (mem_connectedComponentIn hx))
   (image_mono (connectedComponentIn_subset _ _)))

lemma MeetsBoundary.image (g : MeetsBoundary u s) (c : ContinuousOn f s)
    (off : MapsTo f (s \ u) vᶜ) : MeetsBoundary v (f '' s) := by
 rintro _ ⟨x, hx, rfl⟩
 obtain ⟨y, m, n⟩ := g x hx
 exact ⟨_, goes_component c hx m, off ⟨connectedComponentIn_subset s x m, n⟩⟩

lemma PairedEnds.image (k : PairedEnds u s x y) (c : ContinuousOn f s)
    (off : MapsTo f (s \ u) vᶜ) (inj : InjOn f s) :
    PairedEnds v (f '' s) (f x) (f y) :=
 ⟨⟨mem_image_of_mem _ k.1.1, off k.1⟩,
   ⟨goes_component c k.1.1 k.2.1.1, off k.symm.1⟩,
   fun e => k.2.2 (inj k.1.1 k.symm.1.1 e)⟩

lemma MeetsBoundary.connected (g : MeetsBoundary u s) (c : IsPreconnected uᶜ) :
    IsPreconnected (s ∪ uᶜ) := by
 rcases s.eq_empty_or_nonempty with rfl|⟨q,hq⟩
 · rwa [empty_union]
 obtain ⟨p, -, off⟩ := g q hq
 apply isPreconnected_of_forall p
 rintro x (hx|hx)
 · exact ⟨_, union_subset_union (connectedComponentIn_subset s x) Subset.rfl,
    Or.inr off, Or.inl (mem_connectedComponentIn hx),
    isPreconnected_connectedComponentIn.union' (g x hx) c⟩
 · exact ⟨_, subset_union_right, off, hx, c⟩

end

variable {k : ℕ} {N : OpenManifold k} {v : Set N.X} {i : M.X → N.X}

lemma mid_push (h : InteriorPoint M s x) (loc : ImmersionAt M N i x)
    (eq : map i (𝓝[s] x) = 𝓝[i '' s] (i x)) : InteriorPoint N (i '' s) (i x) := by
 obtain ⟨f, t, rfl, r, e⟩ := h
 exact ⟨_, _, rfl, loc.comp r, by rw [← map_map, e, eq]⟩

lemma tip_push (h : Endpoint M s x) (loc : ImmersionAt M N i x)
    (eq : map i (𝓝[s] x) = 𝓝[i '' s] (i x)) : Endpoint N (i '' s) (i x) := by
 obtain ⟨f, t, rfl, r, e⟩ := h
 exact ⟨_, _, rfl, loc.comp r, by rw [← map_map, e, eq]⟩

lemma properCurve_of (cp : IsCompact s) (mid : ∀ x ∈ s ∩ u, InteriorPoint M s x)
    (tip : ∀ x ∈ s \ u, Endpoint M s x) : ProperCurve M u s := by
 refine ⟨⟨cp, fun x hx => (em (x ∈ u)).elim (fun y => Or.inl (mid _ ⟨hx, y⟩))
   (fun y => Or.inr (tip _ ⟨hx, y⟩))⟩, ?_⟩
 exact Subset.antisymm
   (fun _ t => ⟨Endpoint.mem t, fun y => Endpoint.not_interiorPoint t (mid _ ⟨Endpoint.mem t, y⟩)⟩)
   (fun _ h => tip _ h)

lemma ProperCurve.image [T2Space N.X] (a : ProperCurve M u s) (loc : ∀ x ∈ s, ImmersionAt M N i x)
    (inj : InjOn i s) (mem : ∀ x ∈ s, i x ∈ v ↔ x ∈ u) :
    ProperCurve N v (i '' s) := by
 have c : ContinuousOn i s := fun _ x => (loc _ x).continuous.continuousWithinAt
 apply properCurve_of (a.compact.image_of_continuousOn c)
 · rintro _ ⟨⟨x, h, rfl⟩, m⟩
   exact mid_push (a.mid ⟨h, (mem _ h).mp m⟩) (loc _ h)
      (compact_map a.compact c inj h)
 · rintro _ ⟨⟨x, h, rfl⟩, m⟩
   exact tip_push (a.tip ⟨h, mt (mem _ h).mpr m⟩) (loc _ h)
      (compact_map a.compact c inj h)

lemma MeetsBoundary.iUnion {X : Type*} [TopologicalSpace X] {u : Set X}
    {ι : Type*} {s : ι → Set X} (g : ∀ i, MeetsBoundary u (s i)) :
    MeetsBoundary u (⋃ i, s i) := by
 intro x h
 obtain ⟨i, h⟩ := mem_iUnion.mp h
 obtain ⟨y, m, n⟩ := g i x h
 exact ⟨_, connectedComponentIn_mono _ (subset_iUnion _ i) m, n⟩

lemma ProperCurve.iUnion [T2Space M.X] {ι : Type} [Finite ι] {s : ι → Set M.X}
    (a : ∀ i, ProperCurve M u (s i)) (sep : Pairwise (Function.onFun Disjoint s)) :
    ProperCurve M u (⋃ i, s i) := by
 apply properCurve_of (isCompact_iUnion (fun i => (a i).compact))
 · rintro x ⟨h, m⟩
   obtain ⟨i, h⟩ := mem_iUnion.mp h
   exact ((a i).mid ⟨h, m⟩).congr (union_germ (fun i => (a i).compact.isClosed) sep h).symm
 · rintro x ⟨h, m⟩
   obtain ⟨i, h⟩ := mem_iUnion.mp h
   exact ((a i).tip ⟨h, m⟩).congr (union_germ (fun i => (a i).compact.isClosed) sep h).symm

end

end OAI.Geometry.Manifold.PlanarIsotopy
