import OAI.Geometry.Skein.FramedCurve.Arcs

/-!
Compact embedded curves decompose into disjoint parametrized arcs and circles.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {s : Set M.X} {x : M.X}

private lemma small_embeddedArc {g : ℝ → M.X} {a b : ℝ} (lt : a < b)
    (i : InjOn g (Icc a b)) (r : ∀ y ∈ Icc a b, ImmersionAt R M g y)
    (m : MapsTo g (Icc a b) s) (mem : g '' Icc a b ∈ 𝓝[s] x) :
    ∃ f : ℝ → M.X, EmbeddedArc M .edge f ∧ f '' seg ⊆ s ∧ f '' seg ∈ 𝓝[s] x := by
  obtain ⟨p, p0, p1⟩ := Manifold.Collars.IncreasingDiffeo.through zero_lt_one lt
  have t : MapsTo p seg (Icc a b) := fun _ h => ⟨p0 ▸ p.mono h.1, p1 ▸ p.mono h.2⟩
  exact ⟨g ∘ p, ⟨immersedArc_of p p0 p1 r, i.comp p.inj.injOn t⟩,
    (m.comp t).image_subset,by rwa [immersedArc_image p p0 p1]⟩

lemma LocallyEmbedded.embeddedArc (h : LocallyEmbedded M s x) :
    ∃ f : ℝ → M.X, EmbeddedArc M .edge f ∧ f '' seg ⊆ s ∧ f '' seg ∈ 𝓝[s] x := by
  rcases h with ⟨g,t,rfl,r,e⟩ | ⟨g,t,rfl,r,e⟩
  · obtain ⟨u, hu, i⟩ := r.local_inj
    have p : ∀ᶠ (y : ℝ) in 𝓝 t, y ∈ u ∧ ImmersionAt R M g y ∧ g y ∈ s :=
      Eventually.and hu (Eventually.and r.near
        (show s ∈ Filter.map g (𝓝 t) by rw [e]; exact self_mem_nhdsWithin))
    obtain ⟨l, v, ⟨lt, tv⟩, w⟩ := mem_nhds_iff_exists_Ioo_subset.mp p
    obtain ⟨a, la, at'⟩ := exists_between lt
    obtain ⟨b, tb, bv⟩ := exists_between tv
    have ww := (fun {x} (hx : x ∈ Icc a b) =>
      w (show x ∈ Ioo l v from ⟨la.trans_le hx.1, hx.2.trans_lt bv⟩))
    refine small_embeddedArc (at'.trans tb) (i.mono fun _ h => (ww h).1)
      (fun _ h => (ww h).2.1) (fun _ h => (ww h).2.2) ?_
    rw [← e]
    exact image_mem_map (Icc_mem_nhds at' tb)

  · obtain ⟨u, hu, i⟩ := r.local_inj
    have p : ∀ᶠ (y : ℝ) in 𝓝[≥] t, y ∈ u ∧ ImmersionAt R M g y ∧ g y ∈ s :=
      Eventually.and (nhdsWithin_le_nhds hu)
        (Eventually.and (nhdsWithin_le_nhds r.near)
          (show s ∈ Filter.map g (𝓝[≥] t) by rw [e]; exact self_mem_nhdsWithin))
    obtain ⟨b, tb, w⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp p
    refine small_embeddedArc tb (i.mono fun _ h => (w h).1)
      (fun _ h => (w h).2.1) (fun _ h => (w h).2.2) ?_
    rw [← e]
    exact image_mem_map (Icc_mem_nhdsGE tb)

lemma CompactCurve.cover (c : CompactCurve M s) :
    ∃ A : Set (ℝ → M.X), A.Finite ∧
      (∀ f ∈ A, EmbeddedArc M .edge f ∧ f '' seg ⊆ s) ∧
      ∀ x ∈ s, ∃ f ∈ A, f '' seg ∈ 𝓝[s] x := by
  refine c.compact.induction_on
    (p := fun t => ∃ A : Set (ℝ → M.X), A.Finite ∧
      (∀ f ∈ A, EmbeddedArc M .edge f ∧ f '' seg ⊆ s) ∧
      ∀ x ∈ t, ∃ f ∈ A, f '' seg ∈ 𝓝[s] x)
    ⟨∅, by simp⟩ ?_ ?_ ?_
  · rintro a b h ⟨A, fa, u, v⟩
    exact ⟨A, fa, u, fun x hx => v x (h hx)⟩

  · rintro a b ⟨A, fa, u, v⟩ ⟨B, fb, w, z⟩
    refine ⟨A ∪ B, fa.union fb, fun f h => Or.elim h (u f) (w f), ?_⟩
    rintro x (h|h)
    · exact (v x h).imp fun _ => And.imp_left Or.inl
    · exact (z x h).imp fun _ => And.imp_left Or.inr
  · intro x hx
    obtain ⟨f, h, m, u⟩ := (c.curve x hx).embeddedArc
    exact ⟨{y | f '' seg ∈ 𝓝[s] y},eventually_eventually_nhdsWithin.mpr u,
      {f},finite_singleton _,by simpa using And.intro h m,fun _ hy => ⟨_,rfl,hy⟩⟩

lemma CompactCurve.marked [T2Space M.X] (c : CompactCurve M s) :
    ∃ A : Set M.X, A.Finite ∧ ∀ x, InteriorPoint M s x →
      ∃ (f : ℝ → M.X) (a : ℝ), ImmersedArc M f ∧ f '' seg ⊆ s ∧
        f a = x ∧ a ∈ Ioo (0 : ℝ) 1 ∧ f 0 ∈ A ∧ f 1 ∈ A := by
  obtain ⟨F, ff, H, V⟩ := c.cover
  refine ⟨((· 0) '' F) ∪ ((· 1) '' F), (ff.image _).union (ff.image _), ?_⟩
  intro x m
  obtain ⟨f, h, K⟩ := V x m.mem
  obtain ⟨ch, sub⟩ := H f h
  have e : s =ᶠ[𝓝 x] (f '' seg) :=
    nhdsWithin_eq_iff_eventuallyEqSet.mp ((nhdsWithin_le_of_mem K).antisymm (nhdsWithin_mono _ sub))
  obtain ⟨a, ha, rfl⟩ := (m.congr e).mem
  refine ⟨f, a, ch.immersedArc, sub, rfl, ?_, Or.inl ⟨f, h, rfl⟩, Or.inr ⟨f, h, rfl⟩⟩
  have n : a ∉ CurveShape.edge.ends := fun H => (ch.endpoint H).not_interiorPoint (m.congr e)
  simp [CurveShape.ends] at n
  exact ⟨lt_of_le_of_ne ha.1 (Ne.symm n.1), lt_of_le_of_ne ha.2 n.2⟩

private lemma orient_last {A : Set M.X} {f : ℝ → M.X} (r : ImmersedArc M f) (sub : f '' seg ⊆ s)
    (cv : LocallyEmbedded M s (f 1))
    (h : ∃ (g : ℝ → M.X) (a : ℝ), ImmersedArc M g ∧ g '' seg ⊆ s ∧
      g a = f 1 ∧ a ∈ Ioo (0 : ℝ) 1 ∧ g 0 ∈ A ∧ g 1 ∈ A) :
    ∃ (g : ℝ → M.X) (a : ℝ) (p : Manifold.Collars.IncreasingDiffeo), ImmersedArc M g ∧ g '' seg ⊆
      s ∧
      a ∈ Ioo (0 : ℝ) 1 ∧ g 1 ∈ A ∧ p 1 = a ∧ f =ᶠ[𝓝[≤] 1] g ∘ p := by
  obtain ⟨g, a, q, gs, e, ha, g0, g1⟩ := h
  have ha' := Ioo_subset_Icc_self ha
  have l := q.le ha' gs
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ha.1 ha.2)] at l
  have le : map f (𝓝[≤] 1) ≤ map g (𝓝 a) := by
    rw [(show LocallyEmbedded M s (g a) by rwa [e]).full (q _ ha') l, e]
    exact r.right sub
  rcases split_LE (r _ seg_one) (q _ ha') e.symm le with u|u
  · obtain ⟨p, p1, P⟩ := (reparam_LE (r _ seg_one) (q _ ha') e.symm u.le).2
    exact ⟨g, a, p, q, gs, ha, g1, p1, P⟩
  · let b := CurveShape.edge.flip a
    have bi : CurveShape.edge.flip b = a := CurveShape.edge.invol _

    have hb : b ∈ Ioo (0 : ℝ) 1 := by
      change 1-a ∈ _
      exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have F : map CurveShape.edge.flip (𝓝[≤] b) = 𝓝[≥] a := by
      rw [← bi, Manifold.Collars.IncreasingDiffeo.map_ray
          (show LocalDiffeoAt R R CurveShape.edge.flip b from CurveShape.edge.flip_here b)
        (show CurveShape.edge.flip ⁻¹' Ici (CurveShape.edge.flip b) = Iic b by
          ext z; change (1 : ℝ)-b ≤ 1-z ↔ z ≤ b; exact sub_le_sub_iff_left _)]
    obtain ⟨p, p1, P⟩ := (reparam_LE (r _ seg_one) (q.flip _ (Ioo_subset_Icc_self hb))
      (by simp [bi,e]) (by rw [← map_map,F,u])).2
    exact ⟨_, b, p, q.flip, by rwa [flip_image'], hb, by simpa [CurveShape.flip_one], p1, P⟩

lemma ImmersedArc.grow {A : Set M.X} {f : ℝ → M.X} (r : ImmersedArc M f) (sub : f '' seg ⊆ s)
    (cv : LocallyEmbedded M s (f 1))
    (h : ∃ (g : ℝ → M.X) (a : ℝ), ImmersedArc M g ∧ g '' seg ⊆ s ∧
      g a = f 1 ∧ a ∈ Ioo (0 : ℝ) 1 ∧ g 0 ∈ A ∧ g 1 ∈ A) :
    ∃ g : ℝ → M.X, ImmersedArc M g ∧ g '' seg ⊆ s ∧
      (InjOn g seg → f '' seg ∩ A ⊂ g '' seg ∩ A) := by
  obtain ⟨g, a, p, q, gs, ha, g1, p1, e⟩ := orient_last r sub cv h
  obtain ⟨b, pb⟩ := p.onto 1
  have hb : 1 < b := p.strict.lt_iff_lt.mp (p1.symm ▸ pb.symm ▸ ha.2)
  let u (x : ℝ) := if x ≤ 1 then f x else g (p x)
  have mem x (hx : x ∈ Icc (1 : ℝ) b) : p x ∈ seg :=
    ⟨(p1.symm ▸ ha.1.le).trans (p.mono hx.1), pb ▸ p.mono hx.2⟩
  have plain x (hx : x ∈ Icc (0 : ℝ) b) : ImmersionAt R M u x ∧ u x ∈ s := by
    rcases lt_or_ge x 1 with lt|le
    · have E : f =ᶠ[𝓝 x] u :=
        (eventually_lt_nhds lt).mono fun _ hy => (ite_eq_left hy.le).symm
      have X : x ∈ seg := ⟨hx.1, lt.le⟩
      exact ⟨(r _ X).congr E, sub ⟨x, X, E.eq_of_nhds⟩⟩
    · have E : g ∘ p =ᶠ[𝓝 x] u := by
        rcases le.eq_or_lt with rfl|lt
        · filter_upwards [eventually_nhdsWithin_iff.mp e] with y ey
          by_cases hy : y ≤ 1
          · exact (ey hy).symm.trans (ite_eq_left hy).symm
          · exact (ite_eq_right hy).symm
        · exact (eventually_gt_nhds lt).mono fun _ hy => (ite_eq_right hy.not_ge).symm
      have X := mem x ⟨le, hx.2⟩
      exact ⟨((q _ X).comp (p.localDiffeoAt x).immersionAt).congr E, gs ⟨_, X, E.eq_of_nhds⟩⟩
  obtain ⟨t, t0, t1⟩ := Manifold.Collars.IncreasingDiffeo.through zero_lt_one (zero_lt_one.trans hb)
  refine ⟨u ∘ t, immersedArc_of t t0 t1 (fun x hx => (plain _ hx).1), ?_, ?_⟩
  · rw [immersedArc_image t t0 t1]; exact mapsTo_iff_image_subset.mp fun x hx => (plain _ hx).2
  intro i
  have tail : f '' seg ⊆ (u ∘ t) '' Ico 0 1 := by
    rw [image_comp, show t '' Ico 0 1 = Ico 0 b from
      (t.iso.image_Ico 0 1).trans (congrArg₂ Ico t0 t1)]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, hx.2.trans_lt hb⟩, ite_eq_left hx.2⟩
  refine ⟨inter_subset_inter_left _
    (tail.trans (image_mono Ico_subset_Icc_self)), fun h => ?_⟩

  have z : (u ∘ t) 1 ∈ A := by
    simpa [t1, u, hb.not_ge, pb]
  obtain ⟨x, hx, k⟩ := tail (h ⟨mem_image_of_mem _ seg_one, z⟩).1
  exact hx.2.ne (i (Ico_subset_Icc_self hx) seg_one k)

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {s : Set M.X} {x : M.X}

lemma compact_collision {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {u : Set A} {f : A → B} (c : IsCompact u) (t : ContinuousOn f u)
    (inj : ∀ x ∈ u, ∃ v ∈ 𝓝 x, InjOn f v) :
    IsCompact {z ∈ u ×ˢ u | z.1 ≠ z.2 ∧ f z.1 = f z.2} := by
  let V := {z ∈ u ×ˢ u | z.1 ≠ z.2 ∧ f z.1 = f z.2}
  have eq : V = (u ×ˢ u) ∩ closure V := by
    refine Subset.antisymm (fun _ h => ⟨h.1, subset_closure h⟩) ?_
    rintro z ⟨h, k⟩
    have p := mem_closure_iff_frequently.mp k
    refine ⟨h, fun e => ?_, ?_⟩
    · obtain ⟨v, hv, i⟩ := inj _ h.1
      obtain ⟨_, ⟨_, ne, eq⟩, hx, hy⟩ :=
        (p.and_eventually (show ∀ᶠ x in 𝓝 z, x ∈ v ×ˢ v from
          prod_mem_nhds hv (e ▸ hv))).exists
      exact ne (i hx hy eq)
    · exact tendsto_nhds_unique_of_frequently_eq
        ((t.comp continuous_fst.continuousOn (fun _ hz => hz.1)) z h)
        ((t.comp continuous_snd.continuousOn (fun _ hz => hz.2)) z h)
        (frequently_nhdsWithin_iff.mpr (p.mono fun _ hz => ⟨hz.2.2, hz.1⟩))
  change IsCompact V
  rw [eq]
  exact (c.prod c).inter_right isClosed_closure

lemma ImmersedArc.collision [T2Space M.X] {f} (r : ImmersedArc M f) (sub : f '' seg ⊆ s)
    (c : CompactCurve M s) (col : ¬InjOn f seg) :
    ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span ⊆ s := by
  let V := {z ∈ seg ×ˢ seg | z.1 ≠ z.2 ∧ f z.1 = f z.2}
  have cp : IsCompact V := compact_collision isCompact_Icc r.ct (fun x hx => (r x hx).local_inj)
  let W := V ∩ {z | z.1 ≤ z.2}
  have ne : W.Nonempty := by
    by_contra h
    apply col
    intro x hx y hy e
    by_contra n
    apply h
    exact (le_total x y).elim (fun p => ⟨(x, y), ⟨⟨hx, hy⟩, n, e⟩, p⟩)
      (fun p => ⟨(y, x), ⟨⟨hy, hx⟩, Ne.symm n, e.symm⟩, p⟩)
  obtain ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, n, e⟩, le⟩, min⟩ :=
    (cp.inter_right (isClosed_le continuous_fst continuous_snd)).exists_isMinOn ne
      (continuous_snd.sub continuous_fst).continuousOn
  obtain ⟨p, p0, p1⟩ :=
    Manifold.Collars.IncreasingDiffeo.through zero_lt_one (show a < b from lt_of_le_of_ne le n)
  have incl : Icc a b ⊆ seg := Icc_subset_Icc ha.1 hb.2
  have s' : (f ∘ p) '' seg ⊆ s := by
    rw [immersedArc_image p p0 p1]
    exact (image_mono incl).trans sub
  have i : InjOn f (Ioc a b) := by
    have no (x y) (hx : x ∈ Ioc a b) (hy : y ∈ Ioc a b)
        (e : f x = f y) (lt : x < y) : False :=
      have m : b - a ≤ y - x := min (show (x, y) ∈ W from
        ⟨⟨⟨incl (Ioc_subset_Icc_self hx), incl (Ioc_subset_Icc_self hy)⟩, lt.ne, e⟩, lt.le⟩)
      by linarith [hx.1,hy.2]
    intro x hx y hy e
    exact le_antisymm (le_of_not_gt (no y x hy hx e.symm)) (le_of_not_gt (no x y hx hy e))
  obtain ⟨g, h, eq⟩ :=
    (immersedArc_of p p0 p1 (fun x hx => r x (incl hx))).close
      (by rw [comp_apply, comp_apply, p0, p1]; exact e)
      (i.comp p.inj.injOn (fun x hx => ⟨p0 ▸ p.strict hx.1, p1 ▸ p.mono hx.2⟩)) s'
      (c.curve _ (s' (mem_image_of_mem _ seg_zero)))
  exact ⟨g, h, eq.subset.trans s'⟩

variable [T2Space M.X]

/-- Classification, connected case. -/
lemma CompactCurve.embeddedArc (c : CompactCurve M s) (conn : IsConnected s) :
    ∃ (j : CurveShape) (f : j.dom.X → M.X), EmbeddedArc M j f ∧ f '' j.span = s := by
  classical
  by_cases h : ∃ g, EmbeddedArc M .loop g ∧ g '' CurveShape.loop.span ⊆ s
  · obtain ⟨g, ch, sub⟩ := h
    exact ⟨_, g, ch, ch.eq_of_sub c conn.2 sub (fun _ h => h.elim)⟩
  have inj {f} (r : ImmersedArc M f) (sub : f '' seg ⊆ s) : InjOn f seg :=
    by_contradiction (fun n => h (r.collision sub c n))
  obtain ⟨A, fa, cov⟩ := c.marked
  let U := {D : Set M.X | ∃ f : ℝ → M.X, ImmersedArc M f ∧ f '' seg ⊆ s ∧ f '' seg ∩ A = D}
  have fu : U.Finite := fa.powerset.subset (by
    rintro _ ⟨f, _, _, rfl⟩; exact inter_subset_right)
  obtain ⟨D, max⟩ := fu.exists_maximal (by
    obtain ⟨x, hx⟩ := conn.1
    obtain ⟨f, ch, sub, _⟩ := (c.curve x hx).embeddedArc
    exact ⟨_, f, ch.immersedArc, sub, rfl⟩)
  have last {f} (r : ImmersedArc M f) (sub : f '' seg ⊆ s) (eq : f '' seg ∩ A = D) :
      f 1 ∈ endpoints M s := by
    have cv := c.curve _ (sub (mem_image_of_mem _ seg_one))
    rcases cv with m|t
    · obtain ⟨g, rg, sg, G⟩ := r.grow sub (.inl m) (cov _ m)
      have lt := eq ▸ G (inj rg sg)
      exact False.elim (lt.2 (max.2 ⟨g, rg, sg, rfl⟩ lt.1))
    exact t
  obtain ⟨f, r, sub, eq⟩ := max.1
  have ch : EmbeddedArc M .edge f := ⟨r, inj r sub⟩
  refine ⟨.edge, f, ch, ch.eq_of_sub c conn.2 sub ?_⟩
  rintro _ (rfl|one)
  · simpa only [comp_apply, CurveShape.flip_one] using
      last r.flip (by rwa [flip_image']) (by rwa [flip_image'])
  · rw [mem_singleton_iff] at one
    subst one
    exact last r sub eq

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ} {M : OpenManifold n} {s : Set M.X} {x : M.X}

structure Strands (M : OpenManifold n) {ι : Type} (j : ι → CurveShape)
    (f : ∀ i, (j i).dom.X → M.X) :
    Prop where
  embeddedArc : ∀ i, EmbeddedArc M (j i) (f i)
  sep : Pairwise (fun i k => Disjoint (f i '' (j i).span) (f k '' (j k).span))

def route {X : Type} {ι : Type} (j : ι → CurveShape) (f : ∀ i, (j i).dom.X → X) : Set X :=
  ⋃ i, f i '' (j i).span

lemma CompactCurve.component_germ (c : CompactCurve M s) (hx : x ∈ s) :
    s =ᶠ[𝓝 x] connectedComponentIn s x := by
  obtain ⟨f, ch, sub, mem⟩ := (c.curve x hx).embeddedArc
  have sub' : f '' seg ⊆ connectedComponentIn s x :=
    ch.connected.2.subset_connectedComponentIn (mem_of_mem_nhdsWithin hx mem) sub
  exact nhdsWithin_eq_iff_eventuallyEqSet.mp
    ((nhdsWithin_le_of_mem (mem_of_superset mem sub')).antisymm
      (nhdsWithin_mono _ (connectedComponentIn_subset ..)))

lemma CompactCurve.component (c : CompactCurve M s) (hx : x ∈ s) :
    CompactCurve M (connectedComponentIn s x) := by
  constructor
  · rw [connectedComponentIn_eq_image hx]
    let := isCompact_iff_compactSpace.mp c.compact
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · intro y hy
    have m := connectedComponentIn_subset s x hy
    rw [connectedComponentIn_eq hy]
    exact (c.curve y m).congr (c.component_germ m)

/-- Finite components. -/
lemma CompactCurve.finite (c : CompactCurve M s) : (connectedComponentIn s '' s).Finite := by
  obtain ⟨F, fin, H, V⟩ := c.cover
  refine (fin.image (fun f => connectedComponentIn s (f 0))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, h, mem⟩ := V x hx
  have e := (H f h).1.connected.2.subset_connectedComponentIn
    (mem_of_mem_nhdsWithin hx mem) (H f h).2
  exact ⟨f, h, (connectedComponentIn_eq (e (mem_image_of_mem _ seg_zero))).symm⟩

lemma CompactCurve.strands [T2Space M.X] (c : CompactCurve M s) :
    ∃ (ι : Type) (_ : Finite ι) (j : ι → CurveShape) (f : ∀ i, (j i).dom.X → M.X),
      Strands M j f ∧ route j f = s := by
  let ι := ↥(connectedComponentIn s '' s)
  have has (i : ι) :
      ∃ (j : CurveShape) (f : j.dom.X → M.X), EmbeddedArc M j f ∧ f '' j.span = i.val := by
    obtain ⟨x, hx, e⟩ := i.prop
    rw [← e]
    exact (c.component hx).embeddedArc (isConnected_connectedComponentIn_iff.mpr hx)
  choose j f ch eq using has
  refine ⟨ι, c.finite, j, f, ⟨ch, ?_⟩, ?_⟩
  · intro i k n
    rw [eq, eq]
    refine Set.disjoint_left.mpr fun x xi xk => n (Subtype.ext ?_)
    obtain ⟨a, _, e⟩ := i.prop
    obtain ⟨b, _, u⟩ := k.prop
    rw [← e] at xi ⊢
    rw [← u] at xk ⊢
    rw [connectedComponentIn_eq xi, connectedComponentIn_eq xk]
  · simp only [route, eq]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (fun x hx => ?_)
    · obtain ⟨x, h, e⟩ := i.prop
      rw [← e]
      exact connectedComponentIn_subset _ _
    · exact mem_iUnion.mpr ⟨⟨_, x, hx, rfl⟩, mem_connectedComponentIn hx⟩

lemma union_germ {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι] {u : ι → Set X}
    (c : ∀ i, IsClosed (u i)) (d : Pairwise (fun i k => Disjoint (u i) (u k)))
    {x i} (hx : x ∈ u i) :
    (⋃ k, u k) =ᶠ[𝓝 x] u i := by
  have z : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ u k → i = k := by
    refine eventually_all.mpr fun k => ?_
    by_cases e : i = k
    · exact Eventually.of_forall fun _ _ => e
    · exact ((c k).isOpen_compl.eventually_mem
        (disjoint_left.mp (d e) hx)).mono fun _ h a => (h a).elim
  filter_upwards [z] with y hy
  apply propext
  rw [mem_iUnion]
  exact ⟨fun ⟨k, h⟩ => hy k h ▸ h, fun h => ⟨i, h⟩⟩

lemma CompactCurve.iUnion [T2Space M.X] {ι : Type} [Finite ι] {u : ι → Set M.X}
    (c : ∀ i, CompactCurve M (u i)) (d : Pairwise (fun i k => Disjoint (u i) (u k))) :
    CompactCurve M (⋃ i, u i) := by
  refine ⟨isCompact_iUnion fun i => (c i).compact, fun x hx => ?_⟩
  obtain ⟨i, h⟩ := mem_iUnion.mp hx
  exact ((c i).curve x h).congr (union_germ (fun k => (c k).compact.isClosed) d h).symm

variable {ι : Type} {j : ι → CurveShape} {f : ∀ i, (j i).dom.X → M.X}

lemma route_subset (i : ι) : f i '' (j i).span ⊆ route j f := fun _ h => mem_iUnion.mpr ⟨i, h⟩

namespace Strands

lemma unique (c : Strands M j f) {i k} (hi : x ∈ f i '' (j i).span)
    (hk : x ∈ f k '' (j k).span) : i = k :=
  by_contradiction (fun e => disjoint_left.mp (c.sep e) hi hk)

variable [Finite ι] [T2Space M.X]

lemma curveSet (c : Strands M j f) : CompactCurve M (route j f) :=
  CompactCurve.iUnion (fun i => (c.embeddedArc i).curveSet) c.sep

lemma germ (c : Strands M j f) {i} (hx : x ∈ f i '' (j i).span) :
    route j f =ᶠ[𝓝 x] f i '' (j i).span :=
  union_germ (fun i => (c.embeddedArc i).compact.isClosed) c.sep hx

lemma endpoint (c : Strands M j f) {i y} (h : y ∈ (j i).ends) :
    Endpoint M (route j f) (f i y) :=
  ((c.embeddedArc i).endpoint h).congr
    (c.germ (mem_image_of_mem _ ((j i).ends_sub h))).symm

lemma endpoints_eq (c : Strands M j f) :
    endpoints M (route j f) = ⋃ i, f i '' (j i).ends := by
  refine Subset.antisymm (fun x t => ?_) (iUnion_subset fun i => ?_)
  · obtain ⟨i, h⟩ := mem_iUnion.mp (Endpoint.mem t)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [← (c.embeddedArc i).endpoints_eq]
    exact Endpoint.congr t (c.germ h)
  · rintro _ ⟨y, h, rfl⟩
    exact c.endpoint h

lemma component (c : Strands M j f) {i} (h : x ∈ f i '' (j i).span) :
    f i '' (j i).span = connectedComponentIn (route j f) x := by
  have hx := route_subset i h
  have sub := (c.embeddedArc i).connected.2.subset_connectedComponentIn h (route_subset i)
  refine (c.embeddedArc i).eq_of_sub (c.curveSet.component hx)
    isPreconnected_connectedComponentIn sub (fun y hy => ?_)
  rw [connectedComponentIn_eq (sub (mem_image_of_mem _ ((j i).ends_sub hy)))]
  exact (c.endpoint hy).congr (c.curveSet.component_germ (c.endpoint hy).mem)

end Strands

lemma CompactCurve.finite_endpoints [T2Space M.X] (c : CompactCurve M s) :
    (endpoints M s).Finite := by
  obtain ⟨ι, fin, j, f, b, rfl⟩ := c.strands
  rw [b.endpoints_eq]
  have fe (u : CurveShape) : u.ends.Finite := by cases u <;> simp [CurveShape.ends]
  exact finite_iUnion fun i => (fe _).image _

lemma loops [T2Space M.X] (cp : IsCompact s) (m : ∀ x ∈ s, InteriorPoint M s x) :
    ∃ (ι : Type) (_ : Finite ι) (f : ι → Circle → M.X),
      Strands M (fun _ => .loop) f ∧ route (fun _ => .loop) f = s := by
  obtain ⟨ι, fin, j, f, h, rfl⟩ :=
    (show CompactCurve M s from ⟨cp, fun x hx => .inl (m x hx)⟩).strands
  obtain rfl : j = fun _ => .loop := by
    funext i
    cases e : j i with
    | loop => rfl
    | edge =>
      have ne : (j i).ends.Nonempty := by rw [e]; simp [CurveShape.ends]
      obtain ⟨x, hx⟩ := ne
      have t := h.endpoint hx
      exact (t.not_interiorPoint (m _ t.mem)).elim
  exact ⟨ι, fin, f, h, rfl⟩

end

end OAI.Geometry.Skein.FramedCurve
