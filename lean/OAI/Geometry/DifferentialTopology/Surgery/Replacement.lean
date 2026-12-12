import OAI.Geometry.DifferentialTopology.Surgery.RadialInterpolation

/-!
Replacing a closed piece along its boundary gives a pushout. Compare the replacement with the
original space by a variable cylinder.
-/

/-! A closed region for replacement along the overlap. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y W U V P Q L : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]

structure ReplacementRegion (l : P → U) (x : X → W) (n : U → W) : Prop where
  region_inj : ContinuousInjection n
  inclusion_inj : ContinuousInjection x
  covers : CoversByImages x n
  boundary_inj : ContinuousInjection l
  intersection : ∀ u, n u ∈ range x ↔ u ∈ range l

omit [T2Space X] [CompactSpace Y] [CompactSpace P] [T2Space P] in
lemma ContinuousInjection.factor {x : X → Y} {p : P → Y} (a : ContinuousInjection p)
    (q : ContinuousInjection x)
    (e : ∀ z, p z ∈ range x) :
    ∃ c : P → X, ContinuousInjection c ∧ ∀ z, x (c z) = p z := by
  choose c f using e
  rw [← show x ∘ c = p from funext f] at a
  exact ⟨c, ⟨q.isClosedEmbedding.isEmbedding.continuous_iff.mpr a.continuous,
    fun i j h => a.inj (congr_arg x h)⟩, f⟩

variable {x : X → W} {y : Y → W} {n : U → W} {l : P → U}

omit [CompactSpace U] [T2Space U] in
omit [T2Space X] [CompactSpace W] [CompactSpace P] [T2Space P] in
lemma ReplacementRegion.pushoutDiagram (a : ReplacementRegion l x n) :
    ∃ k, PushoutDiagram k l x n := by
  obtain ⟨k, p, e⟩ :=
    (a.boundary_inj.join a.region_inj).factor a.inclusion_inj fun z => (a.intersection _).mpr ⟨z, rfl⟩
  refine ⟨k, ⟨a.inclusion_inj, a.region_inj, ?_⟩, p, a.boundary_inj, a.covers⟩
  intro z u
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := (a.intersection _).mp ⟨z, h⟩
    exact ⟨j, a.inclusion_inj.inj ((e _).trans h.symm), rfl⟩
  · rintro ⟨j, rfl, rfl⟩; exact e _

omit [CompactSpace X] [T2Space X] [CompactSpace W] [T2Space W] [CompactSpace U] [T2Space U]
  [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] in
lemma ReplacementRegion.precomp_homeomorph (a : ReplacementRegion l x n) (e : Q ≃ₜ P) :
    ReplacementRegion (l ∘ e) x n := by
  refine ⟨a.region_inj, a.inclusion_inj, a.covers, a.boundary_inj.comp (.of_homeomorph _), ?_⟩
  rw [range_comp, e.surjective.range_eq, image_univ]; exact a.intersection

variable {r : P → U}

structure RespectsReplacement (x : X → W) (y : Y → W) (n : U → W)
    (l r : P → U) (e : X ≃ₜ Y) : Prop where
  exterior : ∀ z w, x z = y w → e z = w
  interior : ∀ z i, x z = n (l i) → y (e z) = n (r i)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W]
  [CompactSpace U] [T2Space U] [CompactSpace P] [T2Space P] in
lemma RespectsReplacement.eq {e f : X ≃ₜ Y} (a : RespectsReplacement x y n l r e)
    (b : RespectsReplacement x y n l r f)
    (h : ReplacementRegion l x n) (p : ContinuousInjection y) (c : CoversByImages y n) :
    e = f := by
  ext z
  rcases c (x z) with ⟨w,t⟩|⟨s,t⟩
  · rw [a.exterior _ _ t.symm, b.exterior _ _ t.symm]
  obtain ⟨i, rfl⟩ := (h.intersection _).mp ⟨z, t.symm⟩
  exact p.inj ((a.interior _ _ t.symm).trans (b.interior _ _ t.symm).symm)

omit [T2Space U] in
omit [CompactSpace P] [T2Space P] in
lemma ReplacementRegion.variableCylinder {f : U → P × ℝ} {h : P → ℝ}
    (a : ReplacementRegion l x n) (b : ReplacementRegion r y n)
    (c : VariableCylinder l r f h) :
    ∃ e, RespectsReplacement x y n l r e ∧ (a.inclusion_inj.classOf b.inclusion_inj).withCylinder =
      (graphClass e).withCylinder := by
  obtain ⟨p, hp⟩ := a.pushoutDiagram
  let g := Prod.map p id ∘ f
  obtain ⟨w, s, i, j⟩ := hp.into (p := fun z => (z, (0 : ℝ))) (q := g) (by
    refine ⟨(ContinuousInjection.id _).prod_const _, c.continuousInjection.join
        (hp.overlap_left_inj.prod (.id _)), ?_⟩
    intro z u
    constructor
    · intro d
      let v := (f u).1
      have w : f (l v) = f u := by rw [c.bottom]; exact Prod.ext rfl (Prod.mk.inj d).2
      exact ⟨v, (congr_arg Prod.fst d).symm, c.continuousInjection.inj w⟩
    rintro ⟨v, rfl, rfl⟩; simp [g, c.bottom])
  choose t t1 t2 using fun z : X => show ∃ t0 : ℝ,
      (∀ u, (z, u) ∈ range w ↔ u ∈ Icc 0 t0) ∧
      (∀ u, (z, u) ∈ range (w ∘ y) ↔ u = t0) from by
    by_cases d : z ∈ range p
    · obtain ⟨v, rfl⟩ := d
      have lift : ∀ m : W, ∀ u, w m = (p v, u) →
          ∃ o, n o = m ∧ f o = (v, u) := by
        intro m u e
        rcases a.covers m with ⟨k,rfl⟩|⟨o,rfl⟩
        · rw [i] at e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact ⟨l v, (hp.comm_apply v).symm, c.bottom v⟩
        rw [j] at e
        exact ⟨o, rfl, Prod.ext (hp.overlap_left_inj.inj (congr_arg Prod.fst e))
            (congr_arg (Prod.snd (α := X)) e)⟩
      refine ⟨h v, fun u => ?_, fun u => ?_⟩
      · rw [← c.range_iff]
        constructor
        · rintro ⟨m, e⟩
          obtain ⟨o, -, q⟩ := lift m u e
          exact ⟨o, q⟩
        · rintro ⟨o, q⟩
          exact ⟨n o, by simp [j, g, q]⟩
      constructor
      · rintro ⟨m, e⟩
        obtain ⟨o, l, q⟩ := lift (y m) u e
        obtain ⟨v, rfl⟩ := (b.intersection _).mp ⟨m, l.symm⟩
        rw [c.top] at q
        rw [← (Prod.mk.inj q).1, ← (Prod.mk.inj q).2]
      · rintro rfl
        obtain ⟨m, k⟩ := (b.intersection _).mpr ⟨v, rfl⟩
        exact ⟨m, by simp [k, j, g, c.top]⟩
    have k (m u) (e : w m = (z, u)) : u = 0 ∧ m ∉ range n := by
      have f : m ∉ range n := by
        rintro ⟨v, rfl⟩
        rw [j] at e
        exact d ⟨_, congr_arg Prod.fst e⟩
      obtain ⟨v, rfl⟩ := (a.covers m).resolve_right f
      exact ⟨(congr_arg Prod.snd ((i v).symm.trans e)).symm, f⟩
    refine ⟨0, ?_, ?_⟩
    · intro u
      rw [Icc_self, mem_singleton_iff]
      exact ⟨by rintro ⟨m,e⟩; exact (k m u e).1,
        by rintro rfl; exact ⟨_,i z⟩⟩
    intro u
    refine ⟨by rintro ⟨m, e⟩; exact (k _ _ e).1, ?_⟩
    rintro rfl
    obtain ⟨v, e⟩ := (b.covers _).resolve_right (k _ _ (i z)).2
    exact ⟨v, by simp [e, i]⟩
  have u (v : Y) : (w (y v)).2 = t (w (y v)).1 := (t2 _ _).mp ⟨v, rfl⟩
  have k : ContinuousInjection (fun v => (w (y v)).1) :=
    ⟨(b.inclusion_inj.join s).continuous.fst, fun z v e => (b.inclusion_inj.join s).inj (Prod.ext e
      ((u z).trans ((congr_arg t e).trans (u v).symm)))⟩
  obtain ⟨e, l⟩ := k.exists_homeomorph (by
    intro z
    obtain ⟨v, d⟩ := (t2 z (t z)).mpr rfl
    exact ⟨v, congr_arg Prod.fst d⟩)
  have t' (z) : w (y (e.symm z)) = (z, t z) := by
    have q : (w (y (e.symm z))).1 = z := (congrFun l _).symm.trans (e.apply_symm_apply z)
    exact Prod.ext q ((u _).trans (congr_arg t q))
  refine ⟨e.symm, ⟨fun z v d => e.symm_apply_eq.mpr ?_, fun z v d => ?_⟩, ?_⟩
  · simp [l, ← d, i]
  · have z0 : z = p v := a.inclusion_inj.inj (d.trans (hp.comm_apply _).symm)
    obtain ⟨v', d⟩ := (b.intersection _).mpr ⟨v, rfl⟩
    have u0 : e v' = p v := by simp [l,d,j,g,c.top]
    rw [z0, ← u0, e.symm_apply_apply, d]
  have col : VariableCylinder x (y ∘ e.symm) w t := ⟨s, t1, i, t'⟩
  have q := congr_arg (· •• graphClass e.symm)
    (col.withCylinder_eq a.inclusion_inj ((ContinuousInjection.of_homeomorph e.symm).join b.inclusion_inj))
  simp [CospanClass.withCylinder, cospanClass_assoc, graphClass_right] at q
  rw [← show _ = (graphClass e.symm).withCylinder from q]
  congr 1
  apply classOf_congr <;> simp

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W]
  [CompactSpace U] [T2Space U] [CompactSpace P] [T2Space P] in
private lemma maps_replacement_region {e : X ≃ₜ Y}
    (a : ReplacementRegion l x n) (_ : ReplacementRegion r y n)
    (d : ∀ z w, x z = y w → e z = w)
    {z : X} (h : x z ∈ range n) :
    y (e z) ∈ range n := by
  rcases a.covers (y (e z)) with ⟨t,k⟩|w
  · rw [e.injective (d _ _ k)] at k; rwa [← k]
  exact w

omit [CompactSpace U] [T2Space U] in
omit [T2Space X] [CompactSpace W] in
lemma ReplacementRegion.exterior {e : X ≃ₜ Y}
    (a : ReplacementRegion l x n) (b : ReplacementRegion r y n)
    (d : ∀ z w, x z = y w → e z = w) :
    ∃ q : P ≃ₜ P, RespectsReplacement x y n l (r ∘ q) e ∧
      (∀ i u, l i = r u → q i = u) := by
  obtain ⟨p, h⟩ := a.pushoutDiagram
  obtain ⟨s, k⟩ := b.pushoutDiagram
  have inl (v) : e (p v) ∈ range s := by
    obtain ⟨m, t⟩ := maps_replacement_region a b d ⟨_, (h.comm_apply v).symm⟩
    obtain ⟨w, q, -⟩ := (k.intersection _ _).mp t.symm
    exact ⟨w, q⟩
  have inr (w) : e.symm (s w) ∈ range p := by
    obtain ⟨m, t⟩ := maps_replacement_region b a
      (fun z t l => e.symm_apply_eq.mpr (d t z l.symm).symm) ⟨_, (k.comm_apply w).symm⟩
    obtain ⟨v, q, -⟩ := (h.intersection _ _).mp t.symm
    exact ⟨v, q⟩
  obtain ⟨q, f, g⟩ := (h.overlap_left_inj.join (.of_homeomorph e)).factor k.overlap_left_inj inl
  obtain ⟨q, rfl⟩ := f.exists_homeomorph (fun w => by
    obtain ⟨v, t⟩ := inr w
    exact ⟨v, k.overlap_left_inj.inj ((g v).trans (e.eq_symm_apply.mp t))⟩)
  have u (z i) (r : x z = n (l i)) : e z = s (q i) := by
    replace r := h.left_inj.inj (r.trans (h.comm_apply i).symm)
    subst z
    exact (g i).symm
  refine ⟨q, ⟨d, fun z i r => (by rw [u z i r, k.comm_apply]; rfl)⟩, fun i w z => ?_⟩
  exact k.overlap_left_inj.inj ((g _).trans (d _ _ (by rw [h.comm_apply, k.comm_apply, z])))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {P U : Type}
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {K : Set P} {i : P → E} {r : E → ℝ}

private lemma exists_variableCylinder
    (b : RadialCoordinates K i r) (c : Continuous (r ∘ i)) :
    ∃ (W : CompactHausdorff) (l n : P → W),
      GluingDiagram (K.domRestrict id) (K.domRestrict id) l n ∧ RadialBody (range l ∪ range n) ∧
      ∃ f h, VariableCylinder l n f h := by
  let s p := 1-r (i p)
  have d : Continuous s := continuous_const.sub c
  have q (p) : 0 ≤ s p := sub_nonneg.mpr (b.inside p)
  have e (p) : s p ≤ 1 := sub_le_self _ (by
    by_cases h : i p = 0
    · rw [h, b.base]
    exact (b.pos _ h).le)
  let X : Set (P × ℝ) := {z | |z.2| ≤ s z.1}
  have : CompactSpace X := isCompact_iff_compactSpace.mp (by
    apply (isCompact_univ.prod (isCompact_Icc (a := -1) (b := 1))).of_isClosed_subset
      (isClosed_le continuous_snd.abs (d.comp continuous_fst))
    exact fun z w => ⟨trivial, abs_le.mp (le_trans w (e _))⟩)
  let l (p : P) : X := ⟨(p,-s p), show |-s p| ≤ s p from by simp [abs_of_nonneg (q p)]⟩
  let n (p : P) : X := ⟨(p, s p), (abs_of_nonneg (q p)).le⟩
  have h : GluingDiagram (K.domRestrict id) (K.domRestrict id) l n := by
    refine ⟨⟨by unfold l; fun_prop, fun _ _ t => congr_arg Prod.fst (congr_arg Subtype.val t)⟩,
      ⟨by unfold n; fun_prop,fun _ _ t => congr_arg Prod.fst (congr_arg Subtype.val t)⟩, ?_⟩
    rintro p w
    constructor
    · intro t
      obtain ⟨rfl, z⟩ := Prod.mk.inj (congr_arg Subtype.val t)
      exact ⟨⟨p, (b.boundary_iff p).mpr (by dsimp [l, n, s] at z; linarith)⟩, rfl, rfl⟩
    rintro ⟨u, rfl, rfl⟩
    apply Subtype.ext
    simp [l, n, Set.domRestrict, s, (b.boundary_iff u.val).mp u.prop]
  refine ⟨toCompactHausdorff X, l, n, h, ?_, ?_⟩
  · apply RadialCoordinates.radialBody_of_homogeneous ((ContinuousInjection.subtype X).join
        (b.continuousInjection.prod (ContinuousInjection.id ℝ)))
      (h.left_inj.isClosedEmbedding.isClosed_range.union h.right_inj.isClosedEmbedding.isClosed_range)
      (s:=fun z => r z.1 + |z.2|)
    · intro ⟨v, t⟩
      rw [add_comm, ← le_sub_iff_add_le]
      constructor
      · rintro ⟨⟨⟨p, j⟩, w⟩, z⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
        exact w
      intro z
      obtain ⟨p, rfl⟩ := (b.mem_iff v).mpr (by linarith [abs_nonneg t])
      exact ⟨⟨(p, t), z⟩, rfl⟩
    · change ∀ (y : X), _ ↔ r (i y.val.1) + |y.val.2| = 1
      rintro y
      constructor
      · rintro (⟨p,rfl⟩|⟨p,rfl⟩) <;> dsimp [l,n] <;>
          simp [abs_of_nonneg (q p)] <;> unfold s <;> ring
      rcases y with ⟨⟨p, t⟩, _⟩
      change r (i p) + |t| = 1 → _
      rcases le_total t 0 with w|w
      · exact fun u => Or.inl ⟨p, Subtype.ext (Prod.ext rfl (by
          dsimp [l, s]; rw [abs_of_nonpos w] at u; linarith))⟩
      · exact fun u => Or.inr ⟨p, Subtype.ext (Prod.ext rfl (by
          dsimp [n, s]; rw [abs_of_nonneg w] at u; linarith))⟩
    · intro v n
      by_cases t : v.1 = 0
      · rw [t, b.base, zero_add]
        exact abs_pos.mpr (by intro y; exact n (Prod.ext t y))
      exact add_pos_of_pos_of_nonneg (b.pos _ t) (abs_nonneg _)
    intro v t w
    simp [b.homogeneous _ _ w, abs_mul, abs_of_nonneg w, mul_add]
  · refine ⟨(fun z : X => (z.val.1, z.val.2 + s z.val.1)), fun p => s p+s p, ?_⟩
    change VariableCylinder l n _ _
    refine ⟨⟨by fun_prop, ?_⟩, fun p t => ?_, ?_, ?_⟩
    · rintro ⟨⟨p, t⟩, h⟩ ⟨⟨q, u⟩, w⟩ d
      obtain ⟨pq, k⟩ := Prod.mk.inj d
      dsimp at pq k; subst q
      exact Subtype.ext (Prod.ext rfl (by linarith))
    · constructor
      · rintro ⟨⟨⟨b, u⟩, z⟩, h⟩
        obtain ⟨hp, rfl⟩ := Prod.mk.inj h; dsimp at hp; subst b
        obtain ⟨v,k⟩ := abs_le.mp (show |u|≤s p from z)
        constructor <;> dsimp <;> linarith
      · rintro ⟨v, k⟩
        exact ⟨⟨(p,t-s p),abs_le.mpr (by exact
            (show -(s p) ≤ t-s p ∧ t-s p ≤ s p from ⟨by linarith,by linarith⟩))⟩,
          Prod.ext rfl (sub_add_cancel _ _)⟩
    · simp [l]
    · exact fun _ => rfl

def IsVariableCylinder (l r : P → U) :=
  (∃ e : P ≃ₜ P, ∀ z v, l z = r v → e z = v) ∧
  ∀ e : P ≃ₜ P, (∀ z v, l z = r v → e z = v) →
    ∃ f h, VariableCylinder l (r ∘ e) f h

lemma body_ambientMap (b : RadialCoordinates K i r) (c : Continuous (r ∘ i))
    {l m : P → U} (s : ContinuousInjection l) (t : ContinuousInjection m)
    (v : RadialBody (range l ∪ range m))
    (kl : l ⁻¹' range m = K) (km : m ⁻¹' range l = K) :
    IsVariableCylinder l m := by
  let g := m ∘ K.domRestrict id
  have h (z : K) : g z ∈ range l := (show z.val ∈ m ⁻¹' range l from by rw [km];exact z.prop)
  have h' {a u} (e : l a = m u) : a ∈ K ∧ u ∈ K :=
    ⟨kl ▸ show l a ∈ range m from ⟨u, e.symm⟩, km ▸ show m u ∈ range l from ⟨a, e⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp b.closed.isCompact
  constructor
  · choose p q using h
    change ∀ z, l (p z) = m z.val at q
    have pp : range p = K := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        exact (h' (q z)).1
      intro w
      obtain ⟨d, f⟩ := show l a ∈ range m from (show a ∈ l ⁻¹' range m from by rw [kl]; exact w)
      exact ⟨⟨d, (h' f.symm).2⟩, s.inj ((q _).trans f)⟩
    obtain ⟨e, he⟩ := RadialBody.cast (p := p) (q := fun z : K => z.val)
      (by rw [pp]; exact b.radialBody) (by rw [Subtype.range_coe_subtype]; exact b.radialBody)
      (s.isClosedEmbedding.isEmbedding.continuous_iff.mpr (by
        rw [show l ∘ p = g from funext q]
        exact t.continuous.comp continuous_subtype_val))
      continuous_subtype_val (by
        intro u v
        rw [← s.apply_eq_iff, q, q]
        exact t.apply_eq_iff)
    refine ⟨e, fun a d f => ?_⟩
    let z : K := ⟨d, (h' f).2⟩
    rw [s.inj (f.trans (q z).symm)]
    exact he z
  intro e he
  have wt : GluingDiagram (K.domRestrict id) (K.domRestrict id) l (m ∘ e) := by
    refine ⟨s, (ContinuousInjection.of_homeomorph e).join t, ?_⟩
    intro u d
    constructor
    · intro k
      rw [← e.injective (he u _ k)]
      exact ⟨⟨u, (h' k).1⟩, rfl, rfl⟩
    rintro ⟨z, rfl, rfl⟩
    obtain ⟨u, h⟩ := (show l z.val ∈ range m from (show z.val ∈ l ⁻¹' range m from by rw [kl]; exact z.prop))
    change l z.val = (m ∘ e) (z.val)
    rw [comp_apply, he z.val u h.symm, h]
  have d : RadialBody (range l ∪ range (m ∘ e)) := by simpa [range_comp] using v
  obtain ⟨W, a, n, u, w, f, h, g⟩ := exists_variableCylinder b c
  obtain ⟨z, i, j⟩ := d.double w wt u
  refine ⟨f ∘ z, h, (ContinuousInjection.of_homeomorph _).join g.continuousInjection, ?_, ?_, ?_⟩
  · rw [range_comp, z.surjective.range_eq, image_univ]; exact g.range_iff
  · simp [i, g.bottom]
  · intro p
    rw [comp_apply, j, g.top]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {P U W X Y I : Type}
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]

def idprod (I : Type) {P U : Type} (f : P → U) := Prod.map (id : I → I) f

omit [CompactSpace P] [T2Space P] [CompactSpace U] [T2Space U] [CompactSpace I] [T2Space I] in
lemma continuousInjection_idprod {f : P → U} (I : Type) [TopologicalSpace I]
    (u : ContinuousInjection f) :
    ContinuousInjection (idprod I f) := (ContinuousInjection.id _).prod u

omit [CompactSpace I] [T2Space I] [CompactSpace U] [T2Space U] in
omit [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace U] [TopologicalSpace I] in
lemma range_idprod (f : P → U) (z : I × U) :
    z ∈ range (idprod I f) ↔ z.2 ∈ range f := by simp [idprod,Set.range_prodMap]

omit [CompactSpace X] [T2Space X] in
omit [CompactSpace W] [T2Space W] in
lemma VariableCylinder.prod {x y : X → W} {f : W → X × ℝ} {h : X → ℝ}
    (a : VariableCylinder x y f h) (I : Type) [TopologicalSpace I] :
    VariableCylinder (idprod I x) (idprod I y)
      ((Homeomorph.prodAssoc I X ℝ).symm ∘ idprod I f) (fun z => h z.2) := by
  refine ⟨(continuousInjection_idprod I a.continuousInjection).join (.of_homeomorph _), ?_, ?_, ?_⟩
  · intro z t
    rw [range_comp, Homeomorph.image_symm, mem_preimage, range_idprod]
    exact a.range_iff z.2 t
  · simp [idprod, Prod.map, a.bottom]; intros; rfl
  · simp [idprod, Prod.map, a.top]; intros; rfl

variable {l m : P → U} {x : X → W} {y : Y → W} {n : I × U → W}

def RespectsOverlap (x : X → W) (y : Y → W) (e : X ≃ₜ Y) :=
  ∀ z v, x z = y v → e z = v

omit [T2Space I] in
omit [CompactSpace P] [T2Space P] in
omit [T2Space U] in
lemma cylinder_class
    (d : IsVariableCylinder l m)
    (a : ReplacementRegion (idprod I l) x n) (b : ReplacementRegion (idprod I m) y n) :
    ∃ e, RespectsOverlap x y e ∧ (a.inclusion_inj.classOf b.inclusion_inj).withCylinder =
      (graphClass e).withCylinder := by
  obtain ⟨k, h⟩ := d.1
  obtain ⟨_, _, p⟩ := d.2 k h
  obtain ⟨e, c, u⟩ := a.variableCylinder
    (b.precomp_homeomorph ((Homeomorph.refl I).prodCongr k)) (p.prod I)
  exact ⟨e, c.exterior, u⟩

variable [Unique I]

omit [T2Space U] in
lemma cylinder_graph_eq
    (d : IsVariableCylinder l m)
    (a : ReplacementRegion (idprod I l) x n) (b : ReplacementRegion (idprod I m) y n)
    {e : X ≃ₜ Y} (z : RespectsOverlap x y e) :
    (a.inclusion_inj.classOf b.inclusion_inj).withCylinder = (graphClass e).withCylinder := by
  obtain ⟨f, h, k⟩ := a.exterior b z
  obtain ⟨u, w⟩ := ((ContinuousInjection.id P).const_prod (default : I)).exists_homeomorph (by
    rintro ⟨i, p⟩; exact ⟨p, Prod.ext (Subsingleton.elim _ _) rfl⟩)
  let g := (u.trans f).trans u.symm
  obtain ⟨_, _, p⟩ := d.2 g (fun z v j => u.symm_apply_eq.mpr (k _ _ (by
    simp [w, idprod, j])))
  have h' := p.prod I
  rw [show idprod I (m ∘ g) = (idprod I m ∘ f) from by
    funext z
    obtain ⟨v, rfl⟩ := u.surjective z
    have F : f (u v) = u (g v) := by simp [g]
    rw [comp_apply, F]; simp [idprod, w]] at h'
  obtain ⟨e', h1, h2⟩ := a.variableCylinder (b.precomp_homeomorph f) h'
  rwa [h.eq h1 a b.inclusion_inj b.covers]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W A B M L P Q I T U V : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]
 [TopologicalSpace B] [CompactSpace B] [T2Space B]
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]
 [TopologicalSpace T] [CompactSpace T] [T2Space T]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]

variable {ma : M → A} {mb : M → B} {a : A → W} {b : B → W}
  {x : X → A} {u : U → A} {v : V → B}
  {s : U → T} {t : V → T}
  {c : P → T} {h : T → W}

omit [CompactSpace X] [T2Space X] [CompactSpace W] [T2Space W] [CompactSpace A] [T2Space A]
  [CompactSpace B] [T2Space B] [CompactSpace M] [T2Space M] [CompactSpace P] [T2Space P]
  [CompactSpace T] [T2Space T] [TopologicalSpace U] [CompactSpace U] [T2Space U]
  [TopologicalSpace V] [CompactSpace V] [T2Space V] in
lemma ReplacementRegion.comp
    (g : PushoutDiagram ma mb a b)
    (ax : ContinuousInjection x)
    (hc : CoversByImages x u) (hc' : CoversByImages mb v)
    (n : ContinuousInjection h) (d : CoversByImages s t)
    (i : ∀ z, h (s z) = a (u z)) (j : ∀ z, h (t z) = b (v z))
    (p : ContinuousInjection c)
    (q : ∀ z, u z ∈ range x ↔ s z ∈ range c)
    (r : ∀ z, t z ∉ range s → (v z ∈ range mb ↔ t z ∈ range c)) :
    ReplacementRegion c (a ∘ x) h := by
  have cov z : a z ∈ range (a ∘ x) ∨ a z ∈ range h := by
    rcases hc z with ⟨w,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨w, rfl⟩
    · exact .inr ⟨s y, i _⟩
  refine ⟨n, ax.join g.left_inj, ?_, p, ?_⟩
  · intro z
    rcases g.cover z with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact cov _
    rcases hc' z with ⟨z,rfl⟩|⟨z,rfl⟩
    · rw [← g.comm_apply]
      exact cov _
    · exact .inr ⟨t z, j _⟩
  intro z
  by_cases m : z ∈ range s
  · obtain ⟨z, rfl⟩ := m
    rw [i, range_comp, g.left_inj.inj.mem_set_image, q]
  obtain ⟨z, rfl⟩ := (d z).resolve_left m
  rw [j, ← r _ m]
  constructor
  · rintro ⟨k, e⟩
    obtain ⟨y, -, e⟩ := (g.intersection _ _).mp e
    exact ⟨y, e⟩
  rintro ⟨w, e⟩
  rcases hc (ma w) with ⟨k,d⟩|⟨k,d⟩
  · exact ⟨k, by rw [comp_apply, d, g.comm_apply, e]⟩
  exact (m ⟨k, n.inj (by rw [i, d, g.comm_apply, e, j])⟩).elim

variable {ml : L → M} {mq : Q → M} {mu : L → U} {mv : Q → V}
         {cd : P → L} {ce : P → Q} {k : P → U} {e : P → V}

omit [CompactSpace W] [T2Space W] [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
  [CompactSpace M] [T2Space M] [TopologicalSpace L] [CompactSpace L] [T2Space L]
  [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace Q] [CompactSpace Q]
  [T2Space Q] [CompactSpace U] [T2Space U] [CompactSpace V] [T2Space V] in
lemma GluingDiagram.restrict (ha : GluingDiagram ml mu ma u) (hb : GluingDiagram mq mv mb v)
    (g : PushoutDiagram ma mb a b)
    (d : ExactOverlap cd ce ml mq)
    (u1 : ∀ z, mu (cd z) = k z) (v1 : ∀ z, mv (ce z) = e z) :
    GluingDiagram k e (a ∘ u) (b ∘ v) := by
  refine ⟨ha.right_inj.join g.left_inj, hb.right_inj.join g.right_inj,
      fun z w => (g.intersection _ _).trans ?_⟩
  constructor
  · rintro ⟨s, p, l⟩
    obtain ⟨r, rfl, rfl⟩ := (ha.intersection _ _).mp p
    obtain ⟨t, h, rfl⟩ := (hb.intersection _ _).mp l
    obtain ⟨y, rfl, rfl⟩ := (d _ _).mp h.symm
    exact ⟨y, (u1 y).symm, (v1 y).symm⟩
  rintro ⟨z, rfl, rfl⟩
  have m := (d _ _).mpr ⟨z, rfl, rfl⟩
  rw [← u1, ← v1]
  exact ⟨ml (cd z), ha.comm_apply _, m ▸ hb.comm_apply _⟩

omit [CompactSpace A] [T2Space A] [CompactSpace M] [T2Space M] [CompactSpace L] [T2Space L]
  [CompactSpace U] [T2Space U] in
lemma PushoutDiagram.range_iff {s : L → M} {t : L → U} (h : PushoutDiagram s t ma u) (z) :
    u z ∈ range ma ↔ z ∈ range t := by
  exact ⟨by
    rintro ⟨y, e⟩
    obtain ⟨k, -, v⟩ := (h.intersection _ _).mp e
    exact ⟨k, v⟩,
    by rintro ⟨k,rfl⟩; exact ⟨_,h.comm_apply k⟩⟩

omit [CompactSpace A] [T2Space A] [CompactSpace M] [T2Space M] [CompactSpace L] [T2Space L]
  [CompactSpace U] [T2Space U] in
lemma PushoutDiagram.id_prod {s : L → M} {t : L → U} (h : PushoutDiagram s t ma u)
    (I : Type) [TopologicalSpace I] :
    PushoutDiagram (idprod I s) (idprod I t) (idprod I ma) (idprod I u) := by
  refine ⟨⟨continuousInjection_idprod I h.left_inj, continuousInjection_idprod I h.right_inj, ?_⟩,
      continuousInjection_idprod I h.overlap_left_inj,
    continuousInjection_idprod I h.overlap_right_inj, fun z => ?_⟩
  · intro x y
    constructor
    · intro k
      obtain ⟨e1, e2⟩ := Prod.mk.inj k
      obtain ⟨w, c, d⟩ := (h.intersection _ _).mp e2
      exact ⟨(x.1, w), Prod.ext rfl c, Prod.ext e1 d⟩
    · rintro ⟨z, rfl, rfl⟩; exact Prod.ext rfl (h.comm_apply _)
  · rw [range_idprod, range_idprod]; exact h.cover z.2

end

end OAI.Geometry.DifferentialTopology.Surgery
