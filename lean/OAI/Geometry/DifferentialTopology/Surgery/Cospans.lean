import OAI.Geometry.DifferentialTopology.Surgery.Pushouts

/-!
Compose cospans of compact spaces by pushout and pass to homeomorphism classes. Graphs of
homeomorphisms, cylinders and cylinders of variable length give basic examples.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y L : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]

variable {k : L → X} {l : L → Y}
omit [T2Space L]

private lemma separates_points (a : ContinuousInjection k) (b : ContinuousInjection l) {x y : X}
    (e : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)), (∀ t, f (k t) = g (l t)) → f x = f y) : x = y := by
  by_contra n
  obtain ⟨f, u, v, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr n)
  obtain ⟨g, d⟩ := ContinuousMap.exists_extension' b.isClosedEmbedding (f.comp ⟨k, a.continuous⟩)
  have q := e f g (fun t => (congrFun d t).symm)
  rw [u (mem_singleton _), v (mem_singleton _)] at q
  exact zero_ne_one (α := ℝ) q

private lemma exists_gluingDiagram (a : ContinuousInjection k) (b : ContinuousInjection l) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (i : X → W) (j : Y → W), GluingDiagram k l i j := by
  let D := {t : C(X, ℝ) × C(Y, ℝ) // ∀ z, t.1 (k z) = t.2 (l z)}
  let W := D → ℝ
  let i (x : X) (t : D) := t.val.1 x
  let j (y : Y) (t : D) := t.val.2 y
  have p : ContinuousInjection i :=
    ⟨continuous_pi fun t => t.val.1.continuous, fun _ _ e =>
      separates_points a b fun f g w => congrFun e (⟨(f, g), w⟩ : D)⟩
  have q : ContinuousInjection j :=
    ⟨continuous_pi fun t => t.val.2.continuous, fun _ _ e =>
      separates_points b a fun f g w => congrFun e (⟨(g, f), fun z => (w z).symm⟩ : D)⟩
  have c (z) : i (k z) = j (l z) := funext fun t => t.property z
  refine ⟨W, inferInstance, inferInstance, i, j, p, q, fun x y => ⟨?_, ?_⟩⟩
  · intro e
    suffices x ∈ range k by
      obtain ⟨z, rfl⟩ := this
      exact ⟨z, rfl, q.inj ((c z).symm.trans e)⟩
    by_contra n
    obtain ⟨f, u, v, -⟩ := exists_continuous_zero_one_of_isClosed
      a.isClosedEmbedding.isClosed_range isClosed_singleton (disjoint_singleton_right.mpr n)
    have t : f x = 0 := congrFun e
      (⟨(f, ContinuousMap.const _ 0), fun z => u ⟨z, rfl⟩⟩ : D)
    rw [v (mem_singleton _)] at t
    exact one_ne_zero (α := ℝ) t
  · rintro ⟨z, rfl, rfl⟩; exact c z

lemma exists_compact_pushout (a : ContinuousInjection k) (b : ContinuousInjection l) :
    ∃ (W : CompactHausdorff) (i : X → W) (j : Y → W), PushoutDiagram k l i j := by
  obtain ⟨Z, t, h, i, j, w⟩ := exists_gluingDiagram a b
  let K := range i ∪ range j
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_range w.left_inj.continuous).union (isCompact_range w.right_inj.continuous))
  have p (x) : i x ∈ K := .inl ⟨x, rfl⟩
  have q (y) : j y ∈ K := .inr ⟨y, rfl⟩
  refine ⟨toCompactHausdorff K, fun x => (⟨_, p x⟩ : K), fun y => (⟨_, q y⟩ : K),
    ⟨w.left_inj.codRestrict p, w.right_inj.codRestrict q, ?_⟩, a, b, ?_⟩
  · intro x y
    exact Subtype.ext_iff.trans (w.intersection x y)
  · intro ⟨u, e⟩
    rcases e with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩

variable {V M Z W A : Type}
 [TopologicalSpace V]
 [TopologicalSpace M]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

variable {i : X → V} {j : Y → V}
         {p : M → Y} {q : M → Z} {t : V → W} {h : Z → W} {r : Y → A} {s : Z → A}

omit [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace L] [T2Space Z] [CompactSpace W]
  [T2Space W] [CompactSpace A] in
lemma PushoutDiagram.assoc (a : PushoutDiagram k l i j)
    (e : PushoutDiagram (j ∘ p) q t h) (c : PushoutDiagram p q r s) :
    ∃ u : A → W, PushoutDiagram k (r ∘ l) (t ∘ i) u ∧
      (∀ y, u (r y) = t (j y)) ∧ (∀ z, u (s z) = h z) := by
  have d : GluingDiagram p q (t ∘ j) h := by
    refine ⟨a.right_inj.join e.left_inj, e.right_inj, ?_⟩
    intro y z
    simp only [comp_apply, e.intersection (j y) z, a.right_inj.apply_eq_iff]
  obtain ⟨u, f, u1, u2⟩ := c.into d
  refine ⟨u, ⟨⟨a.left_inj.join e.left_inj, f, ?_⟩, a.overlap_left_inj,
    a.overlap_right_inj.join c.left_inj, ?_⟩, u1,
      u2⟩
  · intro x m
    constructor
    · rcases c.cover m with ⟨y,rfl⟩|⟨z,rfl⟩
      · simp [u1, e.left_inj.apply_eq_iff, c.left_inj.apply_eq_iff, a.intersection x y]
      intro g
      obtain ⟨v, w, rfl⟩ := (e.intersection _ _).mp (g.trans (u2 z))
      obtain ⟨d, rfl, l0⟩ := (a.intersection _ _).mp w.symm
      exact ⟨d, rfl, (congr_arg r l0).trans (c.comm_apply v)⟩
    · rintro ⟨d, rfl, rfl⟩
      rw [comp_apply, comp_apply, u1, comp_apply, a.comm_apply]
  · intro w
    rcases e.cover w with ⟨d,rfl⟩|⟨z,rfl⟩
    · rcases a.cover d with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨_, u1 y⟩
    · exact .inr ⟨_, u2 z⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Traces are compact Hausdorff cospans up to homeomorphism relative to both ends. The ends may
overlap. Adjoining a cylinder is idempotent. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

structure Cospan (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  apex : CompactHausdorff
  left : X → apex
  right : Y → apex
  left_inj : ContinuousInjection left
  right_inj : ContinuousInjection right

variable {X Y Z W V : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]

instance : Setoid (Cospan X Y) where
  r a b := ∃ e : a.apex ≃ₜ b.apex, (∀ x, e (a.left x) = b.left x) ∧ ∀ y, e (a.right y) = b.right y
  iseqv :=
    ⟨fun a => ⟨.refl a.apex, fun _ => rfl, fun _ => rfl⟩,
     fun ⟨h,s,t⟩ => ⟨h.symm,fun x => by rw [← s,h.symm_apply_apply],
                              fun y => by rw [← t,h.symm_apply_apply]⟩,
     fun ⟨e, a, b⟩ ⟨h, s, t⟩ => ⟨e.trans h,
       fun x => by simp [a,s], fun y => by simp [b,t]⟩⟩

def CospanClass (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  Quotient (inferInstance : (Setoid (Cospan X Y)))

variable {i : X → W} {j : Y → W} {p : X → V} {q : Y → V}

def ContinuousInjection.classOf (a : ContinuousInjection i) (b : ContinuousInjection j) :
    CospanClass X Y :=
  Quotient.mk _ (Cospan.mk (toCompactHausdorff W) i j a b)

lemma exists_representative (u : CospanClass X Y) :
    ∃ (S : CompactHausdorff) (l : X → S) (r : Y → S) (a : ContinuousInjection l)
      (b : ContinuousInjection r), a.classOf b = u := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep u
  exact ⟨t.apex, t.left, t.right, t.left_inj, t.right_inj, rfl⟩

lemma classOf_eq_iff {a : ContinuousInjection i} {b : ContinuousInjection j}
    {c : ContinuousInjection p} {d : ContinuousInjection q} :
    a.classOf b = c.classOf d ↔ ∃ e : W ≃ₜ V, (∀ x, e (i x) = p x) ∧ ∀ y, e (j y) = q y :=
  ⟨Quotient.exact, by intro e; apply Quotient.sound; exact e⟩

lemma classOf_congr {p : X → W} {q : Y → W}
    {a : ContinuousInjection i} {b : ContinuousInjection j} {c : ContinuousInjection p}
      {d : ContinuousInjection q}
    (u : ∀ x, i x = p x) (v : ∀ y, j y = q y) : a.classOf b = c.classOf d :=
  classOf_eq_iff.mpr ⟨.refl _, u, v⟩

def CospanClass.reverse : CospanClass X Y → CospanClass Y X :=
  Quotient.lift (fun a : Cospan X Y => a.right_inj.classOf a.left_inj)
    (fun _ _ ⟨e, p, q⟩ => classOf_eq_iff.mpr ⟨e, q, p⟩)

lemma reverse_class (a : ContinuousInjection i) (b : ContinuousInjection j) :
    (a.classOf b).reverse = b.classOf a := rfl

@[simp] lemma CospanClass.reverse_reverse (u : CospanClass X Y) : u.reverse.reverse = u := by
  obtain ⟨_, _, _, _, _, rfl⟩ := exists_representative u
  rfl

variable [CompactSpace Y]
namespace CospanClass

private theorem for_mul (s : CospanClass X Y) (t : CospanClass Y Z) :
    ∃ u : CospanClass X Z,
      ∀ {W V R : CompactHausdorff} {l : X → W} {j : Y → W} {k : Y → V} {r : Z → V}
        {i : W → R} {h : V → R} {a : ContinuousInjection l} {b : ContinuousInjection j}
          {c : ContinuousInjection k} {d : ContinuousInjection r}
        (p : PushoutDiagram j k i h),
        a.classOf b = s → c.classOf d = t → (a.join p.left_inj).classOf (d.join p.right_inj) =
          u := by
  obtain ⟨M, j, k, x, y, e⟩ := exists_representative s
  obtain ⟨N, l, r, z, w, f⟩ := exists_representative t
  obtain ⟨R, h1, h2, p⟩ := exists_compact_pushout y z
  refine ⟨(x.join p.left_inj).classOf (w.join p.right_inj), ?_⟩
  intro A B C ia ja ib jb h g a b c d v et ft
  obtain ⟨α, u0, u1⟩ := classOf_eq_iff.mp (et.trans e.symm)
  obtain ⟨β, v0, v1⟩ := classOf_eq_iff.mp (ft.trans f.symm)
  have pr : PushoutDiagram ja ib (h1 ∘ α) (h2 ∘ β) := p.transport α β (.refl Y) u1 v0
  obtain ⟨e, u, v⟩ := v.compare pr
  exact classOf_eq_iff.mpr ⟨e, by simp [u, u0], by simp [v, v1]⟩

def comp (s : CospanClass X Y) (t : CospanClass Y Z) := (for_mul s t).choose

end CospanClass

scoped infixr:72 " •• " => CospanClass.comp

variable {k : Y → V} {l : Z → V} {a : ContinuousInjection i} {b : ContinuousInjection j}
  {c : ContinuousInjection k} {d : ContinuousInjection l}

lemma comp_classOf {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {g : W → A} {h : V → A} (e : PushoutDiagram j k g h)
    (a : ContinuousInjection i) (b : ContinuousInjection j) (c : ContinuousInjection k)
      (d : ContinuousInjection l) :
    a.classOf b •• c.classOf d = (a.join e.left_inj).classOf (d.join e.right_inj) :=
  ((CospanClass.for_mul (a.classOf b) (c.classOf d)).choose_spec
    (W := toCompactHausdorff W) (V := toCompactHausdorff V) (R := toCompactHausdorff A) e rfl rfl).symm

@[simp] lemma rev_mul (s : CospanClass X Y) (t : CospanClass Y Z) :
    (s •• t).reverse = t.reverse •• s.reverse := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative s
  obtain ⟨_, _, _, c, d, rfl⟩ := exists_representative t
  obtain ⟨_, _, _, u⟩ := exists_compact_pushout b c
  rw [comp_classOf u, reverse_class, reverse_class, reverse_class, comp_classOf u.swap]

lemma cospanClass_assoc {Q : Type} [TopologicalSpace Q] [CompactSpace Z]
    (s : CospanClass X Y) (t : CospanClass Y Z) (u : CospanClass Z Q) :
    (s •• t) •• u = s •• (t •• u) := by
  obtain ⟨A, _, _, a, b, rfl⟩ := exists_representative s
  obtain ⟨B, _, r, c, d, rfl⟩ := exists_representative t
  obtain ⟨C, _, v, e, f, rfl⟩ := exists_representative u
  obtain ⟨D, _, j, h⟩ := exists_compact_pushout b c
  obtain ⟨E, _, m, g⟩ := exists_compact_pushout (d.join h.right_inj) e
  obtain ⟨F, _, n, k⟩ := exists_compact_pushout d e
  obtain ⟨q, p, -, w⟩ := h.assoc g k
  rw [comp_classOf h, comp_classOf g, comp_classOf k, comp_classOf p]
  apply classOf_congr fun _ => rfl
  exact fun x => (w (v x)).symm

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

variable {i : Y → W} {j : Z → W}

def graphClass (e : X ≃ₜ Y) : CospanClass X Y :=
  (ContinuousInjection.of_homeomorph e).classOf (.id Y)

lemma graphClass_symm (e : X ≃ₜ Y) :
    graphClass e = (ContinuousInjection.id X).classOf (ContinuousInjection.of_homeomorph e.symm) :=
  classOf_eq_iff.mpr ⟨e.symm, e.symm_apply_apply, fun _ => rfl⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] in
lemma graphClass_left (e : X ≃ₜ Y) (a : ContinuousInjection i) (b : ContinuousInjection j) :
    graphClass e •• a.classOf b = ((ContinuousInjection.of_homeomorph e).join a).classOf b := by
  unfold graphClass
  rw [comp_classOf (PushoutDiagram.id a).swap]

omit [CompactSpace Y] [T2Space Y] in
lemma graphClass_right (e : Z ≃ₜ X) (a : ContinuousInjection i) (b : ContinuousInjection j) :
    a.classOf b •• graphClass e = a.classOf ((ContinuousInjection.of_homeomorph e.symm).join
        b) := by
  rw [graphClass_symm, comp_classOf (PushoutDiagram.id b)]

omit [CompactSpace X] [T2Space X] in
lemma graphClass_mul (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    graphClass e •• graphClass f = graphClass (e.trans f) :=
  graphClass_left e (.of_homeomorph f) (.id _)

def identityClass (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : CospanClass X X :=
  graphClass (.refl X)

@[simp] lemma graphClass_id (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
     graphClass (.refl X) = identityClass X := rfl

omit [CompactSpace Y] [T2Space Y] in
@[simp] lemma identityClass_comp (s : CospanClass X Y) : identityClass X •• s = s := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative s
  exact graphClass_left (.refl X) a b

omit [CompactSpace X] [T2Space X] in
@[simp] lemma comp_identityClass (s : CospanClass X Y) : s •• identityClass Y = s := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative s
  exact graphClass_right (.refl Y) a b

@[simp] lemma graphClass_pair (e : X ≃ₜ Y) :
    graphClass e •• graphClass e.symm = identityClass X := by
  rw [graphClass_mul, Homeomorph.self_trans_symm, graphClass_id]

@[simp] lemma graphClass_pair' (e : X ≃ₜ Y) : graphClass e.symm •• graphClass e = identityClass Y :=
  graphClass_pair e.symm

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

/-- The unit interval as a type. -/
abbrev Time := ↥unitInterval

abbrev cylinderInclusion (X : Type) (t : Time) := fun x : X => (x, t)

lemma cylinderInclusion_continuousInjection (X : Type) [TopologicalSpace X] (t : Time) :
    ContinuousInjection (cylinderInclusion X t) :=
  (ContinuousInjection.id X).prod_const _

def cyl (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : CospanClass X X :=
  (cylinderInclusion_continuousInjection X 0).classOf (cylinderInclusion_continuousInjection X 1)

@[simp]
lemma rev_cyl (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (cyl X).reverse = cyl X := by
  rw [cyl, reverse_class]
  refine classOf_eq_iff.mpr
    ⟨(Homeomorph.refl X).prodCongr unitInterval.symmHomeomorph, ?_, ?_⟩ <;> simp [cylinderInclusion]

lemma cyl_graphClass (e : X ≃ₜ Y) : cyl X •• graphClass e = graphClass e •• cyl Y := by
  rw [cyl, cyl, graphClass_left, graphClass_right]
  refine classOf_eq_iff.mpr ⟨e.prodCongr (.refl _), ?_, ?_⟩ <;> simp [cylinderInclusion]

def lowerHalf (t : Time) : Time :=
  ⟨t.val/2, by have h := t.prop; constructor <;> rcases h with ⟨u, v⟩ <;> linarith⟩

def upperHalf (t : Time) : Time :=
  ⟨(1+t.val)/2, by have h := t.prop; constructor <;> rcases h with ⟨u, v⟩ <;> linarith⟩

lemma lowerHalf_continuousInjection : ContinuousInjection lowerHalf := by
  refine ⟨by unfold lowerHalf; fun_prop, fun x y e => Subtype.ext ?_⟩
  replace e := congr_arg Subtype.val e
  change x.val/2 = y.val/2 at e
  linarith

lemma upperHalf_continuousInjection : ContinuousInjection upperHalf := by
  refine ⟨by unfold upperHalf; fun_prop, fun x y e => Subtype.ext ?_⟩
  replace e := congr_arg Subtype.val e
  change (1+x.val)/2 = (1+y.val)/2 at e
  linarith

@[simp] lemma lowerHalf_zero : lowerHalf 0 = 0 := by ext; simp [lowerHalf]

@[simp] lemma upperHalf_one : upperHalf 1 = 1 := by ext; norm_num [upperHalf]

lemma lowerHalf_upperHalf (t d : Time) : lowerHalf t = upperHalf d ↔ t = 1 ∧ d = 0 := by
  constructor
  · intro e
    replace e := congr_arg Subtype.val e
    change t.val/2 = (1+d.val)/2 at e
    have a := t.prop.2; have b := d.prop.1
    constructor <;> ext
    · change t.val = 1; linarith
    · change d.val = 0; linarith
  · rintro ⟨rfl, rfl⟩
    ext; simp [lowerHalf, upperHalf]

lemma lowerHalf_cover : CoversByImages lowerHalf upperHalf := by
  intro t
  have a := t.prop.1; have b := t.prop.2
  rcases le_total t.val (1/2) with h|h
  · exact .inl ⟨⟨2*t.val, by constructor <;> linarith⟩, Subtype.ext (by simp [lowerHalf])⟩
  · exact .inr ⟨⟨2*t.val-1, by constructor <;> linarith⟩, Subtype.ext (by simp [upperHalf])⟩

lemma lowerHalf_pushoutDiagram (X : Type) [TopologicalSpace X] :
    PushoutDiagram (cylinderInclusion X 1) (cylinderInclusion X 0) (Prod.map id lowerHalf)
      (Prod.map id upperHalf) := by
  refine ⟨⟨(ContinuousInjection.id _).prod lowerHalf_continuousInjection,
        (ContinuousInjection.id _).prod upperHalf_continuousInjection, ?_⟩,
    cylinderInclusion_continuousInjection X _, cylinderInclusion_continuousInjection X _, ?_⟩
  · rintro ⟨x, s⟩ ⟨y, t⟩
    simp [cylinderInclusion, lowerHalf_upperHalf]
    grind
  · rintro ⟨x, t⟩
    rcases lowerHalf_cover t with ⟨s,rfl⟩|⟨s,rfl⟩
    · exact .inl ⟨(x, s), rfl⟩
    · exact .inr ⟨(x, s), rfl⟩

@[simp]
lemma cyl_cyl (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    cyl X •• cyl X = cyl X := by
  rw [cyl, comp_classOf (lowerHalf_pushoutDiagram X)]
  apply classOf_congr <;> simp [cylinderInclusion]

/-- An isotopic change of marking has no effect after composing with a cylinder on that end. -/
lemma graphClass_isotopic (e : X ≃ₜ X) {h : X × Time → X}
    (zero : ∀ x, h (x, 0) = x)
    (one : ∀ x, h (x, 1) = e x)
    (c : Continuous h) (b : ∀ t, Function.Bijective (fun x => h (x, t))) :
    cyl X •• graphClass e = cyl X := by
  have p : ContinuousInjection (fun z => (h z, z.2)) := by
    refine ⟨c.prodMk continuous_snd, ?_⟩
    intro ⟨x, t⟩ ⟨y, u⟩ d
    obtain ⟨d, rfl⟩ := Prod.mk.inj d
    exact congr_arg (·, t) ((b t).1 d)
  obtain ⟨g, w⟩ := p.exists_homeomorph (by
    intro ⟨x, t⟩
    obtain ⟨y, rfl⟩ := (b t).2 x
    exact ⟨(y, t), rfl⟩)
  rw [cyl, graphClass_right]
  apply classOf_eq_iff.mpr
  refine ⟨g, ?_, ?_⟩
  · intro x
    simpa [cylinderInclusion, zero] using congrFun w (x, 0)
  · intro x
    simpa [cylinderInclusion, one] using congrFun w (e.symm x, 1)

def CylinderCommutes (s : CospanClass X Y) := cyl X •• s = s •• cyl Y

lemma CylinderCommutes.mul {s : CospanClass X Y} {t : CospanClass Y Z} (a : CylinderCommutes s)
    (b : CylinderCommutes t) :
    CylinderCommutes (s •• t) := by
  unfold CylinderCommutes at *
  rw [← cospanClass_assoc, a, cospanClass_assoc s, b, cospanClass_assoc]

lemma CylinderCommutes.rev {s : CospanClass X Y} (a : CylinderCommutes s) :
    CylinderCommutes s.reverse := by
  simpa [CylinderCommutes] using congr_arg CospanClass.reverse a.symm

lemma cylinderCommutes_cylinder : CylinderCommutes (cyl X) := rfl

def CospanClass.withCylinder (s : CospanClass X Y) : CospanClass X Y := cyl X •• s

lemma CylinderCommutes.withCylinder_eq_comp {s : CospanClass X Y} (a : CylinderCommutes s) :
    s.withCylinder = s •• cyl Y := a

lemma CylinderCommutes.withCylinder {s : CospanClass X Y} (a : CylinderCommutes s) :
    CylinderCommutes s.withCylinder :=
  cylinderCommutes_cylinder.mul a

lemma CylinderCommutes.withCylinder_reverse {s : CospanClass X Y} (a : CylinderCommutes s) :
    (s.withCylinder).reverse = s.reverse.withCylinder := by
  rw [a.withCylinder_eq_comp, rev_mul, rev_cyl]; rfl

omit [CompactSpace Z] [T2Space Z] in
lemma CylinderCommutes.withCylinder_comp {s : CospanClass X Y} (a : CylinderCommutes s)
    (t : CospanClass Y Z) :
    (s •• t).withCylinder = s.withCylinder •• t.withCylinder := by
  unfold CylinderCommutes CospanClass.withCylinder at *
  rw [← cospanClass_assoc, a, ← cospanClass_assoc, cospanClass_assoc s (cyl Y) (cyl Y), cyl_cyl]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y W U V I : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]

structure VariableCylinder (x y : X → W) (f : W → X × ℝ) (h : X → ℝ) : Prop where
  continuousInjection : ContinuousInjection f
  range_iff : ∀ z t, (z, t) ∈ range f ↔ t ∈ Icc 0 (h z)
  bottom : ∀ z, f (x z) = (z, 0)
  top : ∀ z, f (y z) = (z, h z)

variable {x y : X → W} {f : W → X × ℝ} {h : X → ℝ}
namespace VariableCylinder

abbrev shiftedInclusion (X : Type) := fun z : X × Time => (z.1, z.2.val-1)

omit [T2Space X] [T2Space W] [CompactSpace V] in
lemma extend_downward {u : X × Time → V} {v : W → V}
    (a : VariableCylinder x y f h) (w : PushoutDiagram (cylinderInclusion X 1) x u v) :
    ∃ b : V → X × ℝ, ContinuousInjection b ∧
      (∀ z, b (u z) = shiftedInclusion X z) ∧ (∀ z, b (v z) = f z) ∧
      ∀ z t, (z, t) ∈ range b ↔ t ∈ Icc (-1) (h z) := by
  have q (z) : 0 ≤ h z := ((a.range_iff _ _).mp ⟨_, a.bottom z⟩).2
  have r := w.into (p := shiftedInclusion X) (q := f)
  have e : GluingDiagram (cylinderInclusion X 1) x (shiftedInclusion X) f := by
    refine ⟨⟨by unfold shiftedInclusion; fun_prop, ?_⟩, a.continuousInjection, ?_⟩
    · rintro ⟨z, t⟩ ⟨z', t'⟩ d
      obtain ⟨rfl, k⟩ := Prod.mk.inj d
      exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp k))
    rintro ⟨z, t⟩ v
    constructor
    · intro d
      have j := ((a.range_iff _ _).mp ⟨_, d.symm⟩).1
      have u : t = 1 := Icc.coe_eq_one.mp (le_antisymm t.prop.2 (sub_nonneg.mp j))
      subst t
      simp [shiftedInclusion] at d
      exact ⟨z, rfl, a.continuousInjection.inj ((a.bottom z).trans d)⟩
    · rintro ⟨b, k, rfl⟩
      rw [← k]; simp [shiftedInclusion, a.bottom]
  obtain ⟨b, pen, i, j⟩ := r e
  refine ⟨b, pen, i, j, fun z t => ?_⟩
  constructor
  · rintro ⟨d, s⟩
    rcases w.cover d with ⟨⟨u,k⟩,rfl⟩|⟨d,rfl⟩
    · rw [i] at s
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj s
      constructor <;> dsimp <;> linarith [k.prop.1, k.prop.2, q u]
    · rw [j] at s
      obtain ⟨ht, ht'⟩ := (a.range_iff _ _).mp ⟨d, s⟩
      exact ⟨by linarith, ht'⟩
  intro m
  rcases le_total t 0 with k|k
  · exact ⟨u (z, ⟨t+1, by constructor <;> linarith [m.1]⟩), by simp [i, shiftedInclusion]⟩
  obtain ⟨d, e⟩ := (a.range_iff z t).mpr ⟨k, m.2⟩
  exact ⟨v d, (j d).trans e⟩

lemma withCylinder_eq (a : VariableCylinder x y f h) (p : ContinuousInjection x)
    (q : ContinuousInjection y) :
    (p.classOf q).withCylinder = cyl X := by
  have pos (z) : 0 ≤ h z := ((a.range_iff _ _).mp ⟨_, a.bottom z⟩).2
  have c : Continuous h := by
    simpa [Function.comp_def, a.top] using (a.continuousInjection.continuous.comp q.continuous).snd
  obtain ⟨V, u, v, w⟩ := exists_compact_pushout (cylinderInclusion_continuousInjection X 1) p
  obtain ⟨b, n, i, j, k⟩ := a.extend_downward w
  let g (z : X × Time) := (z.1, -1+z.2.val*(1+h z.1))
  have r (z : X × Time) : g z ∈ range b := by
    rcases z with ⟨z, t⟩
    exact (k _ _).mpr (by constructor <;> nlinarith [pos z, t.prop.1, t.prop.2])
  choose f0 e0 using r
  have m : ContinuousInjection f0 := by
    refine ⟨n.isClosedEmbedding.isEmbedding.continuous_iff.mpr ?_, ?_⟩
    · rw [show b ∘ f0 = g from funext e0]
      unfold g
      fun_prop
    rintro ⟨z, t⟩ ⟨d, s⟩ e
    replace e := congr_arg b e
    rw [e0, e0] at e
    obtain ⟨e, r⟩ := Prod.mk.inj e
    dsimp at e r
    subst d
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (by linarith [pos z]) (add_left_cancel r)))
  obtain ⟨e, rfl⟩ := m.exists_homeomorph (by
    intro z
    generalize w0 : b z = st
    rcases st with ⟨x, t⟩
    obtain ⟨l, r⟩ := (k _ _).mp ⟨_, w0⟩
    have i := pos x
    have t0 : (t+1)/(1+h x) ∈ unitInterval := by
      exact ⟨by apply div_nonneg <;> linarith,
        by rw [div_le_iff₀ (by positivity)]; linarith⟩
    refine ⟨(x, ⟨_, t0⟩), n.inj ?_⟩
    rw [e0, w0]; unfold g
    dsimp
    rw [div_mul_cancel₀ _ (by linarith), show -1+(t+1)=t by ring])
  rw [CospanClass.withCylinder, cyl, comp_classOf w]
  refine classOf_eq_iff.mpr ⟨e.symm, fun z => e.symm_apply_eq.mpr (n.inj ?_),
    fun z => e.symm_apply_eq.mpr (n.inj ?_)⟩
  · simp [cylinderInclusion, e0, g, i, shiftedInclusion]
  · simp [cylinderInclusion, e0, g, j, a.top]

end VariableCylinder

end

end OAI.Geometry.DifferentialTopology.Surgery
