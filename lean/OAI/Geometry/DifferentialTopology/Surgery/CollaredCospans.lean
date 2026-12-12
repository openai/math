import OAI.Geometry.DifferentialTopology.Surgery.Cospans

/-!
Common gluings compare the two ends of a cospan. The comparison respects composition and adjoining a
cylinder.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {L R X Y Z K A : Type}
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace R] [CompactSpace R] [T2Space R]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace K] [CompactSpace K] [T2Space K]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

def CommonGluing (l : L → X) (r : R → Y) (f : L → Z) (g : R → Z)
    (pairs : X → Y → Prop) (s : CospanClass X Y) : Prop :=
  ∃ (W : CompactHausdorff) (p : X → W) (q : Y → W) (i : Z → W)
    (u : PushoutDiagram l f p i) (v : PushoutDiagram r g q i),
    (∀ x y, p x = q y ↔ pairs x y) ∧ u.left_inj.classOf v.left_inj = s

variable {l : L → X} {r : R → Y} {f : L → Z} {g : R → Z}
  {pairs : X → Y → Prop} {s t : CospanClass X Y}

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma CommonGluing.mk {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {p : X → W} {q : Y → W} {i : Z → W}
    (u : PushoutDiagram l f p i) (v : PushoutDiagram r g q i)
    (e : ∀ x y, p x = q y ↔ pairs x y) :
    CommonGluing l r f g pairs (u.left_inj.classOf v.left_inj) :=
  ⟨toCompactHausdorff W, p, q, i, u, v, e, rfl⟩

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma CommonGluing.swap (u : CommonGluing l r f g pairs s) :
    CommonGluing r l g f (fun y x => pairs x y) s.reverse := by
  obtain ⟨_, _, _, _, u, v, e, rfl⟩ := u
  exact CommonGluing.mk v u fun y x => eq_comm.trans (e x y)

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma CommonGluing.congr {d : X → Y → Prop} (a : CommonGluing l r f g pairs s)
    (e : ∀ x y, pairs x y ↔ d x y) : CommonGluing l r f g d s :=
  show (fun p => CommonGluing l r f g p s) _ from
    (show pairs = d from funext fun x => funext fun y => propext (e x y)) ▸ a

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [T2Space X] [CompactSpace Y]
  [T2Space Y] [T2Space Z] in
lemma CommonGluing.unique (a : CommonGluing l r f g pairs s) (b : CommonGluing l r f g pairs t) :
    s = t := by
  obtain ⟨W, p, q, i, u, v, e, rfl⟩ := a
  obtain ⟨V, p', q', i', u', v', e', rfl⟩ := b
  obtain ⟨h, c, d⟩ := u.compare u'
  refine classOf_eq_iff.mpr ⟨h, c, fun y => ?_⟩
  rcases u.cover (q y) with ⟨x,w⟩|⟨z,w⟩
  · rw [← w, c]
    exact ((e x y).trans (e' x y).symm).mp w
  obtain ⟨k, rfl, rfl⟩ := (v.swap.intersection _ _).mp w
  rw [v.comm_apply, d, v'.comm_apply]

variable {X' Y' L' R' Z' : Type}
 [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
 [TopologicalSpace Y'] [CompactSpace Y'] [T2Space Y']
 [TopologicalSpace L'] [CompactSpace L'] [T2Space L']
 [TopologicalSpace R'] [CompactSpace R'] [T2Space R']
 [TopologicalSpace Z'] [CompactSpace Z'] [T2Space Z']

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace Z] [T2Space Z] in
omit [CompactSpace X'] [T2Space X'] [CompactSpace L'] [T2Space L'] [CompactSpace R'] [T2Space R']
  [CompactSpace Z'] [T2Space Z'] in
/-- Reindex the pieces of a surgery trace. -/
lemma CommonGluing.conjugate
    {l' : L' → X'} {r' : R' → Y'} {f' : L' → Z'} {g' : R' → Z'}
    {d : X' → Y' → Prop}
    (u : CommonGluing l r f g pairs s)
    (x : X' ≃ₜ X) (y : Y' ≃ₜ Y) (z : Z' ≃ₜ Z)
    (a : L' ≃ₜ L) (b : R' ≃ₜ R)
    (l0 : ∀ j, x (l' j) = l (a j)) (r0 : ∀ k, y (r' k) = r (b k))
    (f0 : ∀ j, z (f' j) = f (a j)) (g0 : ∀ k, z (g' k) = g (b k))
    (ec : ∀ p q, pairs (x p) (y q) ↔ d p q) :
    CommonGluing l' r' f' g' d (graphClass x •• s •• graphClass y.symm) := by
  obtain ⟨W, p, q, i, h, t, e, rfl⟩ := u
  rw [graphClass_right, graphClass_left]
  exact CommonGluing.mk (h.transport x z a l0 f0) (t.transport y z b r0 g0)
    (fun r s => (e _ _).trans (ec r s))

variable {kl : K → L} {kr : K → R} {ka : K → A} {i : A → X} {j : A → Y}

def IdentifiedAlong (i : A → X) (j : A → Y) (x : X) (y : Y) := ∃ a, i a = x ∧ j a = y

omit [T2Space L] [CompactSpace X] [CompactSpace Z] [T2Space Z] [CompactSpace K] [T2Space K]
  [T2Space A] in
private lemma exists_pushout_factor {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {k : K → Z} {p : A → W} {q : Z → W}
    (a : PushoutDiagram kl ka l i) (e : ContinuousInjection f) (c : ∀ z, f (kl z) = k z)
    (b : PushoutDiagram ka k p q) :
    ∃ (t : X → W), PushoutDiagram l f t q ∧ ∀ x, t (i x) = p x := by
  have h : GluingDiagram kl ka (q ∘ f) p := by
    refine ⟨e.join b.right_inj, b.left_inj, fun u x =>
      (b.swap.intersection _ _).trans (exists_congr (fun z => ?_))⟩
    rw [← c, e.apply_eq_iff]
  obtain ⟨t, t0, t1, t2⟩ := a.into h
  refine ⟨t, ⟨⟨t0, b.right_inj, ?_⟩, a.left_inj, e, ?_⟩, t2⟩
  · intro x z
    constructor
    · intro d
      suffices x ∈ range l by
        obtain ⟨w, rfl⟩ := this
        exact ⟨w, rfl, b.right_inj.inj ((t1 w).symm.trans d)⟩
      rcases a.cover x with g|⟨u,rfl⟩
      · exact g
      rw [t2] at d
      obtain ⟨n, rfl, -⟩ := (b.intersection _ _).mp d
      exact ⟨_, a.comm_apply n⟩
    · rintro ⟨w, rfl, rfl⟩; exact t1 _
  · intro w
    rcases b.cover w with ⟨u,rfl⟩|g
    · exact .inl ⟨_, t2 u⟩
    exact .inr g

omit [T2Space L] [T2Space R] [CompactSpace X] [CompactSpace Y] [T2Space K] in
lemma exists_commonGluing
    (a : PushoutDiagram kl ka l i) (b : PushoutDiagram kr ka r j)
    (w : GluingDiagram kl kr f g) :
    ∃ s, CommonGluing l r f g (IdentifiedAlong i j) s := by
  obtain ⟨W, p, q, h⟩ := exists_compact_pushout a.overlap_right_inj (a.overlap_left_inj.join w.left_inj)
  obtain ⟨t, u, u1⟩ := exists_pushout_factor a w.left_inj (fun _ => rfl) h
  obtain ⟨s, v, v1⟩ := exists_pushout_factor b w.right_inj w.swap.comm_apply h
  refine ⟨_, CommonGluing.mk u v ?_⟩
  intro x y
  constructor
  · intro e
    suffices x ∈ range i by
      obtain ⟨n, rfl⟩ := this
      rw [u1, ← v1] at e
      exact ⟨n, rfl, v.left_inj.inj e⟩
    rcases a.cover x with ⟨c,rfl⟩|d
    · rw [u.comm_apply] at e
      obtain ⟨m, h, -⟩ := (v.swap.intersection _ _).mp e
      obtain ⟨n, rfl, -⟩ := (w.intersection _ _).mp h.symm
      exact ⟨_, a.swap.comm_apply n⟩
    exact d
  · rintro ⟨n, rfl, rfl⟩; rw [u1, v1]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {L R X Y Z K A V V' : Type}
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace R] [CompactSpace R] [T2Space R]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace K] [CompactSpace K] [T2Space K]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]
 [TopologicalSpace V'] [CompactSpace V'] [T2Space V']

def CollaredCospan (l : L → X) (r : R → Y) (i : A → X) (j : A → Y)
    (ka : K → A)
    (m : L → V) (n : R → V) (h : K × Time → V)
    (s : CospanClass X Y) :=
  ∃ (W : CompactHausdorff) (p : X → W) (q : Y → W)
    (b : A × Time → W) (k : V → W)
    (u : ContinuousInjection p) (v : ContinuousInjection q),
    PushoutDiagram (Prod.map ka id) h b k ∧
    (∀ x, p (l x) = k (m x)) ∧ (∀ x, q (r x) = k (n x)) ∧
    (∀ x, p (i x) = b (x, 0)) ∧ (∀ x, q (j x) = b (x, 1)) ∧
    u.classOf v = s

variable {l : L → X} {r : R → Y} {f : L → Z} {g : R → Z}
  {kl : K → L} {kr : K → R} {ka : K → A} {i : A → X} {j : A → Y}
  {m : L → V} {n : R → V} {h : K × Time → V}
  {m' : L → V'} {n' : R → V'} {h' : K × Time → V'}
  {s t : CospanClass X Y}

abbrev reverseCylinder (K : Type) := Prod.map (id : K → K) unitInterval.symm

omit [TopologicalSpace L] [CompactSpace L] [T2Space L] [TopologicalSpace R] [CompactSpace R]
  [T2Space R] [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace K] [T2Space K]
  [CompactSpace A] [T2Space A] [CompactSpace V] [T2Space V] in
lemma CollaredCospan.swap (e : CollaredCospan l r i j ka m n h s) :
    CollaredCospan r l j i ka n m (h ∘ reverseCylinder K) s.reverse := by
  obtain ⟨W, p, q, b, k, u, v, a, u1, v1, u2, v2, rfl⟩ := e
  refine ⟨W, q, p, b ∘ reverseCylinder A, k, v, u, ?_, v1, u1, ?_, ?_, rfl⟩
  · exact a.transport ((Homeomorph.refl A).prodCongr unitInterval.symmHomeomorph) (.refl _)
      ((Homeomorph.refl K).prodCongr unitInterval.symmHomeomorph) (fun _ => rfl) (fun _ => rfl)
  · simp [v2, reverseCylinder]
  simp [u2, reverseCylinder]

omit [TopologicalSpace L] [CompactSpace L] [T2Space L] [TopologicalSpace R] [CompactSpace R]
  [T2Space R] [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace K] [T2Space K]
  [T2Space A] [T2Space V] [CompactSpace V'] [T2Space V'] in
lemma CollaredCospan.compare
    (a : CollaredCospan l r i j ka m n h s)
    (b : CollaredCospan l r i j ka m' n' h' t)
    (p : CoversByImages l i) (q : CoversByImages r j)
    (d : V ≃ₜ V') (dl : ∀ x, d (m x) = m' x) (dr : ∀ x, d (n x) = n' x)
    (ds : ∀ x, d (h x) = h' x) :
    s = t := by
  obtain ⟨W, u, v, x, y, hu, hv, e, l0, r0, a0, b0, rfl⟩ := a
  obtain ⟨W', u', v', x', y', hu', hv', e', l1, r1, a1, b1, rfl⟩ := b
  obtain ⟨g, c, f⟩ := e.compare (e'.transport (.refl _) d (.refl _) (fun _ => rfl) ds)
  apply classOf_eq_iff.mpr
  refine ⟨g, ?_, ?_⟩
  · intro z
    rcases p z with ⟨k,rfl⟩|⟨k,rfl⟩
    · simp [l0, l1, f, dl]
    · simp [a0, a1, c]
  · intro z
    rcases q z with ⟨k,rfl⟩|⟨k,rfl⟩
    · simp [r0, r1, f, dr]
    · simp [b0, b1, c]

omit [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace Y] [T2Space Y] [CompactSpace K]
  [T2Space K] [CompactSpace A] [T2Space A] [CompactSpace V] in
lemma CommonGluing.withCylinder
    (a : PushoutDiagram kl ka l i)
    (e : CommonGluing l r f g (IdentifiedAlong i j) s)
    {u : L × Time → V} {v : Z → V}
    (b : PushoutDiagram (cylinderInclusion L 1) f u v) :
    CollaredCospan l r i j ka
      (u ∘ cylinderInclusion L 0) (v ∘ g) (u ∘ Prod.map kl id) s.withCylinder := by
  obtain ⟨Q, p, q, d, c, y, z, rfl⟩ := e
  obtain ⟨W, h1, h2, h⟩ :=
    exists_compact_pushout (a.left_inj.join (cylinderInclusion_continuousInjection X 1)) b.overlap_right_inj
  obtain ⟨t, w, w1, w2⟩ := (PushoutDiagram.id (cylinderInclusion_continuousInjection X 1)).assoc h c
  obtain ⟨k, x, x1, x2⟩ :=
    (a.swap.prod_id Time).assoc
      (show PushoutDiagram (Prod.map l id ∘ cylinderInclusion L 1) f h1 h2 from h) b
  replace w : PushoutDiagram (cylinderInclusion X 1) p h1 t := w
  rw [CospanClass.withCylinder, cyl, comp_classOf w]
  refine ⟨W, h1 ∘ cylinderInclusion X 0, t ∘ q, h1 ∘ Prod.map i id, k,
    (cylinderInclusion_continuousInjection X 0).join w.left_inj, y.left_inj.join w.right_inj, x, ?_, ?_, fun _ => rfl, ?_, rfl⟩
  · simp [x1, cylinderInclusion]
  · simp [x2, y.comm_apply, w2]
  · intro m
    have d0 := (z _ _).mpr (show IdentifiedAlong i j (i m) (j m) from ⟨m, rfl, rfl⟩)
    simp [← d0, w1, cylinderInclusion]

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Composing independent transitions. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y Z W A B U V K L M N R J : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W]
 [TopologicalSpace A]
 [TopologicalSpace B]
 [TopologicalSpace U]
 [TopologicalSpace V]
 [TopologicalSpace K]
 [TopologicalSpace L]
 [TopologicalSpace M]
 [TopologicalSpace N]
 [TopologicalSpace R]
 [TopologicalSpace J]

lemma ContinuousInjection.elim {x : K → X} {y : L → X}
    (p : ContinuousInjection x) (q : ContinuousInjection y)
    (e : ∀ u v, x u ≠ y v) :
    ContinuousInjection (Sum.elim x y) := ⟨p.continuous.sumElim q.continuous, p.inj.sumElim q.inj e⟩

lemma ContinuousInjection.sum {x : K → X} {y : L → Y} (p : ContinuousInjection x)
    (q : ContinuousInjection y) :
    ContinuousInjection (Sum.map x y) := ⟨p.continuous.sumMap q.continuous, p.inj.sumMap q.inj⟩

lemma PushoutDiagram.paste_vertical {p : Y → X} {q : Y → B}
    {r : K → Y} {s : K → A} {t : A → B}
    {u : X → W} {v : B → W}
    (a : PushoutDiagram r s q t) (b : PushoutDiagram p q u v) :
    PushoutDiagram (p ∘ r) s u (v ∘ t) := by
  refine ⟨⟨b.left_inj, a.right_inj.join b.right_inj, ?_⟩, a.overlap_left_inj.join b.overlap_left_inj, a.overlap_right_inj,
      ?_⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨z, rfl, t0⟩ := (b.intersection _ _).mp e
      obtain ⟨w, rfl, rfl⟩ := (a.intersection _ _).mp t0
      exact ⟨w, rfl, rfl⟩
    · rintro ⟨w, rfl, rfl⟩
      simp only [comp_apply, b.comm_apply, a.comm_apply]
  intro w
  rcases b.cover w with d |⟨z,rfl⟩
  · exact .inl d
  rcases a.cover z with ⟨y,rfl⟩ | ⟨t,rfl⟩
  · exact .inl ⟨_, b.comm_apply y⟩
  exact .inr ⟨t, rfl⟩

section
variable {k : K → X} {f : K → Y} {l : L → X} {g : L → Z}
  {p : X → A} {q : Y → A} {m : A → W} {n : Z → W}

lemma PushoutDiagram.double (a : PushoutDiagram k f p q) (b : PushoutDiagram (p ∘ l) g m n)
    (v : ContinuousInjection (Sum.elim k l)) :
    PushoutDiagram (Sum.elim k l) (Sum.map f g) (m ∘ p) (Sum.elim (m ∘ q) n) := by
  refine ⟨⟨a.left_inj.join b.left_inj, (a.right_inj.join b.left_inj).elim b.right_inj ?_, ?_⟩, v,
      a.overlap_right_inj.sum b.overlap_right_inj, ?_⟩
  · intro y z e
    obtain ⟨x, h, _⟩ := (b.intersection _ _).mp e
    obtain ⟨w, d, _⟩ := (a.intersection _ _).mp h
    cases v.inj (a₁ := Sum.inl w) (a₂ := Sum.inr x) d
  · intro x y
    constructor
    · intro e
      cases y with
      | inl =>
        obtain ⟨w, rfl, rfl⟩ := (a.intersection _ _).mp (b.left_inj.inj e)
        exact ⟨.inl w, rfl, rfl⟩
      | inr =>
        obtain ⟨w, d, rfl⟩ := (b.intersection _ _).mp e
        exact ⟨.inr w, a.left_inj.inj d, rfl⟩
    rintro ⟨(w|w),rfl,rfl⟩
    · exact congr_arg m (a.comm_apply w)
    exact b.comm_apply w
  intro w
  rcases b.cover w with ⟨v,rfl⟩|⟨z,rfl⟩
  · rcases a.cover v with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨x, rfl⟩
    exact .inr ⟨.inl y, rfl⟩
  exact .inr ⟨.inr z, rfl⟩

lemma PushoutDiagram.double' (a : PushoutDiagram k f p q) (b : PushoutDiagram (p ∘ l) g m n)
    (v : ContinuousInjection (Sum.elim l k)) :
    PushoutDiagram (Sum.elim l k) (Sum.map g f) (m ∘ p) (Sum.elim n (m ∘ q)) := by
  have d : ContinuousInjection (Sum.elim k l) := by
    rw [show Sum.elim k l = (Sum.elim l k) ∘ Homeomorph.sumComm K L by
      funext x; cases x <;> rfl]
    exact v.comp (.of_homeomorph _)
  rw [show Sum.elim n (m ∘ q) = (Sum.elim (m ∘ q) n) ∘ Homeomorph.sumComm Z Y by
      funext x; cases x <;> rfl]
  exact (a.double b d).transport (.refl _) _ (.sumComm L K)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)

end

variable
 [CompactSpace X] [T2Space X]
 [CompactSpace Y]
 [CompactSpace Z] [T2Space Z]
 [CompactSpace K] [T2Space K]
 [CompactSpace L] [T2Space L]
 [CompactSpace M] [T2Space M]
 [CompactSpace N] [T2Space N]
 [CompactSpace A] [T2Space A]
 [CompactSpace B] [T2Space B]
 {k : K → X} {k' : M → X}
 {l : L → Y} {m : M → Y}
 {n : N → Z} {n' : L → Z}
 {f : K → A} {g : L → A}
 {i : M → B} {j : N → B}
 {s : CospanClass X Y} {t : CospanClass Y Z}
 {p : X → Y → Prop} {q : Y → Z → Prop}

omit [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] [CompactSpace K] [T2Space K]
  [CompactSpace L] [T2Space L] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B] in
lemma CommonGluing.comp (a : CommonGluing k l f g p s)
    (b : CommonGluing m n i j q t)
    (v : ContinuousInjection (Sum.elim k k'))
    (w : ContinuousInjection (Sum.elim n' n))
    (e : ∀ z, p (k' z) (m z))
    (d : ∀ z, q (l z) (n' z)) :
    CommonGluing (Sum.elim k k') (Sum.elim n' n)
      (Sum.map f i) (Sum.map g j)
      (fun x z => ∃ y, p x y ∧ q y z)
      (s •• t) := by
  obtain ⟨P, u, h, a, u0, h0, a0, rfl⟩ := a
  obtain ⟨Q, r, o, b, r0, o0, b0, rfl⟩ := b
  obtain ⟨T, x, y, tr⟩ := exists_compact_pushout h0.left_inj r0.left_inj
  rw [comp_classOf tr]
  have f' := r0.paste_vertical tr
  rw [show (h ∘ m) = (u ∘ k') by funext z; exact ((a0 _ _).mpr (e z)).symm] at f'
  have g' := h0.paste_vertical tr.swap
  rw [show (r ∘ l) = (o ∘ n') by funext z; exact (b0 _ _).mpr (d z)] at g'
  refine CommonGluing.mk (u0.double f' v) (o0.double' g' w)
    (fun i j => (tr.intersection _ _).trans ?_)
  refine exists_congr (fun r' => ?_)
  rw [← a0, ← b0, eq_comm]

end

end OAI.Geometry.DifferentialTopology.Surgery
