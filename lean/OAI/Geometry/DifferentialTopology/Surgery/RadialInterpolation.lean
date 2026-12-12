import OAI.Geometry.DifferentialTopology.Surgery.Cospans

/-!
Cone coordinates and homogeneous radial functions describe cospans interpolating between two
embedded copies of a compact space.
-/

/-! Cone compatible boundary identifications over compact radial bodies. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {P X Y : Type}
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

structure ConeCoordinates {Z : Type} [TopologicalSpace Z]
    (K : Set Z) (o : Z) (c : K × Time → Z) : Prop where
  continuous : Continuous c
  at_zero : ∀ z, c z = o ↔ z.2 = 0
  at_one : ∀ x, c (x, 1) = x.val
  inj : ∀ x y, c x = c y → x.2 ≠ 0 → x = y
  covers : ∀ x, x ≠ o → x ∈ range c

def RadialBody {Z : Type} [TopologicalSpace Z] (K : Set Z) :=
  IsCompact K ∧ ∃ o c, ConeCoordinates K o c

variable {K : Set X} {p : P → X} {o : X} {c : K × Time → X}

abbrev ConeDomain (P : Type) := Unit ⊕ (P × Time)

private def coneMap {Z : Type} {K : Set Z} {p : P → Z}
    (o : Z) (c : K × Time → Z) (f : ∀ x, p x ∈ K) :
    ConeDomain P → Z :=
  Sum.elim (fun _ => o) (fun z => c (⟨p z.1, f z.1⟩, z.2))

namespace ConeCoordinates

variable (a : ConeCoordinates K o c) (f : ∀ x, p x ∈ K)

private abbrev toCone (f : ∀ x, p x ∈ K) (z : P × Time) : K × Time := (⟨p z.1, f z.1⟩, z.2)

omit [CompactSpace P] [T2Space P] [CompactSpace X] [T2Space X] in
lemma continuous_quotient (a : ConeCoordinates K o c) (f : ∀ x, p x ∈ K) (e : Continuous p) :
    Continuous (coneMap o c f) :=
  continuous_const.sumElim (a.continuous.comp (((e.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd))

omit [TopologicalSpace P] [CompactSpace P] [T2Space P] [CompactSpace X] [T2Space X] in
lemma surjective_quotient (a : ConeCoordinates K o c) (f : ∀ x, p x ∈ K) (e : K ⊆ range p) :
    Surjective (coneMap o c f) := by
  intro x
  by_cases n : x = o
  · exact ⟨.inl (), n.symm⟩
  obtain ⟨⟨⟨u, v⟩, t⟩, rfl⟩ := a.covers x n
  obtain ⟨y, rfl⟩ := e v
  exact ⟨.inr (y, t), rfl⟩

omit [TopologicalSpace P] [CompactSpace P] [T2Space P] [CompactSpace X] [T2Space X] in
lemma ker (a : ConeCoordinates K o c) (f : ∀ x, p x ∈ K) (x y : P × Time) :
    c (toCone f x) = c (toCone f y) ↔
    (x.2 = 0 ∧ y.2 = 0) ∨ (p x.1 = p y.1 ∧ x.2 = y.2) := by
  constructor
  · intro d
    by_cases n : x.2 = 0
    · exact .inl ⟨n, (a.at_zero _).mp (d.symm.trans ((a.at_zero _).mpr n))⟩
    have z := a.inj _ _ d n
    exact .inr ⟨congr_arg Subtype.val (congr_arg Prod.fst z), by simpa using congr_arg Prod.snd z⟩
  rintro (⟨u,v⟩|⟨u,v⟩)
  · exact ((a.at_zero _).mpr u).trans ((a.at_zero _).mpr v).symm
  exact congr_arg c (Prod.ext (Subtype.ext u) v)

end ConeCoordinates

omit [T2Space P] [CompactSpace Y] in
lemma RadialBody.cast {p : P → X} {q : P → Y}
    (a : RadialBody (range p)) (b : RadialBody (range q))
    (i : Continuous p) (j : Continuous q) (e : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ t : X ≃ₜ Y, ∀ x, t (p x) = q x := by
  obtain ⟨-, o, c, h⟩ := a
  obtain ⟨-, r, k, w⟩ := b
  have m (x) : p x ∈ range p := ⟨x, rfl⟩
  have n (x) : q x ∈ range q := ⟨x, rfl⟩
  have : ∀ x y, coneMap o c m x = coneMap o c m y ↔ coneMap r k n x = coneMap r k n y := by
    rintro (_|x) (_|y)
    · exact iff_of_true rfl rfl
    · exact eq_comm.trans ((h.at_zero _).trans ((w.at_zero (ConeCoordinates.toCone n y)).symm.trans
            eq_comm))
    · exact (h.at_zero _).trans (w.at_zero (ConeCoordinates.toCone n x)).symm
    exact (h.ker m x y).trans ((or_congr Iff.rfl
      (and_congr (e _ _) Iff.rfl)).trans (w.ker n x y).symm)
  obtain ⟨t, g⟩ :=
    homeomorph_of_same_fibers (h.continuous_quotient m i) (h.surjective_quotient m subset_rfl)
    (w.continuous_quotient n j) (w.surjective_quotient n subset_rfl) this
  exact ⟨t, fun x => by simpa [coneMap, h.at_one, w.at_one] using g (.inr (x, 1))⟩

variable {L R Kt : Type}
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace R] [CompactSpace R] [T2Space R]
 [TopologicalSpace Kt] [CompactSpace Kt] [T2Space Kt]

variable {a : Kt → L} {b : Kt → R}
         {l : L → X} {r : R → X} {l' : L → Y} {r' : R → Y}

omit [TopologicalSpace Kt] [CompactSpace Kt] [T2Space Kt] in
omit [CompactSpace Y] [T2Space L] [T2Space R] in
lemma RadialBody.double (k : RadialBody (range l ∪ range r)) (h : RadialBody (range l' ∪ range r'))
    (m : GluingDiagram a b l r) (n : GluingDiagram a b l' r') :
    ∃ e : X ≃ₜ Y, (∀ x, e (l x) = l' x) ∧ ∀ y, e (r y) = r' y := by
  rw [← Sum.elim_range] at k h
  obtain ⟨e, d⟩ := k.cast h m.cont n.cont (m.ker n)
  exact ⟨e, fun x => d (.inl x), fun y => d (.inr y)⟩

structure InterpolatingCospan (a : Kt → L) (b : Kt → R) (l : L → X) (r : R → X)
    (u : Kt × Time → X) : Prop where
  lower : GluingDiagram a (cylinderInclusion Kt 0) l u
  upper : GluingDiagram b (cylinderInclusion Kt 1) r u
  disjoint : ∀ x y, l x ≠ r y
  radial : RadialBody (range l ∪ range r ∪ range u)

namespace InterpolatingCospan
variable {u : Kt × Time → X} {v : Kt × Time → Y}

omit [CompactSpace Y] [T2Space L] [T2Space R] [T2Space Kt] in
lemma compatible_homeomorph (k : InterpolatingCospan a b l r u)
    (h : InterpolatingCospan a b l' r' v) :
    ∃ e : X ≃ₜ Y, (∀ x, e (l x) = l' x) ∧ (∀ y, e (r y) = r' y) ∧ ∀ p, e (u p) = v p := by
  have m := k.radial
  have n := h.radial
  rw [← Sum.elim_range, ← Sum.elim_range] at m n
  have c :=
    (k.lower.left_inj.continuous.sumElim k.upper.left_inj.continuous).sumElim
      k.lower.right_inj.continuous
  have d :=
    (h.lower.left_inj.continuous.sumElim h.upper.left_inj.continuous).sumElim
      h.lower.right_inj.continuous
  have ker : ∀ x y, Sum.elim (Sum.elim l r) u x = Sum.elim (Sum.elim l r) u y ↔
      Sum.elim (Sum.elim l' r') v x = Sum.elim (Sum.elim l' r') v y := by
    rintro ((p|q)|i) ((s|t)|j)
    · exact k.lower.left_inj.apply_eq_iff.trans h.lower.left_inj.apply_eq_iff.symm
    · exact iff_of_false (k.disjoint p t) (h.disjoint p t)
    · exact k.lower.ker h.lower (.inl p) (.inr j)
    · exact iff_of_false (k.disjoint s q).symm (h.disjoint s q).symm
    · exact k.upper.left_inj.apply_eq_iff.trans h.upper.left_inj.apply_eq_iff.symm
    · exact k.upper.ker h.upper (.inl q) (.inr j)
    · exact k.lower.ker h.lower (.inr i) (.inl s)
    · exact k.upper.ker h.upper (.inr i) (.inl t)
    · exact k.lower.right_inj.apply_eq_iff.trans h.lower.right_inj.apply_eq_iff.symm
  obtain ⟨e, g⟩ := m.cast n c d ker
  exact ⟨e, fun x => g (.inl (.inl x)), fun y => g (.inl (.inr y)), fun p => g (.inr p)⟩

end InterpolatingCospan
variable {L' R' K' H H' : Type}
 [TopologicalSpace L'] [CompactSpace L'] [T2Space L']
 [TopologicalSpace R'] [CompactSpace R'] [T2Space R']
 [TopologicalSpace K'] [CompactSpace K'] [T2Space K']
 [TopologicalSpace H] [CompactSpace H] [T2Space H]
 [TopologicalSpace H'] [CompactSpace H'] [T2Space H']

omit [CompactSpace X] [T2Space X] [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R]
  [TopologicalSpace Kt] [CompactSpace Kt] [T2Space Kt] [CompactSpace L'] [T2Space L']
  [CompactSpace R'] [T2Space R'] [TopologicalSpace K'] [CompactSpace K'] [T2Space K'] in
lemma GluingDiagram.transport {a' : K' → L'} {b' : K' → R'}
    (d : GluingDiagram a b l r)
    (e : L' ≃ₜ L) (f : R' ≃ₜ R) (g : K' ≃ Kt)
    (u : ∀ j, e (a' j) = a (g j)) (v : ∀ j, f (b' j) = b (g j)) :
    GluingDiagram a' b' (l ∘ e) (r ∘ f) := by
  refine ⟨(ContinuousInjection.of_homeomorph e).join d.left_inj,
      (ContinuousInjection.of_homeomorph f).join d.right_inj,
      fun x y => (d.intersection _ _).trans ?_⟩
  constructor
  · rintro ⟨z, h, i⟩
    obtain ⟨w, rfl⟩ := g.surjective z
    exact ⟨w, e.injective ((u w).trans h), f.injective ((v w).trans i)⟩
  rintro ⟨w, rfl, rfl⟩
  exact ⟨_, (u w).symm, (v w).symm⟩

namespace InterpolatingCospan
variable {u : Kt × Time → X}

omit [CompactSpace X] [T2Space X] [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R]
  [CompactSpace Kt] [T2Space Kt] [CompactSpace L'] [T2Space L'] [CompactSpace R'] [T2Space R']
  [CompactSpace K'] [T2Space K'] in
lemma reparametrize {a' : K' → L'} {b' : K' → R'}
    (d : InterpolatingCospan a b l r u)
    (e : L' ≃ₜ L) (f : R' ≃ₜ R) (g : K' ≃ₜ Kt)
    (m : ∀ j, e (a' j) = a (g j)) (v : ∀ j, f (b' j) = b (g j)) :
    InterpolatingCospan a' b' (l ∘ e) (r ∘ f) (u ∘ Prod.map g id) := by
  refine ⟨d.lower.transport e (g.prodCongr (.refl Time)) g.toEquiv m (fun _ => rfl),
    d.upper.transport f (g.prodCongr (.refl Time)) g.toEquiv v (fun _ => rfl),
    fun x y => d.disjoint (e x) (f y), ?_⟩
  convert d.radial using 1
  simp [range_comp, (g.surjective.prodMap (surjective_id)).range_eq]

omit [CompactSpace X] [T2Space X] [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R]
  [CompactSpace Kt] [T2Space Kt] in
lemma swap (d : InterpolatingCospan a b l r u) :
    InterpolatingCospan b a r l (u ∘ Prod.map id unitInterval.symm) := by
  let e := (Homeomorph.refl Kt).prodCongr unitInterval.symmHomeomorph
  refine ⟨d.upper.transport (.refl _) e (Equiv.refl _) (fun _ => rfl) ?_,
    d.lower.transport (.refl _) e (Equiv.refl _) (fun _ => rfl) ?_,
    fun x y => (d.disjoint y x).symm, ?_⟩
  · simp [e, cylinderInclusion]
  · simp [e, cylinderInclusion]
  rw [union_comm (range r), range_comp]
  show RadialBody (_ ∪ u '' range e)
  simpa using d.radial

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace L] [T2Space L]
  [CompactSpace R] [T2Space R] [CompactSpace Kt] [T2Space Kt] in
lemma left {m : L × Time → Y} {n : X → Y}
    (w : GluingDiagram a b l r) (i : ContinuousInjection a)
    (p : PushoutDiagram (cylinderInclusion L 1) l m n)
    (e : RadialBody (range (m ∘ cylinderInclusion L 0) ∪ range (n ∘ r) ∪
          range (m ∘ Prod.map a id))) :
    InterpolatingCospan a b (m ∘ cylinderInclusion L 0) (n ∘ r) (m ∘ Prod.map a id) := by
  refine ⟨?_, ⟨w.right_inj.join p.right_inj, (i.prod (.id _)).join p.left_inj, ?_⟩, ?_, e⟩
  · refine GluingDiagram.comp ⟨cylinderInclusion_continuousInjection _ _, i.prod (.id _),
        ?_⟩ p.left_inj
    intro x ⟨y, s⟩
    simp [cylinderInclusion]
    grind
  · rintro y ⟨k, t⟩
    constructor
    · intro h
      obtain ⟨x, u, v⟩ := (p.intersection _ _).mp h.symm
      obtain ⟨rfl, nr⟩ := Prod.mk.inj u
      refine ⟨k, w.right_inj.inj ?_, ?_⟩
      · rw [w.swap.comm_apply]; exact v
      · exact Prod.ext rfl nr
    · rintro ⟨k, rfl, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [w.swap.comm_apply, ← p.comm_apply, cylinderInclusion]
  intro x y h
  obtain ⟨z, d, -⟩ := (p.intersection _ _).mp h
  exact one_ne_zero (congr_arg Prod.snd d)

end InterpolatingCospan

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Compact bodies presented via coordinates in a normed space and positive radial gauge. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure RadialCoordinates (K : Set X) (i : X → E) (r : E → ℝ) : Prop where
  continuousInjection : ContinuousInjection i
  mem_iff : ∀ v, v ∈ range i ↔ r v ≤ 1
  boundary_iff : ∀ x, x ∈ K ↔ r (i x) = 1
  closed : IsClosed K
  pos : ∀ v, v ≠ 0 → 0 < r v
  homogeneous : ∀ v t, 0 ≤ t → r (t • v) = t * r v

variable {i : X → E} {j : Y → F} {r : E → ℝ} {s : F → ℝ}
  {K : Set X} {L : Set Y}

namespace RadialCoordinates
variable (b : RadialCoordinates K i r)
include b

omit [CompactSpace X] [T2Space X] in
lemma inside (x) : r (i x) ≤ 1 := (b.mem_iff _).mp (mem_range_self x)

omit [CompactSpace X] [T2Space X] in
lemma base : r 0 = 0 := by simpa using b.homogeneous 0 0 le_rfl

omit [T2Space X] in
lemma cone_eq_smul :
    ∃ (c : K × Time → X), Continuous c ∧
      ∀ (z : K × Time), i (c z) = (z.2 : ℝ) • i z.1 := by
  have h (z : K × Time) : (z.2 : ℝ) • i z.1 ∈ range i := by
    rw [b.mem_iff, b.homogeneous _ _ z.2.prop.1, (b.boundary_iff _).mp z.1.prop, mul_one]
    exact z.2.prop.2
  choose c e using h
  refine ⟨c, b.continuousInjection.isClosedEmbedding.isEmbedding.continuous_iff.mpr ?_, e⟩
  simp only [Function.comp_def, e]
  have := b.continuousInjection.continuous
  fun_prop

omit [T2Space X] in
lemma radialBody : RadialBody K := by
  obtain ⟨o, o0⟩ := (b.mem_iff _).mpr (b.base.le.trans zero_le_one)
  obtain ⟨c, h, e⟩ := b.cone_eq_smul
  have u (z : K × Time) : r (i (c z)) = z.2.val := by
    rw [e, b.homogeneous _ _ z.2.prop.1, (b.boundary_iff _).mp z.1.prop, mul_one]
  refine ⟨b.closed.isCompact, o, c, h, fun z => ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a; rw [← Set.Icc.coe_eq_zero, ← u, a, o0, b.base]
    intro d; apply b.continuousInjection.inj; rw [e, d]; simp [o0]
  · intro k
    apply b.continuousInjection.inj
    simp [e]
  · rintro ⟨x, t⟩ ⟨y, s⟩ a n
    have z := u (x, t)
    rw [a, u] at z
    obtain rfl : t = s := Subtype.ext z.symm
    have w : t ≠ 0 := n
    have ee : t.val • i x.val = t.val • i y.val :=
      (e (x, t)).symm.trans (a ▸ e (y, t))
    exact Prod.ext (Subtype.ext (b.continuousInjection.inj
      (smul_right_injective E (unitInterval.coe_ne_zero.mpr w) ee))) rfl
  intro x n
  have ne : i x ≠ 0 := fun d => n (b.continuousInjection.inj (d.trans o0.symm))
  have m := b.pos _ ne
  have d : r ((r (i x))⁻¹ • i x) = 1 := by
    rw [b.homogeneous _ _ (by positivity), inv_mul_cancel₀ m.ne']
  obtain ⟨z, z0⟩ := (b.mem_iff _).mpr d.le
  refine ⟨(⟨z, (b.boundary_iff _).mpr (by rwa [z0])⟩, ⟨_, m.le, b.inside x⟩),
      b.continuousInjection.inj ?_⟩
  rw [e]
  simp [z0, smul_smul, m.ne']

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma prod (a : RadialCoordinates L j s) :
    RadialCoordinates {z : X × Y | z.1 ∈ K ∨ z.2 ∈ L} (Prod.map i j)
      (fun z => max (r z.1) (s z.2)) := by
  refine ⟨b.continuousInjection.prod a.continuousInjection, fun z => ?_, fun z => ?_, ?_,
      fun z h => ?_, fun z t h => ?_⟩
  · simp only [max_le_iff, ← b.mem_iff, ← a.mem_iff]
    rw [Set.range_prodMap]; rfl
  · change _ ∨ _ ↔ max (r (i z.1)) (s (j z.2)) = 1
    rw [b.boundary_iff, a.boundary_iff]; have := b.inside z.1; have := a.inside z.2
    grind
  · exact (b.closed.preimage continuous_fst).union (a.closed.preimage continuous_snd)
  · by_cases w : z.1 = 0
    · exact lt_of_lt_of_le (a.pos _ fun t => h (Prod.ext w t)) (le_max_right _ _)
    · exact lt_of_lt_of_le (b.pos _ w) (le_max_left _ _)
  · simp [b.homogeneous _ _ h, a.homogeneous _ _ h, mul_max_of_nonneg _ _ h]

omit b
omit [T2Space Y] in
lemma radialBody_of_homogeneous (a : ContinuousInjection j) (k : IsClosed L)
    (mem : ∀ v, v ∈ range j ↔ s v ≤ 1)
    (rim : ∀ y, y ∈ L ↔ s (j y) = 1)
    (pos : ∀ v, v ≠ 0 → 0 < s v)
    (rad : ∀ v t, 0 ≤ t → s (t • v) = t * s v) :
    RadialBody L :=
  (show RadialCoordinates L j s from ⟨a, mem, rim, k, pos, rad⟩).radialBody

lemma time :
    RadialCoordinates {t : Time | t = 0 ∨ t = 1} (fun t => 2*t.val-1) abs := by
  refine ⟨⟨by fun_prop, fun x y h => Subtype.ext ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · intro v
    rw [abs_le]
    constructor
    · rintro ⟨t, rfl⟩; exact
        ⟨by have := t.prop.1; linarith, by have := t.prop.2; linarith⟩
    · rintro ⟨u, t⟩
      exact ⟨⟨(v+1)/2, by constructor <;> linarith⟩, by dsimp; ring⟩
  · intro x
    simp only [mem_ofPred_eq, ← Set.Icc.coe_eq_zero, ← Set.Icc.coe_eq_one]
    grind
  · exact (isClosed_singleton (X := Time)).union isClosed_singleton
  · exact fun v h => abs_pos.mpr h
  · simp +contextual [abs_mul, abs_of_nonneg]

end RadialCoordinates

end

end OAI.Geometry.DifferentialTopology.Surgery
