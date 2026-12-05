module

public import OAI.DifferentialTopology.Handles.Cylinders

namespace OAI

@[expose] public section

/-! Compact radial bodies and coning coherent marks on their boundaries. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {P X Y : Type}
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

structure RadialGauge {Z : Type} [TopologicalSpace Z]
    (K : Set Z) (o : Z) (c : K × timeParameter → Z) : Prop where
  continuous : Continuous c
  center_iff : ∀ z, c z = o ↔ z.2 = 0
  endpoint : ∀ x, c (x, 1) = x.val
  injectiveAwayFromCenter : ∀ x y, c x = c y → x.2 ≠ 0 → x = y
  covers : ∀ x, x ≠ o → x ∈ range c

def CompactRadialBody {Z : Type} [TopologicalSpace Z] (K : Set Z) :=
  IsCompact K ∧ ∃ o c, RadialGauge K o c

variable {K : Set X} {p : P → X} {o : X} {c : K × timeParameter → X}

abbrev ConeParameters (P : Type) := Unit ⊕ (P × timeParameter)

def coneDomain {Z : Type} {K : Set Z} {p : P → Z}
    (o : Z) (c : K × timeParameter → Z) (f : ∀ x, p x ∈ K) :
    ConeParameters P → Z :=
  Sum.elim (fun _ => o) (fun z => c (⟨p z.1, f z.1⟩, z.2))

namespace RadialGauge

variable (a : RadialGauge K o c) (f : ∀ x, p x ∈ K)

abbrev radialBoundaryPoint (f : ∀ x, p x ∈ K) (z : P × timeParameter) : K × timeParameter :=
    (⟨p z.1, f z.1⟩, z.2)

omit [CompactSpace P] [T2Space P] [CompactSpace X] [T2Space X] in
lemma continuous_coneMap (a : RadialGauge K o c) (f : ∀ x, p x ∈ K) (e : Continuous p) :
    Continuous (coneDomain o c f) :=
  continuous_const.sumElim (a.continuous.comp (((e.comp continuous_fst).subtype_mk _).prodMk continuous_snd))

omit [TopologicalSpace P] [CompactSpace P] [T2Space P] [CompactSpace X] [T2Space X] in
lemma surjective_coneMap (a : RadialGauge K o c) (f : ∀ x, p x ∈ K) (e : K ⊆ range p) :
    Surjective (coneDomain o c f) := by
  intro x
  by_cases n : x = o
  · exact ⟨.inl (), n.symm⟩
  obtain ⟨⟨⟨u, v⟩, t⟩, rfl⟩ := a.covers x n
  obtain ⟨y, rfl⟩ := e v
  exact ⟨.inr (y, t), rfl⟩

omit [TopologicalSpace P] [CompactSpace P] [T2Space P] [CompactSpace X] [T2Space X] in
lemma ker (a : RadialGauge K o c) (f : ∀ x, p x ∈ K) (x y : P × timeParameter) :
    c (radialBoundaryPoint f x) = c (radialBoundaryPoint f y) ↔
    (x.2 = 0 ∧ y.2 = 0) ∨ (p x.1 = p y.1 ∧ x.2 = y.2) := by
  constructor
  · intro d
    by_cases n : x.2 = 0
    · exact .inl ⟨n, (a.center_iff _).mp (d.symm.trans ((a.center_iff _).mpr n))⟩
    have z := a.injectiveAwayFromCenter _ _ d n
    exact .inr ⟨congr_arg Subtype.val (congr_arg Prod.fst z), by simpa using congr_arg Prod.snd z⟩
  rintro (⟨u, v⟩|⟨u, v⟩)
  · exact ((a.center_iff _).mpr u).trans ((a.center_iff _).mpr v).symm
  exact congr_arg c (Prod.ext (Subtype.ext u) v)

end RadialGauge

omit [T2Space P] [CompactSpace Y] in
lemma CompactRadialBody.cast {p : P → X} {q : P → Y}
    (a : CompactRadialBody (range p)) (b : CompactRadialBody (range q))
    (i : Continuous p) (j : Continuous q) (e : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ t : X ≃ₜ Y, ∀ x, t (p x) = q x := by
  obtain ⟨-, o, c, h⟩ := a
  obtain ⟨-, r, k, w⟩ := b
  have m (x) : p x ∈ range p := ⟨x, rfl⟩
  have n (x) : q x ∈ range q := ⟨x, rfl⟩
  have : ∀ x y, coneDomain o c m x = coneDomain o c m y ↔ coneDomain r k n x = coneDomain r k n y := by
    rintro (_|x) (_|y)
    · exact iff_of_true rfl rfl
    · exact eq_comm.trans ((h.center_iff _).trans ((w.center_iff (RadialGauge.radialBoundaryPoint n y)).symm.trans eq_comm))
    · exact (h.center_iff _).trans (w.center_iff (RadialGauge.radialBoundaryPoint n x)).symm
    exact (h.ker m x y).trans ((or_congr Iff.rfl
      (and_congr (e _ _) Iff.rfl)).trans (w.ker n x y).symm)
  obtain ⟨t, g⟩ := descend_homeomorph (h.continuous_coneMap m i) (h.surjective_coneMap m subset_rfl)
    (w.continuous_coneMap n j) (w.surjective_coneMap n subset_rfl) this
  exact ⟨t, fun x => by simpa [coneDomain, h.endpoint, w.endpoint] using g (.inr (x, 1))⟩

variable {L R Kt : Type}
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace R] [CompactSpace R] [T2Space R]
 [TopologicalSpace Kt] [CompactSpace Kt] [T2Space Kt]

variable {a : Kt → L} {b : Kt → R}
         {l : L → X} {r : R → X} {l' : L → Y} {r' : R → Y}

omit [TopologicalSpace Kt] [CompactSpace Kt] [T2Space Kt] [CompactSpace Y] [T2Space L] [T2Space R]
    in
lemma CompactRadialBody.double (k : CompactRadialBody (range l ∪ range r))
    (h : CompactRadialBody (range l' ∪ range r'))
    (m : GluedEmbeddings a b l r) (n : GluedEmbeddings a b l' r') :
    ∃ e : X ≃ₜ Y, (∀ x, e (l x) = l' x) ∧ ∀ y, e (r y) = r' y := by
  rw [← Sum.elim_range] at k h
  obtain ⟨e, d⟩ := k.cast h m.cont n.cont (m.ker n)
  exact ⟨e, fun x => d (.inl x), fun y => d (.inr y)⟩

/-- Gluing the two boundary pieces to the ends of a cylinder. -/
structure BoundaryGluing (a : Kt → L) (b : Kt → R) (l : L → X) (r : R → X)
    (u : Kt × timeParameter → X) : Prop where
  leftGluing : GluedEmbeddings a (cylinderSlice Kt 0) l u
  rightGluing : GluedEmbeddings b (cylinderSlice Kt 1) r u
  disjointEnds : ∀ x y, l x ≠ r y
  radialBody : CompactRadialBody (range l ∪ range r ∪ range u)

namespace BoundaryGluing
variable {u : Kt × timeParameter → X} {v : Kt × timeParameter → Y}

omit [CompactSpace Y] [T2Space L] [T2Space R] [T2Space Kt] in
lemma compare (k : BoundaryGluing a b l r u) (h : BoundaryGluing a b l' r' v) :
    ∃ e : X ≃ₜ Y, (∀ x, e (l x) = l' x) ∧ (∀ y, e (r y) = r' y) ∧ ∀ p, e (u p) = v p := by
  have m := k.radialBody
  have n := h.radialBody
  rw [← Sum.elim_range,← Sum.elim_range] at m n
  have c := (k.leftGluing.leftInjection.continuous.sumElim k.rightGluing.leftInjection.continuous).sumElim k.leftGluing.rightInjection.continuous
  have d := (h.leftGluing.leftInjection.continuous.sumElim h.rightGluing.leftInjection.continuous).sumElim h.leftGluing.rightInjection.continuous
  have ker : ∀ x y, Sum.elim (Sum.elim l r) u x = Sum.elim (Sum.elim l r) u y ↔
      Sum.elim (Sum.elim l' r') v x = Sum.elim (Sum.elim l' r') v y := by
    rintro ((p|q)|i) ((s|t)|j)
    · exact k.leftGluing.leftInjection.mem.trans h.leftGluing.leftInjection.mem.symm
    · exact iff_of_false (k.disjointEnds p t) (h.disjointEnds p t)
    · exact k.leftGluing.ker h.leftGluing (.inl p) (.inr j)
    · exact iff_of_false (k.disjointEnds s q).symm (h.disjointEnds s q).symm
    · exact k.rightGluing.leftInjection.mem.trans h.rightGluing.leftInjection.mem.symm
    · exact k.rightGluing.ker h.rightGluing (.inl q) (.inr j)
    · exact k.leftGluing.ker h.leftGluing (.inr i) (.inl s)
    · exact k.rightGluing.ker h.rightGluing (.inr i) (.inl t)
    · exact k.leftGluing.rightInjection.mem.trans h.leftGluing.rightInjection.mem.symm
  obtain ⟨e, g⟩ := m.cast n c d ker
  exact ⟨e, fun x => g (.inl (.inl x)), fun y => g (.inl (.inr y)), fun p => g (.inr p)⟩

end BoundaryGluing
variable {L' R' K' H H' : Type}
 [TopologicalSpace L'] [CompactSpace L'] [T2Space L']
 [TopologicalSpace R'] [CompactSpace R'] [T2Space R']
 [TopologicalSpace K'] [CompactSpace K'] [T2Space K']
 [TopologicalSpace H] [CompactSpace H] [T2Space H]
 [TopologicalSpace H'] [CompactSpace H'] [T2Space H']

omit [CompactSpace X] [T2Space X] [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R]
    [TopologicalSpace Kt] [CompactSpace Kt] [T2Space Kt] [CompactSpace L'] [T2Space L']
    [CompactSpace R'] [T2Space R'] [TopologicalSpace K'] [CompactSpace K'] [T2Space K'] in
lemma GluedEmbeddings.iso {a' : K' → L'} {b' : K' → R'}
    (d : GluedEmbeddings a b l r)
    (e : L' ≃ₜ L) (f : R' ≃ₜ R) (g : K' ≃ Kt)
    (u : ∀ j, e (a' j) = a (g j)) (v : ∀ j, f (b' j) = b (g j)) :
    GluedEmbeddings a' b' (l ∘ e) (r ∘ f) := by
  refine ⟨(ContinuousInjection.of_homeomorph e).join d.leftInjection, (ContinuousInjection.of_homeomorph f).join d.rightInjection, fun x y => (d.intersection _ _).trans ?_⟩
  constructor
  · rintro ⟨z, h, i⟩
    obtain ⟨w, rfl⟩ := g.surjective z
    exact ⟨w, e.injective ((u w).trans h), f.injective ((v w).trans i)⟩
  rintro ⟨w, rfl, rfl⟩
  exact ⟨_, (u w).symm, (v w).symm⟩

namespace BoundaryGluing
variable {u : Kt × timeParameter → X}

omit [CompactSpace X] [T2Space X] [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R]
    [CompactSpace Kt] [T2Space Kt] [CompactSpace L'] [T2Space L'] [CompactSpace R'] [T2Space R']
    [CompactSpace K'] [T2Space K'] in
lemma iso {a' : K' → L'} {b' : K' → R'}
    (d : BoundaryGluing a b l r u)
    (e : L' ≃ₜ L) (f : R' ≃ₜ R) (g : K' ≃ₜ Kt)
    (m : ∀ j, e (a' j) = a (g j)) (v : ∀ j, f (b' j) = b (g j)) :
    BoundaryGluing a' b' (l ∘ e) (r ∘ f) (u ∘ Prod.map g id) := by
  refine ⟨d.leftGluing.iso e (g.prodCongr (.refl timeParameter)) g.toEquiv m (fun _ => rfl),
    d.rightGluing.iso f (g.prodCongr (.refl timeParameter)) g.toEquiv v (fun _ => rfl),
    fun x y => d.disjointEnds (e x) (f y),?_⟩
  convert d.radialBody using 1
  simp [range_comp, (g.surjective.prodMap (surjective_id)).range_eq]

omit [CompactSpace X] [T2Space X] [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R]
    [CompactSpace Kt] [T2Space Kt] in
lemma swap (d : BoundaryGluing a b l r u) :
    BoundaryGluing b a r l (u ∘ Prod.map id unitInterval.symm) := by
  let e := (Homeomorph.refl Kt).prodCongr unitInterval.symmHomeomorph
  refine ⟨d.rightGluing.iso (.refl _) e (Equiv.refl _) (fun _ => rfl) ?_,
    d.leftGluing.iso (.refl _) e (Equiv.refl _) (fun _ => rfl) ?_,
    fun x y => (d.disjointEnds y x).symm,?_⟩
  · simp [e, cylinderSlice]
  · simp [e, cylinderSlice]
  rw [union_comm (range r), range_comp]
  show CompactRadialBody (_ ∪ u '' range e)
  simpa using d.radialBody

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace L] [T2Space L]
    [CompactSpace R] [T2Space R] [CompactSpace Kt] [T2Space Kt] in
lemma left {m : L × timeParameter → Y} {n : X → Y}
    (w : GluedEmbeddings a b l r) (i : ContinuousInjection a)
    (p : CompactPushout (cylinderSlice L 1) l m n)
    (e : CompactRadialBody (range (m ∘ cylinderSlice L 0) ∪ range (n ∘ r) ∪ range (m ∘ Prod.map a id))) :
    BoundaryGluing a b (m ∘ cylinderSlice L 0) (n ∘ r) (m ∘ Prod.map a id) := by
  refine ⟨?_, ⟨w.rightInjection.join p.rightInjection, (i.prod (.identity _)).join p.leftInjection,?_⟩, ?_, e⟩
  · refine GluedEmbeddings.comp ⟨cylinderSlice_continuousInjection _ _, i.prod (.identity _),?_⟩ p.leftInjection
    intro x ⟨y, s⟩
    simp [cylinderSlice]
    grind
  · rintro y ⟨k, t⟩
    constructor
    · intro h
      obtain ⟨x, u, v⟩ := (p.intersection _ _).mp h.symm
      obtain ⟨rfl, nr⟩ := Prod.mk.inj u
      refine ⟨k, w.rightInjection.injective ?_,?_⟩
      · rw [w.swap.eqn]; exact v
      · exact Prod.ext rfl nr
    · rintro ⟨k, rfl, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [w.swap.eqn,← p.eqn, cylinderSlice]
  intro x y h
  obtain ⟨z, d,-⟩ := (p.intersection _ _).mp h
  exact one_ne_zero (congr_arg Prod.snd d)

end BoundaryGluing
end DifferentialTopology.Handles

end

end

end OAI
