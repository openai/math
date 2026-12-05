module

public import OAI.DifferentialTopology.Handles.VariableCylinders

namespace OAI

@[expose] public section

/-! A site in a compact overlap. If the site plug can be given column
coordinates (perhaps several columns, via a parameter product), the
augmented trace gives a cylinder matching even an induced marking
between the ends. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y W U V P Q L : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]

structure SurgerySite (l : P → U) (x : X → W) (n : U → W) : Prop where
  blockInjection : ContinuousInjection n
  exteriorInjection : ContinuousInjection x
  cover : JointlySurjective x n
  boundaryInjection : ContinuousInjection l
  intersection : ∀ u, n u ∈ range x ↔ u ∈ range l

omit [T2Space X] [CompactSpace Y] [CompactSpace P] [T2Space P] in
lemma ContinuousInjection.factor {x : X → Y} {p : P → Y} (a : ContinuousInjection p)
    (q : ContinuousInjection x)
    (e : ∀ z, p z ∈ range x) :
    ∃ c : P → X, ContinuousInjection c ∧ ∀ z, x (c z) = p z := by
  choose c f using e
  rw [← show x ∘ c = p from funext f] at a
  exact ⟨c, ⟨q.isClosedEmbedding.isEmbedding.continuous_iff.mpr a.continuous,
    fun i j h => a.injective (congr_arg x h)⟩, f⟩

variable {x : X → W} {y : Y → W} {n : U → W} {l : P → U}

omit [CompactSpace U] [T2Space U] [T2Space X] [CompactSpace W] [CompactSpace P] [T2Space P] in
lemma SurgerySite.push (a : SurgerySite l x n) : ∃ k, CompactPushout k l x n := by
  obtain ⟨k, p, e⟩ :=
    (a.boundaryInjection.join a.blockInjection).factor a.exteriorInjection fun z => (a.intersection _).mpr ⟨z, rfl⟩
  refine ⟨k, ⟨a.exteriorInjection, a.blockInjection,?_⟩, p, a.boundaryInjection, a.cover⟩
  intro z u
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := (a.intersection _).mp ⟨z, h⟩
    exact ⟨j, a.exteriorInjection.injective ((e _).trans h.symm), rfl⟩
  · rintro ⟨j, rfl, rfl⟩; exact e _

omit [CompactSpace X] [T2Space X] [CompactSpace W] [T2Space W] [CompactSpace U] [T2Space U]
    [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q] in
lemma SurgerySite.iso (a : SurgerySite l x n) (e : Q ≃ₜ P) : SurgerySite (l ∘ e) x n := by
  refine ⟨a.blockInjection, a.exteriorInjection, a.cover, a.boundaryInjection.comp (.of_homeomorph _),?_⟩
  rw [range_comp, e.surjective.range_eq, image_univ]; exact a.intersection

variable {r : P → U}

/-- Criterion for matching ends. -/
structure AgreesOnPieces (x : X → W) (y : Y → W) (n : U → W)
    (l r : P → U) (e : X ≃ₜ Y) : Prop where
  exterior : ∀ z w, x z = y w → e z = w
  interior : ∀ z i, x z = n (l i) → y (e z) = n (r i)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W]
    [CompactSpace U] [T2Space U] [CompactSpace P] [T2Space P] in
lemma AgreesOnPieces.eq {e f : X ≃ₜ Y} (a : AgreesOnPieces x y n l r e)
    (b : AgreesOnPieces x y n l r f)
    (h : SurgerySite l x n) (p : ContinuousInjection y) (c : JointlySurjective y n) :
    e = f := by
  ext z
  rcases c (x z) with ⟨w, t⟩|⟨s, t⟩
  · rw [a.exterior _ _ t.symm, b.exterior _ _ t.symm]
  obtain ⟨i, rfl⟩ := (h.intersection _).mp ⟨z, t.symm⟩
  exact p.injective ((a.interior _ _ t.symm).trans (b.interior _ _ t.symm).symm)

omit [T2Space U] [CompactSpace P] [T2Space P] in
lemma SurgerySite.column {f : U → P × ℝ} {h : P → ℝ}
    (a : SurgerySite l x n) (b : SurgerySite r y n)
    (c : VariableCylinder l r f h) :
    ∃ e, AgreesOnPieces x y n l r e ∧ (a.exteriorInjection.trace b.exteriorInjection).withCylinder = (homeomorphTrace e).withCylinder := by
  obtain ⟨p, hp⟩ := a.push
  let g := Prod.map p id ∘ f
  obtain ⟨w, s, i, j⟩ := hp.into (p := fun z => (z, (0 : ℝ))) (q := g) (by
    refine ⟨(ContinuousInjection.identity _).carry _, c.continuousInjection.join (hp.leftInterface.prod (.identity _)),?_⟩
    intro z u
    constructor
    · intro d
      let v := (f u).1
      have w : f (l v) = f u := by rw [c.bottom]; exact Prod.ext rfl (Prod.mk.inj d).2
      exact ⟨v, (congr_arg Prod.fst d).symm, c.continuousInjection.injective w⟩
    rintro ⟨v, rfl, rfl⟩; simp [g, c.bottom])
  choose t t1 t2 using fun z : X => show ∃ t0 : ℝ,
      (∀ u, (z, u) ∈ range w ↔ u ∈ Icc 0 t0) ∧
      (∀ u, (z, u) ∈ range (w ∘ y) ↔ u = t0) from by
    by_cases d : z ∈ range p
    · obtain ⟨v, rfl⟩ := d
      have lift : ∀ m : W, ∀ u, w m = (p v, u) →
          ∃ o, n o = m ∧ f o = (v, u) := by
        intro m u e
        rcases a.cover m with ⟨k, rfl⟩|⟨o, rfl⟩
        · rw [i] at e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact ⟨l v, (hp.eqn v).symm, c.bottom v⟩
        rw [j] at e
        exact ⟨o, rfl, Prod.ext (hp.leftInterface.injective (congr_arg Prod.fst e)) (congr_arg (Prod.snd (α := X)) e)⟩
      refine ⟨h v, fun u => ?_, fun u => ?_⟩
      · rw [← c.range_iff]
        constructor
        · rintro ⟨m, e⟩
          obtain ⟨o,-, q⟩ := lift m u e
          exact ⟨o, q⟩
        · rintro ⟨o, q⟩
          exact ⟨n o, by simp [j, g, q]⟩
      constructor
      · rintro ⟨m, e⟩
        obtain ⟨o, l, q⟩ := lift (y m) u e
        obtain ⟨v, rfl⟩ := (b.intersection _).mp ⟨m, l.symm⟩
        rw [c.top] at q
        rw [← (Prod.mk.inj q).1,← (Prod.mk.inj q).2]
      · rintro rfl
        obtain ⟨m, k⟩ := (b.intersection _).mpr ⟨v, rfl⟩
        exact ⟨m, by simp [k, j, g, c.top]⟩
    have k (m u) (e : w m = (z, u)) : u = 0 ∧ m ∉ range n := by
      have f : m ∉ range n := by
        rintro ⟨v, rfl⟩
        rw [j] at e
        exact d ⟨_, congr_arg Prod.fst e⟩
      obtain ⟨v, rfl⟩ := (a.cover m).resolve_right f
      exact ⟨(congr_arg Prod.snd ((i v).symm.trans e)).symm, f⟩
    refine ⟨0,?_,?_⟩
    · intro u
      rw [Icc_self, mem_singleton_iff]
      exact ⟨by rintro ⟨m, e⟩; exact (k m u e).1,
        by rintro rfl; exact ⟨_, i z⟩⟩
    intro u
    refine ⟨by rintro ⟨m, e⟩; exact (k _ _ e).1,?_⟩
    rintro rfl
    obtain ⟨v, e⟩ := (b.cover _).resolve_right (k _ _ (i z)).2
    exact ⟨v, by simp [e, i]⟩
  have u (v : Y) : (w (y v)).2 = t (w (y v)).1 := (t2 _ _).mp ⟨v, rfl⟩
  have k : ContinuousInjection (fun v => (w (y v)).1) :=
    ⟨(b.exteriorInjection.join s).continuous.fst, fun z v e => (b.exteriorInjection.join s).injective (Prod.ext e
      ((u z).trans ((congr_arg t e).trans (u v).symm)))⟩
  obtain ⟨e, l⟩ := k.exists_homeomorph (by
    intro z
    obtain ⟨v, d⟩ := (t2 z (t z)).mpr rfl
    exact ⟨v, congr_arg Prod.fst d⟩)
  have t' (z) : w (y (e.symm z)) = (z, t z) := by
    have q : (w (y (e.symm z))).1 = z := (congrFun l _).symm.trans (e.apply_symm_apply z)
    exact Prod.ext q ((u _).trans (congr_arg t q))
  refine ⟨e.symm, ⟨fun z v d => e.symm_apply_eq.mpr ?_, fun z v d => ?_⟩,?_⟩
  · simp [l,← d, i]
  · have z0 : z = p v := a.exteriorInjection.injective (d.trans (hp.eqn _).symm)
    obtain ⟨v', d⟩ := (b.intersection _).mpr ⟨v, rfl⟩
    have u0 : e v' = p v := by simp [l, d, j, g, c.top]
    rw [z0,← u0, e.symm_apply_apply, d]
  have col : VariableCylinder x (y ∘ e.symm) w t := ⟨s, t1, i, t'⟩
  have q := congr_arg (· •• homeomorphTrace e.symm)
    (col.trace a.exteriorInjection ((ContinuousInjection.of_homeomorph e.symm).join b.exteriorInjection))
  simp [Trace.withCylinder, trace_assoc, homeomorphTrace_right] at q
  rw [← show _ = (homeomorphTrace e.symm).withCylinder from q]
  congr 1
  apply trace_congr <;> simp

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W]
    [CompactSpace U] [T2Space U] [CompactSpace P] [T2Space P] in
lemma exterior_aux {e : X ≃ₜ Y}
    (a : SurgerySite l x n) (_ : SurgerySite r y n)
    (d : ∀ z w, x z = y w → e z = w)
    {z : X} (h : x z ∈ range n) :
    y (e z) ∈ range n := by
  rcases a.cover (y (e z)) with ⟨t, k⟩|w
  · rw [e.injective (d _ _ k)] at k; rwa [← k]
  exact w

omit [CompactSpace U] [T2Space U] [T2Space X] [CompactSpace W] in
lemma SurgerySite.exterior {e : X ≃ₜ Y}
    (a : SurgerySite l x n) (b : SurgerySite r y n)
    (d : ∀ z w, x z = y w → e z = w) :
    ∃ q : P ≃ₜ P, AgreesOnPieces x y n l (r ∘ q) e ∧
      (∀ i u, l i = r u → q i = u) := by
  obtain ⟨p, h⟩ := a.push
  obtain ⟨s, k⟩ := b.push
  have inl (v) : e (p v) ∈ range s := by
    obtain ⟨m, t⟩ := exterior_aux a b d ⟨_, (h.eqn v).symm⟩
    obtain ⟨w, q,-⟩ := (k.intersection _ _).mp t.symm
    exact ⟨w, q⟩
  have inr (w) : e.symm (s w) ∈ range p := by
    obtain ⟨m, t⟩ := exterior_aux b a
      (fun z t l => e.symm_apply_eq.mpr (d t z l.symm).symm) ⟨_, (k.eqn w).symm⟩
    obtain ⟨v, q,-⟩ := (h.intersection _ _).mp t.symm
    exact ⟨v, q⟩
  obtain ⟨q, f, g⟩ := (h.leftInterface.join (.of_homeomorph e)).factor k.leftInterface inl
  obtain ⟨q, rfl⟩ := f.exists_homeomorph (fun w => by
    obtain ⟨v, t⟩ := inr w
    exact ⟨v, k.leftInterface.injective ((g v).trans (e.eq_symm_apply.mp t))⟩)
  have u (z i) (r : x z = n (l i)) : e z = s (q i) := by
    replace r := h.leftInjection.injective (r.trans (h.eqn i).symm)
    subst z
    exact (g i).symm
  refine ⟨q, ⟨d, fun z i r => (by rw [u z i r, k.eqn]; rfl)⟩, fun i w z => ?_⟩
  exact k.leftInterface.injective ((g _).trans (d _ _ (by rw [h.eqn, k.eqn, z])))

end DifferentialTopology.Handles

end

end

end OAI
