module

public import OAI.NumberTheory.Langlands.RingFacts

/-!
Fiberwise semilinear projective basis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Matrix Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

structure Mirror (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] where
  i : G →* Gp p
  continuous : Continuous i
  isOpen : IsOpenMap i

namespace Mirror

variable (r : Mirror p G) {I : Type} [Fintype I] [DecidableEq I]

def op (g : G) : BdR p →+* BdR p :=
  MulSemiringAction.toRingHom _ _ (r.i g)

abbrev Sq (p : ℕ) [Fact p.Prime] (I : Type) := Matrix I I (BdR p)

def Calm (R : G → Sq p I) (Y : Sq p I) : Prop :=
  ∀ᶠ g in 𝓝 1, R g * Y.map (r.op g) = Y

def Clear (R : G → Sq p I) : Prop :=
  ∃ Y, IsUnit Y ∧ r.Calm R Y

def Steady (R : G → Sq p I) (A : Sq p I) : Prop :=
  ∀ᶠ g in 𝓝 1, R g * A.map (r.op g) = A * R g

variable [PeriodRingFacts]

lemma smooth (x : BdR p) :
    (∀ᶠ g in 𝓝 1, r.op g x = x) ↔ ∃ a : QpBar p, algebraMap _ _ a = x := by
  constructor
  · intro h
    apply BdR.smooth
    have h' := r.isOpen.nhds_le 1
    rw [map_one] at h'
    exact h' h
  · rintro ⟨a, rfl⟩
    filter_upwards [r.continuous.tendsto 1 ((stabilizer_isOpen_of_isIntegral
      (K := ℚ_[p]) a).mem_nhds (by rw [map_one]; exact one_smul _ _))] with g hg
    change (r.i g) • a = a at hg
    change (r.i g) • algebraMap _ (BdR p) a = _
    rw [BdR.smul_bar, hg]

open Polynomial

variable {r} {R : G → Sq p I}

private lemma descended (hR : ∀ g, IsUnit (R g)) {A} (h : r.Steady R A) :
    ∃ P : (QpBar p)[X], P.map (algebraMap _ _) = A.charpoly := by
  refine (lifts_iff_coeff_lifts _).mpr fun n => (r.smooth _).mp ?_
  filter_upwards [h] with g hg
  rw [← coeff_map, ← charpoly_map]
  have := charpoly_units_conj (hR g).unit (A.map (r.op g))
  rw [IsUnit.unit_spec, hg, mul_assoc, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp (hR g)),
    mul_one] at this
  rw [← this]

omit [PeriodRingFacts] [DecidableEq I] in
lemma Steady.mul {A B} (h : r.Steady R A) (h' : r.Steady R B) : r.Steady R (A * B) := by
  filter_upwards [h, h'] with g hg hg'
  rw [Matrix.map_mul, ← mul_assoc, hg, mul_assoc, hg', mul_assoc]

private lemma Steady.sub_scalar {A} (h : r.Steady R A) (x : QpBar p) :
    r.Steady R (A - algebraMap _ (BdR p) x • 1) := by
  filter_upwards [h, (r.smooth (algebraMap _ (BdR p) x)).mpr ⟨x, rfl⟩] with g hg hx
  rw [Matrix.map_sub, Matrix.map_smul' _ _ _ (map_mul _), hx,
    Matrix.map_one _ (map_zero _) (map_one _), mul_sub, hg, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  exact map_sub _

/-- A minimal nonzero smooth corner is one-dimensional: an elementary
Artin-Wedderburn argument. -/
private lemma minimal_aux {M : Sq p I} (hR : ∀ g, IsUnit (R g)) (hm : r.Steady R M) (ne : M ≠ 0)
    (minim : ∀ A : Sq p I, r.Steady R A → A ≠ 0 →
      Module.finrank (BdR p) M.toLin'.range ≤ Module.finrank (BdR p) A.toLin'.range)
    (A : Sq p I) (h : r.Steady R A) :
    ∃ x : BdR p, M * A * M = x • M := by
  by_contra hn
  have step (c : QpBar p) :
      ((M * A - algebraMap _ (BdR p) c • 1) * M).toLin'.range = M.toLin'.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [show ∀ x : BdR p, (M * A - x • 1) * M = M * (A * M - x • 1) from
        fun x => by rw [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
          mul_assoc, mul_one, one_mul]]
      rw [Matrix.toLin'_mul]
      exact LinearMap.range_comp_le_range _ _
    · refine minim _ (((hm.mul h).sub_scalar _).mul hm) ?_
      rw [sub_mul, smul_mul_assoc, one_mul]
      exact sub_ne_zero.mpr (fun he => hn ⟨_, he⟩)
  obtain ⟨P, hP⟩ := descended hR (hm.mul h)
  have pm : P.Monic := monic_map_iff.mp (hP.symm ▸ charpoly_monic _)
  have same : ((aeval (M * A)) (M * A).charpoly * M).toLin'.range = M.toLin'.range := by
    rw [← hP, (IsAlgClosed.splits P).eq_prod_roots_of_monic pm]
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | @cons c _ ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
        map_X, map_C, _root_.map_mul (aeval (M * A)), _root_.map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one,
        mul_assoc, Matrix.toLin'_mul, LinearMap.range_comp, ih, ← LinearMap.range_comp,
        ← Matrix.toLin'_mul]
      exact step c
  rw [Matrix.aeval_self_charpoly, zero_mul, map_zero, LinearMap.range_zero] at same
  exact ne (Matrix.toLin'.injective ((LinearMap.range_eq_bot.mp same.symm).trans
    (map_zero Matrix.toLin').symm))

variable [Nonempty I]

omit [PeriodRingFacts] [Nonempty I] in
private lemma reach {v : I → BdR p} (hv : v ≠ 0) (w : I → BdR p) :
    ∃ A : Sq p I, A *ᵥ v = w := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra!; exact hv (funext ‹_›)
  exact ⟨vecMulVec w (Pi.single i (v i)⁻¹), by simp [vecMulVec_mulVec, hi]⟩

private lemma axis (hR : ∀ g, IsUnit (R g)) (hs : Submodule.span (BdR p) {A | r.Steady R A} = ⊤) :
    ∃ v : I → BdR p, v ≠ 0 ∧ ∀ᶠ g in 𝓝 1, ∃ x : BdR p, R g *ᵥ (r.op g ∘ v) = x • v := by
  let s : Set (Sq p I) := {A | r.Steady R A ∧ A ≠ 0}
  have hs0 : s.Nonempty := by
    refine ⟨1, Filter.Eventually.of_forall (fun g => ?_), one_ne_zero⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]
  let d (A : Sq p I) := Module.finrank (BdR p) A.toLin'.range
  obtain ⟨M, ⟨hm, ne⟩, minim⟩ := (measure d).wf.has_min s hs0
  have corner (A : Sq p I) : ∃ x : BdR p, M * A * M = x • M := by
    have ha : A ∈ Submodule.span (BdR p) {B | r.Steady R B} := by rw [hs]; trivial
    induction ha using Submodule.span_induction with
    | mem => exact minimal_aux hR hm ne (fun B h n => Nat.le_of_not_gt (minim B ⟨h, n⟩)) _ ‹_›
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := jh
      exact ⟨x + y, by rw [mul_add, add_mul, hx, hy, add_smul]⟩
    | smul c _ _ ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨c * x, by rw [mul_smul_comm, smul_mul_assoc, hx, mul_smul]⟩
  obtain ⟨v, hv⟩ : ∃ v, M *ᵥ v ≠ 0 := by
    by_contra! h
    apply ne
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact LinearMap.ext h
  refine ⟨_, hv, ?_⟩
  filter_upwards [hm] with g hg
  obtain ⟨A, ha⟩ := reach hv (R g *ᵥ (r.op g ∘ v))
  obtain ⟨x, hx⟩ := corner A
  refine ⟨x, ?_⟩
  rw [show r.op g ∘ (M *ᵥ v) = _ from funext ((r.op g).map_mulVec _ _),
    mulVec_mulVec, hg, ← mulVec_mulVec, ← ha, mulVec_mulVec, mulVec_mulVec, hx, smul_mulVec]

omit [Nonempty I] [PeriodRingFacts] in
lemma columns {s : Set (I → BdR p)} (h : ⊤ ≤ Submodule.span (BdR p) s) :
    ∃ Y : Sq p I, IsUnit Y ∧ ∀ i, Y.col i ∈ s := by
  let b := Module.Basis.ofSpan h
  let c := b.reindex (b.indexEquiv (Pi.basisFun _ _))
  refine ⟨Matrix.of (fun i j => c j i),
    Matrix.linearIndependent_cols_iff_isUnit.mp c.linearIndependent,
    fun i => ?_⟩
  apply Module.Basis.ofSpan_subset h
  change c i ∈ Set.range b
  rw [Module.Basis.reindex_apply]
  exact Set.mem_range_self _

/-- If smooth endomorphisms span, there is a basis smooth up to scalars. -/
lemma projective (hR : ∀ g, IsUnit (R g)) (hs : Submodule.span (BdR p) {A | r.Steady R A} = ⊤) :
    ∃ Y : Sq p I, IsUnit Y ∧ ∀ᶠ g in 𝓝 1, ∃ x : BdR p, R g * Y.map (r.op g) = x • Y := by
  obtain ⟨v, hv, h⟩ := axis hR hs
  let s := (· *ᵥ v) '' {A | r.Steady R A}
  have ht : ⊤ ≤ Submodule.span (BdR p) s := by
    intro w hw
    clear hw
    obtain ⟨A, rfl⟩ := reach hv w
    have ha : A ∈ Submodule.span (BdR p) {B | r.Steady R B} := by rw [hs]; trivial
    induction ha using Submodule.span_induction with
    | mem => exact Submodule.subset_span ⟨_, ‹_›, rfl⟩
    | zero => simp
    | add _ _ _ _ ih jh => rw [add_mulVec]; exact Submodule.add_mem _ ih jh
    | smul _ _ _ ih => rw [smul_mulVec]; exact Submodule.smul_mem _ _ ih
  obtain ⟨Y, hu, hy⟩ := columns ht
  have hyy (i) : ∃ A, r.Steady R A ∧ A *ᵥ v = Y.col i := hy i
  choose A ha hb using hyy
  refine ⟨Y, hu, ?_⟩
  filter_upwards [h, eventually_all.mpr ha] with g hg hall
  obtain ⟨x, hx⟩ := hg
  refine ⟨x, ?_⟩
  ext i j
  change (R g *ᵥ (r.op g ∘ Y.col j)) i = (x • Y.col j) i
  rw [← hb, show r.op g ∘ (A j *ᵥ v) = _ from funext ((r.op g).map_mulVec _ _),
    mulVec_mulVec, hall, ← mulVec_mulVec, hx, mulVec_smul]

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.GCC
