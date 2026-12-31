module

public import OAI.NumberTheory.Langlands.AG.PlotPerfect
public import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import OAI.NumberTheory.Langlands.AG.Dense

/-!
# A closed graph on overlaps with a thin patch
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}


namespace ThinPatch

abbrev Param (X : Space k) := Parameter (GD.discrete X)

/-- Thin-overlap condition. -/
def Thin (t : Param X) (f : U ⟶ X) : Prop :=
  ∀ ⦃A B⦄ (φ : A ⟶ B) (u v : U A), f.app u = f.app v →
    (∀ a, (∀ n : ℕ, (t.val (f.app u)) ^ n ∣ a) → φ.hom a = 0) →
    U.map φ u = U.map φ v

/-- Isomorphism on the parameter open. -/
def IsoUnit (t : Param X) (p : Y ⟶ X) : Prop :=
  ∀ ⦃A⦄ (x : X A), IsUnit (t.val x) → ∃! y, p.app y = x

def locus (t : Param X) : Set X.Pt := t.sec.zeroSetᶜ


private lemma res (q : PrimeSpectrum A) (a : A) : (toResidue q) a = 0 ↔ a ∈ q.asIdeal := by
  exact (show a ∈ (primeMap (toResidue q) ⊥).asIdeal ↔ _ by rw [primeMap_toResidue])

lemma point_locus (t : Param X) (x : X A) (q : PrimeSpectrum A) :
    point x q ∈ locus t ↔ t.val x ∉ q.asIdeal := by
  rw [← point_toResidue, locus, mem_compl_iff]
  rw [t.sec.zeroSet_field]
  change t.val _ ≠ 0 ↔ _
  rw [← t.map, ne_eq, res]

open PrimeSpectrum in
private lemma glue_closed {R : Type} [CommRing R] (t : R) (s : Set (PrimeSpectrum R))
    (hs : IsClosed s)
    (h : ∀ q : PrimeSpectrum R, t ∉ q.asIdeal → (∀ a, (∀ n : ℕ, t ^ n ∣ a) → a ∈ q.asIdeal) → q ∈ s) :
    IsClosed ({q | t ∉ q.asIdeal} ∪ s) := by
  let D : Set (PrimeSpectrum R) := {q | t ∉ q.asIdeal}
  apply isClosed_of_closure_subset
  rw [closure_union, hs.closure_eq]
  apply union_subset _ subset_union_right
  intro q hq
  by_cases tq : t ∈ q.asIdeal
  swap; · exact Or.inl tq
  right
  rw [← hs.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure]
  rw [mem_zeroLocus]
  intro a ha
  let I : Ideal R := ⨅ n : ℕ, Ideal.span {t ^ n}
  have m : t * a ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal]
    intro r hr
    by_cases d : t ∈ r.asIdeal
    · exact Ideal.mul_mem_right _ _ d
    apply Ideal.mul_mem_left
    apply (mem_vanishingIdeal _ _).mp ha
    refine h r d fun b hb => (mem_zeroLocus _ _).mp hr ?_
    exact Ideal.mem_iInf.mpr fun n => Ideal.mem_span_singleton.mpr (hb n)
  obtain ⟨n, hn⟩ := m
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_iInf.mp hn (n+1))
  let b := a ^ n - t * c
  have e' : t ^ n * b = 0 := by
    unfold b
    rw [mul_sub, ← mul_pow, e, pow_succ, mul_assoc, sub_self]
  have hb : b ∈ vanishingIdeal D := by
    rw [mem_vanishingIdeal]
    intro r hr
    exact (r.isPrime.mem_or_mem (show t ^ n * b ∈ r.asIdeal by rw [e']; exact Ideal.zero_mem _)).resolve_left
      (fun d => hr (r.isPrime.mem_of_pow_mem n d))
  rw [← zeroLocus_vanishingIdeal_eq_closure, mem_zeroLocus] at hq
  apply q.isPrime.mem_of_pow_mem n
  rw [← sub_add_cancel (a ^ n) (t * c)]
  exact q.asIdeal.add_mem (hq hb) (Ideal.mul_mem_right _ _ tq)

variable (t : Param X) (f : U ⟶ X) (p : Y ⟶ U)

abbrev Source := pb (p ≫ f) f
abbrev Ambient := pb (p ≫ f) (p ≫ f)

def focus : Ambient f p ⟶ Source f p where
  app z := ⟨⟨z.1.1, p.app z.1.2⟩, z.2⟩
  naturality _ _ := Subtype.ext (Prod.ext rfl (p.naturality ..))

lemma focus_pb : IsPullback (pb.snd _ _) (focus f p) p (pb.snd _ _) := by
  apply isPullback_of_app
  · ext; rfl
  · intro _ _ _ e d
    exact Subtype.ext (Prod.ext (congrArg (·.1.1) d) e)
  · rintro A y ⟨⟨z, u⟩, e⟩ (d : p.app y = u)
    subst u
    exact ⟨⟨⟨z, y⟩, e⟩, rfl, rfl⟩

def graph : Set (Ambient f p).Pt :=
  ptMap (pb.fst _ _ ≫ p ≫ f) ⁻¹' locus t ∪ range (ptMap (diagonal (p ≫ f)))

variable {t f p}

lemma graph_closed (hf : Thin t f) (sep : Separated (p ≫ f))
    (hp : IsoUnit (t.over f) p) : IsClosed (graph t f p) := by
  rw [pt_isClosed]
  intro A z
  let u := p.app z.1.1
  let a := t.val (f.app u)
  have e : point z ⁻¹' (ptMap (pb.fst _ _ ≫ p ≫ f) ⁻¹' locus t) =
      {q | a ∉ q.asIdeal} := by ext q; exact point_locus ..
  rw [graph, preimage_union, e]
  apply glue_closed
  · exact (pt_isClosed _).mp sep.diagonal.universallyClosed.isClosed_range z
  intro q h d
  let φ := toResidue q
  have unit : IsUnit ((t.over f).val (U.map φ u)) := by
    rw [← (t.over f).map]
    exact isUnit_iff_ne_zero.mpr (fun l => h ((res q _).mp l))
  have d' := hf φ u (p.app z.1.2) z.2 (fun b hb => (res q b).mpr (d b hb))
  have eq : Y.map φ z.1.1 = Y.map φ z.1.2 :=
    (hp _ unit).unique (p.naturality ..) ((p.naturality ..).trans d'.symm)
  refine ⟨point (Y.map φ z.1.1) ⊥, ?_⟩
  rw [ptMap_point, ← point_toResidue z q]
  exact congrArg (fun w => point w ⊥) (Subtype.ext (Prod.ext rfl eq))

lemma graph_zero (sep : Separated (p ≫ f))
    (ha : IsField A) (z : Ambient f p A) (hz : ∀ q, point z q ∈ graph t f p)
    (d : t.val (f.app (p.app z.1.1)) = 0) : z.1.1 = z.1.2 := by
  let := ha.toField
  have hr : Reduced (Spec A) := by
    intro B φ
    rw [mem_red]
    exact FLocal.of_forall fun ψ =>
      ⟨A, inferInstance, 𝟙 A, fun _ => trivial, φ ≫ ψ, Category.id_comp _⟩
  have s : range (ptMap (ofPoint z)) ⊆ range (ptMap (diagonal (p ≫ f))) := by
    rw [range_ptMap_ofPoint]
    rintro _ ⟨q, rfl⟩
    refine (hz q).resolve_left fun m =>
      (point_locus t (f.app (p.app z.1.1)) q).mp m ?_
    rw [d]
    exact Ideal.zero_mem _
  obtain ⟨g, e⟩ := sep.diagonal.exists_lift hr (ofPoint z) s
  have l : (diagonal (p ≫ f)).app (g.app (𝟙 A)) = z := by
    change (g ≫ diagonal (p ≫ f)).app (𝟙 A) = _
    rw [e]; exact (Ambient f p).map_id z
  rw [← l]
  rfl

lemma Thin.zero (hf : Thin t f) {u v : U A} (e : f.app u = f.app v)
    (d : t.val (f.app u) = 0) : u = v := by
  rw [← U.map_id u, ← U.map_id v]
  refine hf _ u v e fun a h => ?_
  simpa [d] using h 1

lemma branch (hf : Thin t f) (sep : Separated (p ≫ f))
    (hp : IsoUnit (t.over f) p) : ClosedBranch (focus f p) (graph t f p) where
  closed := graph_closed hf sep hp
  fiber A ha := by
    let := ha.toField
    rintro ⟨⟨y, v⟩, (e : f.app (p.app y) = f.app v)⟩
    by_cases d : t.val (f.app (p.app y)) = 0
    · obtain rfl := hf.zero e d
      refine ⟨(Space.diagonal _).app y, ⟨rfl, fun q => Or.inr ⟨point y q, rfl⟩⟩, ?_⟩
      rintro z ⟨l, h⟩
      have m : z.1.1 = y := congrArg (·.1.1) l
      exact Subtype.ext (Prod.ext m ((graph_zero sep ha z h (by rwa [m])).symm.trans m))
    have unit : IsUnit (t.val (f.app (p.app y))) := isUnit_iff_ne_zero.mpr d
    have unit' : IsUnit (t.val (f.app v)) := e ▸ unit
    obtain ⟨z, rfl, h⟩ := hp v unit'
    refine ⟨⟨⟨y, z⟩, e⟩, ⟨rfl, ?_⟩, ?_⟩
    · exact fun q => Or.inl ((point_locus t (f.app (p.app y)) q).mpr
        (fun l => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ l unit)))
    · rintro w ⟨l, -⟩
      exact Subtype.ext (Prod.ext (congrArg (·.1.1) l) (h _ (congrArg (·.1.2) l)))

end ThinPatch
end OAI.NumberTheory.Langlands.AG
