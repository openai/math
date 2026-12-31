module

public import OAI.NumberTheory.Langlands.AG.UniversalRadicial
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Graph sections on spaces presented by perfect plots
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}


/-- A short name for an auxiliary interface. -/
def HasSchemeRed (k : Type) [CommRing k] : Prop :=
  ∀ {X : Space k} [IsScheme X] (s : Set X.Pt), IsClosed s → ClosedImm (X.red s).ι

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private def twist (c : FlatCover A) : FlatCover (rootAlg p A) where
  I := c.I
  B i := rootAlg p (c.B i)
  f i := restrictMap (rootTwist p) (c.f i)
  flat := c.flat
  cover := c.cover


set_option backward.isDefEq.respectTransparency.types false in
lemma red_isPerfect [IsPerfect p X] (s : Set X.Pt) : IsPerfect p (X.red s).space := by
  have bij (A) := IsPerfect.bijective (X := X) (p := p) A
  constructor
  intro A
  refine ⟨fun _ _ e => Subtype.ext ((bij _).1 (congrArg Subtype.val e)), ?_⟩
  rintro ⟨x, h⟩
  obtain ⟨y, rfl⟩ := (bij _).2 x
  obtain ⟨c, hc⟩ := ((mem_red _).mp h).exists_cover
  refine ⟨⟨y, (mem_red _).mpr ⟨twist p c, fun i D φ => ?_⟩⟩, rfl⟩
  obtain ⟨B, hr, b, hb, ψ, e⟩ := hc i
  obtain ⟨z, rfl⟩ := (bij _).2 b
  refine ⟨rootAlg p B, hr, z, fun q => ?_, restrictMap (rootTwist p) ψ ≫ φ, ?_⟩
  · have d : primeMap (rootProj p B) q = q := by
      ext a
      exact q.isPrime.pow_mem_iff_mem p (Fact.out : p.Prime).pos
    simpa only [point_map, d] using hb q
  · rw [map_comp, map_comp]
    refine congrArg _ ((bij _).1 ?_)
    change _ = X.map _ (X.map (restrictMap _ (c.f i)) _)
    rwa [← map_comp, rootProj_naturality, map_comp,
      ← map_comp (φ := restrictMap ..), rootProj_naturality, map_comp]


structure PlotPerfect (X : Space k) : Prop where
  perfect : IsPerfect p X
  atlas : ∃ (ι : Type 1) (U : ι → Space k) (a : ∀ i, U i ⟶ X),
    (∀ i, IsScheme (U i)) ∧ (∀ i, IsPerfect p (U i)) ∧
    (∀ i, Representable (a i)) ∧ FpqcJoint a

namespace PlotPerfect

variable {p}

lemma of_rep (hx : PlotPerfect p X) {f : Y ⟶ X} (hf : Representable f)
    [IsPerfect p Y] : PlotPerfect p Y := by
  have := hx.perfect
  obtain ⟨ι, U, a, _, _, ha, j⟩ := hx.atlas
  have sq i := pb.isPullback (a i) f
  exact ⟨inferInstance, ι, _, _, fun i => (hf.base (sq i).flip).scheme,
    fun i => (sq i).isPerfect p, fun i => (ha i).base (sq i), j.base sq⟩

private lemma reduced_scheme (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [IsScheme X] [IsPerfect p X] : Reduced X :=
  (PerfectLocal.perfectPresentation p X).reduced

lemma reduced (hx : PlotPerfect p X) : Reduced X := by
  obtain ⟨ι, U, a, _, _, -, j⟩ := hx.atlas
  intro A x
  refine red_saturated ((j x).mono ?_)
  rintro _ _ ⟨i, y, e⟩
  rw [← e]
  exact map_mem_red (T := univ) (a i) (fun _ _ => trivial) (reduced_scheme p _ y)

end PlotPerfect

lemma Separated.eq_on_fields {f : X ⟶ Y} (hf : Separated f) (hz : Reduced Z)
    {g h : Z ⟶ X} (e : g ≫ f = h ≫ f)
    (agree : ∀ A : CommAlgCat.{0} k, IsField A → ∀ z : Z A, g.app z = h.app z) : g = h := by
  let S : Subsp Z := {
    mem := fun z => g.app z = h.app z
    map := by
      intro _ _ φ x d
      change g.app x = h.app x at d
      rw [g.naturality, h.naturality, d] }
  refine hf.ext_dense hz e S.ι (Function.Surjective.denseRange ?_) ?_
  · intro t
    induction t using Pt.inductionField with | point K z =>
      exact ⟨point ⟨z, agree _ (Field.toIsField K) _⟩ ⊥, rfl⟩
  · ext A z
    exact z.2

/-- A closed graph condition for a section. -/
structure ClosedBranch (f : Y ⟶ X) (s : Set Y.Pt) : Prop where
  closed : IsClosed s
  fiber : ∀ (A : CommAlgCat.{0} k), IsField A → ∀ x : X A,
    ∃! y, f.app y = x ∧ ∀ q, point y q ∈ s

namespace ClosedBranch

variable {f : Y ⟶ X} {s : Set Y.Pt}

lemma base (h : ClosedBranch f s) (g : Z ⟶ X) :
    ClosedBranch (pb.snd f g) (ptMap (pb.fst f g) ⁻¹' s) where
  closed := h.closed.preimage (continuous_ptMap _)
  fiber A ha z := by
    obtain ⟨y, ⟨e, d⟩, u⟩ := h.fiber A ha (g.app z)
    exact ⟨⟨⟨y, z⟩, e⟩, ⟨rfl, d⟩, by
      rintro ⟨⟨y', z'⟩, l⟩ ⟨rfl, m⟩
      exact Subtype.ext (Prod.ext (u y' ⟨l, m⟩) rfl)⟩

private lemma mono (h : ClosedBranch f s) : FieldMono ((Y.red s).ι ≫ f) := by
  intro A ha x y e
  exact Subtype.ext ((h.fiber A ha _).unique ⟨e, red_subset x.2⟩ ⟨rfl, red_subset y.2⟩)

private lemma surj (h : ClosedBranch f s) :
    Function.Surjective (ptMap ((Y.red s).ι ≫ f)) := by
  intro t
  induction t using Pt.inductionField with | point K x =>
    obtain ⟨y, rfl, d⟩ := (h.fiber _ (Field.toIsField K) x).exists
    exact ⟨point ⟨y, (mem_red_iff _).mpr d⟩ ⊥, rfl⟩

private lemma scheme (h : ClosedBranch f s) (api : HasSchemeRed k)
    (rep : Representable f) (uc : UniversallyClosed f)
    [IsPerfect p X] [IsPerfect p Y] [IsScheme X] :
    ∃ g : X ⟶ Y, g ≫ f = 𝟙 X ∧ ∀ x, ptMap g x ∈ s := by
  have := rep.scheme
  have := red_isPerfect p s
  have c := api s h.closed
  have := c.representable.scheme
  have d := (c.universallyClosed.comp uc).closedImm p (c.representable.comp rep) h.mono
  have := d.isIso_of_reduced (PlotPerfect.reduced_scheme p _) h.surj
  refine ⟨inv ((Y.red s).ι ≫ f) ≫ (Y.red s).ι, by rw [Category.assoc, IsIso.inv_hom_id],
    fun x => ?_⟩
  rw [ptMap_comp]
  exact (range_red s).subset ⟨_, rfl⟩

variable {p}

lemma section_exists (h : ClosedBranch f s) (api : HasSchemeRed k)
    (rep : Representable f) (uc : UniversallyClosed f) (sep : Separated f)
    (hx : PlotPerfect p X) [FpqcSheaf X] [IsPerfect p Y] :
    ∃ g : X ⟶ Y, g ≫ f = 𝟙 X ∧ ∀ x, ptMap g x ∈ s := by
  have := hx.perfect
  have := rep.relFpqc.dom
  obtain ⟨ι, U, a, _, _, ha, hj⟩ := hx.atlas
  have this (i) : ∃ g : U i ⟶ Y, g ≫ f = a i ∧ ∀ x, ptMap g x ∈ s := by
    have sq := pb.isPullback f (a i)
    have := sq.isPerfect p
    obtain ⟨b, e, d⟩ := (h.base (a i)).scheme p api (rep.base sq) (uc.base sq)
    exact ⟨b ≫ pb.fst _ _, by rw [Category.assoc, sq.w, ← Category.assoc, e, Category.id_comp],
      fun x => by rw [ptMap_comp]; exact d x⟩
  choose g e d using this
  have agree (i j) : pb.fst (a i) (a j) ≫ g i = pb.snd _ _ ≫ g j := by
    have sq := pb.isPullback (a i) (a j)
    have := sq.isPerfect p
    have := ((ha i).base sq).scheme
    have w : (pb.fst (a i) (a j) ≫ g i) ≫ f = (pb.snd _ _ ≫ g j) ≫ f := by
      rw [Category.assoc, e, Category.assoc, e, sq.w]
    refine sep.eq_on_fields (PlotPerfect.reduced_scheme p _) w fun A ha z =>
      (h.fiber A ha _).unique ⟨?_, fun q => ?_⟩ ⟨rfl, fun q => ?_⟩
    · exact congrArg (fun u => Hom.app u z) w
    · exact d i (point z.1.1 q)
    · exact d j (point z.1.2 q)
  obtain ⟨t, ht⟩ := hj.exists_desc g fun i j A x y w =>
    congrArg (fun (u : pb (a i) (a j) ⟶ Y) => u.app (A := A) ⟨⟨x, y⟩, w⟩) (agree i j)
  refine ⟨t, hj.hom_ext fun i => by rw [← Category.assoc, ht, e, Category.comp_id], fun x => ?_⟩
  obtain ⟨i, z, rfl⟩ := hj.pt x
  rw [← ptMap_comp, ht]
  exact d i z

end ClosedBranch
end OAI.NumberTheory.Langlands.AG
