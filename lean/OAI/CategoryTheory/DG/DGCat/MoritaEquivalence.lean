import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
Morita equivalences are quasi-fully faithful with split-generating image. On one-object categories
they detect quasi-isomorphisms of DG algebras.
-/

namespace OAI.CategoryTheory.DG.DGCat

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {A B C : DG.DGCat}

def SplitGenerates (f : A ⟶ B) : Prop := B.bundled.Generates f.obj

def MoritaEquivalence (f : A ⟶ B) : Prop := QuasiFullyFaithful f ∧ SplitGenerates f

variable {f : A ⟶ B} {g : B ⟶ C}

lemma EssSurjH₀.splitGenerates (e : EssSurjH₀ f) : SplitGenerates f :=
  Morita.BundledCategory.generates_iff.mpr (fun y =>
    let ⟨x, h⟩ := e y
    (Morita.BundledCategory.BuiltFrom.of ⟨x, rfl⟩).isomorphic h)

lemma DKEquivalence.morita (e : DKEquivalence f) : MoritaEquivalence f := ⟨e.1, e.2.splitGenerates⟩

lemma SplitGenerates.comp (e : SplitGenerates f) (e' : SplitGenerates g) : SplitGenerates (f ≫ g) :=
  Morita.BundledCategory.Generates.transOp e (quasiFunctor g) e'

lemma SplitGenerates.of_comp (e : SplitGenerates (f ≫ g)) : SplitGenerates g :=
  fun M h => e M (fun x => h (f.obj x))

lemma SplitGenerates.left (e : SplitGenerates (f ≫ g)) (h : QuasiFullyFaithful g) :
    SplitGenerates f :=
  Morita.BundledCategory.generates_iff.mpr fun y =>
    (Morita.BundledCategory.BuiltFrom.map_iff (quasiFunctor g) ((qff_iff_quasiFunctor _).mp h)).mp <|
      (Morita.BundledCategory.Generates.builtFrom e (g.obj y)).mono (by
        rintro _ ⟨x, rfl⟩
        exact ⟨_, ⟨x, rfl⟩, rfl⟩)

lemma QuasiFullyFaithful.comp (h : QuasiFullyFaithful f) (h' : QuasiFullyFaithful g) :
    QuasiFullyFaithful (f ≫ g) :=
  fun x y => CochainMap.quasiIso_comp _ _ (h x y) (h' _ _)

lemma QuasiFullyFaithful.left (h : QuasiFullyFaithful (f ≫ g)) (e : QuasiFullyFaithful g) :
    QuasiFullyFaithful f :=
  fun x y => (WeakEq.left (f := DGCat.on f rfl rfl) (g := DGCat.on g rfl rfl)
    (e (f.obj x) (f.obj y))).mp (h x y)

lemma splitGenerates_qff_test {I : Type*} {x : I → A.Obj} (gen : A.bundled.Generates x)
    (b : ∀ i j, (f.map (x i) (x j)).QuasiIso) : QuasiFullyFaithful f := by
  rw [qff_iff_quasiFunctor]
  apply gen.fullyFaithful
  intro i j
  have e : ∀ z, (quasiFunctor f).underlying.mapCohomology (i := x i) (i' := x j) z =
      mapH (f.map (x i) (x j)) z :=
    Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) _ _
  rw [funext e, ← quasi_iff_total]
  exact b _ _

lemma QuasiFullyFaithful.right (h : QuasiFullyFaithful (f ≫ g)) (e : MoritaEquivalence f) :
    QuasiFullyFaithful g :=
  splitGenerates_qff_test e.2 fun i j =>
    (WeakEq.right (f := DGCat.on f rfl rfl) (g := DGCat.on g rfl rfl)
      (e.1 i j)).mp (h i j)

lemma dk_iso (f : A ⟶ B) [IsIso f] : DKEquivalence f :=
  @WeakEq.iso DG.DGCat _ relativeDK _ _ f _

instance relativeMorita : Relative DG.DGCat where
  weakEq _ _ f := MoritaEquivalence f
  iso f _ := (dk_iso f).morita
  three := {
    comp_mem := fun _ _ h e => ⟨h.1.comp e.1, h.2.comp e.2⟩
    of_postcomp := fun _ _ e h => ⟨h.1.left e.1, h.2.left e.1⟩
    of_precomp := fun _ _ e h => ⟨h.1.right e, h.2.of_comp⟩
  }

lemma weakEq_morita (f : A ⟶ B) : WeakEq f ↔ MoritaEquivalence f := .rfl

lemma MoritaEquivalence.dk_of_moritaComplete (e : MoritaEquivalence f) (d : A.bundled.IsComplete) :
    DKEquivalence f := by
  refine ⟨e.1, fun y => ?_⟩
  obtain ⟨x, h⟩ :=
    d.essential ((qff_iff_quasiFunctor _).mp e.1) (Morita.BundledCategory.Generates.builtFrom e.2 y)
  exact ⟨x, h.symm⟩

attribute [local irreducible] Morita.BundledCategory.perf Morita.BundledCategory.inject

lemma weakEq_etaPerf (A : DG.DGCat) : WeakEq (etaPerf.app A) :=
  (weakEq_morita _).mpr ⟨(Morita.toQuasiFunctor_fullyFaithful_iff _).mp
      A.bundled.inject_fullyFaithful, A.bundled.perfGenerates⟩

lemma moritaComplete_perf (A : DG.DGCat) : (Perf.obj A).bundled.IsComplete :=
  A.bundled.perfIsComplete

lemma dk_perf_iff (f : A ⟶ B) : DKEquivalence (Perf.map f) ↔ MoritaEquivalence f := by
  have h : WeakEq (Perf.map f) ↔ WeakEq f := by
    rw [←(weakEq_etaPerf A).right, ← etaPerf.naturality f]
    exact (weakEq_etaPerf B).left
  refine Iff.trans ?_ ((weakEq_morita f).symm.trans h.symm).symm
  rw [weakEq_morita]
  exact ⟨DKEquivalence.morita, fun e => e.dk_of_moritaComplete (moritaComplete_perf A)⟩

lemma morita_sat (f : A ⟶ B) [IsIso (ho f)] : MoritaEquivalence f := by
  rw [← dk_perf_iff, EquivalenceTest.dk_iff]
  intro p X _
  have h : (equivs DG.DGCat).IsInvertedBy (Perf ⋙ EquivalenceTest.test X p) :=
    fun _ _ _ he => (EquivalenceTest.dk_iff _).mp ((dk_perf_iff _).mpr he) p X
  change IsIso ((Perf ⋙ EquivalenceTest.test X p).map f)
  rw [←Ho.ext_map_ho _ h]
  infer_instance

open BigradedDG.Morita.BundledCategory

lemma moritaComplete_pullback {S T : Morita.BundledCategory} (F : S ⥤₀ T)
    (ff : F.toQuasiFunctor.underlying.FullyFaithful)
    (ess : ∀ y, ∃ x, T.Isomorphic (F.obj x) y)
    (d : T.IsComplete) : S.IsComplete where
  shift := by
    choose x hx using ess
    obtain ⟨s⟩ := d.shift
    refine ⟨⟨fun g i => x (s.obj g (F.obj i)), ?_⟩⟩
    intro g i
    apply ShiftedIso.lift ff
    simpa only [zero_add] using (s.iso g (F.obj i)).trans (hx _).symm.some.change
  zero := by
    obtain ⟨y, e⟩ := d.zero
    obtain ⟨x, h⟩ := ess y
    have z := ShiftedIso.zero h.symm.some.change e
    refine ⟨x, (ff x x).1 ?_⟩
    rw [show S.one x = S.underlying.one x from rfl, Morita.QuasiFunctor.mapCohomology_one, map_zero]
    exact z
  cone := by
    intro x y m
    obtain ⟨z, hz⟩ :=
      d.cofiber (F.toQuasiFunctor.underlying.mapCohomology.map_degree (gr_coneArrow m))
    obtain ⟨w, h⟩ := ess z
    exact ⟨w, (realizesCone_iff m w).mpr ((Cofiber.strictFunctor_iff F ff).mp
          (hz.isomorphic h.symm))⟩
  split := by
    intro y a ga ha
    obtain ⟨x, r, e⟩ := d.split _ _ (F.toQuasiFunctor.underlying.mapCohomology.map_degree ga)
      (by rw [← Morita.QuasiFunctor.mapCohomology_mul, ha])
    obtain ⟨z, h⟩ := ess x
    let p := h.some.retract.trans r
    refine ⟨z, p.lift ff, (ff y y).1 ?_⟩
    rw [Morita.QuasiFunctor.mapCohomology_mul]

    have ein : F.toQuasiFunctor.underlying.mapCohomology (p.lift ff).inl = p.inl :=
      F.toQuasiFunctor.underlying.mapCohomology.apply_inv _ _
    have eout : F.toQuasiFunctor.underlying.mapCohomology (p.lift ff).out = p.out :=
      F.toQuasiFunctor.underlying.mapCohomology.apply_inv _ _
    rw [ein, eout]
    change (r.inl ⋄ h.some.val) ⋄ (h.some.inv ⋄ r.out) = _
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc h.some.val, h.some.inverse_laws.1,
        Morita.id_cohomComp]
    exact e

lemma DKEquivalence.moritaComplete (h : DKEquivalence f) (d : B.bundled.IsComplete) :
    A.bundled.IsComplete :=
  moritaComplete_pullback (S := A.bundled) (T := B.bundled) f ((qff_iff_quasiFunctor _).mp h.1) h.2
    d

lemma moritaComplete_iff_dk_eta (A : DG.DGCat) :
    A.bundled.IsComplete ↔ DKEquivalence (etaPerf.app A) :=
  ⟨fun d => ((weakEq_morita _).mp (weakEq_etaPerf A)).dk_of_moritaComplete d,
   fun h => h.moritaComplete (moritaComplete_perf A)⟩

lemma MoritaEquivalence.moritaComplete (h : MoritaEquivalence f) (d : A.bundled.IsComplete) :
    B.bundled.IsComplete := by
  have comp : WeakEq (f ≫ etaPerf.app B) := WeakEq.comp h (weakEq_etaPerf B)
  have dc : DKEquivalence (f ≫ etaPerf.app B) := ((weakEq_morita _).mp comp).dk_of_moritaComplete d
  -- Essential surjectivity passes to second factor.
  refine (moritaComplete_iff_dk_eta B).mpr ⟨((weakEq_morita _).mp (weakEq_etaPerf B)).1, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := dc.2 y
  exact ⟨f.obj x, hx⟩

open MonoidalCategory

def leftPt (a : A.Obj) (B : DG.DGCat) : B ⟶ A ⊗ B :=
  (λ_ B).inv ≫ (point a ⊗ₘ 𝟙 B)

def rightPt (A : DG.DGCat) (b : B.Obj) : A ⟶ A ⊗ B :=
  (ρ_ A).inv ≫ (𝟙 A ⊗ₘ point b)

variable {D : DG.DGCat} {k : C ⟶ D}

lemma QuasiFullyFaithful.tensor (hf : QuasiFullyFaithful f) (hk : QuasiFullyFaithful k) :
    QuasiFullyFaithful (f ⊗ₘ k) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩
  exact Tensor.quasi _ _ (hf x x') (hk y y')

lemma SplitGenerates.tensor (hf : SplitGenerates f) (hk : SplitGenerates k) :
    SplitGenerates (f ⊗ₘ k) := by
  refine generates_iff.mpr ?_
  rintro ⟨x, y⟩
  refine (Generates.builtFrom hf x).map (quasiFunctor (rightPt B y)) ?_
  rintro _ ⟨a, rfl⟩
  refine (Generates.builtFrom hk y).map (quasiFunctor (leftPt (f.obj a) D)) ?_
  rintro _ ⟨c, rfl⟩
  exact .of ⟨(a, c), rfl⟩

lemma EssSurjH₀.tensor (hf : EssSurjH₀ f) (hk : EssSurjH₀ k) : EssSurjH₀ (f ⊗ₘ k) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨c, hc⟩ := hk y
  exact ⟨(a, c), (hc.map (quasiFunctor (leftPt (f.obj a) D))).trans
      (ha.map (quasiFunctor (rightPt B y)))⟩

instance relativeTensorMorita : RelativeTensor DG.DGCat where
  tensor hf hk := by
    rw [weakEq_morita] at hf hk ⊢
    exact ⟨hf.1.tensor hk.1, hf.2.tensor hk.2⟩

attribute [local instance] relativeDK
instance relativeTensorDK : RelativeTensor DG.DGCat where
  tensor hf hk := by
    rw [weakEq_dk] at hf hk ⊢
    exact ⟨hf.1.tensor hk.1, hf.2.tensor hk.2⟩

end

end OAI.CategoryTheory.DG.DGCat

/-! Algebra inclusion preserves and reflects weak equivalences. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

theorem weakEq_asDgCat {A B : Morita.DGAlgebra} (f : A ⟶ B) :
    WeakEq (Morita.DGAlgebra.asCategory.map f) ↔ WeakEq f :=
  ⟨fun h => ((DGCat.weakEq_morita _).mp h).1 () (),
    fun h => DGCat.DKEquivalence.morita
      ⟨fun _ _ => h, fun _ => ⟨(), Morita.BundledCategory.Isomorphic.refl _ _⟩⟩⟩

theorem homotopical_asDgCat : Homotopical Morita.DGAlgebra.asCategory :=
  fun _ _ _ h => (weakEq_asDgCat _).mpr h

end

end OAI.CategoryTheory.DG
