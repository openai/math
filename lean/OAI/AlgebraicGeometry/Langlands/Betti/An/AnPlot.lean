module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnLocal
public import OAI.AlgebraicGeometry.Langlands.Betti.Anti
public import OAI.AlgebraicGeometry.Langlands.Betti.Local

/-!
# Analytic structure for complex points

Plots into affine schemes are characterized by analyticity of coordinates
on common neighborhood. The construction respects products of schemes as
well as Zariski open immersions.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Filter Topology

variable {X Y Z : Over (spec ℂ)} {n : ℕ}
  {A : CommAlgCat.{0} ℤ} {u : Spec A ⟶ spec ℂ} {z : V n}

@[instance_reducible] def holRegular (n : ℕ) : Regular (V n) where
  atPt := AnalyticAt ℂ
  cont h := h.continuousAt
  congr h e := h.congr e
  const _ _ := analyticAt_const
  add := AnalyticAt.add
  neg := AnalyticAt.neg
  mul := AnalyticAt.mul
  inv := AnalyticAt.inv

instance : PlotSpace (An X) where
  plot := FamilyAt (holRegular _)
  const := FamilyAt.const _
  congr := FamilyAt.congr
  eventually := FamilyAt.eventually
  continuousAt := FamilyAt.continuousAt
  comp hp hg := hp.comp hg.continuousAt
    (hg.eventually_analyticAt.mono fun _ h _ hφ => AnalyticAt.comp hφ h)

lemma holo (f : X ⟶ Y) : Holo (map f) :=
  ⟨continuous f, fun _ _ _ => FamilyAt.map f⟩


lemma anti (f : X.left ⟶ Y.left)
    (w : f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ)) : Anti (antiMap f w) := by
  refine ⟨continuous_anti f w, ?_⟩
  intro n p z hp
  refine FamilyAt.anti (R := holRegular _) f w ?_ continuous_star.continuousAt ?_
  · rwa [star_star]
  · exact Eventually.of_forall fun _ _ h =>
      by simpa +unfoldPartialApp only [star_star, holRegular] using analyticAt_conjugate h

lemma plot_spec {p : V n → An (Over.mk u)} :
    Plot p z ↔ ∀ᶠ t in 𝓝 z, ∀ a, AnalyticAt ℂ (coord a ∘ p) t :=
  familyAt_spec (R := holRegular n)

lemma holo_coord (a : A) : Holo (coord (u := u) a) :=
  ⟨continuous_coord a, fun _ _ _ hp => (mem_of_mem_nhds (plot_spec.mp hp)) a⟩

variable {T : Type} [TopologicalSpace T] [PlotSpace T]

lemma holoAt_spec {g : T → An (Over.mk u)} {x : T} :
    HoloAt g x ↔ ∀ᶠ y in 𝓝 x, ∀ a, HoloAt (coord a ∘ g) y := by
  constructor
  · intro h
    exact h.eventually.mono fun _ hy a => (holo_coord a).holoAt.comp hy
  · intro h
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    refine ⟨FamilyAt.continuousAt (R := topRegular T)
      (familyAt_spec.mpr (hy.mono fun _ hy a => (hy a).continuousAt)), ?_⟩
    rintro _ p z rfl hp
    rw [plot_spec]
    filter_upwards [hp.continuousAt.eventually hy, hp.eventually] with t ht ht' a
    exact (ht a).plot ht'


lemma holo_spec {g : T → An (Over.mk u)} :
    Holo g ↔ ∀ a, Holo (coord a ∘ g) :=
  ⟨fun h a => (holo_coord a).comp h, fun h => holo_iff.mpr fun _ =>
    holoAt_spec.mpr (Eventually.of_forall fun _ a => (h a).holoAt)⟩

lemma plot_prod {l : Z ⟶ X} {r : Z ⟶ Y}
    (sq : IsPullback l.left r.left X.hom Y.hom) {p : V n → An Z} :
    Plot ((prodEquiv sq) ∘ p) z ↔ Plot p z :=
  (familyAt_prod (R := holRegular n) sq).symm

lemma holo_prodEquiv {l : Z ⟶ X} {r : Z ⟶ Y}
    (sq : IsPullback l.left r.left X.hom Y.hom) : Holo (prodEquiv sq) :=
  (holo l).prodMk (holo r)

lemma holo_prodInv (hx : IsScheme X.left) (hy : IsScheme Y.left)
    {l : Z ⟶ X} {r : Z ⟶ Y}
    (sq : IsPullback l.left r.left X.hom Y.hom) : Holo (prodEquiv sq).symm := by
  refine ⟨(prodHomeo hx hy sq).symm.continuous, ?_⟩
  intro n p z hp
  rw [← plot_prod sq, ← Function.comp_assoc, Equiv.self_comp_symm]
  exact hp

variable {f : X ⟶ Y}

lemma plot_open (hf : OpenImm f.left) {p : V n → An X} :
    Plot (map f ∘ p) z ↔ Plot p z :=
  familyAt_open hf (R := holRegular n)


lemma holoAt_open (hf : OpenImm f.left) {g : T → An X} {x : T} :
    HoloAt (map f ∘ g) x ↔ HoloAt g x := by
  refine ⟨fun h => ?_, fun h => (holo f).holoAt.comp h⟩
  filter_upwards [h] with y hy
  exact ⟨(open_embedding hf).isInducing.continuousAt_iff.mpr hy.1,
    fun _ _ _ e hp => (plot_open hf).mp (hy.2 e hp)⟩

lemma localIso_open (hf : OpenImm f.left) : LocalIso (map f) := by
  rw [localIso_iff]
  intro x
  let : Nonempty (An X) := ⟨x⟩
  obtain ⟨g,hg⟩ := (map_injective hf.mono).hasLeftInverse
  have e : map f ∘ g =ᶠ[𝓝 (map f x)] id := by
    filter_upwards [(open_embedding hf).isOpen_range.mem_nhds (Set.mem_range_self x)]
    rintro _ ⟨z,rfl⟩
    exact congrArg _ (hg z)
  exact IsoAt.of_inverse (holo f).holoAt
    ((holoAt_open hf).mp (holo_id.holoAt.congr e.symm))
    (Eventually.of_forall hg) e

end OAI.AlgebraicGeometry.Langlands.Betti.An
