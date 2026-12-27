module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Geometric preliminaries

Dimension, normalization to affine space, and normality for a chart.
Two induction principles. Zero loci; linear sections of charts.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon
open AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] [Countable k] {X : Land}

lemma affine_integral (I : Type) [Finite I] :
    AlgebraicGeometry.IsIntegral (affine I (spec k)).scm := by
  change AlgebraicGeometry.IsIntegral 𝔸(I; Spec (.of k))
  infer_instance

lemma affine_dim (I : Type) [Finite I] :
    topologicalKrullDim (affine I (spec k)).scm = Nat.card I := by
  let _ := Fintype.ofFinite I
  change topologicalKrullDim 𝔸(I; Spec (.of k)) = _
  rw [Common.Dimension.eq_finite (AffineSpace.SpecIso I (.of k)).hom,
    Common.Dimension.spec]
  simp [Common.Dimension.field]

lemma Cl.dim_lt {Y : Land} {i : Y ⟶ X} (hi : Cl i)
    [IrreducibleSpace X.scm] (ns : ¬ Function.Surjective i)
    {d : ℕ} (hd : topologicalKrullDim X.scm ≤ d) :
    topologicalKrullDim Y.scm < d := by
  have := hi.lqf
  refine Common.Dimension.lt_of_not_dom i.scm ?_ hd
  rintro ⟨dense⟩
  exact ns fun x => (hi.ft.mem_range x).mpr (by
    rw [← i.scm.isClosedEmbedding.isClosed_range.closure_eq]
    exact dense _)

lemma Chart.dim_le {d : ℕ} {f : X ⟶ spec k} (hf : Chart d f) :
    topologicalKrullDim X.scm ≤ d := by
  obtain ⟨s, h⟩ := hf
  have := h.et_coord.lqf
  exact (Common.Dimension.le_lqf (coord f s).scm).trans (by rw [affine_dim]; simp)

private lemma normalization_spec {k : Type} [Field k] {R : CommRingCat.{0}}
    (f : Spec R ⟶ Spec (.of k)) [LocallyOfFiniteType f] [Nonempty (Spec R)] :
    ∃ (d : ℕ) (g : Spec R ⟶ 𝔸(Fin d; Spec (.of k))),
      IsFinite g ∧ Surjective g ∧ g ≫ 𝔸(Fin d; Spec (.of k)) ↘ Spec (.of k) = f := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  have h := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp inferInstance
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := h
  have : Nontrivial R :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp (show Nonempty (Spec R) from ‹_›)
  obtain ⟨d,i,inj,fin⟩ := exists_finite_inj_algHom_of_fg k R
  let j := CommRingCat.ofHom i.toRingHom
  have : IsFinite (Spec.map j) := (IsFinite.SpecMap_iff _).mpr fin
  have : Surjective (Spec.map j) :=
    ⟨(show i.toRingHom.Finite from fin).to_isIntegral.comap_surjective inj⟩
  refine ⟨d, Spec.map j ≫ (AffineSpace.SpecIso (Fin d) (.of k)).inv,
    inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  congr
  ext a
  exact i.commutes a

lemma exists_finMap' {f : X ⟶ spec k} (hf : Ft f) (aff : IsAffine X.scm)
    [Nonempty X.scm] :
    ∃ (d : ℕ) (g : X ⟶ affine (Fin d) (spec k)),
      topologicalKrullDim X.scm = d ∧ FinMap g ∧ Function.Surjective g ∧
      g ≫ axis (Fin d) (spec k) = f := by
  let e := X.scm.isoSpec
  have : Nonempty (Spec Γ(X.scm, ⊤)) := ⟨e.hom (Classical.ofNonempty)⟩
  obtain ⟨d,g,_,_,w⟩ := normalization_spec (e.inv ≫ f.scm)
  obtain ⟨u,eq⟩ := Land.exists_arrow (X := X) (Y := affine (Fin d) (spec k)) (e.hom ≫ g)
  have hu : FinMap u := by unfold FinMap; rw [eq]; infer_instance
  have : Surjective u.scm := by rw [eq]; infer_instance
  refine ⟨d,u, ?_, hu, fun y => ?_, ?_⟩
  · rw [Common.Dimension.eq_finite u.scm, affine_dim, Nat.card_fin]
  · exact (hu.ft.mem_range y).mpr (u.scm.surjective _)
  · apply Land.arrow_ext
    rw [Land.comp_scm, axis_scm, eq, Category.assoc]
    erw [w, e.hom_inv_id_assoc]

lemma exists_finMap_index {f : X ⟶ spec k} (hf : Ft f) (aff : IsAffine X.scm)
    (I : Type) [Finite I] (hd : topologicalKrullDim X.scm ≤ Nat.card I) :
    ∃ g : X ⟶ affine I (spec k), FinMap g ∧ g ≫ axis I (spec k) = f := by
  classical
  cases isEmpty_or_nonempty X.scm
  · exact ⟨coord f (fun _ => 0), inferInstance, coord_axis ..⟩
  obtain ⟨d,u,eq,hu,-,w⟩ := exists_finMap' hf aff
  rw [eq] at hd
  let e := (Fin.castLEEmb (show d ≤ Nat.card I by exact_mod_cast hd)).trans
    (Finite.equivFin I).symm.toEmbedding
  let g := coord f (Function.extend e (fun i => u.res (spot _ _ i)) (fun _ => 0))
  let r := coord (axis I (spec k)) (fun i => spot _ _ (e i))
  have h : g ≫ r = u := affine_ext
    (by rw [Category.assoc, coord_axis, coord_axis, w])
    (by intro; simp [g, r, e.injective.extend_apply])
  have hs : SepMap r := .of_comp (c := axis _ _) (by rw [coord_axis]; exact axis_sepMap ..)
  exact ⟨g, (h.symm ▸ hu : FinMap (g ≫ r)).of_comp hs, coord_axis ..⟩

lemma exists_finMap {f : X ⟶ spec k} (hf : Ft f) (aff : IsAffine X.scm)
    (d : ℕ) (hd : topologicalKrullDim X.scm ≤ d) :
    ∃ g : X ⟶ affine (Fin d) (spec k), FinMap g ∧ g ≫ axis _ _ = f :=
  exists_finMap_index hf aff _ (by simpa)

omit [Countable k] in
private lemma integral_chart_aux {R : CommRingCat.{0}} [ConnectedSpace (Spec R)]
    (d : ℕ) (f : Spec R ⟶ 𝔸(Fin d; Spec (.of k))) (hf : Etale f) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  have : ConnectedSpace (PrimeSpectrum R) := ‹ConnectedSpace (Spec R)›
  obtain ⟨i,w⟩ := Spec.map_surjective (f ≫ (AffineSpace.SpecIso (Fin d) (.of k)).hom)
  have h := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := i)).mp (by rw [w]; infer_instance)
  let := i.hom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) k) R := h
  exact Common.SmoothIntegral.etale_normal (MvPolynomial (Fin d) k) R

lemma chart_normal_spec {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
    {d : ℕ} {f : spec R ⟶ spec k} (h : Chart d f)
    (hc : ConnectedSpace (spec R).scm) : IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨s, hs⟩ := h
  have : ConnectedSpace (Spec (.of R)) := hc
  exact integral_chart_aux (k := k) (R := .of R) d (coord f s).scm hs.et_coord

lemma Ft.exists_section [IsAlgClosed k] {f : X ⟶ spec k} (hf : Ft f)
    [Nonempty X.scm] : ∃ x : spec k ⟶ X, x ≫ f = 𝟙 _ := by
  obtain ⟨x,-,h⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := X.scm))
  exact ⟨Land.arrow (pointOfClosedPoint f.scm x h), Land.arrow_ext (by
    rw [Land.comp_scm, Land.arrow_scm, Land.id_scm]
    exact pointOfClosedPoint_comp ..)⟩

lemma Ft.exists_cl_point {k : Type} [Field k] [Finite k] {f : X ⟶ spec k} (hf : Ft f) [Nonempty X.scm] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (i : spec L ⟶ X), Cl i := by
  obtain ⟨x,-,h⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := X.scm))
  rw [isClosed_singleton_iff_isClosedImmersion] at h
  let L := X.scm.residueField x
  have hft : LocallyOfFiniteType (X.scm.fromSpecResidueField x ≫ f.scm) :=
    by infer_instance
  obtain ⟨φ,w⟩ := Spec.map_surjective (X.scm.fromSpecResidueField x ≫ f.scm)
  rw [← w] at hft
  have h := HasRingHomProperty.Spec_iff.mp hft
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k L := h
  have := finite_of_finite_type_of_isJacobsonRing k L
  have : Finite L := Module.finite_of_finite k
  exact ⟨L, _, this, Land.arrow (X.scm.fromSpecResidueField x), by
    unfold Cl; rwa [Land.arrow_scm]⟩

lemma Ft.exists_ff_point {k : Type} [Field k] [Finite k] {f : X ⟶ spec k} (hf : Ft f) [Nonempty X.scm] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), Nonempty (spec L ⟶ X) := by
  obtain ⟨L,l,t,i,_⟩ := hf.exists_cl_point
  exact ⟨L,l,t,⟨i⟩⟩

namespace Land
open TopologicalSpace

/-- Induction by passage to proper closed subsets. -/
theorem closed_induction (X : Land) (P : ∀ ⦃Y : Land⦄, (Y ⟶ X) → Prop)
    (step : ∀ ⦃Y⦄ (f : Y ⟶ X), Cl f →
      (∀ ⦃Z⦄ (g : Z ⟶ Y), Cl g → ¬ Function.Surjective g → P (g ≫ f)) → P f) :
    P (𝟙 X) := by
  let Q (C : Closeds X.scm) : Prop := ∀ ⦃Y⦄ (f : Y ⟶ X),
    Cl f → Set.range f.scm = C → P f
  suffices Q ⊤ from this _ (.id _) (by simp)
  refine wellFounded_lt.induction (C := Q) _ ?_
  intro C ih Y f hf w
  apply step f hf
  intro Z g hg ns
  have := hg.comp hf
  refine ih ⟨_, (g ≫ f).scm.isClosedEmbedding.isClosed_range⟩ ?_ _ this rfl
  change Set.range (g ≫ f).scm ⊂ C
  rw [← w, comp_scm]
  refine ⟨Set.range_comp_subset_range g.scm f.scm, fun bad => ns (fun y => ?_)⟩
  apply (hg.ft.mem_range _).mpr
  obtain ⟨z,hz⟩ := bad ⟨y.top, rfl⟩
  exact ⟨z, f.scm.isClosedEmbedding.injective hz⟩

lemma cl_ι (X : Land) (U : X.scm.Opens) (hc : IsClosed (U : Set X.scm)) :
    Cl (X.ι U) := by
  unfold Cl; rw [ι_scm]
  apply IsClosedImmersion.of_isPreimmersion
  erw [U.range_ι]
  exact hc

theorem connected_induction (X : Land) (P : ∀ ⦃Y : Land⦄, (Y ⟶ X) → Prop)
    (empty : ∀ ⦃Y⦄ (f : Y ⟶ X), Op f → Cl f → IsEmpty Y.scm → P f)
    (conn : ∀ ⦃Y⦄ (f : Y ⟶ X), Op f → Cl f → ConnectedSpace Y.scm → P f)
    (glue : ∀ ⦃Y Z W⦄ (f : Y ⟶ X) (i : Z ⟶ Y) (j : W ⟶ Y),
      Op f → Cl f → Op i → Cl i → Op j → Cl j →
      Set.range i = (Set.range j)ᶜ →
      P (i ≫ f) → P (j ≫ f) → P f) :
    P (𝟙 X) := by
  refine X.closed_induction (fun _ f => Op f → P f) ?_ (.id _)
  intro Y f cf ih of_
  cases isEmpty_or_nonempty Y.scm
  · exact empty f of_ cf ‹_›
  by_cases h : PreconnectedSpace Y.scm
  · exact conn f of_ cf ⟨‹_›⟩
  rw [preconnectedSpace_iff_clopen] at h
  push Not at h
  obtain ⟨s,c,ne,nu⟩ := h
  let U : Y.scm.Opens := ⟨s,c.isOpen⟩
  let V : Y.scm.Opens := ⟨sᶜ,c.isClosed.isOpen_compl⟩
  have rec' (u : Y.scm.Opens) (hc : IsClosed (u : Set Y.scm)) (hp : (u : Set Y.scm) ≠ Set.univ) :=
    ih (Y.ι u) (Y.cl_ι u hc) (fun bad => hp (by
      rw [← u.range_ι, ← ι_scm]
      exact Set.range_eq_univ.mpr (surjective_scm bad))) ((Y.op_ι u).comp of_)
  refine glue f (Y.ι V) (Y.ι U) of_ cf (Y.op_ι _) (Y.cl_ι _ c.compl.isClosed)
    (Y.op_ι _) (Y.cl_ι _ c.isClosed) ?_
    (rec' V c.compl.isClosed ?_) (rec' U c.isClosed nu)
  · rw [range_ι,range_ι]; rfl
  · change sᶜ ≠ Set.univ
    simpa using ne.ne_empty

lemma exists_fromSpec (X : Land) (aff : IsAffine X.scm) :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (a : spec R ⟶ X), IsIso a := by
  have : IsNoetherianRing Γ(X.scm, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨_, isAffineOpen_top _⟩
  exact ⟨Γ(X.scm, ⊤), _, inferInstance, this, arrow X.scm.isoSpec.inv, inferInstance⟩

end Land

lemma Chart.exists_normal {f : X ⟶ spec k} {d : ℕ}
    (h : Chart d f) (hc : ConnectedSpace X.scm) (aff : IsAffine X.scm) :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (a : spec R ⟶ X), IsIso a ∧ IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨R,_,_,_,a,ha⟩ := X.exists_fromSpec aff
  exact ⟨R, _, _, _, a, ha, chart_normal_spec (h.pre_et (.of_iso a) (.of_iso _))
    (a.scm.homeomorph.connectedSpace_iff.mpr hc)⟩

end BSD.Moon

/-! ## Linear sections -/

namespace BSD.Moon
open CategoryTheory AlgebraicGeometry

variable {P X Y Z : Land}

lemma PB.of_lift {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : Ft f) (w : a ≫ f = b ≫ g)
    (lift : ∀ ⦃T⦄ (x : T ⟶ X) (y : T ⟶ Y), x ≫ f = y ≫ g →
      ∃ t : T ⟶ P, t ≫ a = x ∧ t ≫ b = y)
    (uniq : ∀ ⦃T⦄ (s t : T ⟶ P), s ≫ a = t ≫ a → s ≫ b = t ≫ b → s = t) :
    PB a b f g := by
  obtain ⟨Q, x, y, pb⟩ := hf.pb g
  obtain ⟨u,rfl,rfl⟩ := pb.exists_lift a b w
  obtain ⟨v,h,k⟩ := lift x y pb.w
  have : IsIso u := ⟨v,
    uniq _ _ (by simp [Category.assoc,h]) (by simp [Category.assoc,k]),
    pb.hom_ext (by simp [Category.assoc,h]) (by simp [Category.assoc,k])⟩
  have h : PB u (u ≫ y) y (𝟙 _) := .of_horiz_isIso (by simp)
  simpa using h.paste_horiz pb

structure ZeroSpot (i : Z ⟶ X) (s : X.Sec) : Prop where
  cl : Cl i
  zero : i.res s = 0
  lift : ∀ ⦃T⦄ (x : T ⟶ X), x.res s = 0 → ∃ u : T ⟶ Z, u ≫ i = x

lemma ZeroSpot.bc {i : Z ⟶ X} {s : X.Sec} (h : ZeroSpot i s)
    {f : Y ⟶ X} {a : P ⟶ Z} {b : P ⟶ Y} (pb : PB a b i f) :
    ZeroSpot b (f.res s) where
  cl := h.cl.bc pb
  zero := by
    rw [← Land.comp_res_apply, ← pb.w, Land.comp_res_apply, h.zero, map_zero]
  lift _ x eq := by
    obtain ⟨t,w⟩ := h.lift (x ≫ f) (by rw [Land.comp_res_apply]; exact eq)
    obtain ⟨u,-,w⟩ := pb.exists_lift t x w
    exact ⟨u,w⟩

lemma ZeroSpot.range {i : Z ⟶ X} {s : X.Sec} (h : ZeroSpot i s) (x : X.Pt) :
    x ∈ Set.range i ↔ x.eval s = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Land.eval_apply, h.zero, map_zero]
  · intro eq
    obtain ⟨u,w⟩ := h.lift x.asArrow
      ((specEquiv _).injective (by rw [map_zero]; exact eq))
    exact ⟨u (center _), by rw [← Land.comp_apply,w,asArrow_center]⟩

lemma zero_axis (X : Land) :
    ZeroSpot (coord (𝟙 X) (fun _ : Unit => 0)) (spot Unit X ()) where
  cl := Cl.of_comp (by rw [coord_axis]; exact Cl.id _) (axis_sepMap _ _)
  zero := coord_res ..
  lift _ t eq := ⟨t ≫ axis Unit X, affine_ext (by simp [Category.assoc]) (by rintro ⟨⟩; simp [eq])⟩

lemma exists_zeroSpot (s : X.Sec) : ∃ (Z : Land) (i : Z ⟶ X), ZeroSpot i s := by
  obtain ⟨Z,a,i,pb⟩ := (zero_axis X).cl.ft.pb (coord (𝟙 X) (fun _ : Unit => s))
  exact ⟨Z,i, by simpa using (zero_axis X).bc pb⟩

namespace Wlt

variable {I : Type} [Fintype I]

lemma split_sum [DecidableEq I] {A : Type} [AddCommMonoid A] (i : I) (f : I → A) :
    ∑ k, f k = f i + ∑ k : {k // k ≠ i}, f k := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· = i)]
  congr 1
  simp
  exact congrArg f (default : {j // j = i}).prop

variable {R : Type} [CommRing R]

lemma solve (i : I) {a : I → R} (h : a i = 1) (b : R) (t : {k // k ≠ i} → R) :
    ∃ u : I → R, (∑ k, a k * u k) = b ∧ ∀ k : {k // k ≠ i}, u k = t k := by
  classical
  let u (k : I) := if hk : k ≠ i then t ⟨k,hk⟩ else
    b - ∑ k : {k // k ≠ i}, a k * t k
  have hu (k : {k // k ≠ i}) : u k = t k := _root_.dite_eq_left k.prop
  refine ⟨u, ?_, hu⟩
  rw [split_sum i, h, one_mul]
  simp_rw [hu]
  simp [u]

lemma unique (i : I) {a : I → R} (h : a i = 1)
    {u v : I → R} (e : ∑ k, a k * u k = ∑ k, a k * v k)
    (eq : ∀ k : {k // k ≠ i}, u k = v k) : ∀ k, u k = v k := by
  classical
  intro k
  by_cases hki : k ≠ i
  · exact eq ⟨_,hki⟩
  obtain rfl := not_not.mp hki
  simpa [split_sum k, eq, h] using e

end Wlt

lemma Frame.zeroSpot {I : Type} [Fintype I] {f : X ⟶ Y} {s : I → X.Sec}
    (h : Frame f s) (i : I) {a : I → Y.Sec} (ha : a i = 1)
    {b : Y.Sec} {j : Z ⟶ X}
    (hz : ZeroSpot j (f.res b + ∑ k, f.res (a k) * s k)) :
    Frame (j ≫ f) (fun k : {k // k ≠ i} => j.res (s k)) := by
  refine ⟨hz.cl.sepMap.comp h.1, ?_⟩
  let g := coord (j ≫ f) (fun k : {k // k ≠ i} => j.res (s k))
  let π := axis {k // k ≠ i} Y
  obtain ⟨u,hu,he⟩ := Wlt.solve i (a := fun k => π.res (a k)) (by rw [ha,map_one])
    (-π.res b) (spot {k // k ≠ i} Y)
  have eval {T : Land} (x : T ⟶ X) (y : T ⟶ affine {k // k ≠ i} Y) (w : x ≫ f = y ≫ π) :
      x.res (f.res b + ∑ k, f.res (a k) * s k) = 0 ↔
      ∑ k, x.res (f.res (a k)) * x.res (s k) = ∑ k, x.res (f.res (a k)) * y.res (u k) := by
    have e (t : Y.Sec) : x.res (f.res t) = y.res (π.res t) := by
      rw [← Land.comp_res_apply, w, Land.comp_res_apply]
    have hy := congrArg y.res hu
    simp only [map_neg,map_sum,map_mul] at hy
    rw [map_add,map_sum]
    simp_rw [map_mul,e]
    rw [hy,add_eq_zero_iff_neg_eq,eq_comm]
  suffices pb : PB j g (coord f s) (coord π u) from h.2.bc pb
  have wg : j ≫ f = g ≫ π := (coord_axis ..).symm
  have := hz.cl.mono
  apply PB.of_lift h.2.ft
  · refine affine_ext (by rw [Category.assoc, Category.assoc, coord_axis, coord_axis, wg]) ?_
    simp only [Land.comp_res_apply, coord_res]
    exact Wlt.unique i (by simp [ha]) ((eval _ _ wg).mp hz.zero)
      (fun k => by rw [he,coord_res])
  · intro T x y w
    have w0 : x ≫ f = y ≫ π := by
      simpa [Category.assoc] using congrArg (· ≫ axis I Y) w
    have eq (k : I) : x.res (s k) = y.res (u k) := by
      simpa using congrArg (fun z => Land.Arrow.res z (spot I Y k)) w
    obtain ⟨z,wz⟩ := hz.lift x ((eval x y w0).mpr (by simp_rw [eq]))
    refine ⟨z, wz, affine_ext ?_ ?_⟩
    · rw [Category.assoc, ← wg, ← Category.assoc, wz,w0]
    · intro k
      rw [Land.comp_res_apply, coord_res, ← Land.comp_res_apply, wz, eq, he k]
  · intro T x y w _
    exact (cancel_mono _).mp w

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
