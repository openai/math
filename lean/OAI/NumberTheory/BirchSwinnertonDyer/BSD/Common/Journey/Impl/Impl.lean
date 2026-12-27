module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Rail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Tube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QProj
import Mathlib.Topology.Homotopy.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map

/-! # The curve through the paths -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Impl

open AlgebraicGeometry CategoryTheory Topology
open BSD.Common
open scoped BSD.Common.Analytic unitInterval

open Sch

section
variable {k : Type} [CommRing k]

open BSD.Plate.GeoOps

open MvPolynomial in
theorem exists_tube (X : Sch k) [Smooth X.scheme.hom] [IsAffine X.scheme.left] :
    ∃ (n : ℕ) (W : Sch k) (j : W ⟶ affineSpace k (Fin n)) (i : X ⟶ W) (r : W ⟶ X),
      Etale j.scheme.left ∧ IsAffineHom j.scheme.left ∧ i ≫ r = 𝟙 X := by
  obtain ⟨c, _⟩ := exists_top_chart X
  let : Algebra k c.S := c.a.toAlgebra
  have : Algebra.Smooth k c.S := c.smooth
  obtain ⟨n, q, hq, -⟩ := Algebra.FinitePresentation.out (R := k) (A := c.S)
  obtain ⟨S, _, p, e, t, het, he, ht, he'⟩ := etale_tube q hq
  let b := p.comp C
  let v : (affineSpace k (Fin n)).pt b := fun i => p (MvPolynomial.X i)
  have eb : e.comp b = c.a := by
    rw [show e.comp b = (e.comp p).comp C from rfl, he]
    exact RingHom.ext q.commutes
  let i := specMap e eb
  let r : spec b ⟶ spec c.a := specMap t ht
  refine ⟨n, spec b, (affineSpace k (Fin n)).ofPt v, inv c.hom ≫ i, r ≫ c.hom, ?_, ?_, ?_⟩
  · apply (prop_probe_iff (@Etale) v).mp
    rw [AffineSpace.etale_probe_iff]
    have : eval₂Hom b v = p :=
      ringHom_ext (fun a => eval₂Hom_C _ _ _) (fun _ => eval₂Hom_X' _ _ _)
    rwa [this]
  · have := spec_isAffine b
    have : IsAffine (affineSpace k (Fin n)).scheme.left := affineSpace_isAffine _ _
    infer_instance
  · have : i ≫ r = 𝟙 _ := by
      ext A _ f x : 1
      refine Subtype.ext ?_
      change x.val.comp (e.comp t) = x.val
      rw [he']; rfl
    rw [Category.assoc, ← Category.assoc i, this, Category.id_comp, IsIso.inv_hom_id]

end

variable {k α : Type} [Field k]

structure Way (X : Sch k) (e : k →+* ℂ) (α : Type) where
  a : X.pts k
  b : X.pts k
  jet : X.pts (DualNumber k)
  red : X.map (DualNum.proj k) rfl jet = a
  path : α → C(I, X.pt e)
  zero (i : α) : path i 0 = X.geometric e a
  one (i : α) : path i 1 = X.geometric e b

variable {e : k →+* ℂ} {X Y Z : Sch k}

def Way.map (p : Way X e α) (f : X ⟶ Y) : Way Y e α where
  a := f.app _ p.a
  b := f.app _ p.b
  jet := f.app _ p.jet
  red := by rw [← f.naturality, p.red]; rfl
  path i := ⟨_, (f.continuous_app e).comp (p.path i).continuous⟩
  zero i := (congrArg _ (p.zero i)).trans (f.naturality _ _ _)
  one i := (congrArg _ (p.one i)).trans (f.naturality _ _ _)

def Way.lift (p : Way X e α) (q : Way Y e α)
    (j : X ⟶ Z) (f : Y ⟶ Z)
    (ha : j.app _ p.a = f.app _ q.a) (hb : j.app _ p.b = f.app _ q.b)
    (hv : j.app _ p.jet = f.app _ q.jet)
    (h : ∀ i t, j.app e (p.path i t) = f.app e (q.path i t)) : Way (fiberProd j f) e α where
  a := ⟨(p.a, q.a), ha⟩
  b := ⟨(p.b, q.b), hb⟩
  jet := ⟨(p.jet,q.jet),hv⟩
  red := Subtype.ext (Prod.ext p.red q.red)
  path i := ⟨fun t => ⟨(p.path i t, q.path i t), h i t⟩,
    (fiberSquare j f).continuous_iff.mpr ⟨(p.path i).continuous, (q.path i).continuous⟩⟩
  zero i := Subtype.ext (Prod.ext (p.zero i) (q.zero i))
  one i := Subtype.ext (Prod.ext (p.one i) (q.one i))

def CurveLike (X : Sch k) : Prop :=
  IsAffineHom X.scheme.hom ∧ SmoothOfRelativeDimension 1 X.scheme.hom

lemma CurveLike.comp (h : CurveLike Y) (j : X ⟶ Y)
    (ha : IsAffineHom j.scheme.left) (he : Etale j.scheme.left) : CurveLike X := by
  obtain ⟨_, _⟩ := h
  rw [CurveLike, ← Over.w j.scheme]
  exact ⟨inferInstance, smoothOfRelativeDimension_comp 0 1 _ _⟩

lemma CurveLike.pull (h : CurveLike Y) (j : X ⟶ Z)
    (ha : IsAffineHom j.scheme.left) (he : Etale j.scheme.left) (f : Y ⟶ Z) :
    CurveLike (fiberProd j f) :=
  h.comp (fiberSnd _ _)
    (MorphismProperty.of_isPullback (fiberSquare j f).scheme ha)
    (MorphismProperty.of_isPullback (fiberSquare j f).scheme he)
-- As in curve slicing over a dense subfield of ℂ, take the component of the first endpoint.
lemma component [Nonempty α] {K : Type} [Field K] {T : Sch K} {s : K →+* ℂ}
    (h : CurveLike T) (p : Way T s α) :
    ∃ (C : Sch K) (i : C ⟶ T) (q : Way C s α), C.IsAffineCurve ∧ q.map i = p := by
  have := h.1
  have := h.2
  have := SmoothOfRelativeDimension.smooth 1 T.scheme.hom
  have := LocallyOfFiniteType.isLocallyNoetherian T.scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace T.scheme.hom
  have : AlgebraicGeometry.IsNoetherian T.scheme.left := ⟨⟩
  let x := T.support (T.geometric s p.a)
  let P : T.OpenSub := OpenSub.ofOpens
    ⟨connectedComponent x, (SmoothIntegral.clopen_component x).2⟩
  have hp i t : P.contains (p.path i t) := by
    rw [P.contains_local, OpenSub.opens_ofOpens]
    exact (isPreconnected_range ((T.continuous_support _).comp (p.path i).continuous))
      |>.subset_connectedComponent (x := x) ⟨0, congrArg T.support (p.zero i)⟩ ⟨t, rfl⟩
  obtain ⟨j⟩ := (inferInstance : Nonempty α)
  have ha := (P.contains_map_local_iff p.a s rfl).mp (by have h := hp j 0; rw [p.zero] at h; exact h)
  have : IsLocalHom (DualNum.proj K) := ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
  have : IsLocalRing (DualNumber K) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun v => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self _
  let q : Way P.obj s α :=
    { a := ⟨_,ha⟩
      b := ⟨p.b, (P.contains_map_local_iff _ s rfl).mp (by have h := hp j 1; rw [p.one] at h; exact h)⟩
      jet := ⟨p.jet,(P.contains_map_local_iff _ (DualNum.proj K) rfl).mp (by rw [p.red]; exact ha)⟩
      red := Subtype.ext p.red
      path i := ⟨fun t => ⟨p.path i t, hp i t⟩,
        (P.ι.isOpenEmbedding_app s).isInducing.continuous_iff.mpr (p.path i).continuous⟩
      zero i := Subtype.ext (p.zero i)
      one i := Subtype.ext (p.one i) }
  refine ⟨_, P.ι, q, ?_, rfl⟩
  have hr : Set.range P.ι.scheme.left = connectedComponent x := by
    rw [P.range_ι, OpenSub.opens_ofOpens]
    rfl
  have he := P.ι.scheme.left.isOpenEmbedding.isEmbedding
  have : ConnectedSpace P.obj.scheme.left := by
    rw [he.toHomeomorph.connectedSpace_iff, hr, ← isConnected_iff_connectedSpace]
    exact isConnected_connectedComponent
  have : IsClosedImmersion P.ι.scheme.left :=
    ⟨⟨he, hr.symm ▸ isClosed_connectedComponent⟩⟩
  have hc := h.comp P.ι (by infer_instance) (by infer_instance)
  exact ⟨hc.1, hc.2, GeomConn.of_section _ _ ((probe_over q.a).trans spMap_id)⟩

-- As in curve slicing over a dense subfield of ℂ, lift perturbations near the graph of the path.
open Filter Set in
/-- Stability of lifting a path under small perturbations. -/
lemma perturb {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) (p : C(I,X)) :
    ∃ r > (0:ℝ), ∀ q : C(I,Y), (∀ t, dist (q t) (f (p t)) < r) →
      ∃ g : C(I,X), (∀ t, f (g t) = q t) ∧ ∀ t, q t = f (p t) → g t = p t := by
  let d : I × X → I × Y := Prod.map id f
  have hd : Continuous d := continuous_id.prodMap hf.continuous
  have ho : IsOpenMap d := IsOpenMap.id.prodMap hf.isOpenMap
  let s := Set.range (fun t => (t,p t))
  have hs : IsCompact s := isCompact_range (continuous_id.prodMk p.continuous)
  have hi : Set.InjOn d s := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    have : a = b := congrArg Prod.fst h
    rw [this]
  have hl (x : I × X) : ∃ u ∈ 𝓝 x, Set.InjOn d u := by
    obtain ⟨v,hv,hx,h⟩ := hf.isLocallyInjective x.2
    refine ⟨Prod.snd ⁻¹' v,(hv.preimage continuous_snd).mem_nhds hx,fun _ ha _ hb he =>
      Prod.ext (by have := congrArg Prod.fst he; exact this) (h ha hb (congrArg Prod.snd he))⟩
  obtain ⟨u,hu,hsu,hinj⟩ := hi.exists_isOpen_superset hs (fun _ _ => hd.continuousAt)
    (fun x _ => hl x)
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric (hs.image hd)
    (fun _ : Unit => ho _ hu) (fun _ hy => Set.mem_iUnion.mpr ⟨(),Set.image_mono hsu hy⟩)
  refine ⟨r,hr,fun q hq => ?_⟩
  have hz (t : I) : ∃ x ∈ u, d x = (t,q t) := by
    obtain ⟨_,hb⟩ := h (d (t,p t)) ⟨_,⟨_,rfl⟩,rfl⟩
    exact hb (by simp [Metric.mem_ball,d,Prod.dist_eq,hq])
  choose z hu' hz' using hz
  have hz_cont : Continuous z := by
    constructor
    intro v hv
    have : z ⁻¹' v = (fun t => (t,q t)) ⁻¹' (d '' (v ∩ u)) := by
      ext t
      constructor
      · exact fun h => ⟨z t, ⟨h,hu' t⟩,hz' t⟩
      · rintro ⟨x,⟨hx,hxu⟩,he⟩
        have : x = z t := hinj hxu (hu' t) (he.trans (hz' t).symm)
        exact show z t ∈ v from this ▸ hx
    rw [this]
    exact (ho _ (hv.inter hu)).preimage (continuous_id.prodMk q.continuous)
  refine ⟨⟨_,hz_cont.snd⟩,fun t => ?_,fun t he => ?_⟩
  · have := congrArg Prod.snd (hz' t)
    exact this
  · have hpt : (t,p t) ∈ s := ⟨_,rfl⟩
    have : z t = (t,p t) := hinj (hu' t) (hsu hpt) (by rw [hz',he]; rfl)
    change (z t).2 = _
    rw [this]

lemma perturb_rel {A B : Type} [TopologicalSpace A] [T2Space A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (hf : IsLocalHomeomorph f) (p : C(I, A)) :
    ∃ ε > (0 : ℝ), ∀ q : C(I, B), (∀ t, dist (q t) (f (p t)) < ε) →
      q 0 = f (p 0) → q 1 = f (p 1) →
        ∃ g : C(I, A), g 0 = p 0 ∧ g 1 = p 1 ∧ (∀ t, f (g t) = q t) ∧ p.HomotopicRel g {0,1} := by
  obtain ⟨ε, hε, h⟩ := perturb hf p
  refine ⟨ε, hε, fun q hq h₀ h₁ => ?_⟩
  have := hf.continuous
  let H : C(I × I, B) :=
    ⟨fun z => (z.2 : ℝ) • (q z.1 - f (p z.1)) + f (p z.1), by fun_prop⟩
  have hh s t : dist (H (t,s)) (f (p t)) < ε := by
    rw [dist_eq_norm_sub]
    change ‖_ + f (p t) - _‖ < _
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg s.2.1, ← dist_eq_norm_sub]
    exact (mul_le_of_le_one_left dist_nonneg s.2.2).trans_lt (hq t)
  let J (s : I) : C(I, B) := ⟨fun t => H (t,s), by fun_prop⟩
  choose G hg hpg using fun s => h (J s) (hh s)
  have zero s : G s 0 = p 0 := hpg _ _ (by simp [J, H, h₀])

  have one s : G s 1 = p 1 := hpg _ _ (by simp [J, H, h₁])
  have hc : Continuous (fun z : I × I => G z.2 z.1) :=
    hf.continuous_lift (T2Space.isSeparatedMap _) H (funext fun z => hg _ _)
      (by simp only [zero]; exact continuous_const) (fun s => (G s).continuous)
  refine ⟨G 1, zero 1, one 1, fun t => (hg _ _).trans (by simp [J, H]), ⟨?_⟩⟩
  exact
    { toFun := fun z => G z.1 z.2
      continuous_toFun := hc.comp continuous_swap
      map_zero_left := fun t => hpg _ _ (by simp [J, H])
      map_one_left := fun _ => rfl
      prop' := by
        rintro s t (rfl | ht)
        · exact zero s
        · obtain rfl : t = 1 := ht; exact one s }

open BSD.Plate.GeoOps

variable [Fintype α] [Nonempty α]

lemma rail_approx {ι : Type} [Fintype ι] (p : Way (affineSpace k ι) e α) (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : Sch k) (f : D ⟶ affineSpace k ι) (q : Way D e α), CurveLike D ∧ q.a ≠ q.b ∧
      f.app _ q.a = p.a ∧ f.app _ q.b = p.b ∧ f.app _ q.jet = p.jet ∧
      ∀ j t, dist (AffineSpace.homeo _ e (f.app e (q.path j t)))
        (AffineSpace.homeo _ e (p.path j t)) < ε := by
  obtain ⟨R⟩ : Nonempty (Rail e α) := inferInstance
  let D := spec (algebraMap k R.S)
  let π (i : ι) : C(I, α → ℂ) :=
    ⟨fun t j => AffineSpace.homeo _ _ (p.path j t) i, by fun_prop⟩
  choose w hwv hw₁ hw using fun i => R.approx (π i) (p.jet i) (p.b i)
    (fun j => by dsimp [π]; rw [p.zero, ← p.red]; rfl)
    (fun j => by dsimp [π]; rw [p.one]; rfl) ε hε
  let f : D ⟶ affineSpace k ι := (affineSpace k ι).ofPt w
  let ev j t : R.S →+* ℂ := ((Pi.evalRingHom (fun _ => ℂ) j).comp
    (ContinuousMap.evalAlgHom ℂ _ t).toRingHom).comp R.ev

  let q : Way D e α :=
    { a := ⟨R.left, RingHom.ext fun c => congrArg (DualNum.proj k) (R.jet_const c)⟩
      b := ⟨R.right, RingHom.ext R.right_const⟩
      jet := ⟨R.jet, RingHom.ext R.jet_const⟩
      red := rfl
      path j := ⟨fun t => ⟨ev j t, RingHom.ext fun c => R.ev_const c t j⟩,
        continuous_spec_iff.mpr fun s => (continuous_apply j).comp (R.ev s).continuous⟩
      zero j := Subtype.ext (RingHom.ext fun s => R.start s j)
      one j := Subtype.ext (RingHom.ext fun s => R.finish s j) }
  have hv : f.app _ q.jet = p.jet := funext hwv
  refine ⟨D, f, q, ?_, fun h => R.ne (congrArg Subtype.val h),
    ?_, funext hw₁, hv, fun j t => (dist_pi_lt_iff hε).mpr fun i => hw i t j⟩
  · have : IsAffine D.scheme.left := spec_isAffine _
    refine ⟨inferInstance, (prop_model_iff (@SmoothOfRelativeDimension 1) (specModel _) _).mp
      ((HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ?_)⟩
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr R.smooth)
  · rw [← p.red, ← hv, ← f.naturality, q.red]; rfl

omit [Fintype α] [Nonempty α] in
def Match (p q : Way X e α) : Prop :=
  q.a = p.a ∧ q.b = p.b ∧ q.jet = p.jet ∧
    ∀ i, (p.path i).HomotopicRel (q.path i) {0,1}

omit [Fintype α] [Nonempty α] in
lemma Match.map {p q : Way X e α} (h : Match p q) (f : X ⟶ Y) :
    Match (p.map f) (q.map f) :=
  ⟨congrArg (f.app _) h.1, congrArg (f.app _) h.2.1, congrArg (f.app _) h.2.2.1,
    fun i => (h.2.2.2 i).comp_continuousMap ⟨_, f.continuous_app e⟩⟩

lemma chart {W : Sch k} {ι : Type} [Fintype ι]
    (j : W ⟶ affineSpace k ι) (het : Etale j.scheme.left)
    (ha : IsAffineHom j.scheme.left) (p : Way W e α) :
    ∃ (C : Sch k) (f : C ⟶ W) (q : Way C e α),
      C.IsAffineCurve ∧ q.a ≠ q.b ∧ Match p (q.map f) := by
  have : IsAffine (affineSpace k ι).scheme.left := affineSpace_isAffine _ _
  have := isAffine_of_isAffineHom j.scheme.left
  have := t2Space_pt W e
  let π := AffineSpace.homeo ι e
  choose ε hε h using fun i => perturb_rel
    (π.isLocalHomeomorph.comp (j.isLocalHomeomorph_app e)) (p.path i)
  obtain ⟨m, hm⟩ := Finite.exists_min ε
  obtain ⟨D, f, q, hD, hne, ha', hb', hv', hd⟩ :=
    rail_approx (p.map j) (ε m) (hε m)

  have h₀ i : f.app e (q.path i 0) = j.app e (p.path i 0) := by
    rw [q.zero, p.zero]; unfold geometric
    rw [f.naturality, j.naturality, ha']; rfl
  have h₁ i : f.app e (q.path i 1) = j.app e (p.path i 1) := by
    rw [q.one, p.one]; unfold geometric
    rw [f.naturality, j.naturality, hb']; rfl
  choose g g₀ g₁ hg hgp using fun i => h i
    ⟨_, π.continuous.comp ((q.map f).path i).continuous⟩
    (fun t => (hd i t).trans_le (hm i)) (congrArg π (h₀ i)) (congrArg π (h₁ i))
  let p' : Way W e α := { p with
    path := g, zero i := (g₀ i).trans (p.zero i), one i := (g₁ i).trans (p.one i) }
  let r := p'.lift q j f ha'.symm hb'.symm hv'.symm (fun i t => π.injective (hg i t))
  obtain ⟨C, i, s, hc, he⟩ := component (hD.pull j ha het f) r
  refine ⟨C, i ≫ fiberFst j f, s, hc, ?_, ?_⟩
  · intro h
    apply hne
    change (fiberSnd j f).app _ r.a = (fiberSnd j f).app _ r.b
    rw [← he]
    exact congrArg _ (congrArg _ h)
  · change Match p ((s.map i).map (fiberFst j f))
    rw [he]
    exact ⟨rfl,rfl,rfl,hgp⟩

open TruncPath

public theorem throughPaths (X : Sch k) [Smooth X.scheme.hom] [IsAffine X.scheme.left]
    (e : k →+* ℂ) (x y : X.pts k) (v : X.pts (DualNumber k))
    (hv : X.map (DualNum.proj k) rfl v = x)
    (p : α → Arc (X.geometric e x) (X.geometric e y)) :
    ∃ (C : Sch k), C.IsAffineCurve ∧
      ∃ (a b : C.pts k) (w : C.pts (DualNumber k)) (f : C ⟶ X)
        (_ : f.onPts _ w = v) (_ : f.onPts _ a = x) (_ : f.onPts _ b = y)
        (ha : f.app e (C.geometric e a) = X.geometric e x)
        (hb : f.app e (C.geometric e b) = X.geometric e y)
        (q : α → Arc (C.geometric e a) (C.geometric e b)),
        C.map (DualNum.proj k) rfl w = a ∧ a ≠ b ∧
          ∀ i, send ⟨_, f.continuous_app e⟩ ha hb (q i) = p i := by
  choose g hg using fun i => Path.Homotopic.Quotient.mk_surjective (p i)
  let P : Way X e α :=
    ⟨x,y,v,hv,fun i => (g i).toContinuousMap,fun i => (g i).source,fun i => (g i).target⟩
  obtain ⟨n, W, j, i, r, hj, ha, hr⟩ := exists_tube X
  obtain ⟨C, f, q, hc, hne, h⟩ := chart j hj ha (P.map i)
  let k' := f ≫ r
  have h' : Match (P.map (i ≫ r)) (q.map k') := h.map r
  rw [hr] at h'
  obtain ⟨hx,hy,hv',hp⟩ : Match P (q.map k') := h'
  change k'.app _ q.a = x at hx
  change k'.app _ q.b = y at hy
  have ha : k'.app e (C.geometric e q.a) = X.geometric e x := by
    unfold geometric; rw [k'.naturality,hx]
  have hb : k'.app e (C.geometric e q.b) = X.geometric e y := by
    unfold geometric; rw [k'.naturality,hy]
  refine ⟨C,hc,q.a,q.b,q.jet,k',hv',hx,hy,ha,hb,
    fun i => .mk ⟨q.path i,q.zero i,q.one i⟩,q.red,hne,fun i => ?_⟩
  rw [← hg]
  symm
  exact Quotient.sound (hp i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey.Impl
