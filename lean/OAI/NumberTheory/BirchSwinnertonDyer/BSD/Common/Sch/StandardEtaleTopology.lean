module
import Mathlib.RingTheory.Unramified.LocalStructure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Standard étale maps and analytification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology Polynomial

set_option autoImplicit false

namespace BSD.Common.Sch.StandardEtale

open scoped Analytic

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace K E]

/-! ## Following simple roots analytically -/

private theorem implicit_root [CompleteSpace E] [FiniteDimensional K E] {p : E × K → K} {a : E} {x : K}
    (hp : AnalyticAt K p (a,x)) (he : p (a,x) = 0)
    {d : K} (hd : HasDerivAt (fun t => p (a,t)) d x) (hne : d ≠ 0) :
    ∃ r : E → K, AnalyticAt K r a ∧ r a = x ∧
      (∀ᶠ b in 𝓝 a, p (b, r b) = 0) ∧
      ∀ᶠ z in 𝓝 (a,x), p z = 0 → z.2 = r z.1 := by
  let D := (ContinuousLinearMap.fst K E K).prod (fderiv K p (a,x))
  have hi : D.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ h
    have hu : u = 0 := congrArg Prod.fst h
    subst u
    have h₁ := hp.hasStrictFDerivAt.hasFDerivAt.comp x
      ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
    have eq : (fderiv K p (a,x)) (0,v) = v * d :=
      DFunLike.congr_fun (h₁.unique hd.hasFDerivAt) v
    exact Prod.ext rfl ((mul_eq_zero.mp (eq.symm.trans (congrArg Prod.snd h))).resolve_right hne)
  let i := ContinuousLinearEquiv.ofBijective D hi
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi)))
  have hf : HasStrictFDerivAt (fun z => (z.1, p z)) i.toContinuousLinearMap (a,x) :=
    hasStrictFDerivAt_fst.prodMk hp.hasStrictFDerivAt
  let e := hf.toOpenPartialHomeomorph _
  have hsrc : (a,x) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have ha : AnalyticAt K e.symm (a,0) := by
    rw [show (a,0) = e (a,x) from Prod.ext rfl he.symm]
    exact e.analyticAt_symm' hsrc (analyticAt_fst.prod hp) hf.hasFDerivAt.fderiv
  have ht : (a,0) ∈ e.target := (show e (a,x) = (a,0) from Prod.ext rfl he) ▸ e.map_source hsrc
  refine ⟨fun b => (e.symm (b,0)).2, (analyticAt_snd.comp ha).comp (f := fun b => (b,0))
    (analyticAt_id.prod analyticAt_const),
    ?_, ?_, ?_⟩
  · dsimp only
    rw [show (a,0) = e (a,x) from Prod.ext rfl he.symm, e.left_inv hsrc]
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (e.open_target.mem_nhds ht)] with b hb
    have h := e.right_inv (show (b,0) ∈ e.target from hb)
    rw [show (b,(e.symm (b,0)).2) = e.symm (b,0) from
      Prod.ext (congrArg Prod.fst h).symm rfl]
    exact congrArg Prod.snd h
  · filter_upwards [e.open_source.mem_nhds hsrc] with z hz eq
    rw [show (z.1,0) = e z from Prod.ext rfl eq.symm, e.left_inv hz]

variable {a : R →+* A} {b : R →+* B} {f : R →+* K}

/-- Follow a simple root as the coefficients vary with a point of the base. -/
lemma root (p : A[X]) (y : (spec a).pt f) (x : K)
    (he : eval₂ y.val x p = 0) (hd : eval₂ y.val x p.derivative ≠ 0) :
    ∃ r : (spec a).pt f → K, r y = x ∧ ContinuousAt r y ∧
      (∀ᶠ z in 𝓝 y, eval₂ z.val (r z) p = 0) ∧
      (∀ᶠ z in 𝓝 (y,x), eval₂ z.1.val z.2 p = 0 → z.2 = r z.1) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace K E] {w : E → (spec a).pt f} {t : E},
        w t = y → (spec a).AnalyticPtAt w t → AnalyticAt K (fun s => r (w s)) t := by
  let n := Fin (p.natDegree + 1)
  let c (z : (spec a).pt f) (i : n) := z.val (p.coeff i.val)
  let P (z : (n → K) × K) := ∑ i, z.1 i * z.2 ^ i.val
  have eq z t : P (c z,t) = eval₂ z.val t p := by
    rw [eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hp : AnalyticAt K P (c y,x) := Finset.analyticAt_fun_sum _ (fun i _ =>
    (((ContinuousLinearMap.proj i : (n → K) →L[K] K).analyticAt _).comp analyticAt_fst).mul
      (analyticAt_snd.pow _))
  have hD : HasDerivAt (fun t => P (c y,t)) (eval₂ y.val x p.derivative) x := by
    simp_rw [eq]
    simpa only [derivative_map, eval_map] using (p.map y.val).hasDerivAt x
  obtain ⟨r,hr,hx,h,h'⟩ := implicit_root hp ((eq _ _).trans he) hD hd
  have hc : Continuous c := continuous_pi (fun _ => continuous_spec _)
  refine ⟨r ∘ c, hx, hr.continuousAt.comp hc.continuousAt, ?_, ?_, ?_⟩
  · filter_upwards [(hc.tendsto _).eventually h] with z hz
    exact (eq _ _).symm.trans hz
  · filter_upwards [(((hc.comp continuous_fst).prodMk continuous_snd).tendsto _).eventually h']
      with z hz
    exact fun e => hz ((eq _ _).trans e)
  · rintro E _ _ w t rfl hw
    exact hr.comp (f := c ∘ w) (AnalyticAt.pi (fun _ => analyticPtAt_spec.mp hw _))

omit [CompleteSpace K] in
lemma continuous_eval (p : A[X]) :
    Continuous (fun z : (spec a).pt f × K => eval₂ z.1.val z.2 p) := by
  simp_rw [eval₂_eq_sum_range]
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_spec _).comp continuous_fst).mul (continuous_snd.pow _))

omit [CompleteSpace K] in
lemma analytic_eval (p : A[X]) {w : E → (spec a).pt f} {r : E → K} {t : E}
    (hw : (spec a).AnalyticPtAt w t) (hr : AnalyticAt K r t) :
    AnalyticAt K (fun s => eval₂ (w s).val (r s) p) t := by
  simp_rw [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticPtAt_spec.mp hw _).mul (hr.pow _))

variable [Algebra A B] (P : StandardEtalePresentation A B)
  (h : (algebraMap A B).comp a = b)

local notation "π" => NatHom.app (specMap (algebraMap A B) h) f

omit [CompleteSpace K] in
lemma at_root (x : (spec b).pt f) :
    eval₂ (π x).val (x.val P.x) P.f = 0 ∧
    eval₂ (π x).val (x.val P.x) P.f.derivative ≠ 0 ∧
    eval₂ (π x).val (x.val P.x) P.g ≠ 0 := by
  let := (π x).val.toAlgebra
  let j : B →ₐ[A] K := { x.val with commutes' := fun _ => rfl }
  have ht := P.hasMap.map j
  exact ⟨ht.1, ht.isUnit_derivative_f.ne_zero, ht.2.ne_zero⟩

omit [CompleteSpace K] in
lemma lift_root (y : (spec a).pt f) (t : K) (he : eval₂ y.val t P.f = 0)
    (hne : eval₂ y.val t P.g ≠ 0) :
    ∃ x : (spec b).pt f, π x = y ∧ x.val P.x = t := by
  let := y.val.toAlgebra
  have ht : P.P.HasMap t := ⟨he, isUnit_iff_ne_zero.mpr hne⟩
  let j := (P.P.lift t ht).comp P.equivRing.toAlgHom
  have hj : j.toRingHom.comp (algebraMap A B) = y.val := j.comp_algebraMap
  refine ⟨⟨j.toRingHom, by rw [← h, ← RingHom.comp_assoc, hj, y.property]⟩, Subtype.ext hj, ?_⟩
  change P.P.lift t ht (P.equivRing P.x) = t
  simp

omit [CompleteSpace K] in
lemma coord_formula (s : B) :
    ∃ (p : A[X]) (n : ℕ), ∀ x : (spec b).pt f,
      x.val s = eval₂ (π x).val (x.val P.x) p / (eval₂ (π x).val (x.val P.x) P.g)^n := by
  obtain ⟨p,n,e⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  refine ⟨p,n,fun x => ?_⟩
  let := (π x).val.toAlgebra
  let j : B →ₐ[A] K := { x.val with commutes' := fun _ => rfl }
  refine (eq_div_iff (pow_ne_zero n (at_root P h x).2.2)).mpr ?_
  change j s * aeval (j P.x) P.g ^ n = aeval (j P.x) p
  rw [aeval_algHom_apply, aeval_algHom_apply, ← map_pow, ← map_mul, e]

include P

lemma analytic {z : E → (spec b).pt f} {t : E}
    (hz : ContinuousAt z t)
    (hw : (spec a).AnalyticPtAt (fun s => π (z s)) t) :
    (spec b).AnalyticPtAt z t := by
  obtain ⟨he,hd,hg⟩ := at_root P h (z t)
  obtain ⟨r,-,-,-,hu,ha⟩ := root P.f _ _ he hd
  have hc : ContinuousAt (fun s => (z s).val P.x) t :=
    (continuous_spec _).continuousAt.comp hz
  have hx : AnalyticAt K (fun s => (z s).val P.x) t := by
    refine (ha (w := fun s => π (z s)) (t := t) rfl hw).congr ?_
    filter_upwards [(hw.continuousAt.prodMk hc).eventually hu] with s hs
    exact (hs (at_root P h (z s)).1).symm
  rw [analyticPtAt_spec]
  intro s
  obtain ⟨p,n,e⟩ := coord_formula (f := f) P h s
  simp_rw [e]
  exact (analytic_eval p hw hx).div ((analytic_eval P.g hw hx).pow n) (pow_ne_zero n hg)

lemma isOpen : IsOpenMap π := by
  apply IsOpenMap.of_nhds_le
  intro x
  have : Nonempty ((spec b).pt f) := ⟨x⟩
  obtain ⟨he,hd,hg⟩ := at_root P h x
  obtain ⟨r,hr,hc,hf,-,-⟩ := root P.f _ _ he hd
  have ht := (tendsto_id (α := (spec a).pt f)).prodMk_nhds hc.tendsto
  rw [hr] at ht
  let Q y z := π z = y ∧ z.val P.x = r y
  let z y := Classical.epsilon (Q y)
  have hz : ∀ᶠ y in 𝓝 (π x), Q y (z y) := by
    filter_upwards [hf, (((continuous_eval P.g).tendsto _).comp ht).eventually
      (eventually_ne_nhds hg)] with y e g
    exact Classical.epsilon_spec (lift_root P h y (r y) e g)
  have hz' : Tendsto z (𝓝 (π x)) (𝓝 x) := by
    rw [tendsto_spec_iff]
    intro s
    obtain ⟨p,n,e⟩ := coord_formula (f := f) P h s
    simp_rw [e]
    refine ((((continuous_eval p).tendsto _).comp ht).div
      ((((continuous_eval P.g).tendsto _).comp ht).pow n) (pow_ne_zero n hg)).congr' ?_
    filter_upwards [hz] with y hy
    rw [hy.1, hy.2]
    rfl
  refine le_trans ?_ (Filter.map_mono (m := π) hz')
  rw [Filter.map_map, Filter.map_congr
    (show π ∘ z =ᶠ[_] id from hz.mono (fun _ hy => hy.1)), Filter.map_id]

lemma localHomeo : IsLocalHomeomorph π := by
  have hc := (specMap _ h).continuous_app f
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨he,hd,-⟩ := at_root P h x
  obtain ⟨r,-,-,-,hu,-⟩ := root P.f _ _ he hd
  have h' : ∀ᶠ z in 𝓝 x, z.val P.x = r (π z) := by
    filter_upwards [((hc.prodMk (continuous_spec P.x)).tendsto x).eventually hu] with z hz
    exact hz (at_root P h z).1
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h'
  refine ⟨U, ho.mem_nhds hx, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ ((isOpen P h).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨y,hy⟩ ⟨z,hz⟩ (e : π y = π z)
  refine Subtype.ext (Subtype.ext (RingHom.ext fun s => ?_))
  obtain ⟨p,n,eq⟩ := coord_formula (f := f) P h s
  change y.val s = z.val s
  rw [eq, eq, hU hy, hU hz, e]

end BSD.Common.Sch.StandardEtale

/-! ## Standard étale neighborhoods -/

namespace BSD.Common.Sch

variable {R A B S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]

def StandardEtale (i : A →+* B) : Prop :=
  letI := i.toAlgebra
  Algebra.IsStandardEtale A B

lemma exists_standardEtale (i : A →+* B) (hi : i.Etale) [IsLocalRing S] (j : B →+* S) :
    ∃ s, IsUnit (j s) ∧ StandardEtale ((algebraMap B (Localization.Away s)).comp i) := by
  let := i.toAlgebra
  have : Algebra.Etale A B := hi
  obtain ⟨s,hs,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A)
    ((IsLocalRing.maximalIdeal S).comap j)
  refine ⟨s, not_not.mp hs, ?_⟩
  change StandardEtale ((algebraMap B _).comp (algebraMap A B))
  rw [← IsScalarTower.algebraMap_eq]
  rw [StandardEtale, toAlgebra_algebraMap]
  exact h

variable {X Y : Sch R}

lemma AffChart.MapsTo.commSq {c : X.AffChart} {d : Y.AffChart} {u : X ⟶ Y}
    (h : c.MapsTo u d) :
    c.hom ≫ u = specMap _ h.triangle ≫ d.hom := by
  rw [hom, hom, specMap_ofPt, h.app_pt, ofPt_comp]

lemma NatHom.exists_standardEtale (u : X ⟶ Y) [hu : Etale u.scheme.left]
    [IsLocalRing S] {f : R →+* S} (x : X.pt f) :
    ∃ (c : X.AffChart) (d : Y.AffChart) (h : c.MapsTo u d),
      c.contains x ∧ StandardEtale h.map := by
  obtain ⟨d,hd⟩ := Y.exists_affChart_contains (u.app _ x)
  obtain ⟨c,hx,h⟩ := AffChart.exists_mapsTo hd
  obtain ⟨s,hs,e⟩ := Sch.exists_standardEtale h.map (h.ringProp (@Etale) hu) (c.lift hx)
  exact ⟨_, _, h.away s, (c.contains_away_iff _ hx).mpr hs, by rwa [h.map_away]⟩

/-! ## Étale morphisms -/

namespace EtaleImpl

open scoped Analytic

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace K E]

theorem isLocalHomeomorph_app (u : X ⟶ Y) [Etale u.scheme.left] (f : R →+* K) :
    IsLocalHomeomorph (u.app f) := by
  intro x
  obtain ⟨c,d,h,hx,he⟩ := u.exists_standardEtale x
  let := h.map.toAlgebra
  obtain ⟨⟨P⟩⟩ := he
  have k : IsLocalHomeomorph (u.app f ∘ c.hom.app f) := by
    change IsLocalHomeomorph ((c.hom ≫ u).app f)
    rw [h.commSq]
    exact (d.isOpenEmbedding f).isLocalHomeomorph.comp (StandardEtale.localHomeo P h.triangle)
  exact IsLocalHomeomorphOn.of_comp_right (s := Set.univ) k.isLocalHomeomorphOn
    (c.isOpenEmbedding f).isLocalHomeomorph.isLocalHomeomorphOn
    x ⟨_, True.intro, c.app_liftPt hx⟩

theorem analyticPtAt_of_etale (u : X ⟶ Y) [Etale u.scheme.left] {f : R →+* K}
    {x : E → X.pt f} {a : E} (hc : ContinuousAt x a)
    (ha : Y.AnalyticPtAt (fun t => u.app f (x t)) a) :
    X.AnalyticPtAt x a := by
  obtain ⟨c,d,h,hx,he⟩ := u.exists_standardEtale (x a)
  obtain ⟨z,hz⟩ := exists_eventually_lift
    ((hc.eventually (c.eventually_contains hx)).mono
      (fun _ ht => (c.contains_iff_range _).mp ht))
  have h' : ContinuousAt z a :=
    (c.isOpenEmbedding f).isInducing.continuousAt_iff.mpr (hc.congr hz.symm)
  have k : Y.AnalyticPtAt (fun t => (c.hom ≫ u).app f (z t)) a :=
    ha.congr (hz.symm.mono (fun _ e => congrArg (u.app f) e))
  rw [h.commSq] at k
  let := h.map.toAlgebra
  obtain ⟨⟨P⟩⟩ := he
  exact ((StandardEtale.analytic P h.triangle h'
    (d.hom.analyticPtAt_iff.mpr k)).app c.hom).congr hz

end EtaleImpl
end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
