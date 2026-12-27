module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Order.Filter.FilterProduct

/-!
# Universal closedness and properness on points

For a proper normed field `K`, a universally closed morphism (in particular a proper
morphism) induces a proper map on `K`-points. We use the valuative criterion.
Any ultrafilter gives a valuation on the ultrapower of K; its ring of integers
consists of germs that converge against the ultrafilter. We first represent an
ultrafilter of points by a point valued in a product ring, after restricting to
an affine chart; then the chartwise notion of convergence is reflected by
specialization of the point over the ultrapower.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common.Sch

open scoped Analytic

variable {R : Type} [CommRing R] {X Y : Sch R}

theorem NatHom.valuation_lift (u : X ⟶ Y) [h : UniversallyClosed u.scheme.left]
    {A K : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    {a : R →+* A} {b : R →+* K}
    (w : (algebraMap A K).comp a = b) (x : X.pt b) (y : Y.pt a)
    (he : Y.map _ w y = u.app b x) :
    ∃ z : X.pt a, X.map _ w z = x ∧ u.app a z = y := by
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  have hs : X.probe x ≫ u.scheme.left = spMap (algebraMap A K) ≫ Y.probe y := by
    rw [← probe_map _ w, he, probe_app]
  obtain ⟨l,hl,h'⟩ := (h.1
    { R := A, K := K, i₁ := X.probe x, i₂ := Y.probe y, commSq := ⟨hs⟩ }).exists_lift
  change Spec (.of A) ⟶ X.scheme.left at l
  change l ≫ u.scheme.left = Y.probe y at h'
  have hover : l ≫ X.scheme.hom = spMap a := by
    rw [← Over.w u.scheme, ← Category.assoc, h', probe_over]
  obtain ⟨z,hz⟩ := exists_probe_of_over _ hover
  refine ⟨z, X.probe_injective ?_, Y.probe_injective ?_⟩
  · rw [probe_map, hz]
    exact hl
  · rw [probe_app, hz, h']

namespace ProperTopology

variable {K I : Type} [NormedField K] {F : Ultrafilter I}
local notation "L" => Germ (F : Filter I) K

lemma converge_unique {x : L} {a b : K} : x.Tendsto (𝓝 a) → x.Tendsto (𝓝 b) → a = b :=
  Germ.inductionOn x fun _ => tendsto_nhds_unique

lemma converge_add {x y : L} {a b : K} :
    x.Tendsto (𝓝 a) → y.Tendsto (𝓝 b) → (x+y).Tendsto (𝓝 (a+b)) :=
  Germ.inductionOn₂ x y fun _ _ => Tendsto.add

lemma converge_mul {x y : L} {a b : K} :
    x.Tendsto (𝓝 a) → y.Tendsto (𝓝 b) → (x*y).Tendsto (𝓝 (a*b)) :=
  Germ.inductionOn₂ x y fun _ _ => Tendsto.mul

lemma converge_neg {x : L} {a : K} :
    x.Tendsto (𝓝 a) → (-x).Tendsto (𝓝 (-a)) :=
  Germ.inductionOn x fun _ => Tendsto.neg

lemma converge_zero : (0 : L).Tendsto (𝓝 0) := tendsto_const_nhds
lemma converge_one : (1 : L).Tendsto (𝓝 1) := tendsto_const_nhds

variable [ProperSpace K]

lemma converge_bounded {f : I → K} (h : ∀ᶠ i in F, ‖f i‖ ≤ 1) :
    ∃ a, (f : L).Tendsto (𝓝 a) := by
  have h' : ∀ᶠ i in F, f i ∈ Metric.closedBall 0 1 := by simpa
  obtain ⟨a,-,ha⟩ := (isCompact_closedBall (0 : K) 1).ultrafilter_le_nhds (F.map f)
    (le_principal_iff.mpr h')
  exact ⟨a,ha⟩

variable (F K) in
def integers : ValuationSubring L where
  carrier := {x | ∃ a, x.Tendsto (𝓝 a)}
  zero_mem' := ⟨_, converge_zero⟩
  one_mem' := ⟨_, converge_one⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, converge_add h k⟩
  mul_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, converge_mul h k⟩
  neg_mem' := by rintro _ ⟨_,h⟩; exact ⟨_, converge_neg h⟩
  mem_or_inv_mem' x := Germ.inductionOn x fun f => by
    rcases F.em (fun i => ‖f i‖ ≤ 1) with h|h
    · exact .inl (converge_bounded h)
    · right
      refine converge_bounded (f := fun i => (f i)⁻¹) ?_
      filter_upwards [h] with i hi
      simpa using (inv_lt_one_of_one_lt₀ (lt_of_not_ge hi)).le

local notation "B" => integers K F

lemma exists_converge (x : B) : ∃ a, (x.val).Tendsto (𝓝 a) := x.property

def residue : B →+* K where
  toFun x := (exists_converge x).choose
  map_zero' := converge_unique (exists_converge _).choose_spec converge_zero
  map_one' := converge_unique (exists_converge _).choose_spec converge_one
  map_add' x y := converge_unique (exists_converge _).choose_spec
    (converge_add (exists_converge x).choose_spec (exists_converge y).choose_spec)
  map_mul' x y := converge_unique (exists_converge _).choose_spec
    (converge_mul (exists_converge x).choose_spec (exists_converge y).choose_spec)

lemma converge (x : B) : (x.val).Tendsto (𝓝 (residue x)) :=
  (exists_converge x).choose_spec

variable {f : R →+* K}
local notation "A" => (I → K)

variable (I f) in
abbrev ambient : R →+* A := (Pi.constRingHom I K).comp f

abbrev ev (i : I) : A →+* K := Pi.evalRingHom _ i
abbrev eval (p : X.pt (ambient I f)) (i : I) : X.pt f := X.map (ev i) rfl p

abbrev proj : A →+* L := Germ.coeRingHom _

variable (F f) in
abbrev generic : R →+* L := proj.comp (ambient I f)

variable (F) in
abbrev genericPt (p : X.pt (ambient I f)) : X.pt (generic F f) := X.map proj rfl p

variable (F f) in
abbrev integral : R →+* B :=
  (generic F f).codRestrict _ (fun x => ⟨f x, tendsto_const_nhds⟩)

lemma residue_integral : residue.comp (integral F f) = f :=
  RingHom.ext fun _ => converge_unique (converge _) tendsto_const_nhds

abbrev fraction (q : X.pt (integral F f)) : X.pt (generic F f) :=
  X.map (algebraMap B L) rfl q

abbrev reduction (q : X.pt (integral F f)) : X.pt f :=
  X.map residue residue_integral q

lemma exists_integral (p : X.pt (ambient I f)) (x : X.pt f)
    (ht : Tendsto (eval p) F (𝓝 x)) (c : X.AffChart)
    (hp : c.contains p) (hx : c.contains x) :
    ∃ q : X.pt (integral F f), fraction q = genericPt F p ∧ reduction q = x := by
  have h (s : c.S) : Tendsto (c.lift hp s) F (𝓝 (c.lift hx s)) := by
    have eq : (fun i => c.coord s (eval p i)) = c.lift hp s := by
      funext i
      rw [eval, c.coord_map hp, c.coord_of_contains hp]
      rfl
    rw [← eq, ← c.coord_of_contains hx]
    exact ((c.tendsto_iff hx).mp ht).2 s
  let k : c.S →+* B :=
    (proj.comp (c.lift hp)).codRestrict _ (fun s => ⟨_, h s⟩)
  have w : k.comp c.a = integral F f := by
    refine RingHom.ext fun r => Subtype.ext ?_
    exact congrArg (proj (F := F)) (RingHom.congr_fun (c.lift_a hp) r)
  have wk : residue.comp k = c.lift hx :=
    RingHom.ext fun s => converge_unique (converge _) (h s)
  refine ⟨X.map k w c.pt, ?_, ?_⟩
  · rw [fraction, X.map_map, genericPt]
    exact (X.map_map _ (c.lift_a hp) proj rfl c.pt).symm.trans (by rw [c.map_lift])
  · exact (X.map_map_eq wk c.pt).trans (c.map_lift hx)

omit [ProperSpace K] in
lemma cutoff (p : X.pt (ambient I f)) (c : X.AffChart) (hp : c.contains (genericPt F p)) :
    ∃ p', c.contains p' ∧ eval p' =ᶠ[F] eval p ∧ genericPt F p' = genericPt F p := by
  classical
  obtain ⟨s,hs,h⟩ := c.hom.exists_unit p proj rfl ((c.contains_iff_range _).mp hp)
  have hs' : ∀ᶠ i in F, s i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun e => hs.ne_zero (Germ.coe_eq.mpr e))
  obtain ⟨i₀,hi₀⟩ := hs'.exists
  let m i := if s i ≠ 0 then i else i₀
  have hm : ∀ᶠ i in F, m i = i := hs'.mono fun _ hi => _root_.ite_eq_left hi
  let j : A →+* A := RingHom.pi (fun i => ev (m i))
  have hj : IsUnit (j s) := by
    refine isUnit_iff_exists_inv.mpr ⟨(j s)⁻¹, funext fun i => mul_inv_cancel₀ ?_⟩
    change s (m i) ≠ 0
    unfold m
    split <;> assumption
  refine ⟨X.map j rfl p, (c.contains_iff_range _).mpr (h j rfl hj), ?_, ?_⟩
  · filter_upwards [hm] with i hi
    apply X.map_map_eq
    change ev (m i) = ev i
    rw [hi]
  · apply X.map_map_eq
    refine RingHom.ext fun a => Germ.coe_eq.mpr ?_
    exact hm.mono fun i hi => congrArg a hi

lemma tendsto_reduction (p : X.pt (ambient I f)) (q : X.pt (integral F f))
    (e : genericPt F p = fraction q) :
    Tendsto (eval p) F (𝓝 (reduction q)) := by
  obtain ⟨c,hq⟩ := X.exists_affChart_contains q
  obtain ⟨p',hp',he,he'⟩ := cutoff (F := F) p c (by rw [e]; exact c.contains_map hq _ _)
  refine (tendsto_congr' he).mp ?_
  rw [c.tendsto_iff (c.contains_map hq _ _)]
  refine ⟨Eventually.of_forall (fun i => c.contains_map hp' _ _), fun s => ?_⟩
  have eq : (fun i => c.coord s (eval p' i)) = c.coord s p' :=
    funext fun i => c.coord_map hp' (ev i) rfl s
  rw [eq, c.coord_map hq]
  change (proj (F := F) _).Tendsto _
  have e' : X.map proj rfl p' = X.map (g := generic F f) (algebraMap B L) rfl q := he'.trans e
  rw [← c.coord_map hp' proj rfl, e', c.coord_map hq]
  exact converge _

omit [ProperSpace K] in
lemma represent (x : I → X.pt f) (d : X.AffChart) (hx : ∀ᶠ i in F, d.contains (x i)) :
    ∃ p : X.pt (ambient I f), d.contains p ∧ eval p =ᶠ[F] x := by
  classical
  obtain ⟨i₀,h₀⟩ := hx.exists
  let t i := if hi : d.contains (x i) then d.liftPt hi else d.liftPt h₀
  let k : d.S →+* A := RingHom.pi (fun i => (t i).val)
  have w : k.comp d.a = ambient I f :=
    RingHom.ext fun r => funext fun i => RingHom.congr_fun (t i).property r
  refine ⟨_, d.contains_map_pt k w, ?_⟩
  filter_upwards [hx] with i hi
  refine (X.map_map_eq ?_ d.pt).trans (d.map_lift hi)
  change (t i).val = _
  rw [show t i = d.liftPt hi from _root_.dite_eq_left hi]
  rfl

variable (u : X ⟶ Y) [UniversallyClosed u.scheme.left]
  (x : I → X.pt f) (y : Y.pt f)

omit [ProperSpace K] in
lemma represent_map (h : Tendsto (u.app f ∘ x) F (𝓝 y))
    (c : Y.AffChart) (hc : c.contains y) :
    ∃ p : X.pt (ambient I f), c.contains (u.app _ p) ∧ eval p =ᶠ[F] x := by
  have h' : Tendsto u.scheme.left (F.map (X.support ∘ x)) (𝓝 (Y.support y)) :=
    tendsto_map'_iff.mpr
      ((((Y.continuous_support f).tendsto y).comp h).congr (fun i => support_app u (x i)))
  obtain ⟨z,e,hz⟩ := u.scheme.left.isProperMap.ultrafilter_le_nhds_of_tendsto h'
  have hz' : z ∈ u.scheme.left ⁻¹ᵁ c.opens := by
    change u.scheme.left z ∈ c.opens
    rw [e, ← c.contains_iff]
    exact hc
  obtain ⟨d,hd,hsub⟩ := exists_affChart_le hz'
  have hx : ∀ᶠ i in F, d.contains (x i) := by
    simp_rw [d.contains_iff]
    exact hz (d.opens.isOpen.mem_nhds hd)
  obtain ⟨p,hp,he⟩ := represent x d hx
  refine ⟨p, ?_, he⟩
  rw [AffChart.contains, probe_app]
  rintro _ ⟨z',rfl⟩
  exact hsub (hp ⟨_, rfl⟩)

lemma exists_limit (h : Tendsto (u.app f ∘ x) F (𝓝 y)) :
    ∃ z : X.pt f, u.app f z = y ∧ Tendsto x F (𝓝 z) := by
  obtain ⟨c,hc⟩ := Y.exists_affChart_contains y
  obtain ⟨p,hp,he⟩ := represent_map u x y h c hc
  have ht : Tendsto (eval (u.app _ p)) F (𝓝 y) := h.congr' <|
    he.symm.mono fun i hi => (congrArg (u.app f) hi).trans (u.naturality (ev i) rfl p)
  obtain ⟨q,hq,hq'⟩ := exists_integral _ _ ht c hp hc
  obtain ⟨z,hz,e⟩ := u.valuation_lift rfl (genericPt F p) q
    (hq.trans (u.naturality proj rfl p).symm)
  refine ⟨reduction z, ?_, (tendsto_reduction p z hz.symm).congr' he⟩
  rw [reduction, u.naturality, e]
  exact hq'

end ProperTopology

variable {K : Type} [NormedField K] [ProperSpace K]

/-- Universal closedness gives a proper map on points over a proper normed field.
No finiteness or separatedness hypotheses are needed. -/
theorem NatHom.isProperMap_app (u : X ⟶ Y) [UniversallyClosed u.scheme.left]
    (f : R →+* K) : IsProperMap (u.app f) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨u.continuous_app f, ?_⟩
  intro F y h
  simpa only [tendsto_id'] using ProperTopology.exists_limit u id y (F := F) h

theorem compactSpace_pt_of_universallyClosed (X : Sch R) [h : UniversallyClosed X.scheme.hom]
    (f : R →+* K) : CompactSpace (X.pt f) := by
  let u : X ⟶ spec (.id R) := ⟨fun a _ => ⟨a,rfl⟩, fun _ w _ => Subtype.ext w.symm⟩
  have : IsIso (spec (.id R)).scheme.hom := by
    refine @IsIso.of_isIso_comp_left _ _ _ _ _ ((spec (.id R)).probe (specId _)) _ _ ?_
    rw [probe_over, spMap_id]
    infer_instance
  rw [← Over.w u.scheme] at h
  have : UniversallyClosed u.scheme.left :=
    (MorphismProperty.cancel_right_of_respectsIso (@UniversallyClosed) _ _).mp h
  refine ⟨?_⟩
  have e : (u.app f) ⁻¹' {⟨f,rfl⟩} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  rw [← e]
  exact (u.isProperMap_app f).isCompact_preimage isCompact_singleton

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.isProperMap_app {G H : GS R} (u : G ⟶ H)
    [h : UniversallyClosed u.scheme.left] (f : R →+* K) : IsProperMap (u.app f) := by
  have : UniversallyClosed u.space.scheme.left := h
  exact u.space.isProperMap_app f

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
