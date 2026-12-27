module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles

open BSD.Common CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {P : Profile R} {X Y Z : Sch R}


namespace Candidate

variable (d : Candidate P)

theorem range_iff (s : Spark R) (l : d.I) (x : d.X.pt s.ι) :
    x ∈ Set.range ((d.incl l).app s.ι) ↔
    d.mark.app s x ∈ Set.range ((d.c l).mark.app s) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (d.realizes l s y).symm⟩
  · rintro ⟨y, h⟩
    exact ⟨y, (d.bijective s).injective ((d.realizes l s y).trans h)⟩

attribute [local instance_reducible] Above.place

theorem valuative {A K : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (a : R →+* A) {s : Spark R} (i : K →+* s.K)
    (hi : i.comp ((algebraMap A K).comp a) = s.ι)
    (x : d.X.pt ((algebraMap A K).comp a)) :
    ∃! y : d.X.pt a, d.X.map (algebraMap A K) rfl y = x := by
  obtain ⟨v⟩ : Nonempty (Above (i.comp (algebraMap A K))) := inferInstance
  have hi' : (i.comp (algebraMap A K)).comp a = s.ι := hi
  let b := v.place hi'
  obtain ⟨l, hl⟩ := d.covers b.special (P.sp b (d.mark.app s (d.X.map i hi x)))
  -- The geometric point lifts in this chart.
  obtain ⟨w, hw⟩ := (d.c l).lift b (d.mark.app s (d.X.map i hi x)) hl
  -- Thus the K-point is also in the chart.
  have hr := (d.range_iff s l (d.X.map i hi x)).mpr ⟨_, hw⟩
  rw [Sch.NatHom.range_app_local, Sch.support_map, ← Sch.NatHom.range_app_local] at hr
  obtain ⟨z, rfl⟩ := hr
  have hz : (d.c l).X.map i hi z = (d.c l).X.map _ b.generic w := by
    apply (d.c l).injective s
    exact ((d.realizes l s _).symm.trans
      (congrArg _ ((d.incl l).naturality i hi z))).trans hw.symm
  obtain ⟨z₀, rfl⟩ := lift_affine (a := a) (IsFractionRing.injective A K) rfl z (fun f => by
    apply Above.valuative i v
    rw [← Sch.eval_map_apply i hi, hz, Sch.eval_map_apply]
    exact ((d.c l).X.eval w f).property)
  refine ⟨(d.incl l).app a z₀, ((d.incl l).naturality _ _ _).symm, ?_⟩
  intro y hy
  change d.X.map _ _ y = _ at hy
  -- Any lift also lies in this chart.
  have h : d.mark.app b.special (d.X.map _ b.residue (d.X.map v.j rfl y)) ∈
      Set.range ((d.c l).mark.app b.special) := by
    rw [← d.mark.specialize]
    have gen : d.X.map _ b.generic (d.X.map v.j rfl y) =
        d.X.map i hi (d.X.map (algebraMap A K) rfl y) :=
      (v.generic hi' y).trans (d.X.map_map _ _ _ _ _).symm
    rw [gen, hy]
    exact hl
  rw [← d.range_iff, Sch.NatHom.range_app_local, v.support hi' y, ← Sch.NatHom.range_app_local] at h
  obtain ⟨z, rfl⟩ := h
  have := (d.c l).aff.scheme
  apply congrArg
  apply (d.c l).X.map_injective_sep (IsFractionRing.injective A K) rfl
  apply (d.incl l).app_injective_of_mono
  exact ((d.incl l).naturality _ _ _).trans hy

variable [IsNoetherianRing R]

instance : IsProper d.X.scheme.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian d.X.scheme.hom
  apply IsProper.of_valuativeCriterion
  apply Sch.valuativeCriterion
  intro A K _ _ _ _ _ _ a
  rw [Function.bijective_iff_existsUnique]
  exact d.valuative a (s := Spark.closure ((algebraMap A K).comp a))
    (algebraMap K (AlgebraicClosure K)) rfl

variable [IsDomain R] [UniqueFactorizationMonoid R] [CharZero R]

theorem represents [Smooth X.scheme.hom] (m : Mark P X) :
    ∃ u, Realizes m d.mark u := by
  apply realizes_local m d.mark (fun s => (d.bijective s).injective)
  intro s x
  obtain ⟨k, hk⟩ := d.covers s (m.app s x)
  obtain ⟨W, i, ho, hx, u, hu⟩ := local_realization m _ x hk
  exact ⟨W, i, ho, hx, u ≫ d.incl k,
    fun t y => (d.realizes k t (u.app _ y)).trans (hu t y)⟩

theorem charts (c : Chart P) : ∃ i, Realizes c.mark d.mark i ∧ IsOpenImmersion i.scheme.left := by
  obtain ⟨i, hi⟩ := d.represents c.mark
  let U := d.mark.locus c
  let j := d.mark.transition c
  obtain ⟨k, rfl, hk⟩ := d.mark.factors c i (𝟙 _) (fun s x => (hi s x).symm)
  have := smooth_open U.ι
  have kj : j ≫ k = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.id_comp, Category.assoc]
    apply hom_ext
    intro s x
    apply (d.bijective s).injective
    exact (hi s (j.app _ x)).trans (d.mark.transition_spec c s x)
  have iso : IsIso k.scheme.left := (Sch.isIso_scheme_iff k).mpr ⟨j, hk, kj⟩
  refine ⟨_, hi, ?_⟩
  rw [Sch.scheme_comp, Over.comp_left]
  infer_instance

end Candidate

private theorem prod_smooth [Smooth X.scheme.hom] [Smooth Y.scheme.hom] :
    Smooth (X.prod Y).scheme.hom := by
  have : Smooth (X.prodFst Y).scheme.left := Sch.prodFst_prop (@Smooth) inferInstance
  rw [← Over.w (X.prodFst Y).scheme]
  infer_instance

attribute [local instance] prod_smooth Sch.trivial_isIso

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [CharZero R]

/-- The construction theorem. -/
theorem exists_model (h : HasCharts P) : Nonempty (Model P) := by
  obtain ⟨d⟩ := exists_candidate h
  let zero : Mark P (Sch.trivial R) :=
    ⟨fun _ _ => 0, fun _ _ _ => (map_zero _).symm, fun _ _ => map_zero _⟩
  let neg : Mark P d.X :=
    { app := fun s x => -d.mark.app s x
      natural := fun _ _ _ => by rw [map_neg, Mark.natural]
      specialize := fun _ _ => by rw [map_neg, Mark.specialize] }
  let m := d.mark.pull (d.X.prodFst d.X)
  let n := d.mark.pull (d.X.prodSnd d.X)
  let plus : Mark P (d.X.prod d.X) :=
    { app := fun s x => m.app s x + n.app s x
      natural := fun _ _ _ => by rw [map_add, Mark.natural, Mark.natural]
      specialize := fun _ _ => by rw [map_add, Mark.specialize, Mark.specialize] }
  obtain ⟨z, hz⟩ := d.represents zero
  obtain ⟨g, hg⟩ := d.represents neg
  obtain ⟨u, hu⟩ := d.represents plus
  let L : Sch.GroupLaw d.X := ⟨z, u, g⟩
  suffices valid : L.Valid from
    ⟨valid.toGS, (show Smooth d.X.scheme.hom from inferInstance),
     (show IsProper d.X.scheme.hom from inferInstance), d.mark, d.bijective,
     fun s x y => hu s (x, y), d.represents, d.charts⟩
  let Z (W : Sch R) := W.toTrivial ≫ z
  let A {W : Sch R} (r t : W ⟶ d.X) := Sch.prodLift r t ≫ u
  have zero' (W : Sch R) s x : d.mark.app s ((Z W).app _ x) = 0 := hz _ _
  have add {W : Sch R} (r t : W ⟶ d.X) s x :
      d.mark.app s ((A r t).app _ x) =
        d.mark.app s (r.app _ x) + d.mark.app s (t.app _ x) := hu _ (_,_)
  have ext {W : Sch R} [Smooth W.scheme.hom] {r t : W ⟶ d.X}
      (h : ∀ s x, d.mark.app s (r.app _ x) = d.mark.app s (t.app _ x)) :
      r = t := hom_ext fun s x => (d.bijective s).injective (h s x)
  let I := 𝟙 d.X
  let p := d.X.prodFst d.X
  let q := d.X.prodSnd d.X
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : A (Z _) I = I := ext (fun _ _ => by rw [add, zero', zero_add])
    exact fun _ _ _ x => congrArg (fun r => r.app _ x) e
  · have e : A g I = Z _ := ext (by
      intro s x
      rw [add, hg, zero']
      exact neg_add_cancel _)
    exact fun _ _ _ x => congrArg (fun r => r.app _ x) e
  · have e : A p q = A q p := ext (fun _ _ => by rw [add, add, add_comm])
    exact fun _ _ _ x y => congrArg (fun r => r.app _ (x, y)) e
  · let b := (d.X.prod d.X).prodFst d.X
    let r := b ≫ p
    let s := b ≫ q
    let t := (d.X.prod d.X).prodSnd d.X
    have e : A (A r s) t = A r (A s t) :=
      ext (fun _ _ => by rw [add, add, add, add, add_assoc])
    exact fun _ _ _ x y w => congrArg (fun f => f.app _ ((x, y), w)) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles
