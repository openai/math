module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval

/-!
Sections in denominator frames. Analytic ratios and Taylor arcs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.BasisRatio
open BSD.Common CategoryTheory Set Filter Topology

open scoped BSD.Common.Analytic PowerSeries Classical
variable {R : Type} [CommRing R] {X : Sch R} {L : LineBundle X}
variable {A : Type} [CommRing A] {f : R →+* A}


open LineBundle Sch
variable (s t : L.Section) {n : ℕ} (v : (L^n).Section)

abbrev On (s : L.Section) (x : X.pt f) := s.basicOpen.contains x

def framed (x : X.pt f) (hx : On s x) : L.Total f :=
  ⟨x, s.app x, (s.mem_basicOpen x).mp hx⟩

def ratio (x : X.pt f) : A :=
  if h : On s x then (framed s x h).coord t else 0

def gr (x : X.pt f) : A :=
  if h : On s x then (framed s x h).read v else 0

lemma coord_framed (x : X.pt f) (hx : On s x) :
    (framed s x hx).coord s = 1 := (framed s x hx).frame.coord_val

lemma framed_eq (u : L.Total f) {x : X.pt f} (hx : On s x)
    (h : u.point = x) (h1 : u.coord s = 1) : framed s x hx = u := by
  subst x
  rcases u with ⟨x,e⟩
  change e.coord (s.app x) = 1 at h1
  have he := e.coord_smul_val (s.app x)
  rw [h1,one_smul] at he
  unfold framed
  exact congrArg (TotalRaw.mk x) (LineMod.Frame.ext he.symm)

lemma ratio_pow_one (x : X.pt f) :
    ratio s t x = gr s (t.pow 1) x := by
  unfold ratio gr
  split_ifs <;> simp

variable {s}

lemma ratio_ok {x : X.pt f} (hx : On s x) :
    ratio s t x = (framed s x hx).coord t := _root_.dite_eq_left hx

lemma gr_ok {x : X.pt f} (hx : On s x) :
    gr s v x = (framed s x hx).read v := _root_.dite_eq_left hx

lemma gr_map {B : Type} [CommRing B] {g : R →+* B}
    {x : X.pt f} (hx : On s x) (i : A →+* B) (h : i.comp f = g) :
    gr s v (X.map i h x) = i (gr s v x) := by
  rw [gr_ok _ hx, gr_ok _ (s.basicOpen.contains_map hx i h), ← Total.map_read _ i h]
  rw [framed_eq (x:=X.map i h x) s (L.mapTotal i h (framed s x hx)) _ rfl (by simp [coord_framed])]

lemma ratio_map {B : Type} [CommRing B] {g : R →+* B}
    {x : X.pt f} (hx : On s x) (i : A →+* B) (h : i.comp f = g) :
    ratio s t (X.map i h x) = i (ratio s t x) := by
  rw [ratio_pow_one,ratio_pow_one,gr_map _ hx]

def grMorphism (s : L.Section) (v : (L^n).Section) :
    s.basicOpen.obj ⟶ (GS.Ga R).space where
  app _ x := gr s v x.val
  naturality i h x := gr_map v x.prop i h

lemma gr_pull (s : L.Section) {Y : Sch R} (u : Y ⟶ X) (x : Y.pt f) :
    gr (s.pull u) (v.pull u) x = gr s v (u.app f x) := rfl

variable {K : Type} [Field K] {σ : R →+* K}

lemma on_field (s : L.Section) (x : X.pt σ) : On s x ↔ s.app x ≠ 0 :=
  s.mem_basicOpen_field x

lemma ratio_ne {x : X.pt σ} (hx : On s x) : ratio s t x ≠ 0 ↔ On t x := by
  rw [ratio_ok t hx, on_field]
  exact map_ne_zero_iff _ (framed s x hx).frame.coord.injective

lemma gr_change {t : L.Section} {x : X.pt σ} (hs : On s x) (ht : On t x) :
    gr s v x = (ratio s t x)^n * gr t v x := by
  let a := Units.mk0 _ ((ratio_ne t hs).mpr ht)
  have he : framed t x ht = a • framed s x hs := by
    refine framed_eq _ _ _ rfl ?_
    rw [Total.smul_coord, ← ratio_ok]
    exact a.inv_mul
  rw [gr_ok _ hs,gr_ok _ ht,he,Total.smul_read,← mul_assoc,← mul_pow,
    show ratio s t x * (a⁻¹:Kˣ) = (1 : K) from a.mul_inv,one_pow,one_mul]

variable {σ : R →+* ℂ}

lemma on_open (s : L.Section) (σ : R →+* ℂ) : IsOpen {x : X.pt σ | On s x} := by
  convert (s.basicOpen.ι.isOpenEmbedding_app σ).isOpen_range using 1
  exact Set.ext (fun x => (s.basicOpen.range_ι_app x).symm)

lemma gr_continuous {x : X.pt σ} (hx : On s x) : ContinuousAt (gr s v) x := by
  let y : s.basicOpen.obj.pt σ := ⟨x,hx⟩
  have hc : Continuous (Y:=ℂ) (gr s v ∘ (s.basicOpen.ι.app σ)) := by
    let ts := s.basicOpen.obj.pointTopology σ
    exact (congrArg (fun top : TopologicalSpace ℂ =>
      @Continuous _ _ ts top (gr s v ∘ (s.basicOpen.ι.app σ)))
      (GS.Ga.pointTopology_eq σ)).mp ((grMorphism s v).continuous_app σ)
  change Tendsto _ (𝓝 ((s.basicOpen.ι.app σ) y)) _
  rw [← (s.basicOpen.ι.isOpenEmbedding_app σ).map_nhds_eq, tendsto_map'_iff]
  exact hc.continuousAt

lemma ratio_continuous {x : X.pt σ} (hx : On s x) : ContinuousAt (ratio s t) x := by
  rw [show ratio s t = fun x : X.pt σ => gr s (t.pow 1) x from funext (ratio_pow_one s t)]
  exact gr_continuous _ hx

variable {d : ℂ → X.pt σ} {z : ℂ}

lemma witness (hd : X.AnalyticPtAt d z) (h : On s (d z)) :
    ∃ p : X.pt (analyticBase σ z), On s p ∧ X.analyticFamily σ z p =ᶠ[𝓝 z] d := by
  let c (t) : s.basicOpen.obj.pt σ :=
    if ht : On s (d t) then ⟨d t,ht⟩ else ⟨d z,h⟩
  have e : (fun t => s.basicOpen.ι.app σ (c t)) =ᶠ[𝓝 z] d := by
    filter_upwards [hd.continuousAt.eventually ((on_open s σ).mem_nhds h)] with t ht
    change (c t).val = _
    rw [show c t = ⟨_,ht⟩ from _root_.dite_eq_left ht]
  obtain ⟨p,hp⟩ := (s.basicOpen.ι.analyticPtAt_iff (x:=c)).mpr (hd.congr e.symm)
  refine ⟨_,p.prop, ?_⟩
  exact (hp.fun_comp (s.basicOpen.ι.app σ)).trans e

lemma germ {p : X.pt (analyticBase σ z)} (h : On s p) (hp : X.analyticFamily σ z p =ᶠ[𝓝 z] d) :
    (gr s v p).val =ᶠ[𝓝 z] (gr s v ∘ d) := by
  filter_upwards [hp] with w hw
  rw [Function.comp_apply, ← hw]
  exact (gr_map v h (analyticEval z w) rfl).symm

lemma gr_analytic (hd : X.AnalyticPtAt d z) (h : On s (d z)) :
    AnalyticAt ℂ (gr s v ∘ d) z := by
  obtain ⟨p,hp,e⟩ := witness hd h
  exact (show AnalyticAt ℂ (gr s v p).val z from (gr s v p).prop).congr (germ v hp e)

lemma ratio_analytic (hd : X.AnalyticPtAt d z) (h : On s (d z)) :
    AnalyticAt ℂ (ratio s t ∘ d) z := by
  rw [show ratio s t = fun x : X.pt σ => gr s (t.pow 1) x from funext (ratio_pow_one s t)]
  exact gr_analytic _ hd h

def polyHom (z : ℂ) : analyticRing ℂ z →+* ℂ⟦X⟧ where
  toFun f := taylor z f.val
  map_zero' := taylor_zero _
  map_one' := taylor_one _
  map_add' f g := taylor_add f.prop g.prop
  map_mul' f g := taylor_mul f.prop g.prop

section
variable {X : Sch ℂ} {L : LineBundle X} {s : L.Section} {c : ℂ → X.pts ℂ}

abbrev familyBase (z : ℂ) := analyticBase (.id ℂ) z

lemma polyHom_comp (z : ℂ) :
    (polyHom z).comp (familyBase z) = algebraMap ℂ ℂ⟦X⟧ :=
  RingHom.ext (fun x => taylor_const z x)

def arc (p : X.pt (familyBase z)) : X.Arc :=
  X.map (polyHom z) (polyHom_comp z) p

lemma arc_on {p : X.pt (familyBase z)} (h : On s p) : On s (arc p) :=
  s.basicOpen.contains_map h _ _

lemma arc_center {p : X.pt (familyBase z)} (hp : X.analyticFamily (.id ℂ) z p =ᶠ[𝓝 z] c) :
    X.center (arc p) = c z := by
  rw [← hp.self_of_nhds, Sch.center, arc, Sch.map_map]
  exact X.map_congr (RingHom.ext (fun f => constantCoeff_taylor z f.val)) p

lemma gr_arc {p : X.pt (familyBase z)} (h : On s p)
    (hp : X.analyticFamily (.id ℂ) z p =ᶠ[𝓝 z] c) (v : (L^n).Section) :
    gr s v (arc p) = taylor z (gr s v ∘ c) := by
  rw [arc,gr_map v h]
  exact taylor_congr (germ v h hp)

lemma ratio_arc {p : X.pt (familyBase z)} (h : On s p)
    (hp : X.analyticFamily (.id ℂ) z p =ᶠ[𝓝 z] c) (t : L.Section) :
    ratio s t (arc p) = taylor z (ratio s t ∘ c) := by
  rw [ratio_pow_one,gr_arc h hp,
    show ratio s t = fun x : X.pts ℂ => gr s (t.pow 1) x from funext (ratio_pow_one s t)]

lemma exists_taylor_frame (hc : X.AnalyticPtAt c z) (h : On s (c z)) :
    ∃ u : L.Total (algebraMap ℂ ℂ⟦X⟧), X.center u.point = c z ∧ u.coord s = 1 ∧
      (∀ t, u.coord t = taylor z (ratio s t ∘ c)) ∧
      (∀ (d : ℕ) (v : (L^d).Section), u.read v = taylor z (gr s v ∘ c)) := by
  obtain ⟨p,hp,e⟩ := witness hc h
  refine ⟨framed s (arc p) (arc_on hp),arc_center e,coord_framed ..,fun t => ?_,fun d v => ?_⟩
  · rw [← ratio_ok,ratio_arc hp e]
  · rw [← gr_ok,gr_arc hp e]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.BasisRatio
