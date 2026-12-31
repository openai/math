module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Arcs for longitude coordinates

Around the equator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open scoped KArith
open ZoomCalc
open ZoomCalc.K KS2
variable [Zoom]

/-! ## Lifts -/

lemma KS2.azimuth_def (φ : K) (n : Fin 3 → K) :
    azimuth φ n = φ + K.arctan (east φ n / fore φ n) := rfl

namespace ZoomCalc.LiftsOn
variable {A R : Type} [Reps A R] {U : Set A}
variable {φ z : A → K} {n : A → Fin 3 → K}

lemma longitude (hf : LiftsOn φ U) (hz : LiftsOn z U) :
    LiftsOn (fun x => longitude (φ x) (z x)) U :=
  ⟨fun x => S2.longitude (hf.model x) (hz.model x),
    fun _ ha _ h => (hf.models ha h).longitude (hz.models ha h)⟩

lemma fore (hf : LiftsOn φ U) (hn : LiftsOn n U) :
    LiftsOn (fun x => fore (φ x) (n x)) U :=
  ((hn.apply _).mul hf.cos).add ((hn.apply _).mul hf.sin)

lemma east (hf : LiftsOn φ U) (hn : LiftsOn n U) :
    LiftsOn (fun x => east (φ x) (n x)) U :=
  ((hn.apply _).mul hf.cos).sub ((hn.apply _).mul hf.sin)

lemma azimuth (hf : LiftsOn φ U) (hn : LiftsOn n U)
    (h : ∀ x ∈ U, KS2.fore (φ x) (n x) ≠ 0) :
    LiftsOn (fun x => azimuth (φ x) (n x)) U :=
  hf.add (((hf.east hn).div (hf.fore hn) h).arctan)

end ZoomCalc.LiftsOn

/-! ## Longitude arcs and their inverse -/

variable [ElemTheory]
lemma ZoomCalc.Arc.latitude_round {z : K → K} (hz : Arc z)
    (h : ∀ t ∈ delta, High 0 (z t)) :
    Arc (fun t => K.sqrt (1-(z t)^2)) :=
  have h' := fun t ht => exact_round_inner (h t ht)
  ((Arc.const _).sub (hz.pow _)).sqrt (h' _ zero_mem_delta).low
    (fun _ ht => (h' _ ht).price.sub (h' _ zero_mem_delta).price)

lemma ZoomCalc.Arc.longitude {φ z : K → K} (hf : Arc φ) (hz : Arc z)
    (hφ : ∀ t ∈ delta, Price 0 (φ t - φ 0))
    (h : ∀ t ∈ delta, High 0 (z t)) :
    Arc (fun t => longitude (φ t) (z t)) := by
  have hr := hz.latitude_round h
  have g : Arc (fun t => arr3 (K.sqrt (1-(z t)^2)*K.cos (φ t))
      (K.sqrt (1-(z t)^2)*K.sin (φ t)) (z t)) := by
    rw [arc_pi_iff]
    intro i
    fin_cases i
    · exact hr.mul (hf.cos hφ)
    · exact hr.mul (hf.sin hφ)
    · exact hz
  exact KSph.arc_iff.mpr (g.congr fun _ ht =>
    (longitude_val _ _ (equator_abs_lt_one (h _ ht)).le).symm)

lemma KS2.hol_longitude {φ z : K} (h : High 0 z) :
    Hol (fun t : K × K => longitude t.1 t.2) (disc 0 (φ, z)) := by
  intro f g hw
  have hh (t) (ht : t ∈ delta) : High 0 (f t - (φ, z)) := hw ht
  refine g.fst.longitude g.snd
    (fun _ ht => (((hh _ ht).sub_trans (hh _ zero_mem_delta).sub_symm).fst).price)
    (fun t ht => ?_)
  simpa only [Prod.snd_sub, sub_add_cancel] using (hh t ht).snd.add h

section
variable [ArcTheory]

lemma KS2.hol_azimuth {φ z : K} (h : High 0 z) :
    Hol (azimuth φ) (disc 0 (longitude φ z).1) := by
  intro f g hw
  have gf : Arc (fun t => fore φ (f t)) :=
    ((g.apply _).mul (.const _)).add ((g.apply _).mul (.const _))
  have ge : Arc (fun t => east φ (f t)) :=
    ((g.apply _).mul (.const _)).sub ((g.apply _).mul (.const _))
  have hf (t) (ht : t ∈ delta) : ExactPrice 0 (fore φ (f t)) :=
    exact_fore_lon h (hw ht)
  have hr (t) (ht : t ∈ delta) : Price 0 (east φ (f t) / fore φ (f t)) :=
    ((price_east_lon (High.price (hw ht))).div (hf t ht).low).mono (sub_zero _).ge
  exact (Arc.const _).add ((ge.div gf (fun _ ht => (hf _ ht).price)
    (hf _ zero_mem_delta).low).arctan (fun _ ht => (hr _ ht).sub (hr _ zero_mem_delta)))

/-- The longitude coordinates give a joint analytic change of variables. -/
lemma KS2.arc_longitude_iff {φ z : K → K}
    (hφ : ∀ t ∈ delta, High 0 (φ t - φ 0)) (h : ∀ t ∈ delta, High 0 (z t)) :
    Arc (fun t => longitude (φ t) (z t)) ↔ Arc φ ∧ Arc z := by
  refine ⟨fun g => ?_, fun g => g.1.longitude g.2 (fun _ ht => (hφ _ ht).price) h⟩
  have g' := KSph.arc_iff.mp g
  have hz := h _ zero_mem_delta
  have ha := hol_azimuth (φ:=φ 0) hz g' (fun t ht =>
    high_longitude_sub (h t ht) hz (hφ t ht) ((h t ht).sub hz))
  refine ⟨ha.congr (fun t ht => azimuth_longitude (equator_abs_lt_one (h t ht)) ?_),
    (g'.apply 2).congr fun t ht => longitude_z _ (equator_abs_lt_one (h t ht)).le⟩
  exact (equator_abs_lt_one (hφ t ht)).trans_le (by
    exact Reads.one.le (.div .pi_const (.ofNat 2) two_ne_zero) (.of_forall Real.one_le_pi_div_two))

end

/-! ## Derivatives -/

namespace KS2

/-- Longitude differential with increments a, b. -/
@[expose] def lonTan (φ z a b : K) : Fin 3 → K :=
  let r := K.sqrt (1-z^2)
  let c := -z*b/r
  arr3 (c*K.cos φ + r*(-K.sin φ*a)) (c*K.sin φ + r*(K.cos φ*a)) b

omit [ElemTheory] in
lemma lonTan_2 (φ z a b : K) : lonTan φ z a b 2 = b := rfl

omit [ElemTheory] in
lemma fore_lonTan (φ z a b : K) :
    fore φ (lonTan φ z a b) = -z*b/K.sqrt (1-z^2) := by
  rw [fore, lonTan, arr3_0, arr3_1]
  karith [K.sin_sq_add_cos_sq φ * (-z*b/K.sqrt (1-z^2))]

omit [ElemTheory] in
lemma east_lonTan (φ z a b : K) :
    east φ (lonTan φ z a b) = K.sqrt (1-z^2)*a := by
  rw [east, lonTan, arr3_0, arr3_1]
  karith [K.sin_sq_add_cos_sq φ * (K.sqrt (1-z^2)*a)]

end KS2

namespace ZoomCalc.HasDifZ

variable {X : Type} [Add X] [SMul K X] {x v : X}
variable {φ z : X → K} {a b : K}

lemma latitude_round (hb : HasDifZ z x v b) (h : |z x| < 1) :
    HasDifZ (fun t => K.sqrt (1-(z t)^2)) x v (-z x*b/K.sqrt (1-(z x)^2)) := by
  have hr : 0 < 1-(z x)^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h)
  apply (((HasDifZ.const _).sub (hb.pow 2)).sqrt hr).congr_value
  ring

lemma longitude (ha : HasDifZ φ x v a) (hb : HasDifZ z x v b) (h : |z x| < 1) :
    HasDifZ (fun t => (longitude (φ t) (z t)).1) x v (lonTan (φ x) (z x) a b) := by
  have hr := hb.latitude_round h
  rw [hasDifZ_pi_iff]
  intro i
  fin_cases i
  · simp only [longitude_val']
    exact hr.mul ha.cos
  · simp only [longitude_val']
    exact hr.mul ha.sin
  · change HasDifZ (fun t => (KS2.longitude (φ t) (z t)).1 2) x v b
    obtain ⟨p, hp⟩ := exists_exact (sub_pos.mpr h).ne'
    refine hasDifZ_iff_limZ.mpr (hb.limZ.congr ?_)
    filter_upwards [hb.limZ_value (p+1)] with t ht
    have hi := (ht.high (lt_add_one p)).abs_lt hp.low
    rw [abs_of_pos (sub_pos.mpr h)] at hi
    have hz : |z (x+t • v)| ≤ 1 :=
      calc
        _ = |(z (x+t • v)-z x) + z x| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le ..).trans (le_sub_iff_add_le.mp hi.le)
    rw [longitude_z _ h.le, longitude_z _ hz]

end ZoomCalc.HasDifZ

lemma KS2.difZ_longitude (φ : K) {z : K} (h : |z| < 1) (a b : K) :
    difZ (fun t : K × K => (longitude t.1 t.2).1) (φ, z) (a, b) = lonTan φ z a b :=
  have hid : HasDifZ (fun x => x) (φ, z) (a, b) (a, b) := .id
  (hid.fst.longitude hid.snd h).difZ

namespace ZoomCalc.HasDifZ

variable {X : Type} [Add X] [SMul K X] {x v : X} {n : X → Fin 3 → K} {y : Fin 3 → K}

omit [ElemTheory] in
lemma fore (hn : HasDifZ n x v y) (φ : K) :
    HasDifZ (fun t => fore φ (n t)) x v (fore φ y) := by
  apply (((hn.apply 0).mul (.const _)).add ((hn.apply 1).mul (.const _))).congr_value
  rw [mul_zero, mul_zero, add_zero, add_zero]
  rfl

omit [ElemTheory] in
lemma east (hn : HasDifZ n x v y) (φ : K) :
    HasDifZ (fun t => east φ (n t)) x v (east φ y) := by
  apply (((hn.apply 1).mul (.const _)).sub ((hn.apply 0).mul (.const _))).congr_value
  rw [mul_zero, mul_zero, add_zero, add_zero]
  rfl

omit [ElemTheory] in
private lemma slope (a b c d : K) (ha : a ≠ 0) :
    (d*a-b*c)/a^2/(1+(b/a)^2) = (d*a-b*c)/(a^2+b^2) := by
  rw [div_div, div_pow]
  congr 1
  rw [mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ ha)]

variable [ArcTheory]

lemma azimuth (hn : HasDifZ n x v y) {φ : K}
    (hf : KS2.fore φ (n x) ≠ 0) :
    HasDifZ (fun t => azimuth φ (n t)) x v
      ((n x 0*y 1-n x 1*y 0)/((n x 0)^2+(n x 1)^2)) := by
  apply ((HasDifZ.const _).add (((hn.east φ).div (hn.fore φ) hf).arctan)).congr_value
  rw [zero_add, slope _ _ _ _ hf]
  unfold KS2.fore KS2.east
  congr 1
  · karith [K.sin_sq_add_cos_sq φ * (n x 0*y 1-n x 1*y 0)]
  · karith [K.sin_sq_add_cos_sq φ * ((n x 0)^2+(n x 1)^2)]

lemma azimuth_of_lon (hn : HasDifZ n x v y) {φ z : K}
    (hz : |z| < 1) (he : n x = (KS2.longitude φ z).1) :
    HasDifZ (fun t => KS2.azimuth φ (n t)) x v
      (KS2.east φ y/K.sqrt (1-z^2)) := by
  have hr := (round_pos hz).ne'
  have hf : KS2.fore φ (n x) ≠ 0 := by rw [he, fore_lon]; exact hr
  apply ((HasDifZ.const _).add (((hn.east φ).div (hn.fore φ) hf).arctan)).congr_value
  rw [zero_add, slope _ _ _ _ hf, he, east_lon, fore_lon, zero_mul, sub_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sq (K.sqrt _), mul_div_mul_right _ _ hr]

end ZoomCalc.HasDifZ

lemma KS2.difZ_azimuth [ArcTheory] (φ : K) {z : K} (h : |z| < 1) (y : Fin 3 → K) :
    difZ (azimuth φ) (longitude φ z).1 y = east φ y/K.sqrt (1-z^2) :=
  have hid : HasDifZ (fun x => x) (longitude φ z).1 y y := .id
  (hid.azimuth_of_lon h rfl).difZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
