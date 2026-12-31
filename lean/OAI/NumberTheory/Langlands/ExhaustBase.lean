module

public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.Base.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.GenMorForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Designations with eventual regularity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open Filter ArithmeticIntersections Arith

theorem ArithmeticIntersections.Arith.PlaceBridge.passes_under
    {I : Type} {U : UFrame I} {R : I → Arith} {S} {p : Passage U R S}
    {v v' : ∀ i, (R i).Place} {w w' : S.Place}
    (a : PlaceBridge p v w) (b : PlaceBridge p v' w')
    (h : ∀ᶠ i in U.f, (v i).Under (v' i)) : w.Under w' := by
  intro t ht
  have k : (a.line t).GenMor p.unit (fun _ => aid _) (aid _) :=
    (a.unit t).inverse (.of_forall fun _ => ⟨Mor.seq_aid _, Mor.seq_aid _⟩)
      (Mor.seq_aid _) (Mor.seq_aid _)
  rw [Form.le_iff]
  have g : (a.line t).GenMor (b.line t) (fun _ => aid _) (aid _) := by
    have e := k.seq (b.unit t)
    erw [Mor.seq_aid] at e
    exact e.congr (.of_forall fun _ => Mor.seq_aid _)
  exact g.integral (h.mono fun _ hi =>
    (Form.le_iff _ _).mp (hi t ht))

namespace Base

structure ApproachesRegular {I : Type} (U : UFrame I) (A : I → Base) : Prop where
  coprime (K : LField) {v w} (h : v ≠ w) :
    ∀ᶠ i in U.f, ((A i).place K v).Coprime ((A i).place K w)
  under {F E : LField} (h : F ≤ E) (v : Place E) :
    ∀ᶠ i in U.f, ((A i).place E v).Under ((A i).place F (v.restrict (LField.incl h)))
  weight (F : LField) (v : Place F) :
    ∀ᶠ i in U.f, ((A i).place F v).weight = v.weight

namespace ApproachesRegular
variable [PlaceBridgeAPI] {I : Type} {U : UFrame I} {A : I → Base}
    (h : ApproachesRegular U A)
include h

lemma regular {B} (r : Relay U A B) : B.Regular where
  coprime K _ _ e := PlaceBridgeAPI.coprime (r.place ..) (r.place ..) (h.coprime K e)
  under e v := (r.place ..).passes_under (r.place ..) (h.under e v)
  weight K v := tendsto_nhds_unique_of_eventuallyEq (r.place K v).weight
    tendsto_const_nhds (h.weight K v)

lemma lift {S} (p : Passage U (fun i => (A i).R) S) :
    ∃ pl sc, ∃ r : Relay U A ⟨S,pl,sc⟩, r.p = p := by
  choose pl hp using fun (F : LField) (v : Place F) =>
    PlaceBridgeAPI.paired p (fun i => (A i).place F v) v.weight_pos
      (tendsto_const_nhds.congr' ((h.weight F v).mono fun _ e => e.symm))
  exact ⟨pl,fun x => p.unit.mor p.unit (fun i => (A i).scalar x),
    ⟨p,fun F v => (hp F v).some,fun _ => rfl⟩,rfl⟩

end ApproachesRegular
end Base

namespace ArithmeticIntersections.Arith.Place
open scoped Ac

variable {R : Arith} {v w : R.Place} (c : {x : ℝ // 0 < x})

private noncomputable def change (v : R.Place) (a b : ℝ) :
    IsoA (C := R.C) (v.window (a/c) (b/c)) ((v.scale c).window a b) :=
  (v.scales_scale c).windowIso (mul_div_cancel₀ _ c.2.ne') (mul_div_cancel₀ _ c.2.ne')

theorem Under.scale_exhaust (h : v.Under w) : (v.scale c).Under (w.scale c) :=
  fun t ht => (Form.scale_le_scale c _ _).mpr (h (t/c) (div_nonneg ht c.2.le))

theorem Coprime.scale_places (h : v.Coprime w) : (v.scale c).Coprime (w.scale c) :=
  fun a b d e => (h ..).of_iso ((change c v a b).tensor (change c w d e)).symm

theorem SectorOf.scale_exhaust (h : v.SectorOf w) : (v.scale c).SectorOf (w.scale c) := by
  obtain ⟨ι,f,g,i,rfl⟩ := h
  exact ⟨ι,fun j => (f j).scale c,⟨g.finite,fun j => (g.under j).scale_exhaust c,
    fun _ _ e => (g.coprime e).scale_places c,g.sum_weight⟩,i,rfl⟩

theorem SectorOf.picks_of_scale [HaveGroupingKit] (h : v.SectorOf w)
    {e : w.Eval} {e' : (w.scale c).Eval} (he : ∀ X, e'.len X = c.val * e.len X)
    (hp : e'.Picks (v.scale c)) : e.Picks v := by
  let u := v.scale c
  have g := h.scale_exhaust c
  have hw := u.isLocal_window 0 c.val
  let iso : IsoA (C := (R.scale c).C) (v.window 0 1) (u.window 0 c.val) :=
    (v.scales_scale c).windowIso (mul_zero _) (mul_one _)
  have pos : 0 < c.val * e.len (v.window 0 1) := by
    erw [← he,e'.len_iso_aux (g.under.isLocal hw) iso,g.over_part hp _ hw,Eval.len_window]
    simp [width,c.prop]
  exact pos_of_mul_pos_right pos c.prop.le

end ArithmeticIntersections.Arith.Place
end OAI.NumberTheory.Langlands
