module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteMeasure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

/-!
# Local Weil degree and phase places

The description of `WeilGroup` by pullback along integral powers
and density thereof. Equivariance of phase place.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory

namespace BSD.P3
open P2

variable {p : Nat.Primes}

namespace WeilGroup

lemma degree_iff (g : GalAbs ℚ_[p]) (n : ℤ) :
    localDegreeMap ℚ_[p] g = ZHat.gen ^ n ↔
      g / localFrob ℚ_[p] ^ n ∈ localInertia ℚ_[p] := by
  rw [← localDegreeMap_eq_one_iff, map_div, map_zpow, localDegreeMap_frob, div_eq_one]

lemma degree_gal (w : WeilGroup p) :
    localDegreeMap ℚ_[p] (gal w) = ZHat.gen ^ w.deg :=
  (degree_iff ..).mpr w.congruent

lemma mem_range_gal (g : GalAbs ℚ_[p]) :
    g ∈ gal.range ↔ ∃ n : ℤ, localDegreeMap ℚ_[p] g = ZHat.gen ^ n :=
  ⟨by rintro ⟨w,rfl⟩; exact ⟨_,degree_gal w⟩,
   by rintro ⟨n,h⟩; exact ⟨mk g n ((degree_iff ..).mp h),rfl⟩⟩

lemma denseRange_gal : DenseRange (gal (p := p)) :=
  (dense_localFrob_inertia ℚ_[p]).mono (by
    rintro _ ⟨⟨n,i⟩,rfl⟩; exact ⟨frob p ^ n * ofInertia i, by simp⟩)

lemma gen_zpow_inj {m n : ℤ} (h : ZHat.gen ^ m = ZHat.gen ^ n) : m = n := by
  have : CharZero ZHat := by
    constructor; intro a b e
    let k : ℕ+ := ⟨max a b + 1, by omega⟩
    have w := congrArg (fun x => (ZHat.eval k x).val) e
    rwa [map_natCast, map_natCast, ZMod.val_natCast_of_lt (show a < (k:ℕ) by dsimp [k]; omega),
      ZMod.val_natCast_of_lt (show b < (k:ℕ) by dsimp [k]; omega)] at w
  simpa [ZHat.gen] using congrArg Multiplicative.toAdd h

lemma gal_injective : Function.Injective (gal (p := p)) :=
  fun _ _ h => ext h <| gen_zpow_inj (by rw [← degree_gal, ← degree_gal, h])

lemma deck_injective : Function.Injective (deck (p := p)) :=
  fun _ _ h => gal_injective <| (ratPlace p).loc_injective (congrArg TimeType.g h)

lemma deck_isClosedEmbedding : Topology.IsClosedEmbedding (deck (p := p)) :=
  .of_continuous_injective_isClosedMap deck.continuous deck_injective proper_deck.isClosedMap

end WeilGroup

namespace Phase

lemma place_of (x : TimeAxis) :
    (of p x).place = x.g • PlaceOver.origin (.finite p) :=
  Subtype.ext (AbsPlace.ext_abs fun a =>
    (place_abs ..).trans (AbsPlace.abs_smul x.g (PlaceOver.origin (.finite p)).1 a).symm)

lemma place_smul (x : TimeAxis) (q : Phase p) : (x • q).place = x.g • q.place := by
  obtain ⟨y,rfl⟩ := of_surjective q
  simp [place_of,mul_smul]

lemma measurePreserving_time_place :
    MeasurePreserving (fun q : Phase p => (q.time, q.place)) volume
      ((uniform p 0).prod (PlaceOver.μ (.finite p))) := by
  have hm := (measurable_time (p := p)).prodMk measurable_place
  refine ⟨hm,?_⟩
  rw [← measurePreserving_chart.map_eq, Measure.map_map hm measurable_chart]
  refine (Measure.map_congr ?_).trans
    (((MeasurePreserving.id _).prod (PlaceOver.measurePreserving_origin _)).map_eq)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_uniform (p := p) 0)]
    with x hx
  exact Prod.ext (timeFrom_of_eq hx) (place_of _)

lemma measurePreserving_place :
    MeasurePreserving (place (p := p)) volume (PlaceOver.μ (.finite p)) :=
  measurePreserving_snd.comp measurePreserving_time_place

lemma transport_smul_origin (w : PhasePlace p) :
    w.transport • PlaceOver.origin (.finite p) = w :=
  (place_of ⟨0,w.transport⟩).symm.trans (PhasePlace.place_transport ..)

end Phase
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
