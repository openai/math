module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Rider
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunEdges
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic

/-!
# Reaching into a window

Shade through tracks. Trail reading and purity (for each regular
prefix, ae its shade at every track is reached via ultralimit).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {s : ℝ} {L : PointLift (legMeasure G p)}
  {x y : F.Generic}

namespace Day

variable (day : Day R p s L)
include day

variable [Scope.SunAPI]

lemma shade_cont (z x) : Continuous (R.shade p s z x) :=
  continuous_const.add ((day.valid z).sf.lip_J_right _).continuous

lemma shade_top (z q) : R.shade p s z ⊤ q = rk q := by
  simp [Radar.shade,day.dark_top,(day.valid z).J_top]

lemma shade_bot (z q) : R.shade p s z ⊥ q = 0 := by
  simp [Radar.shade,day.dark_bot,(day.valid z).J_bot]

variable [Scope.RoomAPI] {A : ℝ → F}

lemma shade_pt {a b} (hx : F.Regular x) (ha : F.Track p s A)
    (lo : F.rail p s a ≤ A) (hi : A ≤ F.rail p s b) (ab : a ≤ b) (z) :
    R.shade p s z x ((R.ray p s z).pt A) =
      R.dark p s x z + (R.rayHt p s z (F.rider (F.rail p s a) A x) - a + a*rk x) := by
  have k := day.valid z
  rw [Radar.shade,k.sf.J_ind hx
      ((k.fm.pt_base _).symm.trans_le (k.pt_mono (k.sees_base a) ha lo))
      ((k.pt_mono ha (k.sees_base b) hi).trans_eq (k.fm.pt_base _))]
  have tr := k.sees_strip ab hx
  have e : A ⊓ (R.ray p s z).strip a b x = F.rider (F.rail p s a) A x :=
    inf_rider lo hi x
  rw [← k.fm.pt_inf ha tr,k.fm.rk_pt (k.sees_inf ha tr),e]
  rfl

lemma shade_trail (hx : F.Regular x) (ha : F.Track p s A) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (F.free.tip x) (A t)) (rk x)
        (-R.shade p s z x ((R.ray p s z).pt A)) := by
  obtain ⟨a,b,ab,lo,hi⟩ := window ha
  have tr := F.track_rail p s a
  filter_upwards [day.height_trail (tr.rider ha x),day.rail_trail hx a,day.height_trail tr]
    with z hd ht h
  have eq : R.rayHt p s z (F.rail p s a) = a := (day.valid z).height_base a
  rw [eq] at h
  exact ((hd.add ht).drop h (Eventually.of_forall (rider_loss _ lo ha x))).cast
    (by ring) (by rw [day.shade_pt hx ha lo hi ab]; ring)

/-- Reach shade along a point lift simultaneously on all tracks. -/
lemma shade_reached (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, ∀ {A}, F.Track p s A →
      Tendsto (fun w => R.shade p s w x ((R.ray p s w).pt A)) (L z)
        (𝓝 (R.shade p s z x ((R.ray p s z).pt A))) := by
  filter_upwards [L.ae_tendsto (day.dark_integrable hx).aestronglyMeasurable.aemeasurable] with z hz A ha
  obtain ⟨a,b,ab,lo,hi⟩ := window ha
  simp only [day.shade_pt hx ha lo hi ab]
  exact hz.add (((day.pure_height ((F.track_rail p s a).rider ha x) z).sub_const _).add_const _)

end Day
end OAI.NumberTheory.Langlands.BlochKato.Transverse
