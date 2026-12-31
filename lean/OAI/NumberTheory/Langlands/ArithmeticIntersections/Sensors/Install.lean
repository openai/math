module

import OAI.NumberTheory.Langlands.Tits.TitsCone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Sight
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Installation via generic extraction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters
open _root_.Filter
variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} {d : Seed W} {t : ℝ}

private lemma rectangle {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X] (p x y : X)
    {a b : ℝ} (hx : dist x 0 ^ 2 = a) (hy : dist y 0 ^ 2 = b)
    (h : a + b ≤ dist x y ^ 2) (hp : dist p 0 ^ 2 = a + b)
    (ex : dist p x ^ 2 ≤ b) (ey : dist p y ^ 2 ≤ a) :
    coneAdd x y = p := by
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply (dist_coneAdd_sq_le x y p).trans
  unfold pairing
  linarith

variable [Standard W] [Recognizable W] [Seed.Good d] [EchoKit] [PredictionResults]

omit [EchoKit] [PredictionResults] in
private lemma split_by_copy (w : FinPlace F) (x : State W.gen (A.prod C)) (u : State W.gen C)
    (h : ∀ t, 0 < t → ∃ a, flow w t x = a ⊗ₑ flow w t u) :
    x = (split x).1 ⊗ₑ u := by
  have hx : push (.swap23 A C C) (x ⊗ₑ u) = x ⊗ₑ u := by
    apply recognize w
    intro t ht
    obtain ⟨a, ha⟩ := h t ht
    rw [flow_push, flow_tens, ha, Gate.swap23, push_trans, push_trans, push_swap,
        push_assoc_symm, push_prod, push_swap, push_refl]
  have q := (splitRetraction_split _).append_fst x u
  rw [hx, split_tens] at q
  exact congrArg Prod.fst q

namespace Seed

open Langlands

lemma Shows.together {x : State W.gen (A.prod C)} {z : C → 𝓞 F}
    (hx : d.Shows x (pad y z) I) (h : Witness w y I b) (ht : 0 < t) :
    flow w t (coneAdd x (0 ⊗ₑ anchor W.gen C 1)) =
      d.ray h.split y I t ⊗ₑ flow w t (anchor W.gen C 1) := by
  let u := anchor W.gen C 1
  let g : State W.gen (A.prod C) := 0 ⊗ₑ u
  let e := (d.receiver h.split y).dir (frame _ I)
  let p := tensDir e ((W.sun w).dir u)
  have pr {t : ℝ} (ht : 0 < t) :
      p.ray 0 t = d.ray h.split y I t ⊗ₑ flow w t u := by
    rw [tensDir_zero_ray _ _ ht.le, flow_ray, (d.laws h.split y).ray (d.receive h) ht.le]
    rfl
  rw [← flow_ray, ← pr ht, (Recognizable.isom (W := W) w _).coneAdd (SunMap.dir_zero _) x g]
  have gsize : dist u 0 ^ 2 = log (Nat.card C) := by
    rw [dist_anchor_one, sq_sqrt, Standard.rate W]
    exact rate_nonneg ..
  apply congrArg (fun r => Tits.ray r 0 t)
  apply rectangle (a := I.len) (b := log (Nat.card C))
  · rw [Solar.dir_speed, hx.size (h.pad z).lit]
  · rw [Solar.dir_speed, dist_tens_zero_sq, gsize]
    simp
  · let s := log w.p.val * exp I.lo
    have hs : 0 < s := mul_pos (log_pos (by exact_mod_cast w.p.property.one_lt)) (exp_pos _)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    rw [← mul_pow]
    have a := Tits.dist_ray_le ((W.sun w).dir x) ((W.sun w).dir g) 0 hs.le
    rw [flow_ray, flow_ray, hx (h.pad z) hs, flow_tens, flow_zero, flow_anchor _ _ _ hs.le] at a
    rw [← d.pad_early h hs.le (pilot h) z]
    exact pow_le_pow_left₀ dist_nonneg a _
  · rw [speed_tensDir, Solar.dir_speed, gsize, (d.laws h.split y).speed (d.receive h)]
    change 1 * Fr.rate 1 (frame _ I) + _ = _
    rw [Fold.rate _ h.len, one_mul]
  · apply velocity_le
    intro s hs
    rw [pr hs, flow_ray, flow_anchor _ _ _ hs.le, hx (h.pad z) hs]
    exact d.pad_bound h hs.le z
  · apply velocity_le
    intro s hs
    rw [pr hs, flow_ray, flow_tens, flow_zero, dist_tens_tens_right, d.size_ray h hs.le]

lemma extracted {z : C → 𝓞 F} {x} (hx : d.Shows x (pad y z) I) :
    ∃ v, d.Shows v y I := by
  let u := anchor W.gen C 1
  let s := coneAdd x (0 ⊗ₑ u)
  refine ⟨(split s).1, ?_⟩
  intro w b h t ht
  have e := split_by_copy w s u (fun t ht => ⟨_, hx.together h ht⟩)
  have q : flow w t s = _ := hx.together h ht
  rw [e, flow_tens] at q
  exact (tens_inj.mp q).1

end Seed

lemma Installed.pad_rule {Q : Query W} (k : Installed d Q) (l : Lit y I) (z : C → 𝓞 F) :
    coneAdd (Q.q (pad y z) I) (0 ⊗ₑ anchor W.gen C 1) =
      Q.q y I ⊗ₑ anchor W.gen C 1 := by
  obtain ⟨w, _, h⟩ := l
  apply recognize w
  intro t ht
  rw [(k (h.pad z).lit).together h ht, flow_tens, k h.lit h ht]

omit [EchoKit] [PredictionResults] in
lemma band_induction (P : Band → Prop)
    (small : ∀ I : Band, 0 ≤ I.len → I.len ≤ log 2 → P I)
    (step : ∀ I J K : Band, Stitch I J K → J.len = log 2 → P I → P K)
    (I : Band) (h : 0 ≤ I.len) : P I := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (I.len / log 2)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing I with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_total I.len (log 2) with le|le
    · exact small _ h le
    let L : Band := ⟨I.lo, I.hi - log 2⟩
    let R : Band := ⟨I.hi - log 2,I.hi⟩
    have l : L.len = I.len - log 2 := by simp only [Band.len, L]; ring
    have r : R.len = log 2 := by simp [Band.len, R]
    have st : Stitch L R I := ⟨by rw [l]; exact sub_nonneg.mpr le,
      pos.le.trans r.ge, rfl,rfl,rfl⟩
    refine step L R I st r (ih _ st.hi ?_)
    rw [l]
    push_cast at hn
    linarith

namespace Seed

/-- Intermediate desideratum: individual short readings. -/
class Localized (d : Seed W) : Prop where
  exists_shows {A : Letter} {y : A → 𝓞 F} {I : Band} (h : Active y I) :
    ∃ x, d.Shows x y I ∧ (∀ c ∈ h.reading.budget, W.height x ≤ (c : ℝ))

variable [Localized d]

omit [PredictionResults] in
lemma exists_shows_bit (hy : Bit y) (hi : 0 ≤ I.len) :
    ∃ x, d.Shows x y I := by
  have small (I : Band) (h : 0 < I.len) (le : I.len ≤ log 2) :
      ∃ x, d.Shows x y I := by
    obtain ⟨x, hx, _⟩ := Localized.exists_shows (d := d) ⟨h, le, hy⟩
    exact ⟨x,hx⟩
  refine band_induction (fun I => ∃ x, d.Shows x y I) ?_ ?_ I hi
  · intro I h le
    rcases h.eq_or_lt with e|e
    · exact ⟨0, shows_zero e.symm⟩
    exact small _ e le
  · rintro I J K e r ⟨x,hx⟩
    obtain ⟨_,hz⟩ := small J (by rw [r]; exact log_pos (by norm_num)) r.le
    exact ⟨_,Shows.merge e hx hz⟩

lemma exists_shows (hi : 0 ≤ I.len) : ∃ x, d.Shows x y I := by
  let z : Lab.ofFinite Bool → 𝓞 F := bitVal
  have bit : Bit (pad y z) := bit_bitVal.add y
  obtain ⟨_,hx⟩ := exists_shows_bit (d := d) bit hi
  exact extracted hx

theorem install (d : Seed W) [Good d] [Localized d] :
    ∃ Q, Installed d Q := by
  refine ⟨⟨fun y I => Classical.epsilon (fun x => d.Shows x y I)⟩, ?_⟩
  intro A I y l
  exact Classical.epsilon_spec (exists_shows (d := d) (y := y) l.len)

end Seed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
