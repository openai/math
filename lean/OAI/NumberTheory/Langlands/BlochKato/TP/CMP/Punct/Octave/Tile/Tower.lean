module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Note
import Mathlib.MeasureTheory.Group.Integral

/-!
# Posts and the exponential mass
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Octave

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)

namespace Tile
open _root_.MeasureTheory
variable {O} (T : O.Tile)

/-- Exponential mass of the lifted tile. -/
def mass := (∫ x in T.zone, exp (-x)) / Fintype.card O.G

/-- Translation convention. -/
theorem mass_at (b a : ℝ) :
    (∫ x in Icc (T.lo-b) (T.hi-b), a * exp (-(x+b))) / Fintype.card O.G =
      a * T.mass := by
  rw [integral_const_mul,mass,mul_div_assoc]
  suffices (∫ x in Icc (T.lo-b) (T.hi-b), exp (-(x+b))) = ∫ x in T.zone, exp (-x) by rw [this]
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_add_right_eq_self ((T.zone).indicator _) b]
  congr 1
  ext x
  have : x ∈ Icc (T.lo-b) (T.hi-b) ↔ x+b ∈ T.zone :=
    and_congr sub_le_iff_le_add le_sub_iff_add_le
  simp [indicator,this]

theorem mass_pos : 0 < T.mass := by
  unfold mass
  refine div_pos ((setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (Real.exp_pos _).le)
    (Real.continuous_exp.comp continuous_neg |>.continuousOn.integrableOn_compact isCompact_Icc)).mpr ?_)
    (by positivity)
  simp [support, Real.exp_ne_zero, T.lt]

def rise (x : ℝ) := x + T.deck * v.period

theorem rise_base {x} (h : x ∈ T.base.zone) : T.rise x ∈ T.zone :=
  by simpa only [shift_base,rise] using (T.base.zone_shift (k := T.deck)).mpr h

/-- The post track. Exponential profile in the coordinates of T,
but always played in the base cell. -/
def tower : Track K :=
  T.base.dewy (O.single T.base.hue)
    (.wave 1 (T.deck * v.period) zero_le_one)

theorem tower_tight : T.tower.Tight := dew_tight ..

theorem tower_carries : T.base.Carries T.tower := dew_carries _ _ _ fun _ h => h

theorem tower_apply (n z) :
    T.tower n z = (v.period * exp (-T.rise (tick n z))) * T.base.drum n z := by
  unfold tower drum
  by_cases e : TimeGroup.gal K z ∈ O.single T.base.hue
  · rw [dew_val _ _ _ e,dew_val _ _ _ e]
    have := O.pos
    unfold rise
    simp only [Rise.wave,Rise.const]
    field_simp
  simp [dewy,Rail.voice_apply,e]

def ratio (_T : O.Tile) (x : ℝ) := v.period * exp (-x)

theorem ratio_pos (x) : 0 < T.ratio x := mul_pos O.pos (Real.exp_pos _)

theorem ratio_anti : Antitone T.ratio :=
  fun _ _ e => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg e)) O.pos.le

/-- Relift by one. -/
theorem tower_shift (n z) :
    O.p * (T.shift 1).tower n z = T.tower n z := by
  rw [tower_apply,tower_apply,base_shift, ← O.freq, ← mul_assoc, mul_left_comm, ← Real.exp_add]
  congr 3
  simp only [rise,shift]
  push_cast; ring

variable [MeasurableSpace K] [BorelSpace K]

theorem tower_cost : T.tower.Cost T.mass := by
  unfold tower
  rw [← one_mul T.mass, ← T.mass_at (T.deck * v.period)]
  rw [show T.lo - T.deck * v.period = T.base.lo from
      sub_eq_iff_eq_add.mpr (by rw [←lo_shift,shift_base]),
    show T.hi - T.deck * v.period = T.base.hi from
      sub_eq_iff_eq_add.mpr (by rw [←hi_shift,shift_base])]
  exact dew_cost _ _ _ _ (O.price _)

end Tile
end Octave

namespace Octave.Tile
open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}

variable (T)

def post (i : ℕ) : ℝ →+ (ℕ → Paint K) where
  toFun r n := seam i F.z (r • (T.tower n).val)
  map_zero' := funext fun _ => by simp
  map_add' r s := funext fun _ => by simp [add_smul]

theorem post_eq (i) (s : ℝ≥0) : T.post i s = (s • T.tower).cut i F.z := rfl

theorem post_nonneg (ha : 0 ≤ a) : 0 ≤ T.post i a := by
  let s : ℝ≥0 := ⟨a,ha⟩
  change 0 ≤ T.post i s
  rw [post_eq]
  exact Track.cut_nonneg (s • T.tower) i F.z

theorem post_mono : Monotone (T.post i) := by
  intro _ _ h
  rw [← sub_nonneg, ← map_sub]
  exact T.post_nonneg (sub_nonneg.mpr h)

theorem post_shift (i r) : (T.shift 1).post i (O.p*r) = T.post i r := by
  funext n
  apply congrArg (seam i F.z)
  apply Seam.ext
  intro z
  change ↑O.p*r*(T.shift 1).tower n z = r*T.tower n z
  rw [mul_comm (O.p:ℝ), mul_assoc, tower_shift]

theorem price (ne : i ≠ F.z) (r) : F.Price i (T.post i r) (r * T.mass) := by
  have h (s : ℝ≥0) : F.Price i (T.post i s) (s * T.mass) :=
    (T.tower_cost.smul s).price F ne
  rcases le_total 0 r with e|e
  · exact h ⟨r,e⟩
  rw [← neg_neg r, map_neg, neg_mul]
  exact (h ⟨-r,neg_nonneg.mpr e⟩).neg

theorem mass_shift : O.p * (T.shift 1).mass = T.mass := by
  -- cost via price
  obtain ⟨i,hi⟩ := exists_ne F.z
  have h := (T.shift 1).price hi (O.p * 1 : ℝ)
  rw [post_shift,mul_one] at h
  have j := T.price hi 1
  rw [one_mul] at j
  exact tendsto_nhds_unique h j

variable [F.Oiled]

theorem twig (ne : i ≠ F.z) (hi : i ∉ A) (hz : F.z ∈ A) (ha : 0 ≤ a) :
    F.Twig A i (T.post i a) :=
  (T.tower_tight.smul ⟨a,ha⟩).twig F.oil hi hz ne

theorem post_pass (ne : i ≠ F.z) (p : A ⊆ F.I) (hi : i ∈ A) (hz : F.z ∈ A) (r) :
    F.Pass A (T.post i r) := by
  have h (s : ℝ≥0) : F.Pass A (T.post i s) :=
    (T.tower_tight.smul s).pass F.oil p hi hz ne ne
  rcases le_total 0 r with e|e
  · exact h ⟨r,e⟩
  rw [← neg_neg r,map_neg]
  exact (h ⟨-r,neg_nonneg.mpr e⟩).neg

theorem post_pass' (m : F.Flag A d i) (r) : F.Pass A (T.post i r) :=
  T.post_pass m.ne m.sub m.here m.perm _

variable {T} (m : F.Flag A d i) {r : ℝ}
include m

theorem post_low (hr : 0 ≤ r) (hb : 0 < b) (h : b ≤ r * T.ratio T.hi) :
    (T.key i).part (F.box A (d - T.post i r)) ≤ F.box A (d - F.nail i b) := by
  let s : ℝ≥0 := ⟨r,hr⟩
  let t : ℝ≥0 := ⟨b,hb.le⟩
  refine le_trans ?_ (T.base.beat.cover m (s := t) hb)
  apply (T.key i).mono
  change F.muff A d i (s • T.tower) ≤ _
  apply F.muff_anti
  apply Eventually.of_forall
  intro n z
  change b * T.base.drum n z ≤ r * T.tower n z
  rw [tower_apply,← mul_assoc]
  rcases ((T.base.drum n).nonneg z).eq_or_lt with p|p
  · rw [← p,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left
      (T.ratio_anti (T.rise_base (Ioo_subset_Icc_self
        (T.base.drum_carries _ _ p).1)).2) hr)) p.le

omit m [F.Oiled] in
private theorem stray (g : U.Sub T) (s t : ℝ≥0)
    (h : ∀ x ∈ U.zone, s * T.ratio x < t) :
    ∃ w : Track K, w.Tight ∧ F.Skew U.base.drum w ∧
      s • T.tower ≤ t • T.base.drum + w := by
  let high := {x | (t:ℝ) ≤ s * T.ratio (T.rise x)}
  have c : IsClosed high := isClosed_le continuous_const
    (by unfold ratio rise; fun_prop)
  have dis : T.base.zone ∩ high ⊆ U.base.zoneᶜ := by
    rintro x ⟨_,y⟩ e
    have z : T.rise x ∈ U.zone := by
      unfold rise
      rw [← g.deck]
      exact U.rise_base e
    exact (h _ z).not_ge y
  obtain ⟨f,_,one,out⟩ := shutter (isCompact_Icc.inter_right c)
    isClosed_Icc.isOpen_compl dis
  let j := Rise.wave (s:ℝ) (T.deck * F.v.period) s.coe_nonneg
  let k : Rise :=
    ⟨fun x => j x * f x, fun x => mul_nonneg (j.nn _) (f.nonneg _), j.shape.mul f.smooth⟩
  let w := T.base.dewy (O.single T.base.hue) k
  have formula (n z) : w n z = s * T.tower n z * f (tick n z) := by
    unfold w tower
    by_cases e : TimeGroup.gal K z ∈ O.single T.base.hue
    · rw [dew_val _ _ _ e,dew_val _ _ _ e]
      simp only [Rise.wave,j,k]; ring
    simp [dewy,Rail.voice_apply,e]
  refine ⟨w,dew_tight ..,Eventually.of_forall ?_,?_⟩
  · intro n x hx a b e pa pb
    have z := (U.base.drum_carries n a pa).1
    have y := Ioo_subset_Icc_self (T.base.dew_pos _ _ pb).1
    obtain ⟨m,l,-⟩ := O.echo n x hx e
    obtain rfl := eq_zero g.base.deck z (l ▸ y)
    rw [Int.cast_zero,zero_mul,add_zero] at l
    rw [formula] at pb
    apply out (foot (pos_of_mul_pos_right pb
      (mul_nonneg s.coe_nonneg ((T.tower _).nonneg _))))
    rw [l]; exact Ioo_subset_Icc_self z
  · intro n z
    change s * T.tower n z ≤ t * T.base.drum n z + w n z
    have nn := mul_nonneg t.coe_nonneg ((T.base.drum n).nonneg z)
    rcases ((T.tower n).nonneg z).eq_or_lt with p|p
    · rw [← p,mul_zero]; exact add_nonneg nn ((w n).nonneg z)
    have z₁ := Ioo_subset_Icc_self (T.tower_carries n z p).1
    rcases le_total (t:ℝ) (s * T.ratio (T.rise (tick n z))) with y|y
    · rw [formula,one _ ⟨z₁,y⟩,mul_one]
      exact le_add_of_nonneg_left nn
    rw [tower_apply, ←mul_assoc]
    exact (mul_le_mul_of_nonneg_right y ((T.base.drum n).nonneg z)).trans
      (le_add_of_nonneg_right ((w n).nonneg z))

/-- Local sharp bound. By localizing the shutter to the subtile
and using the off-tile rule. -/
theorem post_high (g : U.Sub T) (hr : 0 ≤ r) (hb : 0 < b)
    (h : ∀ x ∈ U.zone, r * T.ratio x < b) :
    (U.key i).part (F.box A (d - F.nail i b)) ≤ F.box A (d - T.post i r) := by
  let s : ℝ≥0 := ⟨r,hr⟩
  let t : ℝ≥0 := ⟨b,hb.le⟩
  obtain ⟨w,small,skew,y⟩ := stray g s t h
  refine le_trans ((U.key i).mono (T.base.beat.mute m (s := t) hb)) ?_
  change _ ≤ F.muff A d i (s • T.tower)
  refine le_trans ?_ (F.muff_anti (Eventually.of_forall y))
  rw [muff,Track.add_cut,← sub_sub]
  exact off (T := U.base)
    (m.less F.oil (T.base.beat.tight.smul t)) small skew

end Octave.Tile
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
