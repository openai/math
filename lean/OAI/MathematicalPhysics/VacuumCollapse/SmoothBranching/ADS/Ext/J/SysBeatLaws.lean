module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Basic arithmetic of beat indices

Beat frequency support, soundness of the indexing, gaps and
box bounds for the ADS junction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

namespace Zed

theorem low_val {x : Zed} (h : x ≠ 0) : Low 0 x.val := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one, ← x.val_abs]
  have hp : (0 : Zed).val < |x|.val := abs_pos.mpr h
  simpa only [val_zero, zero_add] using (0 : Zed).int.add_one_le |x|.int hp

theorem mem_floor_iff {x : Zed} {b : K} : x ∈ (Zed.floor b).set ↔ |x.val| ≤ b := by
  rw [mem_set, le_floor, val_abs]

theorem count_floor_price {p : ℝ} (hp : p ≤ 0) :
    Price p (tabCard (Zed.floor (mon p)).set) := by
  have h : 0 ≤ (Zed.floor (mon p)).val :=
    IntK.zero.le_floor_iff.mpr (mon_pos _).le
  have f : Price p (Zed.floor (mon p)).val := (Price.mon p).of_le h (K.floor_le _)
  rw [Zed.card_set, max_eq_left (add_nonneg (add_nonneg h h) zero_le_one)]
  exact (f.add f).add (.mono .one hp)

end Zed

namespace Beat

variable {i : Beat}

theorem pair_injective : Function.Injective pair :=
  fun _ _ h => Prod.ext (Zed.ext (congrArg Prod.fst h)) (Zed.ext (congrArg Prod.snd h))

theorem up_or_neg (i : Beat) : i.Up ∨ Up (-i) := by
  rcases lt_trichotomy 0 i.1 with h|h|h
  · exact .inl (.inl h)
  · rcases le_total 0 i.2 with t|t
    · exact .inl (.inr ⟨h.symm,t⟩)
    · exact .inr (.inr ⟨neg_eq_zero.mpr h.symm, neg_nonneg.mpr t⟩)
  · exact .inr (.inl (neg_pos.mpr h))

@[simp] theorem up_zero : Up 0 := .inr ⟨rfl,le_refl _⟩

theorem Up.eq_zero (h : i.Up) (g : Up (-i)) : i = 0 := by
  rcases h with h | ⟨h,t⟩
  · cases g with
    | inl q => exact (h.not_gt (neg_pos.mp q)).elim
    | inr q => exact (h.ne' (neg_eq_zero.mp q.1)).elim
  · cases g with
    | inl q => exact ((neg_pos.mp q).ne h).elim
    | inr q => exact Prod.ext h (le_antisymm (neg_nonneg.mp q.2) t)

@[simp] theorem neg_mem_box {b : Zed} : -i ∈ box b ↔ i ∈ box b := by
  simp only [mem_box, Prod.fst_neg, Prod.snd_neg, abs_neg]

variable {w : ℝ}

theorem mem_box_floor {b : K} :
    i ∈ box (Zed.floor b) ↔ |i.1.val| ≤ b ∧ |i.2.val| ≤ b :=
  and_congr Zed.mem_floor_iff Zed.mem_floor_iff

theorem price_of_mem_box (h : i ∈ box (Zed.floor (mon w))) : Price w i.pair :=
  let h' := mem_box_floor.mp h
  ⟨Price.of_mon h'.1, Price.of_mon h'.2⟩

theorem mem_box_of_price {p : ℝ} (h : Price p i.pair) (hw : w < p) :
    i ∈ box (Zed.floor (mon w)) :=
  mem_box_floor.mpr ⟨(h.fst.high hw).abs_lt_mon.le, (h.snd.high hw).abs_lt_mon.le⟩

variable {A R : Type} [Reps A R] {f : A → Beat} {U : Set A}

theorem lifts_pair_iff : LiftsOn (fun a => (f a).pair) U ↔ LiftsOn f U :=
  ⟨fun h => .pair (Zed.lifts_val_iff.mp h.fst) (Zed.lifts_val_iff.mp h.snd),
   fun h => .pair (Zed.lifts_val_iff.mpr h.fst) (Zed.lifts_val_iff.mpr h.snd)⟩

theorem lifts_up (h : LiftsOn f U) : LiftsOn (fun a => (f a).Up) U :=
  .or (Zed.lifts_lt (.const _) h.fst)
    (.and (h.fst.eq (.const _)) (Zed.lifts_le (.const _) h.snd))

theorem lifts_box {b : A → Zed} (h : LiftsOn f U) (g : LiftsOn b U) :
    LiftsOn (fun a => f a ∈ box (b a)) U :=
  .and (Zed.lifts_le (Zed.lifts_abs h.fst) g) (Zed.lifts_le (Zed.lifts_abs h.snd) g)

end Beat

namespace Stage

variable [Request] [Design] [Forecast]
variable (s : Stage)

theorem sound_zero : s.sound 0 = 0 := by
  simp only [sound, Clk.tone, Beat.pair_zero, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]

theorem sound_add (i j : Beat) : s.sound (i+j) = s.sound i + s.sound j := by
  simp only [sound, Clk.tone, Beat.pair_add, Prod.fst_add, Prod.snd_add, add_mul]
  exact add_add_add_comm ..

theorem sound_neg (i : Beat) : s.sound (-i) = -s.sound i := by
  simp only [sound, Clk.tone, Beat.pair_neg, Prod.fst_neg, Prod.snd_neg, neg_mul, neg_add]

theorem sound_sub (i j : Beat) : s.sound (i-j) = s.sound i - s.sound j := by
  rw [sub_eq_add_neg, sound_add, sound_neg, sub_eq_add_neg]

theorem sound_zsmul (z : ℤ) (i : Beat) : s.sound (z • i) = z • s.sound i :=
  map_zsmul (⟨⟨s.sound, s.sound_zero⟩, s.sound_add⟩ : Beat →+ K) z i

theorem lifts_sound {A R : Type} [Reps A R] {f : A → Beat} {U : Set A} (h : LiftsOn f U) :
    LiftsOn (fun a => s.sound (f a)) U :=
  let g := Beat.lifts_pair_iff.mpr h
  .add (g.fst.mul (.const _)) (g.snd.mul (.const _))

variable {s} {w w' : ℝ} {i j : Beat}

namespace Allows

theorem mono (h : s.Allows w i) (hw : w ≤ w') : s.Allows w' i :=
  ⟨h.1, h.2.mono (neg_le_neg hw)⟩

theorem zero : s.Allows w 0 := ⟨fun _ => rfl, Price.zero⟩

theorem add (h : s.Allows w i) (g : s.Allows w j) : s.Allows w (i+j) :=
  ⟨fun hh => by rw [Prod.snd_add, h.1 hh, g.1 hh, zero_add], h.2.add g.2⟩

theorem neg (h : s.Allows w i) : s.Allows w (-i) :=
  ⟨fun hh => neg_eq_zero.mpr (h.1 hh), h.2.neg⟩

theorem sub (h : s.Allows w i) (g : s.Allows w j) : s.Allows w (i-j) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem zsmul (h : s.Allows w i) (z : ℤ) : s.Allows w (z • i) :=
  let G : AddSubgroup Beat := {
    carrier := {j | s.Allows w j}
    zero_mem' := .zero
    add_mem' := fun h₁ h₂ => Allows.add h₁ h₂
    neg_mem' := fun h₁ => Allows.neg h₁ }
  G.zsmul_mem h z

theorem fst (h : s.Allows w i) : Price (-w) i.1.val := h.2.fst
theorem snd (h : s.Allows w i) : Price (-w) i.2.val := h.2.snd

theorem isTone (h : s.Allows w i) : s.IsTone i.pair :=
  ⟨i.1.int, i.2.int, fun hh => by rw [Beat.pair_snd, h.1 hh, Zed.val_zero]⟩

theorem mem_beats (h : s.Allows w i) (hw : w ≤ s.fullWidth) : i ∈ s.beats.set :=
  Beat.mem_box_of_price (h.mono hw).2 (by eprice [s.weight_pos])

end Allows

@[simp] theorem allows_zero : s.Allows w 0 := .zero

@[simp] theorem allows_neg_iff : s.Allows w (-i) ↔ s.Allows w i :=

  ⟨fun h => (neg_neg i) ▸ h.neg, Allows.neg⟩

theorem price_mem_beats (h : i ∈ s.beats.set) : Price (-(s.fy (35*s.b'))) i.pair := by
  simpa only [Params.fy, neg_mul, mul_neg] using Beat.price_of_mem_box h

namespace Valid
open scoped DPrice

theorem sound_mesh (hs : s.Valid) (i : Beat) : IntK (s.sound i / s.mesh) := by
  rw [sound, Clk.tone, add_div, mul_div_assoc, mul_div_assoc]
  exact .add (i.1.int.mul hs.clk.fast_mesh) (i.2.int.mul hs.clk.slow_mesh)

theorem price_sound (hs : s.Valid) (hi : Price (-w) i.pair) :
    Price (-w - s.fy (s.b' / 10)) (s.sound i) := by
  have hf := hs.clk.fast_price
  have hg := hs.clk.slow_price
  rw [sub_eq_add_neg]
  exact .add (hi.fst.mul (by dprice s.weight_pos [hf]))
    (hi.snd.mul (by dprice s.weight_pos [hg]))

theorem price_sound_slow (hs : s.Valid) (h : i.1 = 0) (hi : Price (-w) i.pair) :
    Price (-w + s.fy (s.v 234.8)) (s.sound i) := by
  rw [sound, Clk.tone, Beat.pair_fst, h, Zed.val_zero, zero_mul, zero_add]
  exact hi.snd.mul hs.clk.slow_price

theorem low_sound_fast (hs : s.Valid) (h : i.1 ≠ 0)
    (hi : Price (-s.fy (100*s.b')) i.2.val) :
    Low (s.fy (s.b' / 10)) (s.sound i) := by
  rw [sound, Clk.tone, Beat.pair_fst, Beat.pair_snd]

  dprice s.weight_pos [Zed.low_val h, hi, hs.clk.fast_pos.ne', hs.clk.fast_inv_price,
    hs.clk.slow_price]

theorem low_sound (hs : s.Valid) (hi : s.Allows (s.fy (100*s.b')) i) (h : i ≠ 0) :
    Low (s.fy (s.v 235.5)) (s.sound i) := by
  by_cases h' : i.1 = 0
  · have he : i.2 ≠ 0 := fun e => h (Prod.ext h' e)
    have hn : s.slow ≠ 0 := fun e => he (hi.1 e)
    rw [sound, Clk.tone, Beat.pair_fst, h', Zed.val_zero, zero_mul, zero_add, Beat.pair_snd]
    dprice s.weight_pos [hn, hs.clk.slow_inv_price, Zed.low_val he]
  dprice s.weight_pos [hs.low_sound_fast h' hi.snd]

theorem eq_of_sound (hs : s.Valid) (hi : s.Allows (s.fy (100*s.b')) i)
    (hj : s.Allows (s.fy (100*s.b')) j) (h : s.sound i = s.sound j) :
    i = j := by
  by_contra hh
  exact (hs.low_sound (hi.sub hj) (sub_ne_zero.mpr hh)).ne_zero
    (by rw [sound_sub, h, sub_self])

end Valid
end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
