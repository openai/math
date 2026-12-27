module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FreqBox.Bisection

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Coloured bands and packets

Conveniences for working with the period axioms and fine meshes.
A `Stripe F` is simply a bin at level F of length at most 0.54.
A packet adds a constant height; we'll usually picture it as a rectangle.
Intervals are half-open as usual. Mass in log coordinates is denoted `κ`,
frequency integral is denoted `ικ`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Real MeasureTheory Filter

namespace BSD.P2.Film

/-- A short bin of the log axis, in one colour at a fixed level. -/
@[ext] structure Stripe (F : Level) where
  x : ℝ
  y : ℝ
  g : F.G
  xy : x < y
  len_le : y - x ≤ 0.54

namespace Stripe

variable {F : Level} (I : Stripe F)

def len := I.y - I.x
def κ := I.len / (F.degree : ℝ)
def ικ := (exp I.y - exp I.x) / (F.degree : ℝ)

def cell : TimeCell := ⟨F, I.g, I.x, I.y, I.xy⟩
def band := Ico I.x I.y
def set := I.cell.set
def atSet : Set F.Time := {z | z.t ∈ I.band ∧ z.g = I.g}

lemma len_pos : 0 < I.len := sub_pos.mpr I.xy
lemma κ_pos : 0 < I.κ := I.cell.mass_pos
lemma ικ_pos : 0 < I.ικ :=
  div_pos (sub_pos.mpr (exp_lt_exp.mpr I.xy)) (by exact_mod_cast F.degree_pos)

lemma mem_set (z) : z ∈ I.set ↔ z.t ∈ I.band ∧ F.res z.g = I.g := Iff.rfl

lemma mem_closure (z) : z ∈ closure I.set ↔ z.t ∈ Icc I.x I.y ∧ F.res z.g = I.g :=
  I.cell.mem_closure_set z

lemma nonempty_set : I.set.Nonempty := I.cell.nonempty_set

@[simp] lemma resTime_mem (z) : F.resTime z ∈ I.atSet ↔ z ∈ I.set := Iff.rfl

lemma abs_sub_le {v w} (hv : v ∈ closure I.set) (hw : w ∈ closure I.set) :
    |v.t - w.t| ≤ I.len := by
  rw [mem_closure] at hv hw
  exact abs_sub_le_iff.mpr ⟨sub_le_sub hv.1.2 hw.1.1, sub_le_sub hw.1.2 hv.1.1⟩

/-- A rectangular mask. -/
def packet (h : ℝ) : Profile := h • I.cell.profile

lemma packet_of_mem {z} (hz : z ∈ I.set) (h) : I.packet h z = h := by
  rw [packet, Profile.smul_apply, I.cell.profile_apply_of_mem hz, mul_one]

lemma packet_of_notMem {z} (hz : z ∉ I.set) (h) : I.packet h z = 0 := by
  rw [packet, Profile.smul_apply, I.cell.profile_apply_of_notMem hz, mul_zero]

@[simp] lemma packet_zero : I.packet 0 = 0 := zero_smul ..

lemma packet_nonneg {h} (hh : 0 ≤ h) : 0 ≤ I.packet h :=
  smul_nonneg hh I.cell.profile_nonneg

lemma packet_le {p : Profile} (hp : 0 ≤ p) {h} (hle : ∀ z ∈ I.set, h ≤ p z) :
    I.packet h ≤ p := by
  intro z
  by_cases hz : z ∈ I.set
  · rw [packet_of_mem _ hz]; exact hle z hz
  · rw [packet_of_notMem _ hz]; exact hp z

lemma packet_basic {h} (hh : 0 ≤ h) : (I.packet h).Basic :=
  ⟨I.packet_nonneg hh, I.cell.compact_profile.smul _⟩

lemma packet_level (h) : (I.packet h).AtLevel F :=
  I.cell.atLevel_profile.smul _

lemma packet_add (h k) : I.packet (h + k) = I.packet h + I.packet k := add_smul ..

lemma mu_packet (h) : (I.packet h).mu = h * I.κ := by
  rw [packet, Profile.mu_smul, TimeCell.mu_profile]
  rfl

lemma nu_packet (h) : (I.packet h).nu = h * I.ικ := by
  rw [packet, Profile.nu_smul, TimeCell.nu_profile]
  rfl

lemma lower_le : exp I.x * I.κ ≤ I.ικ := by
  have h := I.cell.exp_mass_le_nu .left
  rw [TimeCell.nu_cutProfile] at h
  exact h

lemma le_upper : I.ικ ≤ exp I.y * I.κ := by
  have h := I.cell.nu_le_exp_mass .left
  rw [TimeCell.nu_cutProfile] at h
  exact h

lemma cell_injective : Function.Injective (cell (F := F)) := by
  rintro ⟨⟩ ⟨⟩ h
  simpa [cell, and_comm, and_left_comm, and_assoc] using h

lemma set_injective : Function.Injective (set (F := F)) :=
  TimeCell.set_injective.comp cell_injective

instance : PartialOrder (Stripe F) := .lift set set_injective

variable {I} {J : Stripe F}

lemma le_def : I ≤ J ↔ I.set ⊆ J.set := Iff.rfl

lemma le_iff : I ≤ J ↔ J.x ≤ I.x ∧ I.y ≤ J.y ∧ I.g = J.g := by
  refine ⟨fun h => ?_, ?_⟩
  · have hr : I.cell.Refines J.cell := ⟨le_refl F, h⟩
    obtain ⟨z, hz⟩ := I.nonempty_set
    have hg (K : Stripe F) (hz' : z ∈ K.set) := ((K.mem_set z).mp hz').2
    exact ⟨hr.bounds.1, hr.bounds.2, (hg I hz).symm.trans (hg J (le_def.mp h hz))⟩
  · rintro ⟨hx,hy,hg⟩ z ⟨⟨hx',hy'⟩,hg'⟩
    exact ⟨⟨hx.trans hx', hy'.trans_le hy⟩, hg'.trans hg⟩

lemma packet_mono (h : I ≤ J) {a b} (hab : a ≤ b) (hb : 0 ≤ b) :
    I.packet a ≤ J.packet b := by
  apply packet_le _ (J.packet_nonneg hb)
  intro z hz
  rwa [packet_of_mem _ (le_def.mp h hz)]

lemma len_mono (h : I ≤ J) : I.len ≤ J.len :=
  sub_le_sub (le_iff.mp h).2.1 (le_iff.mp h).1

lemma κ_mono (h : I ≤ J) : I.κ ≤ J.κ :=
  div_le_div_of_nonneg_right (len_mono h) (Nat.cast_nonneg _)

variable (I)

/-- Right translate. -/
def shift (z : F.Time) : Stripe F where
  x := I.x + z.t
  y := I.y + z.t
  g := I.g * z.g
  xy := by simpa using I.xy
  len_le := by simpa using I.len_le

@[simp] lemma shift_x (z) : (I.shift z).x = I.x + z.t := rfl
@[simp] lemma shift_y (z) : (I.shift z).y = I.y + z.t := rfl
@[simp] lemma shift_g (z) : (I.shift z).g = I.g * z.g := rfl
@[simp] lemma shift_len (z) : (I.shift z).len = I.len := by simp [len]
@[simp] lemma shift_κ (z) : (I.shift z).κ = I.κ := by simp [κ]
@[simp] lemma shift_ικ (z) : (I.shift z).ικ = z.R * I.ικ := by
  rw [ικ, shift_x, shift_y, exp_add, exp_add, ικ, TimeType.R]
  ring

@[simp] lemma shift_one : I.shift 1 = I := by ext <;> simp

@[simp] lemma shift_shift (z w) : (I.shift z).shift w = I.shift (z * w) := by
  ext <;> simp [add_assoc, mul_assoc]

@[simp] lemma shift_le_shift_iff (J : Stripe F) (z) : I.shift z ≤ J.shift z ↔ I ≤ J := by
  simp [le_iff]

@[simp] lemma mul_mem_shift (v z) : v * z ∈ (I.shift z).atSet ↔ v ∈ I.atSet := by
  simp [atSet, band]

@[simp] lemma mul_mem_shift_set (v z) :
    v * z ∈ (I.shift (F.resTime z)).set ↔ v ∈ I.set :=
  I.cell.mul_mem_translate_set ..

lemma right_packet (h z) :
    (I.packet h).right z = (I.shift (F.resTime z)).packet h := by
  rw [packet, Profile.right_smul, ← TimeCell.profile_translate]
  rfl

/-- Left translation (a right translation depending on the colour). -/
def lshift (z : F.Time) : Stripe F := I.shift ⟨z.t, I.g⁻¹ * z.g * I.g⟩

@[simp] lemma lshift_x (z) : (I.lshift z).x = I.x + z.t := rfl
@[simp] lemma lshift_y (z) : (I.lshift z).y = I.y + z.t := rfl
@[simp] lemma lshift_g (z) : (I.lshift z).g = z.g * I.g := by simp [lshift, mul_assoc]
@[simp] lemma lshift_len (z) : (I.lshift z).len = I.len := by simp [len]
@[simp] lemma lshift_κ (z) : (I.lshift z).κ = I.κ := by simp [κ]

@[simp] lemma mul_mem_lshift_set (v z) :
    z * v ∈ (I.lshift (F.resTime z)).set ↔ v ∈ I.set := by
  rw [mem_set, mem_set]
  simp [band, add_comm z.t]

lemma left_packet (h z) :
    (I.packet h).left z = (I.lshift (F.resTime z)).packet h := by
  ext v
  obtain ⟨v, rfl⟩ := (Equiv.mulLeft z).surjective v
  simp only [Equiv.coe_mulLeft]
  rw [Profile.left_apply, inv_mul_cancel_left]
  by_cases hv : v ∈ I.set
  · rw [packet_of_mem _ hv, packet_of_mem _ ((mul_mem_lshift_set ..).mpr hv)]
  · rw [packet_of_notMem _ hv, packet_of_notMem _ (mt (mul_mem_lshift_set ..).mp hv)]

def box {h : ℝ} (hh : 0 < h) : FreqBox := ⟨I.x, I.y, h, I.xy, I.len_le, hh⟩

section
variable {h : ℝ} (hh : 0 < h)
@[simp] lemma box_x : (I.box hh).x = I.x := rfl
@[simp] lemma box_y : (I.box hh).y = I.y := rfl
@[simp] lemma box_len : (I.box hh).len = I.len := rfl
@[simp] lemma box_h : (I.box hh).h = h := rfl
@[simp] lemma box_band : (I.box hh).band = I.band := rfl
@[simp] lemma box_μ : (I.box hh).μ = h * I.len := rfl
end

def ofBox (B : FreqBox) (g : F.G) : Stripe F := ⟨B.x, B.y, g, B.xy, B.len_le⟩

lemma ofBox_mono {B C : FreqBox} (h : B ≤ C) (g : F.G) : ofBox B g ≤ ofBox C g :=
  le_def.mpr fun _ hz => ⟨h.1 hz.1, hz.2⟩

def halfL := ofBox (I.box zero_lt_one).halfL I.g
def halfR := ofBox (I.box zero_lt_one).halfR I.g

@[simp] lemma halfL_len : I.halfL.len = I.len / 2 := (I.box zero_lt_one).halfL_len
@[simp] lemma halfR_len : I.halfR.len = I.len / 2 := (I.box zero_lt_one).halfR_len

lemma halfL_le : I.halfL ≤ I := ofBox_mono (I.box zero_lt_one).halfL_le _
lemma halfR_le : I.halfR ≤ I := ofBox_mono (I.box zero_lt_one).halfR_le _

lemma half_disjoint : Disjoint I.halfL.band I.halfR.band :=
  (I.box zero_lt_one).half_disjoint

lemma half_union : I.halfL.set ∪ I.halfR.set = I.set := by
  have hu : I.halfL.band ∪ I.halfR.band = I.band := (I.box zero_lt_one).half_union
  ext
  rw [mem_union, mem_set, mem_set, mem_set, ← hu, mem_union, or_and_right]
  rfl

lemma packet_half {h} (hh : 0 ≤ h) :
    I.halfL.packet h ⊔ I.halfR.packet h = I.packet h := by
  apply (sup_le (packet_mono I.halfL_le le_rfl hh) (packet_mono I.halfR_le le_rfl hh)).antisymm
  apply packet_le _ ((packet_nonneg _ hh).trans le_sup_left)
  intro z hz
  rw [← I.half_union] at hz
  rw [Profile.sup_apply]
  rcases hz with hz|hz
  · exact le_sup_of_le_left (packet_of_mem _ hz _).symm.le
  · exact le_sup_of_le_right (packet_of_mem _ hz _).symm.le

lemma half_κ : I.halfL.κ + I.halfR.κ = I.κ := by simp [κ, ← add_div]

lemma shift_halfL (z) : (I.shift z).halfL = I.halfL.shift z :=
  congrArg (fun B => ofBox B (I.g * z.g)) ((I.box zero_lt_one).trans_halfL z.t)

lemma shift_halfR (z) : (I.shift z).halfR = I.halfR.shift z :=
  congrArg (fun B => ofBox B (I.g * z.g)) ((I.box zero_lt_one).trans_halfR z.t)

/-- Upgrade a super-additive lower estimate from left to integrated frequency. -/
lemma bisect_ικ {c : ℝ} (hc : 0 ≤ c) (f : Stripe F → ℝ)
    (low : ∀ J ≤ I, exp J.x * J.κ * c ≤ f J)
    (add : ∀ J ≤ I, f J.halfL + f J.halfR ≤ f J) : I.ικ * c ≤ f I := by
  let B := I.box zero_lt_one
  have : I.ικ * c = B.ν * (c / F.degree) := by
    simp [ικ, B, FreqBox.ν]; ring
  rw [this]
  apply B.bisect_ν (div_nonneg hc (Nat.cast_nonneg _)) (fun C => f (ofBox C I.g))
  · intro C h h'
    let J := ofBox C I.g
    apply le_of_eq_of_le _ (low J (ofBox_mono h I.g))
    change _ = exp C.x * (C.len / _) * c
    rw [FreqBox.μ, show C.h = 1 from h']
    ring
  · exact fun _ h _ => add _ (ofBox_mono h I.g)

lemma bisect_induction {δ : ℝ} (hδ : 0 < δ) (P : Stripe F → Prop)
    (small : ∀ J ≤ I, J.len < δ → P J)
    (step : ∀ J ≤ I, P J.halfL → P J.halfR → P J) : P I := by
  have aux (n : ℕ) (J : Stripe F) (h : J ≤ I) (hlen : J.len < 2 ^ n * δ) : P J := by
    induction n generalizing J with
    | zero =>
      rw [pow_zero, one_mul] at hlen
      exact small J h hlen
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← div_lt_iff₀' (by norm_num : (0:ℝ) < 2)] at hlen
      apply step J h
      · apply ih _ (J.halfL_le.trans h)
        rwa [halfL_len]
      · apply ih _ (J.halfR_le.trans h)
        rwa [halfR_len]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (I.len / δ) one_lt_two
  exact aux n I le_rfl ((div_lt_iff₀ hδ).mp hn)

end Stripe
end BSD.P2.Film

end OAI.NumberTheory.BirchSwinnertonDyer
