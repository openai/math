module
public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Tent.Flare
public import OAI.NumberTheory.BSD.C02.Tent.Cloth

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Transcendence.Tensor

abbrev Turn := Arena2 ≃ₗᵢ[ℝ] Arena2

abbrev ident : Turn := LinearIsometryEquiv.refl ..

/-- Family of finite row tensors. -/
abbrev Pouch (p : Nat.Primes) (A : Slot) :=
  ℕ+ → Silk Arena2 (A → Cp p)

namespace Pouch
variable {p : Nat.Primes} {A : Slot}

abbrev pose (D : Pouch p A) (h : ℝ) (R : Turn) (x : Arena2) : Pouch p A :=
  fun t => ((D t).dilate h).send (fun s => R s + x)

abbrev bell (D : Pouch p A) (h : ℝ) (R : Turn) (x : Arena2) : Bell p (A → Cp p) :=
  Silk.bell p (pose D h R x)

/-- The pouch is free, reveals the row at center, and supported within
the radius. -/
structure Fits (D : Pouch p A) (B : ℝ) : Prop where
  free (t) : (D t).Free
  holds (t) : (D t).Holds 0
  radius (t) {s} : s ∈ (D t).loc.supp → ‖s‖ ≤ B

variable {D E : Pouch p A} {B : ℝ}

theorem Fits.mono (hd : Fits D B) {C} (h : B ≤ C) : Fits D C :=
  ⟨hd.free,hd.holds,fun t _ hs => (hd.radius t hs).trans h⟩

theorem pose_one (D : Pouch p A) :
    pose D 1 ident 0 = D := by
  funext t
  rw [pose, Silk.dilate_one, show (fun s => ident s + 0) = id by ext; simp [ident], Silk.send_id]

theorem bell_one (D : Pouch p A) :
    bell D 1 ident 0 = Silk.bell p D := by rw [bell, pose_one]

abbrev hold (p : Nat.Primes) (A : Slot) : Pouch p A :=
  fun _ => Silk.record (Cp p) A 0

theorem fits_hold (p : Nat.Primes) (A : Slot) (hb : 0 ≤ B) :
    Fits (hold p A) B where
  free _ := Silk.free_record _ _
  holds _ := Silk.holds_record ..
  radius _ s hs := by rw [show s = 0 from Layout.supp_atom _ _ hs, norm_zero]; exact hb

theorem bell_hold (p : Nat.Primes) (A : Slot) (h : ℝ) (R : Turn) (x : Arena2) :
    bell (hold p A) h R x = Bell.record p id (loc x) := by
  unfold bell pose hold
  simp [Silk.dilate_record,Silk.send_record,Silk.bell_record]

abbrev join (D E : Pouch p A) : Pouch p A :=
  fun t => (D t).prod (E t)

theorem Fits.join (hd : Fits D B) (he : Fits E B) : Fits (join D E) B where
  free t := (hd.free t).prod (he.free t)
  holds t := (hd.holds t).prod_left _
  radius t _ hs := by
    rcases Layout.supp_prod (D t).loc (E t).loc hs with h|h
    · exact hd.radius t h
    · exact he.radius t h

theorem bell_join (D E : Pouch p A) (h : ℝ) (R : Turn) (x : Arena2) :
    bell (join D E) h R x = bell D h R x * bell E h R x := by
  unfold bell pose join
  simp only [Silk.dilate_prod, Silk.send_prod, Silk.bell_prod]

abbrev reward (D : Pouch p A) (c : ℝ) : Pouch p A :=
  fun t => (D t).bonus c

theorem Fits.reward (hd : Fits D B) (c : ℝ) : Fits (reward D c) B :=
  ⟨hd.free,hd.holds,hd.radius⟩

theorem bell_reward (D : Pouch p A) (c h : ℝ) (R : Turn) (x : Arena2) :
    bell (reward D c) h R x = bell D h R x * Bell.cash (h*c) := by
  unfold bell pose reward
  simp only [Silk.dilate_bonus, Silk.send_bonus, Silk.bell_bonus]

end Pouch

variable {p : Nat.Primes} {A : Slot}

/-- A target family of bells can be obtained by posing a single pouch
for any coordinates and any scale up to H. -/
def Can (p : Nat.Primes) (A : Slot) (B H : ℝ)
    (v : ℝ → Turn → Arena2 → Bell p (A → Cp p)) : Prop :=
  ∃ D : Pouch p A, D.Fits B ∧ ∀ h, 0 ≤ h → h ≤ H → ∀ R x, D.bell h R x = v h R x

namespace Can
variable {B H : ℝ} {u v : ℝ → Turn → Arena2 → Bell p (A → Cp p)}

theorem mul (hu : Can p A B H u) (hv : Can p A B H v) :
    Can p A B H (fun h R x => u h R x * v h R x) := by
  obtain ⟨D,hd,hd'⟩ := hu
  obtain ⟨E,he,he'⟩ := hv
  exact ⟨D.join E,hd.join he,
    fun h hh hH R x => by rw [Pouch.bell_join, hd' _ hh hH, he' _ hh hH]⟩

theorem mono (hu : Can p A B H u) {C : ℝ} (h : B ≤ C) :
    Can p A C H u := by
  obtain ⟨D,hD,hD'⟩ := hu
  exact ⟨D,hD.mono h,hD'⟩

theorem congr (hu : Can p A B H u)
    (h : ∀ d, 0 ≤ d → d ≤ H → ∀ R x, u d R x = v d R x) :
    Can p A B H v := by
  obtain ⟨D,hD,hD'⟩ := hu
  exact ⟨D,hD,fun d hd hH R x => (hD' d hd hH R x).trans (h d hd hH R x)⟩

theorem reward (hu : Can p A B H u) (c : ℝ) :
    Can p A B H (fun h R x => u h R x * Bell.cash (h*c)) := by
  obtain ⟨D,hD,hD'⟩ := hu
  exact ⟨D.reward c,hD.reward c,fun h hh hH R x => by rw [Pouch.bell_reward, hD' _ hh hH]⟩

theorem record (hb : 0 ≤ B) :
    Can p A B H (fun _ _ x => Bell.record p id (loc x)) :=
  ⟨_,Pouch.fits_hold _ _ hb,fun _ _ _ _ _ => Pouch.bell_hold ..⟩

end Can

/-- Threshold profile, in rotated coordinates, times scale. -/
abbrev wave (f : ℝ → ℝ) (h : ℝ) (R : Turn) (q : Plane) : ℝ :=
  h * f (R.symm q).fst

open scoped NumberField

class Synthesis [Timbre] : Prop where
  can_digit {p : Nat.Primes} (A : Slot)
      (y : A → Ainf p) (k : ℕ) {B H : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H)
      {f : ℝ → ℝ} (hf : IsTent B f) :
      Can p A B H (fun h R x => Bell.record p id (loc x) *
        (digit x y k (wave f h R)).run)
  can_branch {p : Nat.Primes} (A : Slot)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (y : A → 𝓞 K) (k : ℕ) {B H : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ H)
      {f : ℝ → ℝ} (hf : IsTent B f) :
      Can p A B H (fun h R x => Bell.record p id (loc x) *
        (branch x v j y k (wave f h R)).run)

end OAI.NumberTheory.BSD.C02.Tent
