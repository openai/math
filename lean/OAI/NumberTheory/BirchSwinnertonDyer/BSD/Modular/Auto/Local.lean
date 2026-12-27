module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Local compact-open levels

Base definitions; for more results see `LocalAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix

namespace BSD.Modular.Auto

variable (q : Nat.Primes)

/-- Local maximal compact inclusion. -/
def includeK : GL2 ℤ_[q] →* GL2 ℚ_[q] :=
  GL2.map (algebraMap _ _)

/-- Reduction mod prime power. -/
def reduceKn (n : ℕ) : GL2 ℤ_[q] →* GL2 (ZMod ((q : ℕ)^n)) :=
  GL2.map (PadicInt.toZModPow _)

/-- Reduction mod prime. -/
def reduceK : GL2 ℤ_[q] →* GL2 (ZMod q) :=
  GL2.map PadicInt.toZMod

/-- Neighborhoods via congruence to 1 mod prime powers. -/
def ballSub (n : ℕ) : Subgroup (GL2 ℤ_[q]) :=
  (reduceKn q n).ker

/-- An open subgroup of the maximal compact. -/
@[ext] structure LocalLevel where
  sub : Subgroup (GL2 ℤ_[q])
  contains : ∃ n, ballSub q n ≤ sub

variable {q}

@[simp] lemma includeK_apply (g : GL2 ℤ_[q]) (i j) :
    includeK q g i j = g i j := rfl

lemma includeK_injective : Function.Injective (includeK q) :=
  GL2.map_injective fun _ _ => PadicInt.ext

@[simp] lemma reduceKn_apply (n) (g : GL2 ℤ_[q]) (i j) :
    reduceKn q n g i j = PadicInt.toZModPow n (g i j) := rfl

@[simp] lemma reduceK_apply (g : GL2 ℤ_[q]) (i j) :
    reduceK q g i j = PadicInt.toZMod (g i j) := rfl

lemma reduceKn_of_le {m n} (h : m ≤ n) (g : GL2 ℤ_[q]) :
    reduceKn q m g =
      GL2.map (ZMod.castHom (pow_dvd_pow _ h) _) (reduceKn q n g) := by
  ext i j
  simp only [reduceKn_apply, GL2.map_apply]
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, RingHom.comp_apply]

lemma ballSub_anti : Antitone (ballSub q) := by
  intro m n h g hg
  change reduceKn q m g = 1
  rw [reduceKn_of_le h, show reduceKn q n g = 1 from hg, map_one]

namespace LocalLevel

instance : SemilatticeInf (LocalLevel q) where
  __ := PartialOrder.lift sub fun _ _ => LocalLevel.ext
  inf K L := ⟨K.sub ⊓ L.sub, by
    obtain ⟨m, hm⟩ := K.contains
    obtain ⟨n, hn⟩ := L.contains
    exact ⟨max m n, le_inf ((ballSub_anti (le_max_left ..)).trans hm)
      ((ballSub_anti (le_max_right ..)).trans hn)⟩⟩
  inf_le_left K L := show K.sub ⊓ L.sub ≤ K.sub from inf_le_left
  inf_le_right K L := show K.sub ⊓ L.sub ≤ L.sub from inf_le_right
  le_inf K L M h h' := show K.sub ≤ L.sub ⊓ M.sub from le_inf h h'

instance : OrderTop (LocalLevel q) where
  top := ⟨⊤, 0, le_top⟩
  le_top K := show K.sub ≤ ⊤ from le_top

lemma le_def {K L : LocalLevel q} : K ≤ L ↔ K.sub ≤ L.sub := Iff.rfl

@[simp] lemma sub_inf (K L : LocalLevel q) :
    (K ⊓ L).sub = K.sub ⊓ L.sub := rfl

@[simp] lemma sub_top : (⊤ : LocalLevel q).sub = ⊤ := rfl

/-- Image in full local group. -/
def image (L : LocalLevel q) : Subgroup (GL2 ℚ_[q]) :=
  L.sub.map (includeK q)

lemma le_image {L : LocalLevel q} :
    L.image ≤ (includeK q).range := Subgroup.map_le_range _ _

@[simp] lemma image_top :
    (⊤ : LocalLevel q).image = (includeK q).range := (includeK q).range_eq_map.symm

@[simp] lemma include_mem_image (L : LocalLevel q) (g : GL2 ℤ_[q]) :
    includeK q g ∈ L.image ↔ g ∈ L.sub :=
  Subgroup.mem_map_iff_mem includeK_injective

/-- Principal congruence level mod q^n. -/
def ball (q : Nat.Primes) (n : ℕ) : LocalLevel q :=
  ⟨ballSub q n, n, le_rfl⟩

lemma mem_ball (n) (g : GL2 ℤ_[q]) :
    g ∈ (ball q n).sub ↔ reduceKn q n g = 1 := Iff.rfl

lemma ball_anti : Antitone (ball q) := ballSub_anti

lemma exists_ball_le (L : LocalLevel q) : ∃ n, ball q n ≤ L :=
  L.contains

instance (n : ℕ) : (ball q n).sub.Normal :=
  inferInstanceAs (reduceKn q n).ker.Normal

@[simp] lemma ball_zero : ball q 0 = ⊤ := by
  have : Subsingleton (ZMod ((q : ℕ)^0)) := by
    rw [pow_zero]
    infer_instance
  refine top_unique ?_
  rw [le_def]
  intro g _
  rw [mem_ball]; ext; exact Subsingleton.elim _ _

/-- Level by mod q^n condition. -/
def preimageN (q : Nat.Primes) (n : ℕ)
    (H : Subgroup (GL2 (ZMod ((q : ℕ)^n)))) : LocalLevel q :=
  ⟨H.comap (reduceKn q n), n, by
    intro g hg
    change reduceKn q n g ∈ H
    rw [show reduceKn q n g = 1 from hg]
    exact H.one_mem⟩

end LocalLevel

/-- Upper triangular subgroup. -/
def GL2.borel (R : Type*) [CommRing R] : Subgroup (GL2 R) where
  carrier := {g | g 1 0 = 0}
  one_mem' := by change (1 : GL2 R) 1 0 = 0; simp
  mul_mem' {g h} hg hh := by
    change (g*h) 1 0 = 0
    simp [GL2.mul_apply, show g 1 0 = 0 from hg, show h 1 0 = 0 from hh]
  inv_mem' {g} hg := by
    change (g⁻¹) 1 0 = 0
    simp [GL2.inv_eq, show g 1 0 = 0 from hg]

lemma GL2.mem_borel {R : Type*} [CommRing R] (g : GL2 R) :
    g ∈ GL2.borel R ↔ g 1 0 = 0 := Iff.rfl

lemma mod_one_eq {x y : ℤ_[q]} :
    PadicInt.toZModPow 1 x = PadicInt.toZModPow 1 y ↔
    PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, pow_one]
  rw [← sub_eq_zero (a := PadicInt.toZMod x), ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]

lemma reduceKn_one_eq {g h : GL2 ℤ_[q]} :
    reduceKn q 1 g = reduceKn q 1 h ↔ reduceK q g = reduceK q h := by
  simp only [GL2.ext_iff, reduceKn_apply, reduceK_apply, mod_one_eq]

namespace LocalLevel

lemma mem_ball_one (g : GL2 ℤ_[q]) :
    g ∈ (ball q 1).sub ↔ reduceK q g = 1 := by
  rw [mem_ball, ← map_one (reduceKn q 1), reduceKn_one_eq, map_one]

/-- Level by mod q condition. -/
def preimage (q : Nat.Primes) (H : Subgroup (GL2 (ZMod q))) : LocalLevel q :=
  ⟨H.comap (reduceK q), 1, by
    intro g hg
    change reduceK q g ∈ H
    rw [(mem_ball_one g).mp hg]
    exact H.one_mem⟩

/-- Upper triangular modulo q^n. -/
def borel (q : Nat.Primes) (n : ℕ) : LocalLevel q :=
  preimageN q n (GL2.borel _)

lemma mem_borel (n) (g : GL2 ℤ_[q]) :
    g ∈ (borel q n).sub ↔ PadicInt.toZModPow n (g 1 0) = 0 := Iff.rfl

lemma ball_le_borel (n : ℕ) :
    ball q n ≤ borel q n := by
  rw [le_def]
  intro g hg
  change reduceKn q n g ∈ GL2.borel _
  rw [(mem_ball n g).mp hg]
  exact Subgroup.one_mem _

@[simp] lemma borel_zero : borel q 0 = ⊤ :=
  top_unique (by simpa only [ball_zero] using ball_le_borel (q := q) 0)

/-- Level contains scalar units. -/
def Centered (L : LocalLevel q) : Prop :=
  ∀ a, GL2.scalar a ∈ L.sub

lemma borel_centered (n : ℕ) : (borel q n).Centered := by
  intro a; simp [mem_borel]

@[simp] lemma top_centered : (⊤ : LocalLevel q).Centered :=
  fun _ => Subgroup.mem_top _

/-- Add all scalar units. -/
def center (L : LocalLevel q) : LocalLevel q :=
  ⟨L.sub ⊔ GL2.scalar.range, by
    obtain ⟨n, hn⟩ := L.contains
    exact ⟨n, hn.trans le_sup_left⟩⟩

lemma le_center (L : LocalLevel q) : L ≤ L.center :=
  le_def.mpr le_sup_left

lemma centered_center (L : LocalLevel q) : L.center.Centered :=
  fun a => (show GL2.scalar.range ≤ L.center.sub from le_sup_right) ⟨a, rfl⟩

lemma mem_center (L : LocalLevel q) (g : GL2 ℤ_[q]) :
    g ∈ L.center.sub ↔ ∃ h ∈ L.sub, ∃ a, h * GL2.scalar a = g := by
  have : (GL2.scalar (R := ℤ_[q])).range.Normal := by
    constructor
    rintro _ ⟨a, rfl⟩ h
    rw [← (GL2.scalar_commute a h).eq, mul_inv_cancel_right]
    exact ⟨a, rfl⟩
  change g ∈ L.sub ⊔ GL2.scalar.range ↔ _
  rw [Subgroup.mem_sup_of_normal_right]
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨h, hh, _, ⟨a, rfl⟩, e⟩
    exact ⟨h, hh, a, e⟩
  · rintro ⟨h, hh, a, e⟩
    exact ⟨h, hh, _, ⟨a, rfl⟩, e⟩

end LocalLevel

/-- Iwahori (upper). -/
def iw (q : Nat.Primes) : LocalLevel q :=
  LocalLevel.borel q 1

lemma mem_iw (g : GL2 ℤ_[q]) :
    g ∈ (iw q).sub ↔ reduceK q g 1 0 = 0 := by
  simpa [iw, LocalLevel.mem_borel] using (mod_one_eq (x := g 1 0) (y := 0))

lemma iw_centered : (iw q).Centered :=
  LocalLevel.borel_centered 1

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
