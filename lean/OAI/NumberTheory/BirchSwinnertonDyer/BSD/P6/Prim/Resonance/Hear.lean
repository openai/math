module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Aria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# Restriction of finite relative cocycles to L: image condition and kernel
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common Orbit.Sieve Duplex Cant Patch Tune
open Nat (Primes)

open scoped West
local notation "Γ" => GalAbs ℚ

variable {p : Primes} {n : ℕ}
local notation "Q" => ZMod (p.val ^ n)
local notation "Δ" => GLabel p
local notation "X" => Skin p n
local notation "Z" => ℤ_[p]
local notation "J" => refE.cofShape
variable {hp : p.val ≠ 2} {χ : Ch p} (A : Aria hp χ)
local notation "Vq" => J → Q
local notation "S₂" => ({(Subtype.mk 2 Nat.prime_two), p} : Finset Primes)
local notation "Ω" => A.D.space Q

@[expose] section

/-! ## Finite coordinate representation -/

/-- Reduction map. -/
abbrev red (p : Primes) (n : ℕ) := algebraMap ℤ_[p] (ZMod (p.val ^ n))

lemma red_kappa (g : Γ) : red p n (κ p g) = kappa p n g := rfl

lemma kappa_star : kappa p n qbarConj = -1 := by
  change red p n (cyc ℚ p qbarConj).val = _
  rw [cyc_qbarConj, Units.val_neg, Units.val_one, map_neg, map_one]

lemma kappa_quiet {r : Primes} (rp : r ≠ p) {g : Γ}
    (hg : g ∈ (ratPlace r).inertia) : kappa p n g = 1 := by
  change red p n (cyc ℚ p g).val = _
  rw [cyc_inertia (ratPlace r) rp hg, Units.val_one, map_one]

/-- First coordinate (real part). -/
def high : (Vq) →ₗ[Q] Q :=
  (QuadraticAlgebra.reₗ _ _).comp (A.Y Q).toLinearMap

/-- Second coordinate (imaginary part). -/
def low : (Vq) →ₗ[Q] Q :=
  (QuadraticAlgebra.imₗ _ _).comp (A.Y Q).toLinearMap

lemma high_val (x : Vq) : high A x = (A.Y Q x).re := rfl
lemma low_val (x : Vq) : low A x = (A.Y Q x).im := rfl

lemma hi_lo {x y : Vq}
    (h : high A x = high A y) (l : low A x = low A y) :
    x = y :=
  (A.Y Q).injective (QuadraticAlgebra.ext h l)

lemma keyboard (g : Γ) (x : Vq) :
    act (A.ρ g) x = act (pushM (red p n) A.ρ g) x := rfl

private lemma play_g {g : Γ} (hg : g ∈ gSub) (x : Vq) :
    A.Y Q (act (A.ρ g) x) =
      gMap (red p n) (κ p g • song χ (betaMod p g)) * A.Y Q x := by
  rw [keyboard]
  exact A.play hg x

lemma high_g {g : Γ} (hg : g ∈ gSub) (x : Vq) :
    high A (act (A.ρ g) x) =
      kappa p n g * (red p n (song χ (betaMod p g)).re * high A x -
        red p n (song χ (betaMod p g)).im * low A x) := by
  rw [high_val, play_g A hg, high_val, low_val]
  simp [red_kappa]
  ring

lemma low_g {g : Γ} (hg : g ∈ gSub) (x : Vq) :
    low A (act (A.ρ g) x) =
      kappa p n g * (red p n (song χ (betaMod p g)).re * low A x +
        red p n (song χ (betaMod p g)).im * high A x) := by
  rw [low_val, play_g A hg, high_val, low_val]
  simp [red_kappa]

lemma act_depth {g : Γ} (hg : g ∈ depth p) (x : Vq) :
    act (A.ρ g) x = kappa p n g • x := by
  apply hi_lo A
  · rw [high_g A hg.1, map_smul, hg.2]
    simp
  · rw [low_g A hg.1, map_smul, hg.2]
    simp

private lemma play_c (x : Vq) :
    A.Y Q (act (A.ρ qbarConj) x) = -gI * star (A.Y Q x) := by
  rw [keyboard]
  exact A.conj x

lemma high_c (x : Vq) :
    high A (act (A.ρ qbarConj) x) = - low A x := by
  rw [high_val, play_c, low_val]
  simp

lemma low_c (x : Vq) :
    low A (act (A.ρ qbarConj) x) = - high A x := by
  rw [low_val, play_c, high_val]
  simp

/-- Form a vector given its two coordinates. -/
def key (h l : Q) : Vq := (A.Y Q).symm ⟨h, l⟩

lemma high_key (h l : Q) : high A (key A h l) = h := by
  rw [high_val, key, LinearEquiv.apply_symm_apply]

lemma low_key (h l : Q) : low A (key A h l) = l := by
  rw [low_val, key, LinearEquiv.apply_symm_apply]

end

/-! ## Reading the Kummer class of a model solution -/

/-- A level-n solution, evaluated at g. -/
@[expose] def sample (s : Ω) (g : Γ) : Vq := Function.curry s.val g

lemma model_finite (f : Γ → Vq) :
    A.D.Accepts (Function.uncurry f) ↔ Relative S₂ A.ρ f :=
  (A.model.finite _).trans smallRel_iff

lemma sample_rel (s : Ω) : Relative S₂ A.ρ (sample A s) :=
  (model_finite A _).mp s.property

lemma sample_add (s t : Ω) (g : Γ) :
    sample A (s + t) g = sample A s g + sample A t g := rfl

lemma sample_smul (z : Z) (s : Ω) (g : Γ) :
    sample A (z • s) g = red p n z • sample A s g := rfl

private lemma audible (s : Ω) :
    ∃ x, Beam (fun g => high A (sample A s g)) x := by
  have r := sample_rel A s
  refine Beam.exists_of ?_ (fun g hg h _ => ?_)
  · exact ((IsLocallyConstant.iff_continuous _).mpr r.continuous).comp _
  · rw [r.law, act_depth A hg, map_add, map_smul, smul_eq_mul]

/-- Kummer inverse after restriction to the depth and taking the first coordinate. -/
def hear : Ω →ₗ[Z] X where
  toFun s := (audible A s).choose
  map_add' s t := (audible A (s + t)).choose_spec.unique <|
    ((audible A s).choose_spec.add (audible A t).choose_spec).congr fun g _ => by
      rw [sample_add, map_add]; rfl
  map_smul' z s := (audible A (z • s)).choose_spec.unique <|
    ((audible A s).choose_spec.smul (red p n z)).congr fun g _ => by
      rw [sample_smul, map_smul]; rfl

lemma heard (s : Ω) :
    Beam (fun g => high A (sample A s g)) (hear A s) :=
  (audible A s).choose_spec

lemma high_move {R : Type} [CommRing R] [Algebra Z R] (f : R →ₐ[Z] Q)
    (v : J → R) :
    high A (f ∘ v) = f (A.Y R v).re := by
  rw [high_val, A.move]
  rfl

lemma high_drop {m : ℕ} (h : n ≤ m) (v : J → ZMod (p.val ^ m)) :
    high A (drop h ∘ v) = drop h (high A v) :=
  high_move A { ZMod.castHom (pow_dvd_pow p.val h) Q with
    commutes' := PadicInt.cast_toZModPow _ _ h } _

lemma high_down (v : J → Z) :
    high A (down n ∘ v) = red p n (A.Y Z v).re :=
  high_move A (Algebra.ofId _ _) _

lemma hear_drop {m : ℕ} (h : n ≤ m)
    (s : A.D.space (ZMod (p.val ^ m))) :
    hear A (A.D.relay (drop h) s) = lower (pow_dvd_pow p.val h) (hear A s) :=
  (heard A _).unique <|
    ((heard A s).drop h).congr fun g _ => (high_drop A h (sample A s g)).symm

/-! ## Isotypy and singularity -/

/-- Conjugating by g on the depth. -/
lemma ret (s : Ω) (g : Γ) {h : Γ} (hh : h ∈ depth p) :
    sample A s (g⁻¹ * h * g) +
      (kappa p n h • sample A s g⁻¹ - sample A s g⁻¹) =
        act (A.ρ g⁻¹) (sample A s h) := by
  have hi : g⁻¹ * h * g ∈ depth p := by
    have hn : (depth p).Normal := inferInstance
    simpa using hn.conj_mem h hh g⁻¹
  have e := (sample_rel A s).law (g⁻¹ * h * g) g⁻¹
  rw [mul_inv_cancel_right, (sample_rel A s).law g⁻¹ h, act_depth A hi, map_mul, map_mul,
    mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul] at e
  rw [← add_sub_assoc, ← e, add_sub_cancel_left]

/-- Covariance of the Kummer inverse: by `ret`, conjugation
translates to acting by the inverse (and twisting by κ), up to
a coboundary. -/
lemma reverb (s : Ω) (g : Γ) :
    Beam (fun h => kappa p n g * high A (act (A.ρ g⁻¹) (sample A s h)))
      (wake g (hear A s)) := by
  let a := high A (sample A s g⁻¹)
  have z : Beam (fun h => kappa p n g * (kappa p n h * a - a)) 0 :=
    Beam.at_zero.mpr ⟨kappa p n g * a, fun _ _ => by ring⟩
  have t := ((heard A s).wake g).add z
  rw [add_zero] at t
  apply t.congr
  intro h hh
  rw [← ret A s g hh, map_add, map_sub, map_smul, mul_add]
  rfl

/-- Second Kummer class equals conjugate of the first. -/
lemma second (s : Ω) :
    Beam (fun g => low A (sample A s g)) (flip (hear A s)) :=
  (reverb A s qbarConj).congr fun _ _ => by
    rw [inv_qbarConj, kappa_star, high_c, neg_one_mul, neg_neg]

lemma part_hear (s : Ω) : Part hp χ (hear A s) := by
  intro d
  obtain ⟨g, hg, rfl⟩ := ref_onto hp d
  rw [← wake_beta hp hg, volume_smul, volume_smul, sub_eq_add_neg, ← neg_smul]
  apply (reverb A s g).unique
  refine (((heard A s).smul _).add ((second A s).smul _)).congr fun h _ => ?_
  rw [high_g A (gSub.inv_mem hg), beta_inverse hg, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    one_mul, sub_eq_add_neg, ← neg_mul]
  rfl

lemma omitted (r : Primes) :
    r ∉ S₂ ↔ r.val ≠ 2 ∧ r ≠ p := by
  let t : Primes := ⟨2, Nat.prime_two⟩
  have h : r = t ↔ r.val = 2 := Subtype.ext_iff
  change r ∉ ({t, p} : Finset Primes) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton, h, not_or]

/-- The first class is in the projected singular classes. -/
lemma into {b : Δ} (hb : Anchors p b) (hon : On b χ) (s : Ω) :
    hear A s ∈ upper n hp χ := by
  have h := part_hear A s
  refine (upper_iff _ _).mpr ⟨?_, h⟩
  refine (heard A s).sing hb (part_mask_top h hb.norm hon) ?_
  intro r hr rp g h' hh'
  have e := ret A s g (inertia_le_depth hr rp hh')
  have omit_r := (omitted r).mpr ⟨hr, rp⟩
  rw [kappa_quiet rp hh', one_smul, sub_self, add_zero,
    (sample_rel A s).quiet r omit_r _ hh', act_zero] at e
  rw [e, map_zero]

@[expose] section

/-! ## Kummer kernel and the first column -/

/-- The first column (coboundary). -/
def rod : A.D.space Z :=
  ⟨_, (A.model.rel _).mpr A.postRel⟩

/-- First column primitive vector reduced. -/
def rodRoot : Vq := down n ∘ A.v

/-- First column reduced. -/
def rodCut : Ω :=
  A.D.relay (down n) (rod A)

lemma rod_sample (g : Γ) :
    sample A (rodCut A) g = post A.ρ (rodRoot (n := n) A) g := by
  unfold post rodRoot
  rw [← map_act]
  exact funext fun _ => map_sub (down n) _ _

private lemma post_kills {s : Ω} (v : Vq)
    (h : ∀ g, sample A s g = post A.ρ v g) :
    hear A s = 0 := by
  apply (heard A s).unique
  exact Beam.at_zero.mpr ⟨high A v, fun g hg => by
    rw [h, post, act_depth A hg, map_sub, map_smul, smul_eq_mul]⟩

lemma rod_kills : hear A (rodCut (n := n) A) = 0 :=
  post_kills A _ (rod_sample A)

/-- Trivial class forces both coordinates to be coboundaries,
first on depth then on the whole Galois group. -/
lemma post_of_zero (s : Ω) (h : hear A s = 0) :
    ∃ v, ∀ g, sample A s g = post A.ρ v g := by
  have i := heard A s
  have j := second A s
  rw [h] at i j
  rw [map_zero] at j
  obtain ⟨x, hx⟩ := Beam.at_zero.mp i
  obtain ⟨y, hy⟩ := Beam.at_zero.mp j
  refine average (R := Z) (depth p) ?_ ?_ (fun g => actL Q (A.ρ g)) ?_
    (sample A s) (sample_rel A s).law (key A x y) ?_
  · rw [depth_index hp]
    exact mul_ne_zero Nat.card_pos.ne' (by decide)
  · rw [depth_index hp, Nat.cast_mul, Nat.cast_ofNat]
    exact (isUnit_card_label p hp).mul (unit_two p hp)
  · intro g k v
    rw [actL_apply, map_mul, mul_act]
    rfl
  · intro g hg
    rw [actL_apply, act_depth A hg]
    apply hi_lo A
    · rw [hx g hg, map_sub, map_smul, high_key, smul_eq_mul]
    · rw [hy g hg, map_sub, map_smul, low_key, smul_eq_mul]

private lemma arch_vec {s : Ω} {v : Vq}
    (h : ∀ g, sample A s g = post A.ρ v g) :
    low A v = - high A v := by
  have e := (sample_rel A s).arch
  rw [h, post, sub_eq_zero] at e
  exact (congrArg (low A) e.symm).trans (low_c A v)

/-- Kernel spanned by the reduced first column. -/
lemma via_rod (s : Ω) (h : hear A s = 0) :
    ∃ z : Z, z • rodCut A = s := by
  obtain ⟨v, hv⟩ := post_of_zero A s h
  have hu : IsUnit (high A (rodRoot (n := n) A)) := by
    rw [rodRoot, high_down]
    exact A.unit.map _
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (red p n) (high A v * b)
  have he : v = red p n z • rodRoot A := by
    apply hi_lo A
    · rw [map_smul, smul_eq_mul, hz, mul_assoc, hb, mul_one]
    · rw [map_smul, arch_vec A hv, arch_vec A (rod_sample A),
        smul_neg, smul_eq_mul, hz, mul_assoc, hb, mul_one]
  refine ⟨z, Subtype.ext (funext fun ⟨g, i⟩ => ?_)⟩
  change sample A (z • rodCut A) g i = sample A s g i
  rw [sample_smul, hv, rod_sample, post, post, he, keyboard A g,
    keyboard A g, act_smul, smul_sub]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
