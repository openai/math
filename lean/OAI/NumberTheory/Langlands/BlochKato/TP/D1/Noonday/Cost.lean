module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Leg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CRT.Duo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins

/-!
# Uniformly paying a timer modulo positive leg

Uniform in level (we don't reduce mod p). Uses coaway from Teich p-flat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday

open Local Studio Function
open scoped DC

open ENV BKF

private lemma jump_apart_z (p : ℕ) [Fact p.Prime] {i j : ℤ} (ij : i ≤ j) :
    Coaway p (jump p i j) (z p) := by
  refine Coaway.of_dvd ?_ (jump_assoc p ij).dvd
  generalize Finset.Ico i j = S
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨0, 1, 0, by simp⟩
  | @insert i S h ih =>
    rw [Finset.prod_insert h]
    exact Coaway.mul
      (Coaway.iff_away.mpr (z_ξ_coprime _ Coaway.unit i).symm) ih

lemma leg_apart_z (p : ℕ) [Fact p.Prime] {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    Light.Apart (leg p a b) (Light.const (BKF.z p)) := by
  apply Coaway.steps
  intro r
  obtain ⟨i, hi⟩ := ix_coe r ha
  obtain ⟨j, hj⟩ := ix_coe r (ha.trans_le ab)
  have ij := ix_mono r ab
  rw [leg_apply, hi, hj]
  rw [hi, hj] at ij
  exact jump_apart_z p (WithBot.coe_le_coe.mp ij)

private lemma split {p : ℕ} [Fact p.Prime] {f g u v : Light p}
    {k : ℕ} (h : (p : Light p)^k = f*u + g*v)
    {R : Type} [Ring R] {X : DC R} (φ : Light p →+* DC.End X)
    (i x) :
    ∃ y z, p^k • x = (φ f).cycles i y + (φ g).cycles i z := by
  let ψ := (DC.End.cyclesRing X i).comp φ
  have e := congrArg ψ h
  rw [← Nat.cast_pow, map_natCast, map_add, map_mul, map_mul] at e
  refine ⟨ψ u x, ψ v x, ?_⟩
  rw [← Module.End.natCast_apply (R := R), e]
  rfl

/-- Earn timer cost after multiplying by p-power, modulo any operator coaway with z.
Use with `leg_apart_z`. -/
lemma pay_timer {p : ℕ} [Fact p.Prime] {f : Light p}
    (apart : Light.Apart f (Light.const (BKF.z p))) {s : ℝ} (hs : 0 ≤ s) :
    ∃ k : ℕ, ∀ {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
      [IsOrderedAddMonoid D]
      {F : Fabric R D} {K : Set D} {e : ℝ →+o D} {l : Lit p F e},
      l.Speed → F.RadReg e K → ∀ d i x,
      ∃ y z, p^k • x =
        ((l.capOne K d f).cycles i) y +
        ((F.capUp [e] K (sub_le_self d (map_nonneg e hs))).cycles i) z := by
  have hp := (Fact.out : p.Prime).pos
  have ne : Tilt.pFlat p ≠ 0 := norm_pos_iff.mp (by rw [Tilt.norm_pFlat]; positivity)
  let n := ⌈p*s⌉₊
  have away : Coaway p f (Light.teich (Tilt.pFlat p ^ n)) := by
    rw [map_pow]
    simpa only [pow_one] using! Coaway.pow apart 1 n
  have depth (r : Ray p) : s ≤ r.h * tv (Tilt.pFlat p ^ n) := calc
    _ ≤ (p : ℝ)⁻¹ * n := (le_inv_mul_iff₀ (by positivity)).mpr (Nat.le_ceil _)
    _ ≤ r.h * n := mul_le_mul_of_nonneg_right r.inv_lt_h.le (by positivity)
    _ = _ := by rw [tv_pow ne, tv_pFlat, mul_one]
  obtain ⟨k, u, v, eqn⟩ := away
  refine ⟨k, ?_⟩
  intro R D _ _ _ _ F K e l spd reg d i x
  obtain ⟨y, z, eq⟩ := split eqn (l.capOne K d) i x
  rw [eq]
  have kill := spd.cap_send K d ⊤ _ (pow_ne_zero n ne) hs (fun r _ => depth r) z
  rw [Sector.ind_top, one_mul] at kill
  let w := ((l.capOne K d (Light.teich (Tilt.pFlat p ^ n))).cycles i) z
  have ses := F.capShort e reg d hs
  obtain ⟨t, et⟩ := Lit.Speed.cycle_lift _ ses.inj i w ((ses.ex _).mp kill)
  exact ⟨y, t, congrArg (_ + ·) et.symm⟩

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {K : Set D} {p : ℕ} [Fact p.Prime]

lemma pay_off {e : ℝ →+o D} {a : D} (ha : 0 ≤ a)
    (crt : ∀ t, 0 ≤ t → F.CRT a (e t)) (d i) :
    Surjective ((F.capUp [e] K (sub_le_self d ha)).cycles i) := by
  intro x
  let P := F.capUpBy [e] K (sub_le_self d ha)
  have bij : ∀ t ht, Bijective (P.stage t ht).f := fun t ht =>
    (crt t ht).bij_guard_sub (F.guard_mem (Set.mem_insert ..) (map_nonneg e ht)) d
  have inj := P.proInj (fun t ht => (bij t ht).injective)
  exact Lit.Speed.cycle_lift _ (P.inj inj) _ _ (P.image inj _ (fun t ht =>
    (bij t ht).surjective _))

private lemma bound_pin (p : ℕ) [Fact p.Prime] (f : Pin) (a : Spot p) :
    ∃ (s : ℝ) (g : Pin), 0 ≤ s ∧ 0 ≤ g ∧
      f ≤ a.tick s + g ∧ ∀ t, 0 ≤ t → g ⊓ a.tick t = 0 := by
  obtain ⟨C, hC⟩ := Pin.bdd f
  have hp : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  let s := max C 0 / Real.log p
  let g := (f - a.tick s) ⊔ 0
  refine ⟨s, g, div_nonneg (le_max_right ..) hp.le, le_sup_right,
    sub_le_iff_le_add'.mp le_sup_left, ?_⟩
  intro t ht
  apply le_antisymm _ (le_inf le_sup_right (map_nonneg _ ht))
  intro x
  change max (f x - a.tick s x) 0 ⊓ a.tick t x ≤ 0
  by_cases h : x ∈ a.zone
  · refine inf_le_left.trans (sup_le (sub_nonpos.mpr ?_) le_rfl)
    rw [Spot.tick_on h, show s = max C 0 / Real.log p from rfl, div_mul_cancel₀ _ hp.ne']
    exact ((le_abs_self _).trans (hC x)).trans (le_max_left ..)
  · exact inf_le_right.trans (Spot.tick_off h t).le

variable (n : Pin →+o D)
local notation "e" => timer p n

private lemma cap_up_factor {a b c : D} (S : List (ℝ →+o D))
    (ab : a ≤ b) (bc : b ≤ c) (i x) :
    ((F.capUp S K bc).cycles i) (((F.capUp S K ab).cycles i) x) =
      ((F.capUp S K (ab.trans bc)).cycles i) x :=
  Subtype.ext (F.capUp_up _ _ _ _ _)

/-- Earn any pin charge under CRT hypothesis. -/
lemma pay_pin {f : Light p} (apart : Light.Apart f (Light.const (BKF.z p))) (P : Pin) :
    ∃ k : ℕ, ∀ {F : Fabric R D} {l : Lit p F e},
      l.Speed → F.RadReg e K →
      (∀ P Q, P ⊓ Q = 0 → F.CRT (n P) (n Q)) →
      ∀ {c d}, d ≤ c + n P → ∀ (h : c ≤ d) i x,
      ∃ y z, p^k • x =
        ((l.capOne K d f).cycles i) y +
        ((F.capUp [e] K h).cycles i) z := by
  obtain ⟨s, g, hs, hg, le, off⟩ := bound_pin p P ⊤
  obtain ⟨k, pay⟩ := pay_timer apart hs
  refine ⟨k, ?_⟩
  intro F l spd reg crt c d d_le h i x
  obtain ⟨y, z, eqn⟩ := pay spd reg d i x
  obtain ⟨w, rfl⟩ := pay_off («e» := e) (map_nonneg n hg)
    (fun t ht => crt _ _ (off t ht)) _ i z
  have small : d - e s - n g ≤ c := by
    rw [sub_sub, sub_le_iff_le_add]
    refine d_le.trans (add_le_add_right ?_ _)
    simpa only [map_add, timer_apply] using ((OrderHomClass.monotone n) le)
  exact ⟨y, ((F.capUp [e] K small).cycles i) w,
    by rw [eqn, cap_up_factor, cap_up_factor]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday
