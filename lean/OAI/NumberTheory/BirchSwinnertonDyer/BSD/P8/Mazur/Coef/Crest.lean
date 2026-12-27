module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Tack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.RohrlichTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Orbit

/-!
# Nonvanishing and normalization at finite levels

`high`: from Rohrlich nonvanishing (already proved in P6),
using `resolvent_nonzero` (see Balls).

`normalized`: label-tap character formula normalized on actual
logs and periods. `identity` deduces the `Identity` required
for `Challenge`, assuming a `Wash` identity on the PT side.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef

open Common P6 Filter Comparator.Kato
open Brand hiding reduce
open BSDSpec.Kato (Deck reduce)
open Nat (Primes)
variable {E : EC ℚ} {p : Primes} {W : WeierstrassCurve ℤ}

private lemma fresh_dir (τ : Branch p) (j : Warp p) (n : ℕ) (hn : rad p < n) :
    ∃ (χ : DirichletCharacter ℂ (p.val^n)) (f : Λ p →+* ℂ),
      χ.IsPrimitive ∧ (∀ x, f (PowerSeries.C x) = j.base x) ∧
      ∀ a, f (Brand.char τ a).val = χ (reduce p n a).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (p.val^m)
  obtain ⟨f, hc, hx⟩ := orbit_exists p (j.base.comp (algebraMap ℤ_[p] ℚ_[p])) ζ hz.pow_eq_one
  obtain ⟨χ, hχ, he⟩ := gal_primitive τ f (show 0 < m by omega) (hx.symm ▸ hz)
  refine ⟨χ, f, hχ, hc, fun a => ?_⟩
  obtain ⟨g, -, rfl⟩ := cyc_full p a
  refine (he g).trans (congrArg χ ?_)
  exact (cyc_toZModPow ..).symm

lemma fresh (τ : Branch p) (j : Warp p) (R : Rig E W p) :
    ∀ᶠ n : ℕ in atTop, ∃ (χ : Deck p (n + 1) →* ℂ) (f : Λ p →+* ℂ),
      (∀ x, f (PowerSeries.C x) = j.base x) ∧
      (∀ a, f (Brand.char τ a).val = χ (reduce p (n + 1) a)) ∧
      (∃ d, ZMod.unitsMap (pow_dvd_pow p.val (Nat.le_succ n)) d = 1 ∧ χ d ≠ 1) ∧
      R.F.L (n + 1) χ ≠ 0 := by
  filter_upwards [eventually_ge_atTop (rad p),
    (tendsto_add_atTop_nat 1).eventually (E.rohrlich_twS p.val 1)] with n hn nz
  obtain ⟨χ, f, hχ, hc, hh⟩ := fresh_dir τ j (n + 1) (by omega)
  refine ⟨χ.toMonoidHom.comp (Units.coeHom _), f, hc, hh, ?_, ?_⟩
  · by_contra! h
    have ht := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ)
      (pow_dvd_pow p.val (Nat.le_succ n))).mpr (fun d hd => Units.ext (h d hd))
    have : χ.conductor ≤ p.val^n := Nat.sInf_le ht
    rw [hχ] at this
    exact (pow_lt_pow_right₀ p.prop.one_lt (Nat.lt_succ_self n)).not_ge this
  · rw [R.L]
    refine nz 1 χ hχ _ _ fun q hq => ?_
    rw [MulChar.one_apply (by rw [Subsingleton.elim (q.val : ZMod 1) 1]; exact isUnit_one), one_mul]
    change χ (PadicInt.toZModPow _ (cyc ℚ p (ratPlace q).arithFrob).val) = _
    rw [cyc_frob p q (by simpa using hq), map_natCast]

open BSDSpec.Mazur

lemma period_nz (R : Rig E W p) (k : ℕ) : BSDSpec.Mazur.period R.F k ≠ 0 :=
  mul_ne_zero (by exact_mod_cast R.F.speed_ne) (Compass.period_ne _ (neg_one_pow_eq_or ℤ k))

lemma high (R : Rig E W p) : High R.F := by
  intro k
  filter_upwards [fresh k (warp p) R] with n hh
  obtain ⟨χ, f, hc, ht, hp, hn⟩ := hh
  intro y c nz hy
  refine ⟨χ, f, ⟨hc, ht⟩, ?_⟩
  rw [goal_eq]
  exact mul_ne_zero (div_ne_zero hn (period_nz R k)) (resolvent_nonzero hp nz hy)

/-! ### Normalizing the character formula -/

open scoped LocalNorm
open Compass (tide)
open Hull

variable (s : Survey E W p) {k n : ℕ}

def wheel (d : Deck p n) : E.pts (tide p n) →+ E.pts (tide p n) :=
  send ((gal p n d).toAlgHom.toRingHom)

lemma wheel_one (x : E.pts (tide p n)) : wheel 1 x = x := by
  rw [wheel, map_one]; exact send_id x

lemma wheel_mul (d e : Deck p n) (x : E.pts (tide p n)) :
    wheel (d * e) x = wheel d (wheel e x) := by
  rw [wheel, map_mul, wheel, wheel]; exact (send_triangle (fun _ => rfl) x).symm

def brim (x : E.pts (tide p n)) : Sky p :=
  s.log (send (emb p n).toRingHom x)

lemma brim_step (x : E.pts (tide p n)) :
    brim s x = emb p n (stageLog E s.r.F.speed x) := s.step n x

lemma brim_mem (x : E.pts (tide p n)) : brim s x ∈ level p n := by rw [brim_step]; exact emb_mem _ _

lemma brim_seat (d : Deck p n) (x : E.pts (tide p n)) :
    (dial p).seat n d (brim s x) = brim s (wheel d x) := by
  rw [dial_seat, brim, brim, ← s.gal]
  refine congrArg s.log (show send ((spin p _).toAlgHom.toRingHom) _ = _ from ?_)
  refine (send_square ?_ x).symm
  exact emb_gal p n d

private lemma brim_aux (d : Deck p n) (x : tide p n) (q : ℚ) :
    see p ((dial p).seat n d (emb p n (q * x))) = q * j p (gal p n d x) := by
  rw [← emb_gal, map_mul, map_ratCast, map_mul, map_ratCast, map_mul, map_ratCast]
  rfl

lemma brim_trace (χ : Chars p n) (x : E.boundedOver (tide p n)) :
    resolvent χ (brim s (n := n) x.val) =
      s.r.F.speed * E.readingTrace (warp p) (twistChar χ) (tide p n) x := by
  rw [brim_step, stageLog_apply, Subtype.coe_eta, EC.readingTrace, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (gal p n).symm.toEquiv _ _ fun g => ?_
  have hc : twistChar χ ((ratPlace p).loc ((tide p n).up g)) = χ ((gal p n).symm g) := by
    change χ (Compass.index p n _) = _
    rw [Compass.index_eq, gal_up, ← κ_loc]
    rfl
  rw [hc, brim_aux, show (gal p n).symm.toEquiv g = (gal p n).symm g from rfl,
    MulEquiv.apply_symm_apply]
  exact mul_left_comm ..

open Length

variable {S : Finset Primes} {hs : E.Eligible p S}
  (z : (Crew hs k).Z1) {b : Z p}

def liftZ : (Hull hs (split p)).Z1 :=
  CRep.Hom.Z1 (hoist hs (split p) k) z

private lemma scale {v b L y u sp pr : ℂ} (h : pr * v = b * L * y)
    (nz : sp * pr ≠ 0) (hz : u = sp * y) :
    v = b * (L / (sp * pr) * u) := by
  apply mul_left_cancel₀ nz
  rw [hz, mul_assoc sp, h]
  obtain ⟨hs, hp⟩ := mul_ne_zero_iff.mp nz
  field_simp

open scoped PowerSeries.WithPiTopology

lemma normalized
    (hc : E.Crit (s.r.F.y ((-1)^k)) p (Patch.wind k) {p} b (fun g => z (GalS.proj ℚ S g)))
    {χ : Chars p n} {ev : Λ p →+* ℂ} (ht : Tests (j p) (eta p k) χ ev)
    (x : E.pts (tide p n)) :
    ∑ a, χ a * scalar (j p) (tap (liftZ z) a x) =
      scalar (j p) ((2 * b : Z p)) * goal s.r.F (dial p) (j p) k n χ (brim s x) := by
  rw [goal_eq]
  exact scale
    (sound _ z (tests_paired ht) (tests_critical ht) s.r hc ⟨x, allBounded E x⟩)
    (period_nz s.r k)
    (brim_trace s χ ⟨x, allBounded E x⟩)

/-! ### Moments -/

private lemma sweep {G : Type} [CommGroup G] [Fintype G] (χ : G →* ℂ)
    (φ : G → ℂ) (t : G → G → ℂ) (C : ℂ)
    (h : ∀ d, (Fintype.card G : ℂ) * φ d = ∑ a, t a (a * d))
    (ht : ∀ d, ∑ a, χ a * t a d = χ d * C) :
    ∑ b, χ b * φ b⁻¹ = C := by
  apply mul_left_cancel₀ (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  calc
    _ = ∑ b, ∑ a, χ b * t a (a * b⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [mul_left_comm, h, Finset.mul_sum]
    _ = ∑ a, ∑ d, χ d⁻¹ * (χ a * t a d) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Fintype.sum_equiv
        ((Equiv.inv G).trans (Equiv.mulLeft a)) _ _ fun b => ?_
      rw [← mul_assoc, ← map_mul]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ht, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma mom_scale (χ : Chars p n) (f : Forms p) (c : K p) (y : Sky p) :
    mom (dial p) (j p) f n χ (c • y) = scalar (j p) c * mom (dial p) (j p) f n χ y := by
  rw [mom, mom, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def,
      map_smul, smul_eq_mul, map_mul, mul_left_comm]

/-- Required equation from PT, saying that the sum of taps on deck translates
is degree times reading. -/
def Wash (chip : s.t.Ch) : Prop :=
  ∀ n (x : E.pts (tide p n)),
    Module.finrank (K p) (tide p n) • s.t.read chip (brim s x) =
      ((∑ a, tap (liftZ z) a (wheel a x) : Z p) : K p)

variable
  (hc : E.Crit (s.r.F.y ((-1)^k)) p (Patch.wind k) {p} b (fun g => z (GalS.proj ℚ S g)))
  {chip : s.t.Ch} (wash : Wash s z chip)

include hc wash

lemma moment
    {χ : Chars p n} {ev : Λ p →+* ℂ} (ht : Tests (j p) (eta p k) χ ev)
    (x : E.pts (tide p n)) :
    mom (dial p) (j p) (s.t.read chip) n χ (brim s x) =
      scalar (j p) ((2 * b : Z p)) * goal s.r.F (dial p) (j p) k n χ (brim s x) := by
  apply sweep χ (fun d => scalar (j p) (s.t.read chip ((dial p).seat n d (brim s x))))
    (fun a d => scalar (j p) (tap (liftZ z) a (wheel d x)))
  · intro d
    rw [brim_seat, ← finrank_tide, ← map_natCast (scalar (j p)), ← map_mul,
      ← nsmul_eq_mul, wash, PadicInt.coe_sum, map_sum]
    simp only [wheel_mul]
  · intro d
    rw [normalized s z hc ht, ← brim_seat, goal_seat _ _ _ d (brim_mem s x), mul_left_comm]

lemma identity : Identity s.r.F s.t k (2 * b) chip := by
  intro n χ ev ht y hy
  obtain ⟨y, rfl⟩ := exists_emb hy
  obtain ⟨x, r, (he : brim s x = _)⟩ := s.absorb n y
  have eqn := moment s z hc wash ht x
  rw [he, ← Nat.cast_smul_eq_nsmul (K p), mom_scale, goal_smul, mul_left_comm] at eqn
  exact mul_left_cancel₀ ((map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero))) eqn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef
