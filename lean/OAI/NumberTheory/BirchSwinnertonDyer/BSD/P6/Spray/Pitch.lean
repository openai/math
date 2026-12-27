module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Root

/-!
# The powers at finite levels

Powers of determinant characters will weight our classes.
Here we check compatibility of the power characters, the
transformation law of the weights, and the coefficient-reduction
facts about the corresponding twists.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

variable {p : Nat.Primes} {D : ℕ} [Tall D] {a j n m : ℕ} {B : Vista ℚ}

/-- Phase transforms by the cyclotomic character. -/
lemma phase_turn (t : B.Turn) (x) :
    phase (D := D) B.emb (t.on _ x) = cycMod ℚ D t.res * phase B.emb x :=
  phase_gal B.emb B.inc _ t.res (fun y => (t.inc_res y).symm) B.emb t.comp_emb x

lemma phase_map_turn {A : Type*} [Monoid A] (ν : (ZMod D)ˣ →* A)
    (t : B.Turn) (x) :
    ν (phase B.emb (t.on _ x)) = ν (cycMod ℚ D t.res) * ν (phase B.emb x) := by
  rw [phase_turn,map_mul]

lemma lc_map_cycMod {A : Type*} (ν : (ZMod D)ˣ → A) :
    IsLocallyConstant (fun g => ν (cycMod ℚ D g)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(lc_cycTw (k := ℚ) (n := D)).eventually_eq g] with h hh
  exact congrArg ν (Units.ext hh)

namespace Stair

variable (s : Stair p)

lemma pitch_dvd (h : n ≤ j) : p.val^n ∣ s.D j :=
  (pow_dvd_pow p.val h).trans (s.power j)

/-- Power character from determinant labels to coefficients. -/
def pitch (h : n ≤ j) (z : ℤ) : (ZMod (s.D j))ˣ →* ZMod (p.val^n) :=
  (Units.coeHom _).comp ((zpowGroupHom z).comp
    (ZMod.unitsMap (s.pitch_dvd h)))

lemma pitch_apply (h : n ≤ j) (z : ℤ) (x) :
    s.pitch h z x = (ZMod.unitsMap (s.pitch_dvd h) x ^ z).val := rfl

lemma pitch_natCast (h : n ≤ j) (k : ℕ) (x) :
    s.pitch h k x = (ZMod.castHom (s.pitch_dvd h) (ZMod (p.val^n)) x.val) ^ k := by
  rw [pitch_apply, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

lemma pitch_neg_one (h : n ≤ j) (x) :
    s.pitch h (-1) x = (ZMod.castHom (s.pitch_dvd h) (ZMod (p.val^n))) (x⁻¹).val := by
  rw [pitch_apply, zpow_neg_one, ← map_inv]
  rfl

lemma pitch_zero (h : n ≤ j) : s.pitch h 0 = 1 := by
  ext x
  simp [pitch_apply]

lemma pitch_add (h : n ≤ j) (k l : ℤ) :
    s.pitch h (k+l) = s.pitch h k * s.pitch h l := by
  ext x
  simp [pitch_apply, zpow_add]

lemma pitch_down (h : n ≤ a) (k : a ≤ j) (z : ℤ) :
    (s.pitch h z).comp (ZMod.unitsMap (s.step k)) = s.pitch (h.trans k) z := by
  ext x
  rw [MonoidHom.comp_apply,pitch_apply,pitch_apply,← MonoidHom.comp_apply,ZMod.unitsMap_comp]

lemma pitch_reduce (h : m ≤ n) (k : n ≤ j) (z : ℤ) :
    (ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val^m))).toMonoidHom.comp (s.pitch k z)
    = s.pitch (h.trans k) z := by
  ext x
  rw [MonoidHom.comp_apply,pitch_apply,pitch_apply]
  change (ZMod.unitsMap (pow_dvd_pow p.val h) (ZMod.unitsMap (s.pitch_dvd k) x ^ z)).val = _
  rw [map_zpow,← MonoidHom.comp_apply,ZMod.unitsMap_comp]

lemma pitch_cyc (h : n ≤ j) (z : ℤ) (g) :
    s.pitch h z (cycMod ℚ _ g) = (cycMod ℚ (p.val^n) g ^ z).val := by
  have e : ZMod.unitsMap (s.pitch_dvd h) (cycMod ℚ _ g) = cycMod ℚ (p.val^n) g :=
    Units.ext (cycMod_cast g (s.pitch_dvd h)).symm
  rw [pitch_apply,e]

lemma pitch_nat_cyc (h : n ≤ j) (k : ℕ) (g) :
    s.pitch h k (cycMod ℚ _ g) = cycTw ℚ (p.val^n) g ^ k := by
  rw [pitch_cyc,zpow_natCast,cycTw_apply,Units.val_pow_eq_pow_val]

lemma pitch_cancel (h : n ≤ j) (g) :
    cycTw ℚ (p.val^n) g * s.pitch h (-1) (cycMod ℚ _ g) = 1 := by
  rw [pitch_cyc,zpow_neg_one,cycTw_apply]
  exact Units.mul_inv _

lemma pitch_padic (h : n ≤ j) (k : ℕ) (g) :
    s.pitch h k (cycMod ℚ _ g) = PadicInt.toZModPow n ((cyc ℚ p g).val ^ k) := by
  rw [pitch_nat_cyc,map_pow,cyc_toZModPow,cycTw_apply]

/-- Phase to finite coefficients on the fiber power. -/
def pulse (B : Vista ℚ) (j t : ℕ) (x : B.pt (vine (s.D j) t)) : ZMod (p.val^j) :=
  s.pitch le_rfl 1 (phase B.emb ((foot _ _).hom.app B.emb x))

lemma pulse_turn (j t : ℕ) (u : B.Turn) (x) :
    s.pulse B j t (u.on _ x) = cycTw ℚ (p.val^j) u.res * s.pulse B j t x := by
  rw [pulse, ← u.on_map, phase_map_turn,pitch_cyc,zpow_one,cycTw_apply]
  rfl

lemma pulse_lc (B : Vista ℚ) (j t : ℕ) :
    IsLocallyConstant (s.pulse B j t) :=
  ((phase_locallyConstant _).comp _).comp_continuous ((foot _ _).hom.continuous_app B.emb)

lemma pulse_ch (B : Vista ℚ) (j t : ℕ) (M) (z : ℂ) (hz : 0 < z.im) (x) :
    s.pulse B j t (ch B.emb M z x) = (redLabel (s.power j) M).val.det := by
  rw [pulse,foot_ch _ _ hz,phase_rootPt _ _ hz,pitch_apply,zpow_one,← redLabel_det]
  rfl

end Stair

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
