module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Visor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Top

/-!
# Cyclotomic classes

At finite coefficients, compatibly across levels.

See also `Theorem` for power interpolation using arithmetic moments.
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

open Scint

section
variable {K : Type} [Field K] {B : Vista K} {W V : QP K}
variable {A : Type} [CommRing A]

lemma Scint.tr_eq {f g : W ⟶ V} (e : f = g) (c : Scint B W A)
    (hf : f.IsEtCover) (hg : g.IsEtCover) :
    c.tr hf = c.tr hg := by subst g; rfl

end

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {d₀ : Smoother s}
variable {A A' : Type} [CommRing A] [CommRing A']
variable {a i j m n : ℕ}

namespace Stair

variable (s) (B : Vista ℚ)

/-- Weight by a phase character. A degree-zero class on the curve. -/
def halo (ν : (ZMod (s.D j))ˣ →* A) : Scint B (vine (s.D j) 0) A :=
  ink B _ (ν.comp (cycMod ℚ _)) (fun x => ν (phase B.emb x))
    (lc_map_cycMod ν)
    (fun x y h => congrArg ν ((joined_iff_phase _ x y).mp h)) (phase_map_turn ν)

variable (ν : (ZMod (s.D j))ˣ →* A)

lemma ink_halo : (s.halo B ν).Ink (fun x => ν (phase B.emb x)) :=
  ink_spec ..

@[simp] lemma deg_halo : (s.halo B ν).deg = 0 := rfl

@[simp] lemma tw_halo : (s.halo B ν).tw = ν.comp (cycMod ℚ _) := rfl

lemma halo_mul (μ) : s.halo B (ν * μ) = s.halo B ν * s.halo B μ :=
  (s.ink_halo ..).eq ((s.ink_halo ..).mul (s.ink_halo ..)) rfl

lemma coeff_halo (f : A →+* A') :
    (s.halo B ν).coeff f = s.halo B (f.toMonoidHom.comp ν) :=
  ((s.ink_halo ..).coeff _).eq (s.ink_halo ..) rfl

lemma pull_halo (h : j ≤ i) :
    (s.halo B ν).pull (down (s.step h) 0) = s.halo B (ν.comp (ZMod.unitsMap (s.step h))) := by
  refine ((s.ink_halo B ν).pull _).eq ((s.ink_halo ..).congr fun x =>
    congrArg ν (phase_down ..).symm) ?_
  exact MonoidHom.ext fun g => congrArg ν (Units.ext (cycMod_cast g (s.step h)))

variable {B}

lemma tr_chain (u : a ≤ i) (v : i ≤ j) (c : Scint B (vine (s.D j) 0) A) :
    (c.tr (down_cover (s.step v) 0)).tr (down_cover (s.step u) 0) =
      c.tr (down_cover (s.step (u.trans v)) 0) :=
  (tr_comp ..).symm.trans (tr_eq (Garden.down_comp (s.step u) (s.step v) 0) c ..)

end Stair

namespace Kite

variable (k : Kite g) (B : Vista ℚ)

/-- Ordered Kummer pair at one level of the tower. -/
def couple (j n : ℕ) : Scint B (vine (s.D j) 0) (ZMod (p.val ^ n)) :=
  kum B (p.val ^ n) (unit g.l.c (k.P j)) * kum B (p.val ^ n) (unit g.r.c (s.Q j))

@[simp] lemma deg_couple (j n) : (k.couple B j n).deg = 2 := by simp [couple]

@[simp] lemma tw_couple (j n) :
    (k.couple B j n).tw = (cycTw ℚ (p.val ^ n)) * (cycTw ℚ (p.val ^ n)) := by
  simp [couple]

lemma coeff_couple (j) (h : m ≤ n) :
    (k.couple B j n).coeff (ZMod.castHom (pow_dvd_pow p.val h) _) = k.couple B j m := by
  rw [couple, coeff_mul, coeff_kum, coeff_kum, couple]

private lemma couple_norm (r : Shard d₀) (h : i ≤ j) :
    kum B (p.val ^ n) (r.gem i) = (kum B _ (r.disc h)).tr (r.blind_cover i j) :=
  (tr_kum _ _ (fun q => (r.norm_disc h B.emb q).symm)).symm

/-- Trace compatibility from the one-division covers and
norm relations. The ordered pair gives an **exact**
transfer law including at 2. -/
lemma tr_couple (n) (h : i ≤ j) :
    (k.couple B j n).tr (down_cover (s.step h) 0) = k.couple B i n := by
  change _ = kum B (p.val ^ n) (k.left.gem i) * kum B _ (k.right.gem i)
  rw [couple_norm B k.left h, couple_norm B k.right h,
    tr_mul_tr (k.visor_pb h), pull_kum, pull_kum, Shard.across_disc, Shard.across_disc]
  exact tr_eq (k.left.across_blind h).symm (k.couple B j n) _ _

/-- Twist the Kummer pair down using the inverse phase. -/
def current (h : n ≤ j) : Scint B (vine (s.D j) 0) (ZMod (p.val ^ n)) :=
  k.couple B j n * s.halo B (s.pitch h (-1))

@[simp] lemma deg_current (h : n ≤ j) : (k.current B h).deg = 2 := by simp [current]

@[simp] lemma tw_current (h : n ≤ j) :
    (k.current B h).tw = cycTw ℚ (p.val ^ n) := by
  rw [current, tw_mul, tw_couple, Stair.tw_halo]
  ext g
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.comp_apply,
    mul_assoc, Stair.pitch_cancel, mul_one]

lemma coeff_current (h : n ≤ j) (e : m ≤ n) :
    (k.current B h).coeff (ZMod.castHom (pow_dvd_pow p.val e) _) = k.current B (e.trans h) := by
  rw [current, coeff_mul, k.coeff_couple B _ e, Stair.coeff_halo, s.pitch_reduce e, current]

lemma tr_current (h : n ≤ i) (e : i ≤ j) :
    (k.current B (h.trans e)).tr (down_cover (s.step e) 0) = k.current B h := by
  conv_rhs => rw [current, ← k.tr_couple B n e]
  rw [tr_mul, s.pull_halo B _ e, s.pitch_down h e, current]

/-- The compatible classes at a fixed lower level, with trivial
additional twist. -/
def pool (a n : ℕ) : Scint B (vine (s.D a) 0) (ZMod (p.val ^ n)) :=
  (k.current B (Nat.le_add_left n a)).tr (down_cover (s.step (Nat.le_add_right a n)) 0)

@[simp] lemma deg_pool (a n) : (k.pool B a n).deg = 2 := by simp [pool]

@[simp] lemma tw_pool (a n) : (k.pool B a n).tw = cycTw ℚ (p.val ^ n) := by simp [pool]

lemma pool_eq_tr (h : n ≤ j) (u : a ≤ j) :
    k.pool B a n = (k.current B h).tr (down_cover (s.step u) 0) := by
  rcases le_total (a+n) j with e|e
  · rw [pool, ← k.tr_current B _ e, s.tr_chain (Nat.le_add_right ..) e]
  · rw [← k.tr_current B h e, s.tr_chain u e, pool]

lemma coeff_pool (a) (e : m ≤ n) :
    (k.pool B a n).coeff (ZMod.castHom (pow_dvd_pow p.val e) _) = k.pool B a m := by
  rw [pool, coeff_tr, k.coeff_current B _ e, ← k.pool_eq_tr B _ (Nat.le_add_right ..)]

section

variable (u : a ≤ j) (ρ : ZMod (p.val ^ j) →+* A) (ν : (ZMod (s.D j))ˣ →* A)

/-- Finite-level twisting by an arbitrary character through
the level. -/
def spray : Scint B (vine (s.D a) 0) A :=
  ((k.current B (le_refl j)).coeff ρ * s.halo B ν).tr (down_cover (s.step u) 0)

@[simp] lemma deg_spray : (k.spray B u ρ ν).deg = 2 := by simp [spray]

@[simp] lemma tw_spray : (k.spray B u ρ ν).tw =
    ρ.toMonoidHom.comp (cycTw ℚ (p.val ^ j)) * ν.comp (cycMod ℚ _) := by
  simp [spray]

lemma tr_spray (e : i ≤ a) :
    (k.spray B u ρ ν).tr (down_cover (s.step e) 0) = k.spray B (e.trans u) ρ ν :=
  s.tr_chain e u _

lemma coeff_spray (f : A →+* A') :
    (k.spray B u ρ ν).coeff f = k.spray B u (f.comp ρ) (f.toMonoidHom.comp ν) := by
  rw [spray, coeff_tr, coeff_mul, ← coeff_comp, Stair.coeff_halo, spray]

private lemma coeff_current_alt (h : i ≤ j) (σ : ZMod (p.val ^ i) →+* A) :
    (k.current B (le_refl j)).coeff ρ = (k.current B h).coeff σ := by
  obtain rfl : ρ = σ.comp (ZMod.castHom (pow_dvd_pow p.val h) _) := Subsingleton.elim _ _
  rw [coeff_comp, k.coeff_current B _ h]

/-- Freedom to raise the twisting level. -/
lemma spray_raise (v : j ≤ i) (σ : ZMod (p.val ^ i) →+* A) :
    k.spray B (u.trans v) σ (ν.comp (ZMod.unitsMap (s.step v))) = k.spray B u ρ ν := by
  conv_rhs =>
    rw [spray, ← k.tr_current B _ v, coeff_tr, tr_mul, s.pull_halo B _ v, s.tr_chain u v]
  rw [spray, k.coeff_current_alt B σ v ρ]

/-- Compatibility on changing coefficients from a higher level. -/
lemma coeff_spray_lower (f : A →+* A') (h : i ≤ j) (v : a ≤ i)
    (σ : ZMod (p.val ^ i) →+* A') (μ : (ZMod (s.D i))ˣ →* A')
    (e : f.toMonoidHom.comp ν = μ.comp (ZMod.unitsMap (s.step h))) :
    (k.spray B u ρ ν).coeff f = k.spray B v σ μ := by
  rw [coeff_spray, e]
  exact k.spray_raise B v σ μ h _

/-- Detecting `spray` via `pool`, when the twist is already
visible at the low level. -/
lemma spray_pool (h : n ≤ j) (σ : ZMod (p.val ^ n) →+* A) (μ : (ZMod (s.D a))ˣ →* A) :
    k.spray B u ρ (μ.comp (ZMod.unitsMap (s.step u))) = (k.pool B a n).coeff σ * s.halo B μ := by
  rw [k.pool_eq_tr B h u, coeff_tr, tr_mul, s.pull_halo B _ u, spray,
    k.coeff_current_alt B ρ h σ]

end

/-- Power specialization at exponent `t+1`. -/
def rise (t j : ℕ) : Scint B (vine (s.D 0) 0) (ZMod (p.val ^ j)) :=
  k.spray B (Nat.zero_le j) (.id _) (s.pitch (le_refl j) ((t+1:ℕ):ℤ))

@[simp] lemma deg_rise (t j) : (k.rise B t j).deg = 2 := by simp [rise]

@[simp] lemma tw_rise (t j) :
    (k.rise B t j).tw = (cycTw ℚ (p.val ^ j)) ^ (t+2) := by
  ext g
  rw [rise, tw_spray, MonoidHom.mul_apply, MonoidHom.pow_apply,
    MonoidHom.comp_apply, MonoidHom.comp_apply, Stair.pitch_nat_cyc, pow_succ' _ (t+1)]
  rfl

lemma coeff_rise (t) (h : i ≤ j) :
    (k.rise B t j).coeff (ZMod.castHom (pow_dvd_pow p.val h) _) = k.rise B t i := by
  refine k.coeff_spray_lower B _ _ _ _ h _ _ _ ?_
  rw [s.pitch_reduce h, s.pitch_down le_rfl h]

/-- Net twist on the ordered cup is exponent `t`. -/
lemma rise_eq (t j) :
    k.rise B t j =
      (k.couple B j j * s.halo B (s.pitch (le_refl j) t)).tr (down_cover (s.base j) 0) := by
  rw [rise, spray, coeff_id, current, mul_assoc, ← Stair.halo_mul, ← Stair.pitch_add,
    show (-1 + ((t+1:ℕ):ℤ)) = t by omega]

lemma rise_zero (j) : k.rise B 0 j = k.couple B 0 j := by
  have : s.halo B (1 : (ZMod (s.D j))ˣ →* ZMod (p.val ^ j)) = 1 :=
    (s.ink_halo B _).eq (ink_one ..) rfl
  rw [rise_eq, Nat.cast_zero, Stair.pitch_zero, this, mul_one]
  exact k.tr_couple B j (Nat.zero_le j)

end Kite

/-- All the degree-two classes above (with finite coefficients)
have arithmetic edges. -/
lemma Scint.sends_vine {D : ℕ} [Tall D] {B : Vista ℚ} [Finite A]
    (c : Scint B (vine D 0) A) (dc : c.deg = 2) : ∃ e, c.Sends e :=
  c.exists_sends dc.le <|
    (book D 0 B.emb).betti_zero_finite (by rw [dc]; exact le_rfl) c.deg_betti

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
