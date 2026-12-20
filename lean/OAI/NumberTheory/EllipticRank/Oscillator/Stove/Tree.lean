module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Worst

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

@[trop_unfold] def cQ (m : ℕ) := topS.res (Q m)

/-- Reference cube depth for stabilized horizontal sessions. -/
abbrev short := Qbits 933
theorem short_full : short ≤ full := Qbits_strictMono.monotone (by decide)

instance : topS.Small (Forks short) := forks_small short_full

namespace Stove

@[internal] def w (u : Fork short) : ℝˢ :=
  2^(Qbits 951 * (u.k + 1))

private theorem w_bounds (u : Fork short) : Q 951 ≤ w u ∧ w u ≤ Q 952 := by
  have h : (u.k : ℝˢ) ≤ short := by exact_mod_cast u.le
  have b : Qbits 951 * (u.k+1) ≤ Qbits 952 := by
    exact_mod_cast (show (Qbits 951 : ℝˢ) * (u.k+1) ≤ Qbits 952 by trop)
  rw [Q_pow_two,Q_pow_two]
  standardize with b
  constructor
  · exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  · exact pow_le_pow_right₀ (by norm_num) b

def gauge (u : Fork short) := topS.res (w u)

theorem gauge_bounds (u : Fork short) : cQ 951 ≤ gauge u ∧ gauge u ≤ cQ 952 := by
  unfold gauge; rtrop [w_bounds u]

@[legal] theorem legal_gauge : Legal gauge :=
  Scale.legal_res_of_mod (by legal) (fun u => by trop [w_bounds u])

theorem gauge_nonneg (u : Fork short) : 0 ≤ gauge u := by rtrop [gauge_bounds u]

theorem gauge_step (u v : Fork short) (h : v.k = u.k+1) :
    gauge v = gauge u * cQ 951 := by
  have e : w v = w u * Q 951 := by
    unfold w
    rw [Q_pow_two,h]
    standardize
    rw [← pow_add, mul_add _ (_+1), mul_one]
  exact (congrArg topS.res e).trans
    (Scale.res_mul (by trop [w_bounds u]) (by trop))

/-- Small ensemble for stabilization. -/
class Compact (I : Obj.{0}) : Prop where
  finite : HFinite I
  size : (hcard I : ℝˢ) ≤ Q 939

scoped instance (priority := low) (I : Obj.{0}) [Compact I] : topS.Small I :=
  ⟨Compact.finite, by trop [Compact.size (I:=I)]⟩

abbrev Peg (I : Obj.{0}) := I ×ᵢ Forks short
abbrev Wire (I : Obj.{0}) := Peg I ×ᵢ Peg I

variable {I : Obj.{0}}

@[internal] def spot (p : Peg I) : Fork short := isnd p
@[internal] def hot (p : Peg I) : Prop := (spot p).k < short
@[internal] def west (p : Peg I) : Peg I := ipair (ifst p) (spot p).left
@[internal] def east (p : Peg I) : Peg I := ipair (ifst p) (spot p).right

theorem hot_next {p : Peg I} (h : hot p) :
    (spot (west p)).k = (spot p).k+1 ∧
    (spot (east p)).k = (spot p).k+1 := by
  unfold west east spot
  rw [isnd_ipair,isnd_ipair]
  exact ⟨((spot p).coords h).1, ((spot p).coords h).2.1⟩

theorem hot_ne {p : Peg I} (h : hot p) :
    west p ≠ p ∧ east p ≠ p := by
  obtain ⟨u,v⟩ := hot_next h
  constructor
  · intro e; rw [e] at u
    exact (show (spot p).k ≠ (spot p).k+1 by standardize; omega) u
  · intro e; rw [e] at v
    exact (show (spot p).k ≠ (spot p).k+1 by standardize; omega) v

theorem wire_bound (I : Obj.{0}) [Compact I] :
    topS.res (hcard (Wire I)) ≤ cQ 940 := by
  have e : (hcard (Wire I) : ℝˢ) = ((hcard I : ℝˢ) * hcard (Forks short))^2 := by
    standardize; simp [sq]
  have b := forks_card short
  rw [← Q_pow_two] at b
  rtrop [Compact.size (I:=I)]
