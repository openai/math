module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.DeckDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Deck translation on theta lines

At degree divisible by n², deck action of n-torsion. The
definition via the order is independent of the supplied n.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open AG AG.Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]

namespace AG.Line

variable {X : Space A} [Space.Group X] [X.ProperConnected]
  {t : pt A ⟶ X} {n m : ℕ} {L M N : Line X}

/-- Shift via the pullback from a quotient by n-torsion or
further from a quotient by nm-torsion gives the same result. -/
theorem Ready.shift_levels
    (h : (L - M.pull (n • 𝟙 _)).Ready 0)
    (k : (M - N.pull (m • 𝟙 _)).Ready 0) (ht : n • t = 0) :
    L.shift (M.pull (n • 𝟙 _)) t =
      L.shift (N.pull ((n*m) • 𝟙 _)) t := by
  have e : N.pull ((n*m) • 𝟙 _) - M.pull (n • 𝟙 _) =
      (N.pull (m • 𝟙 _) - M).pull (n • 𝟙 _) := by
    rw [pull_sub, ← pull_comp, Hom.comp_nsmul, Category.comp_id, ← mul_smul, mul_comm]
  apply h.shift_eq
  · rw [e]
    exact k.symm.pull _ (by simp)
  · rw [e]
    exact k.symm.canon_invariant_nsmul ht

end AG.Line

namespace Curve

variable (E : Curve) [E.Smooth A]

@[simp] theorem thetaDeck_zero (d : ℕ) (s : (E.X A).Fn) : E.thetaDeck d 0 s = s :=
  Line.shift_zero ..

@[simp] theorem thetaDeck_degree_zero (t : pt A ⟶ E.X A) (s : (E.X A).Fn) :
    E.thetaDeck 0 t s = (translate t).comap s := by
  simp [thetaDeck]

theorem thetaDeck_injective (d : ℕ) (t : pt A ⟶ E.X A) :
    Function.Injective (E.thetaDeck d t) :=
  Line.shift_injective ..

variable [CubeLaw]

theorem ready_theta_deg (n m : ℕ) :
    ((n^2 * m) • E.theta A - (m • E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  have h := (E.ready_theta_nsmul A n).nsmul m
  rw [smul_sub, ← mul_smul, mul_comm, ← Line.pull_nsmul] at h
  exact h

variable {n d d' : ℕ} {t u : pt A ⟶ E.X A}

theorem thetaDeck_eq (hn : 0 < n) (ht : n • t = 0) (m : ℕ) :
    E.thetaDeck (n^2 * m) t =
      ((n^2 * m) • E.theta A).shift ((m • E.theta A).pull (n • 𝟙 _)) t := by
  obtain ⟨k,rfl⟩ := addOrderOf_dvd_of_nsmul_eq_zero ht
  have hpos : 0 < addOrderOf t := Nat.pos_of_mul_pos_right hn
  dsimp only [thetaDeck]
  rw [mul_pow, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hpos _)]
  exact (E.ready_theta_deg _ _).shift_levels (E.ready_theta_deg _ _) (addOrderOf_nsmul_eq_zero _)

theorem thetaDeck_mem (hn : 0 < n) (ht : n • t = 0) (hd : n^2 ∣ d)
    {s} (hs : s ∈ (d • E.theta A).sects) :
    E.thetaDeck d t s ∈ (d • E.theta A).sects := by
  obtain ⟨m,rfl⟩ := hd
  rw [E.thetaDeck_eq hn ht]
  exact (E.ready_theta_deg ..).shift_mem (Line.pull_nsmul_translate _ ht) hs

theorem thetaDeck_add (hn : 0 < n) (ht : n • t = 0) (hu : n • u = 0) (hd : n^2 ∣ d)
    (s : (E.X A).Fn) :
    E.thetaDeck d (t+u) s = E.thetaDeck d t (E.thetaDeck d u s) := by
  obtain ⟨m,rfl⟩ := hd
  have h : n • (t+u) = 0 := by rw [smul_add, ht, hu, add_zero]
  rw [E.thetaDeck_eq hn h, E.thetaDeck_eq hn ht, E.thetaDeck_eq hn hu, Line.shift_add]

theorem thetaDeck_mul (hn : 0 < n) (ht : n • t = 0) (hd : n^2 ∣ d) (hd' : n^2 ∣ d')
    (s s' : (E.X A).Fn) :
    E.thetaDeck (d+d') t (s*s') = E.thetaDeck d t s * E.thetaDeck d' t s' := by
  obtain ⟨m,rfl⟩ := hd
  obtain ⟨m',rfl⟩ := hd'
  rw [← mul_add, E.thetaDeck_eq hn ht, E.thetaDeck_eq hn ht, E.thetaDeck_eq hn ht,
      mul_add, add_smul, add_smul, Line.pull_add]
  exact (E.ready_theta_deg ..).shift_mul (E.ready_theta_deg ..) ..

theorem thetaDeck_pow (hn : 0 < n) (ht : n • t = 0) (hd : n^2 ∣ d)
    (s : (E.X A).Fn) (k : ℕ) :
    E.thetaDeck (k*d) t (s^k) = E.thetaDeck d t s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, E.thetaDeck_mul hn ht (dvd_mul_of_dvd_right hd _) hd,
      ih, pow_succ]

theorem extend_thetaDeck [E.Smooth B] (hn : 0 < n) (ht : n • t = 0) (hd : n^2 ∣ d)
    (φ : A →+* B) (s : (E.X A).Fn) :
    (E.X A).extend φ (E.thetaDeck d t s) =
      E.thetaDeck d (t.base φ) ((E.X A).extend φ s) := by
  obtain ⟨m,rfl⟩ := hd
  have hb : n • t.base φ = 0 := by rw [← Hom.base_nsmul, ht, Hom.base_zero]
  rw [E.thetaDeck_eq hn ht, E.thetaDeck_eq hn hb,
      (E.ready_theta_deg ..).extend_shift, Line.base_nsmul, Line.base_pull,
      Hom.base_nsmul, Line.base_nsmul]
  rfl

end Curve
end OAI.NumberTheory.BSD.RADCOM
