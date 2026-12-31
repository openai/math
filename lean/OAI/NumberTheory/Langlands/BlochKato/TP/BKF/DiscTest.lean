module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Germ
import Mathlib.Algebra.CharP.Lemmas

/-!
## Testing on bounded-disc rings

Any individual lower leg is enough for a disk identity : its equation
is regular and the disk ring is separated along it. Specialization
at nilpotent orders thus catches exact equality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {R : Type u} [CommRing R]

lemma Pair.sep_perturb {a t d : R} (h : Pair a t) (ha : Separated a)
    (ht : Closed t) (hd : a ∣ d - t) :
    Pair a d ∧ Separated d := by
  obtain ⟨w, e⟩ := dvd_sub_comm.mp hd
  have pair := h.of_mod ha 1 w (c := d) (by rw [mul_one, ← e, add_sub_cancel])
  refine ⟨pair, fun x hx => ha _ fun n => ?_⟩
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have ax : a ∣ x := h.symm.dvd_of_approx ht _ (fun k => by
      obtain ⟨v, rfl⟩ := hx k
      obtain ⟨b, hb⟩ := hd.trans (sub_dvd_pow_sub_pow d t k)
      exact ⟨b * v, v, by rw [← mul_assoc, ← hb, sub_mul, sub_sub_cancel]⟩)
    obtain ⟨u, rfl⟩ := ax
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u fun k => (pair.symm.pow_left k).cancel (hx k))

namespace Bench

variable {p : ℕ} (b : Bench p R)

lemma sep_disk {n : ℕ} {d : b.D n} (h : Pair (p : b.D n) d) (sep : Separated d) :
    Separated (b.j n d) := by
  intro x hx
  obtain ⟨m, hm⟩ := b.clear x
  obtain ⟨a, e⟩ := b.ball_lift hm
  suffices a = 0 from ((b.unit_p _).pow m).mul_right_eq_zero.mp (by rw [← e, this, map_zero])
  apply sep
  intro k
  obtain ⟨y, ey⟩ := hx k
  rw [ey, mul_left_comm, ← map_pow] at e
  obtain ⟨w, r⟩ := b.ball_lift (b.cancel_ball (h.pow_right k) (e ▸ b.j_ball n a))
  exact ⟨w, b.j_inj _ (by rw [e, map_mul, r])⟩

variable [Fact p.Prime]

lemma sep_hinge {n k : ℕ} (hk : k ≠ 0) (d : R) (hd : d ^ p ^ k = b.z ^ n) (hn : 0 < n) :
    Separated (b.i n (d - p)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp (d - p) p k
  obtain ⟨s, es⟩ : (p : R) ^ 2 ∣ (p : R) ^ p ^ k :=
    pow_dvd_pow _ (one_lt_pow₀ hp.one_lt hk)
  rw [sub_add_cancel, hd, es] at e
  have w : (d - p) ^ p ^ k = b.z ^ n + (p : R) ^ 2 * (-s - (d - p) * r) := by rw [e]; ring
  let u := b.T n + (p : b.D n) * b.inD n (-s - (d - p) * r)
  have f : b.inD n (d - p) ^ p ^ k = p * u := by
    rw [← map_pow, w, map_add, map_mul, ← b.ptD, map_pow, map_natCast]
    unfold u
    ring
  have q : b.j n u ∣ b.i n (d - p) ^ p ^ k := by
    rw [i, RingHom.comp_apply, ← map_pow, f, map_mul]
    exact dvd_mul_left ..
  obtain ⟨g, sep⟩ := b.pairD.sep_perturb (b.pClosedD hn).sep (b.tClosed hn)
    (d := u) (by simp [u])
  exact fun x hx => b.sep_disk g sep x fun m => (pow_dvd_pow_of_dvd q m).trans (by rw [← pow_mul]; exact hx _)

end Bench

abbrev height (m : ℕ) := ((m : ℤ) + 1)
abbrev topCut (m : ℕ) : Cut := ↑(height m)
abbrev rad (p m : ℕ) := p ^ (m + 1)

lemma rad_pos (p : ℕ) [Fact p.Prime] (m) : 0 < rad p m := pow_pos (Fact.out : p.Prime).pos _

lemma rad_mono {p : ℕ} [Fact p.Prime] {i j} (h : i ≤ j) : rad p i ≤ rad p j :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.add_le_add_right h _)

namespace Bench

variable {p : ℕ} [Fact p.Prime] {b : Bench p R} {x : AinfC p →+* R}
    (hx : x (BKF.z p) = b.z)
include hx

lemma sep_ξ {f : ℤ} {m : ℕ} (hf : f < height m) :
    Separated (b.i (rad p m) (x (ξ p f))) := by
  rw [ξ, map_sub, map_natCast]
  have le : f ≤ (↑(m + 1 : ℕ) : ℤ) := hf.le
  refine b.sep_hinge (k := (↑(m + 1 : ℕ) - f).toNat) (by unfold height at hf; omega) _ ?_ (rad_pos ..)
  rw [← map_pow, phi_z_pow p le, phi_nat_z, map_pow, hx]

lemma good_top (m) : b.Good (rad p m) (x (δ p (topCut m))) 2 :=
  good_delta hx (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self _))

lemma good_ξ {f : ℤ} {m : ℕ} (hf : f < height m) :
    b.Good (rad p m) (x (ξ p f)) 2 :=
  (good_top hx _).of_dvd (map_dvd _ (ξ_dvd_δ p (WithBot.coe_lt_coe.mpr hf)))

end Bench

namespace Bench.Good

variable {p : ℕ} {b : Bench p R} {n c : ℕ} {d : R}
    {J : Type*} [CommRing J]

lemma liftQ (h : b.Good n d c) (l : b.Coeff →+* J)
    (hd : IsNilpotent (l (b.loc d))) :
    ∃ g : b.B n →+* J, ∀ q, g (b.iQ n q) = l q := by
  obtain ⟨k, e⟩ := hd
  exact (h.pow k).touch.lift l (by rw [map_pow, map_pow, e])

lemma lift_base (h : b.Good n d c) (l : R →+* J)
    (hp : IsUnit (p : J)) (hd : IsNilpotent (l d)) :
    ∃ g : b.B n →+* J, ∀ x, g (b.i n x) = l x := by
  let q : b.Coeff →+* J := IsLocalization.Away.lift (p : R) (g := l) (by rwa [map_natCast])
  have e x : q (b.loc x) = l x := IsLocalization.Away.lift_eq ..
  obtain ⟨g, h⟩ := h.liftQ q (by rwa [e])
  exact ⟨g, fun x => by rw [← b.iQ_loc, h, e]⟩

end Bench.Good

lemma Separated.test {ι κ : Type*} {a : R} (sep : Separated a)
    {A B : Matrix ι κ R}
    (h : ∀ {J : Type u} [CommRing J] (l : R →+* J), IsNilpotent (l a) → A.map l = B.map l) :
    A = B := by
  ext i j
  refine sub_eq_zero.mp (sep _ fun k => CongMat.entry (A := A) (B := B) ?_ i j)
  exact CongMat.check fun l e => h l ⟨k, by rwa [← map_pow]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
