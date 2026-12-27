module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.WittVector.InitTail
public import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Some Witt vector tools
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]

abbrev W (p : Nat.Primes) (R : Type) := WittVector (p : ℕ) R

open WittVector

abbrev gh (n : ℕ) : W p R →+* R := ghostComponent n

lemma gh0 (w : W p R) : gh 0 w = w.coeff 0 := by
  simp [gh, ghostComponent_apply]

abbrev te (p : Nat.Primes) : R →* W p R := teichmuller _

lemma v_of (w : W p R) (h : w.coeff 0 = 0) :
    ∃ t, w = verschiebung t := by
  refine ⟨mk _ fun n => w.coeff (n+1), ?_⟩
  ext (_|n)
  · exact h
  · rfl

lemma gh_ext (hp : IsRegular (p : R)) {x y : W p R} (e : ∀ n, gh n x = gh n y) : x = y := by
  suffices ∀ n (w : W p R), (∀ i, gh i w = 0) → w.coeff n = 0 by
    refine sub_eq_zero.mp (WittVector.ext fun n => ?_)
    simpa using this n (x-y) (fun i => by rw [map_sub, e, sub_self])
  intro n
  induction n with
  | zero => exact fun _ h => (gh0 _).symm.trans (h 0)
  | succ n ih =>
    intro w h
    obtain ⟨w, rfl⟩ := v_of w ((gh0 _).symm.trans (h 0))
    rw [verschiebung_coeff_succ]
    apply ih
    intro i
    exact hp.left (((ghostComponent_verschiebung w i).symm.trans (h _)).trans (mul_zero _).symm)

lemma reg_ghost (hp : IsRegular (p : R)) {w : W p R} (h : ∀ n, IsRegular (gh n w)) :
    IsRegular w := by
  refine isLeftRegular_iff_isRegular.mp fun x y e => gh_ext hp fun n => (h n).left ?_
  dsimp only
  rw [← map_mul, ← map_mul]
  exact congrArg _ e

lemma write_te (w : W p R) :
    ∃ a v, w = te p a + verschiebung v := by
  obtain ⟨v, e⟩ := v_of (w - te p (w.coeff 0)) (by
    rw [← gh0, map_sub, gh0, gh0, te, teichmuller_coeff_zero, sub_self])
  exact ⟨_, v, (sub_eq_iff_eq_add'.mp e)⟩

lemma gh_te (a : R) (n : ℕ) : gh n (te p a) = a^(p.val^n) := ghostComponent_teichmuller ..

lemma gh_map (f : R →+* S) (n : ℕ) (w : W p R) : gh n (map f w) = f (gh n w) := by
  induction n generalizing w with
  | zero => rw [gh0, gh0]; rfl
  | succ n ih =>
    obtain ⟨a, v, rfl⟩ := write_te w
    dsimp only [gh, te] at *
    rw [map_add, map_add, map_add, map_add, map_teichmuller, map_verschiebung,
      ghostComponent_teichmuller, ghostComponent_teichmuller,
      ghostComponent_verschiebung, ghostComponent_verschiebung, ih,
      map_pow, map_mul, map_natCast]

lemma gh_mod (w : W p R) (n : ℕ) :
    (p : R) ∣ gh n w - gh 0 w ^ (p.val^n) := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨a, v, rfl⟩ := write_te w
    rw [map_add, map_add, gh_te, gh_te]
    dsimp only [gh]
    rw [ghostComponent_verschiebung, ghostComponent_zero_verschiebung, add_zero, pow_zero,
      pow_one, add_sub_cancel_left]
    exact dvd_mul_right ..

private lemma stream (X : Type) (a : X → R) (next : X → X) :
    ∃ w : X → W p R, ∀ x, w x = te p (a x) + verschiebung (w (next x)) := by
  let w : X → W p R := fun x => mk _ fun n => a (next^[n] x)
  refine ⟨w, fun x => ?_⟩
  ext n
  rw [coeff_add_of_disjoint]
  · cases n with
    | zero => rw [te, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]; rfl
    | succ n =>
      rw [te, teichmuller_coeff_pos _ _ _ (Nat.succ_pos n), zero_add, verschiebung_coeff_succ]
      rfl
  · rintro (_|n)
    · exact .inr (verschiebung_coeff_zero _)
    · exact .inl (teichmuller_coeff_pos _ _ _ (Nat.succ_pos n))

lemma unit_ghost (w : W p R) (hw : ∀ n, IsUnit (gh n w)) : IsUnit w := by
  let X := { w : W p R // ∀ n, IsUnit (gh n w) } × W p R
  have step (x : X) : ∃ (a : R) (z : X), z.1.val = WittVector.frobenius x.1.val ∧
      x.2 = te p a * x.1.val + verschiebung z.2 := by
    obtain ⟨a, ha⟩ := (x.1.property 0).dvd (a := gh 0 x.2)
    obtain ⟨v, e⟩ := v_of (x.2 - te p a * x.1.val) (by
      rw [← gh0, map_sub, map_mul, gh_te, pow_zero, pow_one, ha, mul_comm, sub_self])
    exact ⟨a, (⟨_, fun n => by
      dsimp only [gh]; rw [ghostComponent_frobenius]; exact x.1.property _⟩, v),
        rfl, sub_eq_iff_eq_add'.mp e⟩
  choose a next ef ev using step
  obtain ⟨b, hb⟩ := stream (p := p) _ a next
  let d (x : X) := x.2 - b x * x.1.val
  have recu (x) : d x = verschiebung (d (next x)) := by
    unfold d
    rw [ev x, hb x, add_mul, ef, add_sub_add_left_eq_sub, map_sub,
      verschiebung_mul_frobenius]
  have zero (x) (n) : (d x).coeff n = 0 := by
    induction n generalizing x with
    | zero => rw [recu, verschiebung_coeff_zero]
    | succ n ih => rw [recu, verschiebung_coeff_succ]; exact ih _
  let u : X := (⟨w, hw⟩, 1)
  have h : d u = 0 := WittVector.ext fun n => by simp [zero]
  exact isUnit_iff_exists_inv.mpr ⟨b u, (mul_comm _ _).trans (sub_eq_zero.mp h).symm⟩

lemma unit_of_coeff (hp : (p : R) ∈ (⊥ : Ideal R).jacobson) {w : W p R}
    (hw : IsUnit (gh 0 w)) : IsUnit w := by
  refine unit_ghost _ fun n => ?_
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (hw.pow (p.val^n))
  have hj := Ideal.mem_jacobson_bot.mp
    ((⊥ : Ideal R).jacobson.mem_of_dvd (gh_mod w n) hp) a
  rw [sub_mul, ha, sub_add_cancel] at hj
  exact isUnit_of_mul_isUnit_left hj

lemma pow_gain {x y : R} (h : (p : R) ∣ x - y) (n : ℕ) :
    (p : R)^(n+1) ∣ x^(p.val^n) - y^(p.val^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ p.val, pow_mul, pow_mul]
    rw [← sub_add_cancel (x^(p.val^n)) (y^(p.val^n))]
    apply p.2.dvd_add_pow_sub_pow_of_dvd
    · have le : n+1+1 ≤ (n+1)*p.val := le_trans (by omega) (Nat.mul_le_mul_left _ p.2.two_le)
      refine (pow_dvd_pow _ le).trans ?_
      rw [pow_mul]; exact pow_dvd_pow_of_dvd ih _
    · rw [pow_succ']
      exact mul_dvd_mul_left _ ih

private lemma ghosts (hp : IsRegular (p : R)) (F : R →+* R)
    (hF : ∀ x, (p : R) ∣ F x - x^p.val) (c : ℕ → R)
    (hc : ∀ n, (p : R)^(n+1) ∣ F (c n) - c (n+1)) :
    ∃ w : W p R, ∀ n, gh n w = c n := by
  let X := { d : ℕ → R // ∀ n, (p : R)^(n+1) ∣ F (d n) - d (n+1) }
  have step (z : X) : ∃ y : X, ∀ n, z.val 0 ^ (p.val^(n+1)) + p * y.val n = z.val (n+1) := by
    let d := fun n => z.val n - z.val 0 ^ (p.val^n)
    have h (n) : (p : R)^(n+1) ∣ F (d n) - d (n+1) := by
      unfold d
      rw [map_sub, map_pow, pow_succ' p.val, pow_mul, sub_sub_sub_comm]
      exact dvd_sub (z.property n) (pow_gain (hF _) n)
    have h0 (n) : (p : R) ∣ d n := by
      induction n with
      | zero => simp [d]
      | succ n ih =>
        have h' := map_dvd F ih
        rw [map_natCast] at h'
        rw [← sub_sub_cancel (F (d n)) (d (n+1))]
        exact dvd_sub h' ((dvd_pow_self _ n.succ_ne_zero).trans (h n))
    choose t et using h0
    refine ⟨⟨fun n => t (n+1), ?_⟩, ?_⟩
    · intro n
      have := h (n+1)
      rw [et (n+1), et (n+1+1), map_mul, map_natCast, ← mul_sub, pow_succ',
        Common.Hodge.regular_cancel hp] at this
      exact this
    · intro n
      dsimp only
      rw [← et, add_comm, sub_add_cancel]
  choose s hs using step
  obtain ⟨w, hw⟩ := stream (p := p) _ (fun z => z.val 0) s
  suffices ∀ n z, gh n (w z) = z.val n from ⟨w ⟨c, hc⟩, fun n => this n _⟩
  intro n
  induction n with
  | zero =>
    intro z
    rw [hw, map_add, gh_te, pow_zero, pow_one, gh, ghostComponent_zero_verschiebung, add_zero]
  | succ n ih =>
    intro z
    rw [hw, map_add, gh_te, gh, ghostComponent_verschiebung]
    rw [← gh, ih, hs]

/-- Witt lift attached to Frobenius lift. -/
lemma ghost_lift (hp : IsRegular (p : R)) (F : R →+* R)
    (hF : ∀ x, (p : R) ∣ F x - x^p.val) :
    ∃ f : R →+* W p R, ∀ x n, gh n (f x) = (F ^ n) x := by
  choose g hg using fun x => ghosts hp F hF (fun n => (F ^ n) x) (fun n => by
    rw [pow_succ' F, show (F * F ^ n) x = F ((F ^ n) x) from rfl, sub_self]
    exact dvd_zero _)
  exact ⟨{
    toFun := g
    map_one' := gh_ext hp fun n => by rw [hg, map_one, map_one]
    map_mul' := fun x y => gh_ext hp fun n => by rw [map_mul, hg, hg, hg, map_mul]
    map_zero' := gh_ext hp fun n => by rw [hg, map_zero, map_zero]
    map_add' := fun x y => gh_ext hp fun n => by rw [map_add, hg, hg, hg, map_add] }, hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag
