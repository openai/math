module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Echo

/-!
## An asymptotic leg probe

Pass from estimates modulo successive legs to the boundary.
Use sequences, killing those that, up to the chosen color, vanish
on the moving thick leg to arbitrary p-adic accuracy.

In the resulting rational quotient the two high-shifted maps
coincide up to Galois. It still faithfully detects constant
equations (even after spending some leg thickness) when the
desired output is read on the p-nilpotent boundary with that color.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {A : Type u} [CommRing A]

lemma Pair.remove {a b x c : A} (h : Pair a b)
    (hx : a * x ∈ Ideal.span {a * c, b}) : x ∈ Ideal.span {c, b} := by
  obtain ⟨d, e, hd⟩ := Ideal.mem_span_pair.mp hx
  have w : a * (x - d * c) = b * e := by rw [mul_sub, ← hd]; ring
  obtain ⟨r, er⟩ := h.symm.cancel ⟨_, w⟩
  exact Ideal.mem_span_pair.mpr ⟨d, r, by rw [sub_eq_iff_eq_add.mp er]; ring⟩

variable {p : ℕ} [Fact p.Prime] {T : Test p A}

namespace Test

abbrev spot (T : Test p A) (m : ℕ) := T.x (ξ p m)
abbrev fog (T : Test p A) (n k m : ℕ) := Ideal.span {(p : A) ^ n, T.spot m ^ k}

namespace Sound
variable (h : T.Sound)
include h

lemma spot_pair (m) : Pair (p : A) (T.spot m) := h.pair.depth h.sep (depth_ξ p _)

lemma unspot {k m n} {x : A} (hx : T.spot m ^ k * x ∈ T.fog n (k + 1) m) : x ∈ T.fog n 1 m := by
  unfold fog at *
  rw [Set.pair_comm, pow_succ] at hx
  rw [Set.pair_comm, pow_one]
  exact (((h.spot_pair m).pow_left n).symm.pow_left k).remove hx

lemma defog {k m n} {x : A} (hx : (p : A) * x ∈ T.fog (n + 1) k m) : x ∈ T.fog n k m := by
  unfold fog at hx
  rw [pow_succ'] at hx
  exact ((h.spot_pair m).pow_right k).remove hx

lemma constant {n l} {x : A} (hx : ∀ m ≥ l, x ∈ T.fog n 1 m) : (p : A) ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have d : (p : A) ∣ x := by
      refine h.pair.symm.dvd_of_approx h.bench.zClosed x fun k => ?_
      let m := max l k
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp (hx m (le_max_left ..))
      rw [pow_succ, pow_one, spot, ξ_nat, map_sub, map_pow, map_natCast] at e
      refine ⟨a * (p : A) ^ n - b, dvd_trans (pow_dvd_pow _ ((le_max_right l k).trans (Nat.lt_pow_self (Fact.out : p.Prime).two_le).le)) ?_⟩
      exact ⟨b, by rw [← e]; unfold Z; ring⟩
    obtain ⟨y, rfl⟩ := d
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (fun m le => h.defog (hx m le)))

variable (g : Gp p)

def loss (k : ℕ) : Ideal (ℕ → A) where
  carrier := {x|∀ n, ∃ a, T.Token g a ∧ ∃ l, ∀ m ≥ l, a * x m ∈ T.fog n k m}
  zero_mem' n := ⟨_, h.token_one g, 0, by simp⟩
  smul_mem' x _ hy n := by
    obtain ⟨a, t, l, e⟩ := hy n
    exact ⟨_, t, l, fun m le => by rw [smul_eq_mul, Pi.mul_apply, mul_left_comm]; exact Ideal.mul_mem_left _ _ (e m le)⟩
  add_mem' {x y} hx hy n := by
    obtain ⟨a, t, l, e⟩ := hx n
    obtain ⟨b, u, r, d⟩ := hy n
    refine ⟨_, h.token_mul t u, max l r, fun m le => ?_⟩
    rw [Pi.add_apply, mul_add, mul_assoc, mul_left_comm, mul_assoc]
    exact add_mem (Ideal.mul_mem_left _ _ (e m (max_le_iff.mp le).1))
      (Ideal.mul_mem_left _ _ (d m (max_le_iff.mp le).2))

variable {g} {k : ℕ}

lemma loss_remove_p {x : ℕ → A} (hx : (p : (ℕ → A)) * x ∈ h.loss g k) : x ∈ h.loss g k := by
  intro n
  obtain ⟨a, t, l, e⟩ := hx (n + 1)
  refine ⟨_, t, l, fun m le => h.defog ?_⟩
  rw [mul_left_comm]
  simpa using e m le

lemma loss_tail {x : ℕ → A} {l} (hx : ∀ m ≥ l, T.spot m ^ k ∣ x m) : x ∈ h.loss g k := by
  intro n
  refine ⟨_, h.token_one g, l, fun m le => ?_⟩
  obtain ⟨a, e⟩ := hx m le
  exact Ideal.mem_span_pair.mpr ⟨0, a, by rw [e]; ring⟩

variable (g k)

lemma loss_error (x : AinfC p) : (fun m : ℕ => T.error g (phi p m x)) ∈ h.loss g k := by
  intro n
  have hi m : T.cloud ^ (p ^ m * (2 * (n + k))) ≤ T.fog n k m := by
    apply le_trans _ (T.cloud_leg (m : ℤ) n k)
    rw [Int.toNat_natCast, ← mul_assoc, mul_two]
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) _))
  obtain ⟨a, t, e⟩ := h.deep g (H := n) (fun _ => Ideal.subset_span (by simp)) hi x
  exact ⟨_, t, 0, fun m _ => by simpa using e m 1⟩

variable {g k}

lemma loss_detect {B : Type*} [CommRing B] (hp : IsNilpotent (p : B)) {l : T.S →+* B} (hg : T.Color l g)
    {x : A} (hx : (fun m => T.spot m ^ k * x) ∈ h.loss g (k + 1)) :
    l (T.loc x) = 0 := by
  obtain ⟨n, en⟩ := hp
  obtain ⟨a, t, r, e⟩ := hx n
  have d : (p : A) ^ n ∣ a * x := by
    refine h.constant (l := r) fun m le => h.unspot (k := k) ?_
    rw [mul_left_comm]; exact e m le
  obtain ⟨L, t⟩ := hg.token a t
  have := map_dvd l (map_dvd T.loc d)
  rw [map_pow, map_pow, map_natCast, map_natCast, en, zero_dvd_iff, map_mul, map_mul, t] at this
  exact ((T.Z_unit.map l).pow L).mul_right_eq_zero.mp this

lemma loss_probe (g k) :
    ∃ (J : Type u) (_ : CommRing J), IsUnit (p : J) ∧
      ∃ l : (ℕ → A) →+* J, ∀ x, l x = 0 ↔ x ∈ h.loss g k := by
  let I := h.loss g k
  let R := (ℕ → A) ⧸ I
  let q := Ideal.Quotient.mk I
  have reg : IsRegular (p : R) := by
    refine reg_of_zero fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.loss_remove_p
      (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, map_natCast]; exact hx)))
  refine ⟨RatR p R, inferInstance, ?_, (valR p R).comp q, fun _ => ?_⟩
  · rw [← map_natCast (valR p R) p]; exact IsLocalization.Away.algebraMap_isUnit _
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (away_inj _ reg)]
    exact Ideal.Quotient.eq_zero_iff_mem
end Sound
end Test

abbrev longPhi (x : AinfC p →+* A) : AinfC p →+* (ℕ → A) := RingHom.pi fun m : ℕ => liftPhi x m

abbrev forever : A →+* (ℕ → A) := RingHom.pi fun _ => RingHom.id A

lemma long_xi (x : AinfC p →+* A) (m : ℕ) : longPhi x (ξ p 0) m = x (ξ p m) := lift_xi ..

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
