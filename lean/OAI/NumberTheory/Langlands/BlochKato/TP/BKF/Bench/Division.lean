module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Bench.Disk

/-!
## Good divisors for an open bounded disk

A good divisor d gives an isomorphism modulo d on inverting p. 
We also keep track of the denominator cost of division. The key
example: if d divides Z ^ (n - 1) mod p, it is good with cost 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

namespace Bench

variable {p : ℕ} {R : Type*} [CommRing R]

structure Good (b : Bench p R) (n : ℕ) (d : R) (c : ℕ) : Prop where
  regular : IsRegular (b.i n d)
  contract {r} : b.i n d ∣ b.i n r → d ∣ r
  cost {x} : b.i n d * x ∈ b.ball n → (p : b.B n) ^ c * x ∈ b.ball n
  lift {x} : x ∈ b.ball n → ∃ r, ∃ y ∈ b.ball n,
    (p : b.B n) ^ c * x = b.i n r + b.i n d * y

namespace Good
variable {b : Bench p R} {n : ℕ} {d f : R} {c k : ℕ}

lemma mul (h : b.Good n d c) (g : b.Good n f k) : b.Good n (d * f) (c + k) := by
  constructor
  · rw [map_mul];exact h.regular.mul g.regular
  · intro r e
    rw [map_mul] at e
    obtain ⟨s, rfl⟩ := h.contract ((dvd_mul_right _ _).trans e)
    rw [map_mul] at e
    exact mul_dvd_mul_left _ (g.contract (dvd_cancel h.regular e))
  · intro x e
    rw [map_mul, mul_assoc] at e
    have := h.cost e
    rw [mul_left_comm] at this
    rw [add_comm, pow_add, mul_assoc]; exact g.cost this
  · intro x hx
    obtain ⟨r, y, hy, e⟩ := h.lift hx
    obtain ⟨s, z, hz, e'⟩ := g.lift hy
    refine ⟨p ^ k * r + d * s, z, hz, ?_⟩
    rw [add_comm c, pow_add, mul_assoc, e, mul_add, mul_left_comm _ _ y, e',
      map_add, map_mul, map_mul, map_pow, map_natCast, map_mul]
    ring

lemma of_dvd (h : b.Good n d c) (le : f ∣ d) : b.Good n f c := by
  obtain ⟨a, rfl⟩ := le
  constructor
  · exact reg_of_dvd h.regular (map_dvd _ (dvd_mul_right _ _))
  · intro r e
    obtain ⟨s, hs⟩ := h.contract (r := r * a) (by rw [map_mul, map_mul];exact mul_dvd_mul_right e _)
    rw [mul_right_comm] at hs
    refine ⟨s, b.i_inj n ?_⟩
    have reg := reg_of_dvd h.regular (map_dvd _ (dvd_mul_left _ _))
    exact reg.right (by dsimp; rw [← map_mul, ← map_mul, hs])
  · intro x e
    apply h.cost
    rw [mul_comm f, map_mul, mul_assoc]
    exact mul_mem (b.i_ball _ _) e
  · intro x e
    obtain ⟨r, y, hy, d⟩ := h.lift e
    rw [map_mul, mul_assoc] at d
    exact ⟨r, _, mul_mem (b.i_ball _ _) hy, d⟩

lemma one : b.Good n 1 0 where
  regular := by rw [map_one]; exact isUnit_one.isRegular
  contract _ := one_dvd _
  cost h := by simpa using h
  lift {x} h := ⟨0, x, h, by simp⟩

lemma pow (h : b.Good n d c) (m : ℕ) : b.Good n (d ^ m) (m * c) := by
  induction m with
  | zero => simpa using (one (b := b) (n := n))
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

lemma reflect (h : b.Good n d c) {x} (hd : b.i n d ∣ b.iQ n x) :
    b.loc d ∣ x := by
  obtain ⟨k, r, e⟩ := IsLocalization.Away.surj (p : R) x
  have : d ∣ r := h.contract (by rw [← b.iQ_loc n r, ← e, map_mul];exact dvd_mul_of_dvd_left hd _)
  obtain ⟨u, hu⟩ := (b.loc_punit.pow k).exists_right_inv
  rw [← mul_one x, ← hu, ← mul_assoc, e]
  exact dvd_mul_of_dvd_left (map_dvd _ this) _

lemma approximate (h : b.Good n d c) (x) : ∃ q, b.i n d ∣ x - b.iQ n q := by
  obtain ⟨k, hk⟩ := b.clear x
  obtain ⟨r, y, -, e⟩ := h.lift hk
  obtain ⟨u, hu⟩ := (b.loc_punit.pow (c + k)).exists_left_inv
  have eu := congrArg (b.iQ n) hu
  rw [map_mul, map_one, map_pow, b.iQ_loc, map_natCast, pow_add] at eu
  refine ⟨u * b.loc r, ?_⟩
  rw [map_mul, b.iQ_loc, ← one_mul x, ← eu, mul_assoc, mul_assoc, e, mul_add, add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

end Good

section Shift
variable (b : Bench p R) {n : ℕ} (hn : 0 < n) {s : R} (hs : b.z ∣ s)

private lemma chain (x : b.D n) :
    ∃ (y : ℕ → b.D n) (c : ℕ → R), y 0 = x ∧
    ∀ i, y i = b.inD n (c i) + b.T n * y (i + 1) := by
  choose h t e using (b.headD (n := n))
  let y : ℕ → b.D n := Nat.rec x (fun _ => t)
  exact ⟨y, fun i => h (y i), rfl, fun i => e _⟩

include hn hs

private lemma shift_surj (x : b.D n) :
    ∃ r w, x = b.inD n r + (b.T n - b.inD n s) * w := by
  have d := (b.zClosedD hn).dvd (map_dvd _ hs)
  obtain ⟨y, c, rfl, e⟩ := b.chain x
  obtain ⟨r, hr⟩ := (b.zClosed.dvd hs).solve c
  obtain ⟨w, hw⟩ := d.solve fun i => y (i + 1)
  refine ⟨r 0, w 0, d.sep.unique y
    (fun i => b.inD n (r i) + (b.T n - b.inD n s) * w i) (fun i => ?_) 0⟩
  rw [e i, hr i, hw i, map_add, map_mul]
  ring

private lemma shift_inj {r y} (e : (b.T n - b.inD n s) * y = b.inD n r) :
    b.z ^ n - p * s ∣ r := by
  obtain ⟨u, c, rfl, eu⟩ := b.chain y
  let atImg i := ∃ r, (b.T n - b.inD n s) * u i = b.inD n r
  have step i (hi : atImg i) : ∃ k, u i - b.inD n s * u (i + 1) = p * b.inD n k := by
    obtain ⟨v, hv⟩ := hi
    have he : b.T n * (u i - b.inD n s * u (i + 1)) = b.inD n (v + s * c i) := by
      rw [map_add, map_mul, ← hv, eu i]
      ring
    obtain ⟨k, hk⟩ := b.t_dvd.mp (show b.T n ∣ b.inD n (v + s * c i) from ⟨_, he.symm⟩)
    refine ⟨k, b.pairD.snd.left ?_⟩
    dsimp
    rw [he, hk, map_mul, ← b.ptD, mul_comm (p : b.D n) (b.T n), mul_assoc]
  have hi i : atImg i := by
    induction i with
    | zero => exact ⟨r, e⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := step i ih
      exact ⟨p * k - c i, by rw [map_sub, map_mul, map_natCast, ← hk, eu i];ring⟩
  choose k hk using (fun i => step i (hi i))
  obtain ⟨r', hr⟩ := (b.zClosed.dvd hs).solve k
  have eq : u 0 = p * b.inD n (r' 0) :=
    ((b.zClosedD hn).dvd (map_dvd _ hs)).sep.unique
      u (fun i => p * b.inD n (r' i)) (fun i => by rw [hk i, hr i, map_add, map_mul];ring) _
  have inj : Function.Injective (b.inD n) := fun _ _ h => b.i_inj n (congrArg (b.j n) h)
  exact ⟨r' 0, inj (by
    rw [← e, eq, map_mul, map_sub, map_mul, map_natCast, ← b.ptD]
    ring)⟩

private lemma shift_pair : Pair (p : b.D n) (b.T n - b.inD n s) := by
  obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow (b.T n) (b.inD n s) n
  have d : (p : b.D n) ∣ (b.inD n s) ^ n := by
    rw [← map_pow]
    apply dvd_trans _ (map_dvd _ (pow_dvd_pow_of_dvd hs n))
    rw [← b.ptD]
    exact dvd_mul_right ..
  obtain ⟨v, hv⟩ := d
  apply (b.pairD.pow_right n).of_mod (b.pClosedD hn).sep u v
  rw [← hu, ← hv, sub_add_cancel]

omit hn hs in
lemma cancel_ball {u : b.D n} (h : Pair (p : b.D n) u) {x : b.B n}
    (hx : b.j n u * x ∈ b.ball n) : x ∈ b.ball n := by
  obtain ⟨w, hw⟩ := b.ball_lift hx
  obtain ⟨k, hk⟩ := b.clear x
  obtain ⟨a, ha⟩ := b.ball_lift hk
  obtain ⟨v, e⟩ : (p : b.D n) ^ k ∣ a :=
    (h.pow_left k).cancel ⟨w, b.j_inj _ (by
      rw [map_mul, map_mul, map_pow, map_natCast, ha, hw, mul_left_comm])⟩
  rw [e, map_mul, map_pow, map_natCast] at ha
  rw [← ((b.unit_p n).pow k).mul_left_cancel ha]
  exact b.j_ball _ _

omit hn hs in
lemma j_regular {u : b.D n} (h : IsRegular u) : IsRegular (b.j n u) := by
  apply reg_of_zero
  intro x hx
  obtain ⟨k, hk⟩ := b.clear x
  obtain ⟨a, ha⟩ := b.ball_lift hk
  have : a=0 := h.left (b.j_inj _ (by dsimp;rw [mul_zero, map_mul, map_zero, ha,
    mul_left_comm, hx, mul_zero]))
  exact ((b.unit_p n).pow k).mul_left_cancel (by rw [← ha, this, map_zero, mul_zero])

lemma good_shift : b.Good n (b.z ^ n - p * s) 1 := by
  let h := b.T n - b.inD n s
  have pair : Pair (p : b.D n) h := b.shift_pair hn hs
  have eq : b.i n (b.z ^ n - p * s) = b.j n h * p := by
    have : b.inD n (b.z ^ n - p * s) = h * p := by
      rw [map_sub, map_mul, map_natCast, ← b.ptD]
      dsimp [h]; ring
    rw [i, RingHom.comp_apply, this, map_mul, map_natCast]
  constructor
  · rw [eq]
    exact (b.j_regular pair.snd).mul (b.unit_p _).isRegular
  · rintro r ⟨w, e⟩
    rw [eq, mul_assoc] at e
    obtain ⟨u, hu⟩ := b.ball_lift (b.cancel_ball pair (e ▸ b.i_ball n r :
      b.j n h * (p * w) ∈ b.ball n))
    apply b.shift_inj hn hs (y := u)
    apply b.j_inj
    rw [map_mul, hu]
    exact e.symm
  · intro x hx
    rw [eq, mul_assoc] at hx
    rw [pow_one]; exact b.cancel_ball pair hx
  · intro x hx
    obtain ⟨y, rfl⟩ := b.ball_lift hx
    obtain ⟨r, w, e⟩ := b.shift_surj hn hs y
    refine ⟨p * r, b.j n w, b.j_ball _ _, ?_⟩
    rw [e, map_add, map_mul, pow_one, map_mul, map_natCast, eq]
    change _ * (b.i n r + b.j n h * _) = _
    ring

end Shift

lemma good (b : Bench p R) {d u v : R} {n : ℕ} (hn : 0 < n)
    (e : b.z ^ (n - 1)=d * u + p * v) : b.Good n d 1 :=
  (b.good_shift hn (dvd_mul_right _ v)).of_dvd ⟨b.z * u, by
    nth_rw 1 [← Nat.sub_add_cancel hn]
    rw [pow_succ, e]
    ring⟩

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
