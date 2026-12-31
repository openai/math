module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Touch

/-!
## Extending maps on a p-dense subring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {R : Type*} {S : Type*} {T : Type*} [CommRing R] [CommRing S] [CommRing T]

lemma Touch.complete {f : R →+* S} {d : R}
    (h : Touch f d) (reg : IsRegular (f d))
    (g : R →+* T) (hc : Closed (g d)) :
    ∃ k : S →+* T, ∀ r, k (f r) = g r := by
  let q (n : ℕ) := red (g d ^ n)
  choose m me using fun n => (h.pow reg n).lift ((q n).comp g)
    (by rw [RingHom.comp_apply, map_pow]; exact red_zero _)
  have eq (x : S) : ∃ y, ∀ n, q n y = m n x := by
    choose a ha using fun n => (h.pow reg n).approx x
    obtain ⟨y, hy⟩ := hc.lim (fun n => g (a n)) (fun n => by
      rw [← map_pow, ← map_sub]
      refine map_dvd _ ((h.pow reg n).reflect ?_)
      have : f (d ^ n) ∣ x - f (a (n + 1)) :=
        (map_dvd _ (pow_dvd_pow _ (Nat.le_succ n))).trans (ha _)
      rw [map_sub]
      simpa using dvd_sub (ha n) this)
    refine ⟨y, fun n => ?_⟩
    have eu := map_dvd (m n) (ha n)
    rw [me, RingHom.comp_apply, map_pow, show q n (g d ^ n) = 0 from red_zero _,
        map_sub, me, RingHom.comp_apply, zero_dvd_iff, sub_eq_zero] at eu
    rw [eu]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hy n))
  choose k hk using eq
  have sep {x y} (h : ∀ n, q n x = q n y) : x = y :=
    sub_eq_zero.mp (hc.sep _ fun n =>
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h n)))
  let l : S →+* T := {
    toFun := k
    map_zero' := sep fun n => by rw [hk, map_zero, map_zero]
    map_one' := sep fun n => by rw [hk, map_one, map_one]
    map_add' := fun _ _ => sep fun n => by rw [hk, map_add, map_add, hk, hk]
    map_mul' := fun _ _ => sep fun n => by rw [hk, map_mul, map_mul, hk, hk]
  }
  exact ⟨l, fun r => sep fun n => (hk _ _).trans (me _ _)⟩

lemma extend_subring {p : ℕ} (a : Subring R) (hp : IsUnit (p:R))
    (clear : ∀ x, ∃ n : ℕ, (p:R) ^ n * x ∈ a)
    (f : a →+* S) (hp' : IsUnit (p:S)) :
    ∃ g : R →+* S, ∀ x:a, g x = f x := by
  let := a.subtype.toAlgebra
  have : IsLocalization.Away (p:a) R := by
    apply IsLocalization.Away.mk
    · rwa [map_natCast]
    · intro x
      obtain ⟨n, hn⟩ := clear x
      exact ⟨n, ⟨_, hn⟩, by rw [map_natCast, mul_comm];rfl⟩
    · exact fun _ _ h => ⟨0, congrArg (_ * ·) (Subtype.ext h)⟩
  exact ⟨IsLocalization.Away.lift (p:a) (g := f) (by rwa [map_natCast]),
    fun _ => IsLocalization.Away.lift_eq ..⟩

lemma Bench.extend_disk {p : ℕ} (b : Bench p R) {n} (hn : 0 < n)
    (f : S →+* T) (g : S →+* b.B n) (a : Subring T)
    (hp : IsUnit (p:S))
    (clear : ∀ x, ∃ k : ℕ, (p:T) ^ k * x ∈ a)
    (approx : ∀ x, ∃ y z, z ∈ a ∧ x - f y = (p:T) * z)
    (bound : ∀ x, f x ∈ a → g x ∈ b.ball n) :
    ∃ k : T →+* b.B n, ∀ x, k (f x) = g x := by
  have ht : IsUnit (p:T) := by simpa using hp.map f
  let c := a.comap f
  let i : c →+* a := (f.comp c.subtype).codRestrict _ fun x => x.property
  have touch : Touch i (p:c) := by
    constructor
    · intro x
      obtain ⟨y, z, hz, e⟩ := approx x
      have : f y ∈ a := by
        rw [← sub_sub_cancel (x:T) (f y), e]
        exact sub_mem x.property (mul_mem (natCast_mem ..) hz)
      exact ⟨⟨y, this⟩, ⟨z, hz⟩, by rw [map_natCast]; exact Subtype.ext e⟩
    · rintro y ⟨z, hz⟩
      obtain ⟨x, hx⟩ : (p:S) ∣ (y:S) := hp.dvd
      rw [map_natCast] at hz
      have : f x = z := ht.mul_left_cancel (by
        have h := congrArg a.subtype hz
        rw [map_mul, map_natCast] at h
        change f y = _ at h
        rwa [hx, map_mul, map_natCast] at h)
      exact ⟨⟨x, show f x ∈ a from this.symm ▸ z.property⟩, Subtype.ext hx⟩
  have reg : IsRegular (i (p:c)) := by
    rw [map_natCast]
    refine reg_of_zero fun x h => Subtype.ext (ht.mul_right_eq_zero.mp ?_)
    simpa using congrArg a.subtype h
  let v : c →+* b.D n :=
    ((b.expn n).comp (g.comp c.subtype)).codRestrict _ fun x => bound _ x.property
  obtain ⟨w, hw⟩ := touch.complete reg v (by rw [map_natCast]; exact b.pClosedD hn)
  obtain ⟨k, hk⟩ := extend_subring a ht clear ((b.j n).comp w) (b.unit_p _)
  refine ⟨k, fun x => ?_⟩
  obtain ⟨m, hm⟩ := clear (f x)
  let y : c := ⟨p ^ m * x, show f _∈a from by rwa [map_mul, map_pow, map_natCast]⟩
  have hy := hk (i y)
  rw [RingHom.comp_apply, hw] at hy
  change k (f (p ^ m * x)) = g (p ^ m * x) at hy
  simp only [map_mul, map_pow, map_natCast] at hy
  exact ((b.unit_p n).pow m).mul_left_cancel hy

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
