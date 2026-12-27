module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Rim


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.P3 Common.Hodge Function Filter

variable (p : Nat.Primes) {R S : Type} [CommRing R] [CommRing S]

namespace Rainbow

abbrev inc : R →+* InvertP p R := algebraMap _ _

abbrev A : Subring (InvertP p R) := (inc p).range

def power (x : InvertP p R) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, p^d * x^n ∈ A p

lemma power_of_ring {x : InvertP p R} (hx : x ∈ A p) : power p x :=
  ⟨0, fun n => by rw [pow_zero, one_mul]; exact (A p).pow_mem hx n⟩

def pb : Subring (InvertP p R) where
  carrier := {x | power p x}
  one_mem' := power_of_ring p (A p).one_mem
  zero_mem' := power_of_ring p (A p).zero_mem
  mul_mem' := by
    rintro x y ⟨d, h⟩ ⟨e, k⟩
    refine ⟨d+e, fun n => ?_⟩
    rw [pow_add, mul_pow, mul_mul_mul_comm]
    exact (A p).mul_mem (h n) (k n)
  neg_mem' := by
    rintro x ⟨d, h⟩
    refine ⟨d, fun n => ?_⟩
    rw [← mul_neg_one x, mul_pow, ← mul_assoc]
    exact (A p).mul_mem (h n) ((A p).pow_mem ((A p).neg_mem (A p).one_mem) n)
  add_mem' := by
    rintro x y ⟨d, h⟩ ⟨e, k⟩
    refine ⟨d+e, fun n => ?_⟩
    rw [pow_add, add_pow, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, mul_mul_mul_comm]
    exact (A p).mul_mem ((A p).mul_mem (h _) (k _)) (natCast_mem (A p) _)

lemma base : A p ≤ (pb p : Subring (InvertP p R)) := fun _ => power_of_ring p

lemma inc_mem (x : R) : inc p x ∈ pb p := base p ⟨_, rfl⟩

lemma idem_mem {e : InvertP p R} (he : IsIdempotentElem e) : e ∈ pb p := by
  obtain ⟨d, r, h⟩ := InvertP.clear p e
  refine ⟨d, ?_⟩
  rintro (_ | n)
  · rw [pow_zero, mul_one]
    exact (A p).pow_mem (natCast_mem (A p) _) _
  rw [he.pow_succ_eq, h]
  exact ⟨_, rfl⟩

/-- A ring between R and a fixed p-power multiple of R is complete. -/
lemma complete [IsAdicComplete (pIdeal p R) R] (f : R →+* S) (inj : Injective f)
    (reg : IsRegular (p : S)) (d : ℕ) (clear : ∀ a, (p:S)^d * a ∈ f.range) :
    IsAdicComplete (pIdeal p S) S := by
  refine @IsAdicComplete.mk _ _ _ _ _ _ ?_ ?_
  · rw [pIdeal, isHausdorff_span_iff]
    intro x hx
    obtain ⟨x, ex⟩ := clear x
    apply (reg.pow d).left
    dsimp only
    rw [mul_zero, ← ex, show x = 0 from adic_zero (p:R) ?_, map_zero]
    intro n
    obtain ⟨a, ea⟩ := hx n
    obtain ⟨b, eb⟩ := clear a
    exact ⟨b, inj (by rw [ex, ea, map_mul, map_pow, map_natCast, eb, mul_left_comm])⟩
  rw [pIdeal, isPrecomplete_span_iff]
  intro u hu
  have close n d' : (p : S)^n ∣ u (n+d') - u n := by
    induction d' with
    | zero => simp
    | succ d ih =>
      rw [← sub_add_sub_cancel _ (u (n+d))]
      exact dvd_add ((pow_dvd_pow _ (Nat.le_add_right ..)).trans (hu (n+d))) ih
  have tail n : u (n+d) - u d ∈ f.range := by
    rw [add_comm]
    obtain ⟨a, e⟩ := close d n
    rw [e]; exact clear a
  choose v ev using tail
  obtain ⟨b, hb⟩ := adic_limit (p:R) v fun n => by
    obtain ⟨a, e⟩ := hu (n+d)
    obtain ⟨w, ew⟩ := clear a
    exact ⟨w, inj (by rw [map_sub, ev, ev, sub_sub_sub_cancel_right,
      add_right_comm n 1, e, pow_add, mul_assoc, map_mul, map_pow, map_natCast, ew])⟩
  refine ⟨f b + u d, fun n => ?_⟩
  rw [← sub_add_sub_cancel _ (u (n+d)), ← sub_sub_eq_add_sub, ← ev, ← map_sub]
  exact dvd_add (map_dvd_p p f (hb n)) (close _ _)

/-- Work in a bounded complete lattice containing one given powerbounded element. -/
lemma adjoin [IsAdicComplete (pIdeal p R) R] (reg : IsRegular (p:R))
    {x : InvertP p R} (hx : x ∈ pb p) :
    ∃ (B : Subring (InvertP p R)), A p ≤ B ∧ x ∈ B ∧
      IsAdicComplete (pIdeal p B) B ∧
      ∃ d : ℕ, ∀ b : B, (p : InvertP p R)^d * b ∈ A p := by
  obtain ⟨d, hd⟩ := hx
  let B := (Polynomial.eval₂RingHom (inc p) x).range
  have le : A p ≤ B := by
    rintro _ ⟨r, rfl⟩
    exact ⟨Polynomial.C r, Polynomial.eval₂_C ..⟩
  have clear (b : B) : (p : InvertP p R)^d * b ∈ A p := by
    obtain ⟨P, e⟩ := b.property
    rw [← e]
    exact pole_eval (inc p) _ x hd P
  refine ⟨B, le, ⟨Polynomial.X, Polynomial.eval₂_X ..⟩, ?_, d, clear⟩
  refine complete p ((inc p).codRestrict B (fun _ => le ⟨_, rfl⟩))
    (fun _ _ e => InvertP.injective p reg (Subtype.mk.inj e))
    (regular_pull B.subtype B.subtype_injective
      (by rw [map_natCast]; exact (InvertP.isUnit_p ..).isRegular)) d (fun b => ?_)
  obtain ⟨r, e⟩ := clear b
  exact ⟨r, Subtype.ext (by simpa using e)⟩

lemma geom [IsAdicComplete (pIdeal p R) R] (reg : IsRegular (p:R))
    {x : InvertP p R} (hx : x ∈ pb p) :
    IsUnit (p*x + 1) := by
  obtain ⟨B, _, hx, _, _⟩ := adjoin p reg hx
  have h := IsAdicComplete.le_jacobson_bot (pIdeal p B) (Ideal.mem_span_singleton_self _)
  simpa using (Ideal.mem_jacobson_bot.mp h ⟨x, hx⟩).map B.subtype

lemma powers [IsAdicComplete (pIdeal p R) R] (reg : IsRegular (p:R))
    {x : InvertP p R} (hx : x ∈ pb p) :
    ∃ n : ℕ, ∃ y : R, (p : R) ∣ y - 1 ∧ inc p y = (p*x+1)^((p:ℕ)^n) := by
  obtain ⟨B, _, hx, _, d, clear⟩ := adjoin p reg hx
  let a : B := ⟨x, hx⟩
  obtain ⟨b, e⟩ := dvd_sub_pow_of_dvd_sub
    (show (p:B) ∣ p*a+1 - 1 by simp) d
  obtain ⟨z, ez⟩ := clear b
  refine ⟨d, p*z+1, by simp, ?_⟩
  rw [map_add, map_mul, map_natCast, ez, map_one]
  rw [one_pow, sub_eq_iff_eq_add, pow_succ', mul_assoc] at e
  simpa [a] using congrArg B.subtype e.symm

/-! ## Working locally -/

variable (f : InvertP p R →+* S)

/-- Power bounded on some idempotent piece focusing above f. -/
def localize : Subring (InvertP p R) where
  carrier := {x | ∃ e, IsIdempotentElem e ∧ f e = 1 ∧ e*x ∈ pb p}
  zero_mem' := ⟨1, .one, map_one f, by simp⟩
  one_mem' := ⟨1, .one, map_one f, by simp⟩
  neg_mem' := by
    rintro x ⟨e, he, fe, h⟩
    exact ⟨e, he, fe, by rw [mul_neg]; exact neg_mem h⟩
  mul_mem' := by
    rintro x y ⟨e, he, fe, h⟩ ⟨g, hg, fg, k⟩
    exact ⟨_, he.mul hg, by rw [map_mul, fe, fg, mul_one],
      by rw [mul_mul_mul_comm]; exact mul_mem h k⟩
  add_mem' := by
    rintro x y ⟨e, he, fe, h⟩ ⟨g, hg, fg, k⟩
    refine ⟨_, he.mul hg, by rw [map_mul, fe, fg, mul_one], ?_⟩
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm e g x]
    exact add_mem (mul_mem (idem_mem p hg) h) (mul_mem (idem_mem p he) k)

lemma le_localize : pb p ≤ localize p f :=
  fun _ h => ⟨1, .one, map_one f, by rwa [one_mul]⟩

lemma geom_loc [IsAdicComplete (pIdeal p R) R] (reg : IsRegular (p:R))
    {x : InvertP p R} (hx : x ∈ localize p f) :
    IsUnit (p * f x + 1) := by
  obtain ⟨_, _, e, h⟩ := hx
  simpa [e] using (geom p reg h).map f

lemma mem_global {x : InvertP p R}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T]
      (f : InvertP p R →+* T), x ∈ localize p f) :
    x ∈ pb p := by
  by_contra hx
  let M : Submonoid (InvertP p R) := {
    carrier := {e | IsIdempotentElem e ∧ x - e*x ∈ pb p}
    one_mem' := ⟨.one, by simp⟩
    mul_mem' := by
      rintro e g ⟨he, h⟩ ⟨hg, k⟩
      exact ⟨he.mul hg, by simpa [mul_sub, mul_assoc] using add_mem h (mul_mem (idem_mem p he) k)⟩ }
  obtain ⟨P, hP, _, d⟩ := Ideal.exists_le_prime_disjoint ⊥ M
    (Set.disjoint_left.mpr fun e he h => hx (by
      simpa [show e = 0 from he] using h.2))
  obtain ⟨e, he, fe, h⟩ := h (algebraMap _ P.ResidueField)
  exact Set.disjoint_left.mp d (show 1-e ∈ (P : Set _) by
    change _ ∈ P
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_one, fe, sub_self]) ⟨he.one_sub, by rwa [sub_mul, one_mul, sub_sub_cancel]⟩

/-- Power-bounded using any invertible denominator. -/
lemma pb_of_denom {x z : InvertP p R} (hu : IsUnit z) (h : ∀ n : ℕ, z*x^n ∈ A p) :
    x ∈ pb p := by
  obtain ⟨w, e⟩ := isUnit_iff_exists_inv'.mp hu
  obtain ⟨d, r, h'⟩ := InvertP.clear p w
  refine ⟨d, fun n => ?_⟩
  rw [← mul_one ((p : InvertP p R)^d), ← e, ← mul_assoc, h', mul_assoc]
  exact (A p).mul_mem ⟨_, rfl⟩ (h n)

end Rainbow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
