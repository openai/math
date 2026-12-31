module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Color
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Integer pulses and boundedness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Color

variable {R S : Type} [CommRing R] [CommRing S]
variable {M : ℕ}
open Label

/-- The pulse of an integer label, at modulus `M`. -/
def intOf (Q : Subring R) (M : ℕ) : Label R ℤ →+ Color Q (ZMod M) :=
  (of Q).comp (LocallyConstant.mapAddMonoidHom (Int.castAddHom (ZMod M)))

lemma intOf_apply (Q : Subring R) (M : ℕ) (t : Label R ℤ) :
    intOf Q M t = of Q (t.map (Int.cast : ℤ → ZMod M)) := rfl

variable {Q : Subring R}

/-- A bounded integer label detected by the sensor represents the pulse. -/
def Bounded (A : Subring R) (r : ℝ) (x : Color Q (ZMod M)) : Prop :=
  ∃ t : Label R ℤ, Meas A t ∧ (∀ p, |(t p : ℝ)| ≤ r) ∧ intOf Q M t = x

namespace Bounded

variable {A B : Subring R} {r s : ℝ} {x y : Color Q (ZMod M)}

lemma mem (h : Bounded A r x) : x ∈ part Q A (ZMod M) := by
  obtain ⟨_, h, _, rfl⟩ := h
  exact mem_part.mpr ⟨_, h.map Int.cast, rfl⟩

lemma mono (h : Bounded A r x) (hrs : r ≤ s) : Bounded A s x := by
  obtain ⟨_, h, hr, rfl⟩ := h
  exact ⟨_, h, fun p => (hr p).trans hrs, rfl⟩

lemma larger (h : Bounded A r x) (hAB : A ≤ B) : Bounded B r x := by
  obtain ⟨_, h, hr, rfl⟩ := h
  exact ⟨_, h.mono hAB, hr, rfl⟩

lemma zero (hr : 0 ≤ r) : Bounded A r (0 : Color Q (ZMod M)) :=
  ⟨0, meas_zero A, by simpa using (fun _ : PrimeSpectrum R => hr), map_zero _⟩

lemma add (h : Bounded A r x) (k : Bounded A s y) : Bounded A (r + s) (x + y) := by
  obtain ⟨t, h, hr, rfl⟩ := h
  obtain ⟨u, k, hs, rfl⟩ := k
  refine ⟨_, h.add k, fun p => ?_, map_add ..⟩
  change |((t p + u p : ℤ) : ℝ)| ≤ _
  rw [Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (hr _) (hs _))

lemma neg (h : Bounded A r x) : Bounded A r (-x) := by
  obtain ⟨t, h, hr, rfl⟩ := h
  refine ⟨_, h.neg, fun p => ?_, map_neg ..⟩
  change |((-t p : ℤ) : ℝ)| ≤ _
  rw [Int.cast_neg, abs_neg]
  exact hr p

lemma zsmul (h : Bounded A r x) (n : ℤ) : Bounded A (|(n : ℝ)| * r) (n • x) := by
  obtain ⟨t, h, hr, rfl⟩ := h
  refine ⟨n • t, h.map (n • ·), fun p => ?_, map_zsmul ..⟩
  change |((n • t p : ℤ) : ℝ)| ≤ _
  rw [smul_eq_mul, Int.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hr p) (abs_nonneg _)

variable {Q' B' : Subring S}

lemma move (h : Bounded A r x) (f : R →+* S) (hq : Q ≤ Q'.comap f)
    (hab : A ≤ B'.comap f) : Bounded B' r (move f hq x) := by
  obtain ⟨t, h, hr, rfl⟩ := h
  rw [intOf_apply, move_of, push_map]
  exact ⟨_, (meas_push f _).mpr (h.mono hab), fun _ => hr _, rfl⟩

lemma cover (h : x ∈ part Q A (ZMod M)) {n : ℕ} (hn : 0 < n) :
    ∃ y ∈ part Q A (ZMod M), Bounded A n (x - n • y) := by
  choose lift hlift using (ZMod.intCast_surjective (n := M))
  obtain ⟨t, ht, rfl⟩ := mem_part.mp h
  let u := t.map fun a => lift a % n
  let v := t.map fun a => lift a / n
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  refine ⟨intOf Q M v, mem_part.mpr ⟨_, (ht.map (fun a => lift a / n)).map Int.cast, rfl⟩,
    u, ht.map _, fun p => ?_, ?_⟩
  · have hp : |u p| ≤ (n : ℤ) := by
      rw [abs_of_nonneg (show 0 ≤ u p from Int.emod_nonneg _ hn'.ne')]
      exact (Int.emod_lt_of_pos _ hn').le
    exact_mod_cast hp
  rw [eq_sub_iff_add_eq, ← map_nsmul, ← map_add, intOf_apply]
  refine congrArg _ (LocallyConstant.ext fun p => ?_)
  change ((lift (t p) % n + n • (lift (t p) / n) : ℤ) : ZMod M) = t p
  rw [nsmul_eq_mul, Int.emod_add_mul_ediv, hlift]

lemma detect {n : ℕ} (h : Bounded A r (n • y)) (hd : n ∣ M) (hr : r + r < n) : n • y = 0 := by
  let f := ZMod.castHom hd (ZMod n)
  obtain ⟨t, _, ht, he⟩ := h
  obtain ⟨v, rfl⟩ := of_surjective Q y
  have hq : Meas Q (t.map (Int.cast : ℤ → ZMod n)) := by
    apply (of_eq_zero (Q := Q)).mp
    have he' := congrArg (map Q f.toAddMonoidHom) he
    rw [intOf_apply, map_nsmul, map_of, map_of, ← map_nsmul] at he'
    have ho : n • (v.map f.toAddMonoidHom) = 0 :=
      LocallyConstant.ext fun p => by
        change n • (f (v p)) = 0
        simp [nsmul_eq_mul]
    rw [ho, map_zero] at he'
    exact (congrArg (of Q) (LocallyConstant.ext fun p => (map_intCast f (t p)).symm)).trans he'
  let z := fun p => (t p : ZMod n)
  have hconst : Function.FactorsThrough t z := by
    intro p q hpq
    apply sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hpq.symm) ?_)
    have : |(t p : ℝ) - t q| < n := (abs_sub ..).trans_lt ((add_le_add (ht p) (ht q)).trans_lt hr)
    exact_mod_cast this
  let g : ZMod n → ℤ := Function.extend z t 0
  have ht' : (t.map (Int.cast : ℤ → ZMod n)).map g = t :=
    LocallyConstant.ext fun p => hconst.extend_apply 0 p
  rw [← he, intOf_apply, of_eq_zero]
  exact (show Meas Q t from ht' ▸ hq.map g).map _

end Bounded

lemma zm_killed (x : Color Q (ZMod M)) : M • x = 0 := by
  obtain ⟨v, rfl⟩ := of_surjective Q x
  have ho : M • v = 0 := LocallyConstant.ext fun p => by
    change M • v p = 0
    simp [nsmul_eq_mul]
  rw [← map_nsmul, ho, map_zero]

lemma Bounded.all {A : Subring R} {x : Color Q (ZMod M)} (h : x ∈ part Q A (ZMod M))
    [NeZero M] : Bounded A M x := by
  obtain ⟨y, _, hy⟩ := cover h (NeZero.pos M)
  rwa [zm_killed, sub_zero] at hy

end OAI.NumberTheory.Langlands.BlochKato.TP.Color
