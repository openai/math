module

public import OAI.NumberTheory.Langlands.OpenNumberField
public import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.BlochKato.GCC.Absolute

/-!
Imaginary halves and their supply.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

/-- Imaginary root at a positive integer. -/
structure Sable (q : ℕ) (F : Type) [Field F] where
  root : F
  sq : root ^ 2 = -(q : F)

namespace Sable

variable {F K : Type} [Field F] [Field K] {q : ℕ}

def map (x : Sable q F) (f : F →+* K) : Sable q K where
  root := f x.root
  sq := by rw [← map_pow, x.sq, map_neg, map_natCast]

instance [IsAlgClosed F] : Nonempty (Sable q F) := by
  obtain ⟨x, h⟩ := IsAlgClosed.exists_pow_nat_eq (-(q : F)) (by decide : 0 < 2)
  exact ⟨⟨_, h⟩⟩

def Pos (x : Sable q F) (y : Sable q K) (τ : F →+* K) : Prop := τ x.root = y.root

lemma not_real (x : Sable q ℂ) (h : 0 < q) : star x.root ≠ x.root := by
  intro e
  have t : (↑x.root.re : ℂ) ^ 2 = -(q : ℂ) := by rw [Complex.conj_eq_iff_re.mp e]; exact x.sq
  have r : x.root.re ^ 2 = -(q : ℝ) := by exact_mod_cast t
  exact not_lt_of_ge (sq_nonneg x.root.re) (by rw [r]; exact neg_neg_of_pos (by positivity))

lemma either (x y : Sable q F) : x.root = y.root ∨ x.root = -y.root :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (x.sq.trans y.sq.symm)

lemma opposite (x : Sable q F) (y : Sable q K) (h : 0 < q)
    (ι : K →+* ℂ) {τ υ : F →+* K}
    (e : ∀ z, ι (υ z) = star (ι (τ z))) :
    x.Pos y υ ↔ ¬x.Pos y τ := by
  have hn : υ x.root ≠ τ x.root := fun he =>
    (x.map (ι.comp τ)).not_real h ((e _).symm.trans (congrArg ι he))
  constructor
  · exact fun hv ht => hn (hv.trans ht.symm)
  · intro n
    rcases (x.map υ).either y with v | v
    · exact v
    · exact (hn (v.trans (((x.map τ).either y).resolve_left n).symm)).elim

def field (x : Sable q (AlgClosure F)) : Subgroup (AbsGal F) :=
  MulAction.stabilizer _ x.root

lemma isOpen (x : Sable q (AlgClosure F)) : IsOpen (x.field : Set (AbsGal F)) :=
  stabilizer_isOpen_of_isIntegral _

lemma below [NumberField K] (x : Sable q (AlgClosure F))
    (e : ClosureHom F K) (h : e.range ≤ x.field) :
    ∃ y : Sable q K, e.bar x.root = algebraMap K _ y.root := by
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := K) (e.bar x.root)).mpr
    (fun σ => by rw [← e.bar_galMap];
                 rw [show e.galMap σ x.root = x.root from h ⟨_, rfl⟩])
  change algebraMap K _ y = _ at hy
  refine ⟨⟨y, ?_⟩, hy.symm⟩
  apply (algebraMap K (AlgClosure K)).injective
  rw [map_pow, hy, ← map_pow, x.sq, map_neg, map_neg, map_natCast, map_natCast]

lemma exists_extension (F : Type) [Field F] [NumberField F] (q : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : ClosureHom F K), Nonempty (Sable q K) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sable q (AlgClosure F)))
  obtain ⟨K, _, _, e, h⟩ := exists_range x.field x.isOpen
  obtain ⟨y, -⟩ := x.below e h.le
  exact ⟨K, _, inferInstance, e, ⟨y⟩⟩

lemma flip (x : Sable q (AlgClosure F)) {g : AbsGal F} (h : g ∉ x.field) :
    g x.root = -x.root :=
  ((x.map g.toAlgHom.toRingHom).either x).resolve_left h

lemma index_two (x : Sable q (AlgClosure ℚ)) (h : 0 < q) : x.field.index = 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ x.field := by
    by_contra! hAll
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := ℚ) x.root).mpr hAll
    change algebraMap ℚ _ y = x.root at hy
    have e : y ^ 2 = -(q : ℚ) := (algebraMap ℚ (AlgClosure ℚ)).injective
      (by rw [map_pow, hy, x.sq, map_neg, map_natCast])
    exact not_lt_of_ge (sq_nonneg y) (by rw [e]; exact neg_neg_of_pos (by positivity))
  refine Subgroup.index_eq_two_iff.mpr ⟨a, fun b => ?_⟩
  by_cases hb : b ∈ x.field
  · exact Or.inr ⟨hb, fun h => ha (x.field.mul_mem_cancel_left hb |>.mp h)⟩
  · refine Or.inl ⟨?_, hb⟩
    change b (a x.root) = x.root
    rw [x.flip ha, map_neg, x.flip hb, neg_neg]

lemma distinct {n : ℕ} (x : Sable q (AlgClosure ℚ)) (y : Sable n (AlgClosure ℚ))
    (h : x.field = y.field) (p : q.Prime) (m : n.Prime) : q = n := by
  obtain ⟨z, hz⟩ : ∃ z, algebraMap ℚ _ z = x.root * y.root := by
    apply (InfiniteGalois.mem_bot_iff_fixed (k := ℚ) _).mpr
    intro g
    rw [map_mul]
    by_cases b : g ∈ x.field
    · have b' : g ∈ y.field := h ▸ b
      exact congrArg₂ (· * ·) b b'
    · have b' : g ∉ y.field := h ▸ b
      rw [x.flip b, y.flip b', neg_mul_neg]
  obtain ⟨k, hk⟩ : IsSquare (q * n) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨z, (algebraMap ℚ (AlgClosure ℚ)).injective ?_⟩
    rw [← pow_two z, map_pow, hz, mul_pow, x.sq, y.sq, neg_mul_neg, map_natCast, Nat.cast_mul]
  have dk : q ∣ k := Or.elim (p.dvd_mul.mp (show q ∣ k * k from hk ▸ dvd_mul_right q n)) id id
  obtain ⟨a, rfl⟩ := dk
  have hn : n = q * (a * a) := Nat.eq_of_mul_eq_mul_left p.pos (by rw [hk]; ring)
  exact (Nat.prime_dvd_prime_iff_eq p m).mp ⟨_, hn⟩

lemma many {P : Set (Subgroup (AbsGal ℚ))}
    (h : ∀ n : ℕ, 0 < n → ∀ x : Sable n (AlgClosure ℚ), x.field ∈ P) : P.Infinite := by
  let x (p : Nat.Primes) : Sable p.val (AlgClosure ℚ) := Classical.ofNonempty
  refine (Set.infinite_range_of_injective (f := fun p => (x p).field) ?_).mono ?_
  · exact fun {p q} e => Subtype.ext (distinct _ _ e p.property q.property)
  · rintro _ ⟨p, rfl⟩; exact h _ p.property.pos _

end Sable
end OAI.NumberTheory.Langlands.BlochKato.GCC
