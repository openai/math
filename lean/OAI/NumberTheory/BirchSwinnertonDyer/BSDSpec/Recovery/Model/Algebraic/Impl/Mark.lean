module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Number
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-!
# Marking a prime ideal

Given a number field F in integral-basis coordinates and a prime number p,
use a list of stamps to mark some of 𝓞/p𝓞, and check (by scanning this finite
ring via representatives in a box) that these marks form a prime ideal.
This gives a place over p, hence an embedding into Q-bar
realizing it relative to our choice of prolongation (`IdealOK.sound`).
Conversely any embedding admits stamps realizing its place (`match_exists`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
open Module NumberField FP BSD

abbrev Stamps := List Element

def mark (p n : ℕ) (s : Stamps) (x : Element) : Prop :=
  ExIn s fun y => testLattice n (scale n (p : ℚ)⁻¹ (subV n x y))

def IdealOK (p n : ℕ) (t : Table) (s : Stamps) : Prop :=
  mark p n s [] ∧ ¬ mark p n s t.1 ∧
  AllIn (boxV n 1 p) fun x => AllIn (boxV n 1 p) fun y =>
    Imp (mark p n s x ∧ mark p n s y) (mark p n s (subV n x y)) ∧
    (mark p n s (mulV n t x y) ↔ mark p n s x ∨ mark p n s y)

section
variable {α : Type} [Code α]

@[fun_prop] theorem r_mark {p n : α → ℕ} {z : α → Stamps} {x : α → Element}
    (hp : R p) (hn : R n) (hz : R z) (hx : R x) : R (fun s => mark (p s) (n s) (z s) (x s)) := by
  unfold mark; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_IdealOK {p n : α → ℕ} {t : α → Table} {z : α → Stamps}
    (hp : R p) (hn : R n) (ht : R t) (hz : R z) : R (fun s => IdealOK (p s) (n s) (t s) (z s)) := by
  unfold IdealOK; with_reducible_and_instances fun_prop

end

variable {F : Type} [Field F] [NumberField F] {p n : ℕ}
  {b : Basis (Fin n) ℚ F} {t : Table} {s : Stamps}

/-- The meaning of a mark, in terms of divisibility in the integers
(we only use it at algebraic integers; no restrictions on the stamps). -/
def InMark (b : Basis (Fin n) ℚ F) (p : ℕ) (s : Stamps) (x : F) : Prop :=
  ∃ y ∈ s, IsIntegral ℤ ((x - decode b y) / p)

lemma mark_iff (hb : IntegralBasis b) (x) :
    mark p n s x ↔ InMark b p s (decode b x) := by
  simp only [mark, ExIn, testLattice_iff b, decode_scale, decode_subV, hb _, InMark]
  simp [Algebra.smul_def, div_eq_mul_inv, mul_comm]

def Near (p : ℕ) (x y : 𝓞 F) : Prop := (p : 𝓞 F) ∣ x - y

namespace Near
variable {x y u v : 𝓞 F}

omit [NumberField F] in
lemma sub (h : Near p x y) (g : Near p u v) : Near p (x - u) (y - v) := by
  unfold Near
  rw [sub_sub_sub_comm]
  exact dvd_sub h g

omit [NumberField F] in
lemma mul (h : Near p x y) (g : Near p u v) : Near p (x * u) (y * v) := by
  unfold Near
  rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

omit [NumberField F] in
lemma pow (h : Near p x y) (k : ℕ) : Near p (x ^ k) (y ^ k) :=
  dvd_trans h (sub_dvd_pow_sub_pow ..)

lemma gal (h : Near p x y) (σ : Gal(F/ℚ)) : Near p (σ • x) (σ • y) := by
  have g := map_dvd (MulSemiringAction.toRingHom _ _ σ) h
  rw [map_natCast, map_sub] at g
  exact g

lemma iff (hp : 0 < p) :
    Near p x y ↔ IsIntegral ℤ (((x : F) - y) / p) := by
  have hn : (p : F) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · rintro ⟨z, e⟩
    have : ((x : F) - y) / p = z := by
      rw [div_eq_iff hn, mul_comm]
      exact congrArg (fun w : 𝓞 F => (w : F)) e
    rw [this]; exact z.property
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ _ hn).symm

lemma move (h : Near p x y) (hp : 0 < p) : InMark b p s y → InMark b p s x := by
  rintro ⟨z, hz, hg⟩
  refine ⟨z, hz, ?_⟩
  rw [← sub_add_sub_cancel (x : F) y _, add_div]
  exact ((iff hp).mp h).add hg

lemma mark (h : Near p x y) (hp : 0 < p) : InMark b p s x ↔ InMark b p s y :=
  ⟨move (dvd_sub_comm.mp h) hp, move h hp⟩

omit [NumberField F] in
lemma prime (h : Near p x y) {I : Ideal (𝓞 F)} (hp : (p : 𝓞 F) ∈ I) :
    x ∈ I ↔ y ∈ I := by
  have : x - y ∈ I := I.mem_of_dvd h hp
  simpa using I.add_mem_iff_right this (b := y)

end Near

lemma box_int (hb : IntegralBasis b) (P : Element → Prop) :
    AllIn (boxV n 1 p) P ↔
      ∀ x : 𝓞 F, InBox b 1 p x → P (encode b x) := by
  rw [box_iff b zero_lt_one]
  refine ⟨fun h x => h _, fun h x hx => h ⟨_, (hb x).mp ?_⟩ hx⟩
  simpa [InLattice, Scaled] using hx.1

lemma has_small (hp : 0 < p) (hb : IntegralBasis b) (x : 𝓞 F) :
    ∃ y : 𝓞 F, InBox b 1 p y ∧ Near p x y := by
  let z : F := ∑ i, (⌊b.repr x i / p⌋ : ℚ) • b i
  let w : 𝓞 F := ⟨z, (hb _).mp fun i => by rw [b.repr_sum_self]; simp⟩
  let y := x - (p : 𝓞 F) * w
  refine ⟨y, ⟨?_, fun i => ?_⟩, w, sub_sub_cancel ..⟩
  · simp [Scaled]
    exact (hb _).mpr y.property
  · have e : (y : F) = (x : F) - (p : ℚ) • z := by
      rw [Algebra.smul_def, map_natCast]; rfl
    have pp : 0 < (p : ℚ) := by positivity
    rw [e, Nat.cast_one, one_mul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      b.repr_sum_self, smul_eq_mul]
    generalize b.repr x i = t
    rw [abs_le]
    have := (le_div_iff₀ pp).mp (Int.floor_le (t / p))
    have := (div_lt_iff₀ pp).mp (Int.lt_floor_add_one (t / p))
    constructor <;> linarith

def M (b : Basis (Fin n) ℚ F) (p : ℕ) (s : Stamps) (x : 𝓞 F) : Prop := InMark b p s x

lemma Near.badge {x y : 𝓞 F} (h : Near p x y) (hp : 0 < p) :
    M b p s x ↔ M b p s y := h.mark hp

lemma ideal_iff (hp : 0 < p) (hb : IntegralBasis b) (ht : Fits b t) :
    IdealOK p n t s ↔ M b p s 0 ∧ ¬M b p s 1 ∧
      ∀ x y, (M b p s x ∧ M b p s y → M b p s (x - y)) ∧
        (M b p s (x * y) ↔ M b p s x ∨ M b p s y) := by
  simp only [IdealOK, box_int hb, mark_iff hb, decode_nil, ht.one, decode_subV,
    ht.mul, decode_encode]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, fun h x _ y _ => h x y⟩)
  intro h x y
  obtain ⟨u, hu, hx⟩ := has_small hp hb x
  obtain ⟨v, hv, hy⟩ := has_small hp hb y
  rw [hx.badge hp, hy.badge hp, (hx.sub hy).badge hp, (hx.mul hy).badge hp]
  exact h u hu v hv

variable [Places F] {v : FPlace ℚ} {a : F →ₐ[ℚ] AlgebraicClosure ℚ}

/-- Marks on integers are exactly the prime ideal determined by an embedding. -/
def Match (v : FPlace ℚ) (a : F →ₐ[ℚ] AlgebraicClosure ℚ)
    (b : Basis (Fin n) ℚ F) (s : Stamps) : Prop :=
  ∀ x, M b v.p s x ↔ x ∈ (v.over a).asIdeal

lemma IdealOK.sound (ok : IdealOK v.p n t s) (hb : IntegralBasis b) (ht : Fits b t) :
    ∃ a, Match v a b s := by
  have hp := v.p.prop.pos
  obtain ⟨hz, hn, H⟩ := (ideal_iff hp hb ht).mp ok
  let I : Ideal (𝓞 F) := {
    carrier := {x | M b v.p s x}
    zero_mem' := hz
    add_mem' := by
      intro x y hx hy
      rw [show x + y = x - (0 - y) by abel]
      exact (H ..).1 ⟨hx, (H ..).1 ⟨hz, hy⟩⟩
    smul_mem' := fun x y hy => (H ..).2.mpr (.inr hy)
  }
  have hI : I.IsPrime := ⟨(I.ne_top_iff_one).mpr hn, fun {x y} => (H x y).2.mp⟩
  have mem : ((v.p : ℕ) : 𝓞 F) ∈ I :=
    (Near.badge (by unfold Near; rw [sub_zero]) hp).mpr hz
  have ne : I ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at mem
    exact hp.ne' (by exact_mod_cast mem)
  obtain ⟨w, hw⟩ := (FPlace.equivPrime (K := F)).surjective ⟨I, hI, ne⟩
  have eq : w.asIdeal = I := congrArg (·.asIdeal) hw
  have hv : w.below ℚ = v := by
    rw [← eq, w.natCast_mem] at mem
    change (w.below ℚ).p = v.p
    rw [w.p_below ℚ]
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq w.p.prop v.p.prop).mp mem)
  obtain ⟨a, ha⟩ := v.exists_over hv
  exact ⟨a, fun x => by rw [ha, eq]; rfl⟩

lemma Match.ok (hm : Match v a b s) (hb : IntegralBasis b) (ht : Fits b t) :
    IdealOK v.p n t s := by
  rw [ideal_iff v.p.prop.pos hb ht]
  unfold Match at hm
  simp_rw [hm]
  have h : (v.over a).asIdeal.IsPrime := inferInstance
  exact ⟨zero_mem _, (Ideal.ne_top_iff_one _).mp h.ne_top,
    fun x y => ⟨fun ⟨hx, hy⟩ => sub_mem hx hy, h.mul_mem_iff_mem_or_mem⟩⟩

lemma match_exists (v : FPlace ℚ) (a : F →ₐ[ℚ] AlgebraicClosure ℚ)
    (hb : IntegralBasis b) : ∃ s, Match v a b s := by
  have hp := v.p.prop.pos
  let I := (v.over a).asIdeal
  have mem : ((v.p : ℕ) : 𝓞 F) ∈ I := by
    have e := (v.over a).p_below ℚ
    rw [v.below_over] at e
    rw [e]
    exact (v.over a).p_mem
  have fin : {x : 𝓞 F | InBox b 1 v.p x ∧ x ∈ I}.Finite :=
    ((small_finite b zero_lt_one v.p).preimage Subtype.val_injective.injOn).subset
      (fun _ h => h.1)
  refine ⟨fin.toFinset.toList.map (fun x : 𝓞 F => encode b x), fun x => ?_⟩
  simp only [M, InMark, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
    _root_.Set.mem_ofPred_eq, exists_exists_and_eq_and, decode_encode, ← Near.iff hp]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, h⟩
    exact (h.prime mem).mpr hy
  · intro hx
    obtain ⟨y, hy, h⟩ := has_small hp hb x
    exact ⟨y, ⟨hy, (h.prime mem).mp hx⟩, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
