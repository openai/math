module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Frequency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Arithmetic

/-!
# Stream comparisons

Uniform interface for count or trace listening.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open FP Filter
open scoped Classical

/-- Comparison at a finite stage. Takes dimension, level, predicted factors, readings. -/
abbrev Ear := ℕ × ℕ × List (List ℤ) × List ℚ → Prop

def listen (e : Ear) (g N : ℕ) (factors : ℕ → List ℤ) (xs : List ℚ) : Prop :=
  e (g,N,(List.range xs.length).map
    (fun p => if p.Prime ∧ ¬ p ∣ N then factors p else []),xs)

def hears (e : Ear) (T : Target) (s : ℕ → ℚ) (N n : ℕ) : Prop :=
  listen e T.g N (fun p => row (T.P p)) (prefixList s n)

/-- Comparison gives eventual agreement, which forces isogeny. -/
structure Listener (reads : Target → (ℕ → ℚ) → Prop) where
  ear : Ear
  fast : F ear
  agrees (T s N) : reads T s → 0 < N → ∀ᶠ n in atTop, hears ear T s N n
  detects (T U s N) : reads T s → 0 < N →
    (∀ᶠ n in atTop, hears ear U s N n) → T.A.Isogenous U.A

theorem evt_succ (p : ℕ → Prop) :
    (∀ᶠ n in atTop, p n) ↔ (∀ᶠ n in atTop, p (n+1)) := by
  rw [eventually_atTop, eventually_atTop]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, fun m hm => h _ (by omega)⟩
  · rintro ⟨n,h⟩
    refine ⟨n+1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ m => exact h m (by omega)

@[simp] theorem length_prefixList (s : ℕ → ℚ) (n) : (prefixList s n).length = n := by
  simp [prefixList]

private theorem slot {β : Type} (f : ℕ → β) (n i : ℕ) (d : β) (h : i < n) :
    ((List.range n).map f)[i]?.getD d = f i := by
  simp [h]

/-- A fast way to read the normalized count from its coefficients. -/
def readScale (p : ℕ) (cs : List ℤ) : ℚ :=
  ∑ i ∈ Finset.range cs.length, (cs[i]?.getD 0 : ℚ) * (p:ℚ)⁻¹ ^ i

theorem readScale_eq (T : Target) (p) :
    readScale p (row (T.P p)) = T.scale p := by
  rw [Target.scale, Polynomial.eval₂_eq_sum_range, readScale, row, List.length_map,
    List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [slot _ _ _ _ (Finset.mem_range.mp hi)]
  rfl

@[fun_prop] theorem fast_readScale {α : Type} [Code α] {p : α → ℕ} {cs : α → List ℤ}
    (hp : F p) (hc : F cs) :
    F (fun x => readScale (p x) (cs x)) := by
  unfold readScale
  with_reducible_and_instances fun_prop

def primesTrue (n : ℕ) (p : ℕ → Prop) : ℚ :=
  ∑ i ∈ Finset.range n, if i.Prime ∧ p i then (1:ℚ) else 0

@[fun_prop] theorem fast_primesTrue {α : Type} [Code α] {n : α → ℕ} {p : α → ℕ → Prop}
    (hn : F n) (hp : F (fun x : α × ℕ => p x.1 x.2)) :
    F (fun x => primesTrue (n x) (p x)) := by
  unfold primesTrue
  with_reducible_and_instances fun_prop

private theorem primesTrue_cast (n : ℕ) (p : ℕ → Prop) :
    (primesTrue n p : ℝ) =
      ((Finset.range n).filter (fun i => i.Prime ∧ p i)).card := by
  unfold primesTrue
  rw [← Finset.sum_filter]
  simp

/-- Among eligible primes, fraction matching neither normalization;
reject when it reaches threshold. Implemented as ratio of two frequencies. -/
def countEar : Ear := fun x =>
  let n := x.2.2.2.length
  let all := primesTrue n (fun _ => True)
  (primesTrue n (fun p =>
    let sc := readScale p (x.2.2.1[p]?.getD [])
    (¬ p ∣ x.2.1) ∧ ¬(x.2.2.2[p]?.getD 0 = (p:ℚ) ^ x.1 * sc ∨
      x.2.2.2[p]?.getD 0 = sc)) / all) /
    (primesTrue n (fun p => ¬ p ∣ x.2.1) / all) < 1 / (8 * (max 1 x.1 : ℚ)^2)

theorem fast_countEar : F countEar := by
  unfold countEar
  with_reducible_and_instances fun_prop

theorem hears_countEar (T : Target) (s : ℕ → ℚ) (N n) :
    hears countEar T s N (n+1) ↔ fraction T s N n < delta T.g := by
  rw [fraction, show away N ∩ misses T s =
      {p : Nat.Primes | ¬ (p:ℕ) ∣ N ∧ ¬ accepts T p (s p)} from rfl,
    freq_eq n (fun i => ¬ i ∣ N ∧ ¬ accepts T i (s i)), away,
    freq_eq n (fun i => ¬ i ∣ N), delta]
  unfold hears listen countEar
  simp only [length_prefixList]
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  simp only [primesTrue_cast, and_true]
  apply Eq.to_iff
  congr 5
  · refine @Finset.filter_congr _ _ _ (_) (_) _ ?_
    intro p hp
    refine and_congr_right fun prime => and_congr_right fun test => ?_
    rw [prefixList, slot _ _ _ _ (Finset.mem_range.mp hp),
      slot _ _ _ _ (Finset.mem_range.mp hp), _root_.ite_eq_left ⟨prime,test⟩, readScale_eq]
    rfl
  · refine @Finset.filter_congr _ _ _ (_) (_) _ fun _ _ => Iff.rfl

def countListener (sep : Separation) : Listener Reads where
  ear := countEar
  fast := fast_countEar
  agrees T s N h pos := by
    rw [evt_succ]
    exact (h.agree pos).mono fun n hn => (hears_countEar ..).mpr hn
  detects T U s N h pos hs := by
    by_contra hn
    obtain ⟨e,he,hh⟩ := h.lower sep pos hn
    obtain ⟨n,h₀,h₁⟩ := (hh.and ((evt_succ _).mp hs)).exists
    exact lt_asymm (he.trans h₀) ((hears_countEar ..).mp h₁)

section
variable (trace : List ℤ → ℤ)

def traceEar : Ear := fun x =>
  let p := x.2.2.2.length - 1
  Imp (p.Prime ∧ ¬ p ∣ x.2.1) (x.2.2.2[p]?.getD 0 = trace (x.2.2.1[p]?.getD []))

variable (eqn : ∀ (T : Target) p, trace (row (T.P p)) = T.t p 1)
include eqn

theorem hears_trace (T : Target) (s : ℕ → ℚ) {N : ℕ} (pos : 0 < N) :
    (∀ᶠ n in atTop, hears (traceEar trace) T s N n) ↔ Decoder.ReadsTrace T s := by
  rw [evt_succ]
  apply eventually_congr
  filter_upwards [eventually_gt_atTop N] with n hn
  unfold hears listen traceEar
  simp only [length_prefixList, Nat.add_sub_cancel, Nat.not_dvd_of_pos_of_lt pos hn,
    not_false_eq_true, and_true]
  refine imp_congr_right fun pn => ?_
  rw [prefixList, slot s _ n _ (Nat.lt_succ_self n),
    slot _ _ n _ (Nat.lt_succ_self n), _root_.ite_eq_left ⟨pn, Nat.not_dvd_of_pos_of_lt pos hn⟩, eqn]

def traceListener (ht : F trace)
    (detect : ∀ T U : Target,
      (∀ᶠ p : ℕ in atTop, p.Prime → T.t p 1 = U.t p 1) → T.A.Isogenous U.A) :
    Listener Decoder.ReadsTrace where
  ear := traceEar trace
  fast := by
    unfold traceEar
    with_reducible_and_instances fun_prop
  agrees T s N h pos := (hears_trace trace eqn T s pos).mpr h
  detects T U s N h pos hs := detect T U (by
    filter_upwards [h, (hears_trace trace eqn U s pos).mp hs] with p ht hu hp
    have e := (ht hp).symm.trans (hu hp)
    exact_mod_cast e)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
