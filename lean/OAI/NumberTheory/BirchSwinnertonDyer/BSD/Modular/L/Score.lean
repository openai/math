module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Character

/-!
# Integral peak coefficients and recovery

All conclusions needed from the finite group computation in the typhoon.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Module Auto Auto.GL2 Polynomial
open scoped Classical

variable {q : Nat.Primes}
local notation "k" => ZMod q
local notation "G" => GL2 k

inductive Mark where
  | scalar
  | unip
  | plus (j : ℕ)
  | minus (j : ℕ)

variable (F : Fork q)

def fits (g : G) : Mark → Prop
  | .scalar => ∃ b, IsConj g (scalar b)
  | .unip => ∃ b, IsConj g (scalar b * upper 1)
  | .plus j => F.a^j ≠ 1 ∧ ∃ b, IsConj g (scalar b * D (F.a^j))
  | .minus j => ¬ q.val+1 ∣ j ∧ IsConj g (F.n^j)

lemma mark_exists (g : G) : ∃ m, fits F g m := by
  rcases F.singer.classes g with h|⟨j,h⟩
  swap
  · exact ⟨.minus j,h⟩
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,d,x,rfl⟩ := triangle hb
  have hc {u} (h : IsConj (D d * upper x) u) : IsConj g (scalar c * u) := by
    obtain ⟨w,rfl⟩ := isConj_iff.mp h
    exact he.trans (isConj_iff.mpr ⟨w,by
      rw [← mul_assoc w,← (scalar_commute ..).eq]; simp only [mul_assoc]⟩)
  by_cases hd : d = 1
  · by_cases hx : x = 0
    · rw [hd,hx,map_one,upper_zero,mul_one,mul_one] at he
      exact ⟨.scalar,c,he⟩
    · exact ⟨.unip,c,hc (by rw [hd,map_one,one_mul]; exact upper_conj hx)⟩
  · obtain ⟨j,rfl⟩ := F.generates d
    exact ⟨.plus j, hd,c,hc (D_conj hd x)⟩

def Fork.mark (g : G) : Mark := (mark_exists F g).choose

section
variable {R S : Type*} [CommRing R] [CommRing S]

def chord (t : R) (j : ℕ) : R := (Chebyshev.C R j).eval t

def Mark.value (q : Nat.Primes) (t : R) : Mark → R
  | .scalar => q.val
  | .unip => 0
  | .plus j => if chord t (q.val-1) = 2 then chord t j - 1 else 1
  | .minus j => if chord t (q.val-1) = 2 then -1 else 1 - chord t j

/-- Integral peak coefficients. -/
def Fork.score (t : R) (g : G) : R :=
  stamp (fun a => Mark.value q t (F.mark (a*g)))

lemma chord_voice (z : Rˣ) (j) : chord (voice z) j = voice (z^j) := (voice_pow ..).symm

lemma chord_two (j : ℕ) : chord (2:R) j = 2 := by
  rw [← voice_one,chord_voice,one_pow]

lemma map_chord (f : R →+* S) (t : R) (j) : f (chord t j) = chord (f t) j := by
  rw [chord,chord,← eval₂_at_apply, ← eval_map,Chebyshev.map_C]

lemma Fork.map_score (f : R →+* S) (t : R)
    (hf : Function.Injective f ∨ f t = 2) (g : G) :
    f (F.score t g) = F.score (f t) g := by
  rw [score,score,stamp_map]
  congr 1; funext a
  generalize F.mark (a*g) = m
  rcases hf with hf|hf
  · have e : chord (f t) (q.val-1) = 2 ↔ chord t (q.val-1) = 2 := by
      rw [← map_chord,← map_ofNat f,hf.eq_iff]
    cases m <;> simp [Mark.value,e,apply_ite f,map_chord]
  · cases m <;> simp [Mark.value,hf,chord_two, apply_ite f,map_chord]
    all_goals intro; ring

lemma Song.pull {f : G → R} (i : R →+* S) (hi : Function.Injective i)
    (h : Song (fun g => i (f g))) : Song f where
  one := hi (by rw [map_natCast]; exact h.one)
  scalar g b := hi (h.scalar g b)
  mix a b := hi (by rw [stamp_map,map_mul]; exact h.mix a b)

end

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Inverse formula for the trace. -/
def Fork.listen (f : G → K) : K :=
  (q.val : K)⁻¹ * (∑ x, recover f (D F.a * upper x)) - recover f F.n

variable [CharZero K] {F} {ρ : GL2 (ZMod q) →* End K V} {z : Kˣ}

section
variable [FiniteDimensional K V]

private lemma Chart.value (h : Chart ρ F z) (g) :
    Mark.value q (voice z) (F.mark g) = character ρ g - character ρ (GL2.upper 1) := by
  have e : fits F g (F.mark g) := (mark_exists F g).choose_spec
  have cs (b a) : character ρ (scalar b * a) = character ρ a := by
    rw [character,map_mul ρ,h.central,one_mul]; rfl
  have sp : chord (voice z) (q.val-1) = 2 ↔ z^(q.val-1) = 1 := by
    rw [chord_voice,← voice_one,voice_eq,inv_one,or_self]
  rw [chord_voice] at sp
  generalize F.mark g = m at *
  cases m with
  | scalar =>
    obtain ⟨b,hb⟩ := e
    rw [Mark.value,char_conj ρ hb, ← mul_one (scalar b),cs,char_one,
      char_upper,h.one,Nat.cast_one]
    ring
  | unip =>
    obtain ⟨b,hb⟩ := e
    rw [Mark.value,char_conj ρ hb,cs,sub_self]
  | plus j =>
    obtain ⟨hj,b,hb⟩ := e
    rw [char_conj ρ hb,cs, ← half_char ρ hj,h.upper,Mark.value]
    simp only [sp,chord_voice]
  | minus j =>
    obtain ⟨hj,he⟩ := e
    rw [char_conj ρ he,h.lower j hj,Mark.value]
    simp only [sp,chord_voice]

lemma Chart.score (h : Chart ρ F z) : F.score (voice z) = coeff ρ := by
  funext g
  simp only [Fork.score,h.value,coeff_stamp]
  exact stamp_offset _ _

lemma Chart.listen [IsAlgClosed K] [Nontrivial V]
    (h : Chart ρ F z) (hs : simple ρ) : F.listen (coeff ρ) = voice z := by
  rw [Fork.listen,recover_coeff ρ hs h.one, ← half_eq]
  have a := h.upper 1
  have b := h.lower 1 (by
    intro e
    have := Nat.le_of_dvd (by decide) e
    have := q.prop.pos
    omega)
  rw [pow_one,pow_one] at a b
  split_ifs at a b <;> linear_combination a - b

end

structure Fork.Audible (F : Fork q) (t : K) : Prop where
  song : Song (F.score t)
  listen : F.listen (F.score t) = t

variable [IsAlgClosed K]

lemma Chart.audible [FiniteDimensional K V] [Nontrivial V]
    (h : Chart ρ F z) (hs : simple ρ) : F.Audible (voice z) where
  song := h.score ▸ song _ h.central h.one
  listen := h.score ▸ h.listen hs

lemma Fork.audible_two (F : Fork q) : F.Audible (2:K) := by
  obtain ⟨S,H,hnt,hfd,hs,h⟩ := steinberg K F
  rw [← voice_one]
  exact h.audible hs

lemma Tone.audible (h : Tone ρ F z) {x : V} (hx : x ≠ 0) :
    F.Audible (voice z) := by
  obtain ⟨S,H,-,hnt,hfd,hs⟩ := simple_sub ρ hx
  exact ((h.stable H).chart hs).audible hs

lemma Tone.listen (h : Tone ρ F z) {x : V} (hx : x ≠ 0) {f} (hp : Peak ρ f x) :
    F.listen f = voice z := by
  obtain ⟨S,H,hl,hnt,hfd,hs⟩ := simple_sub ρ hx
  have c := (h.stable H).chart hs
  rw [hp.coeff H hl c.one]
  exact c.listen hs

lemma Tone.peak (h : Tone ρ F z) {x : V} (hx : x ≠ 0) :
    ∃ y ∈ orbit ρ x, y ≠ 0 ∧ Peak ρ (F.score (voice z)) y := by
  obtain ⟨S,H,hl,hnt,hfd,hs⟩ := simple_sub ρ hx
  have c := (h.stable H).chart hs
  obtain ⟨v,hv⟩ := exists_bright _ c.one
  rw [c.score]
  exact ⟨_,hl (bright _ v).prop, fun e => hv (Subtype.ext e),H.lift_peak (peak_bright _ c.one v)⟩

lemma Tone.borel (h : Tone ρ F z) {x : V} (hx : x ≠ 0) (hz : voice z = 2) :
    ∃ y ∈ orbit ρ x, y ≠ 0 ∧ Bfix ρ y := by
  obtain ⟨S,H,hl,hnt,hfd,hs⟩ := simple_sub ρ hx
  have c := (h.stable H).chart hs
  rw [← voice_one,voice_eq,inv_one,or_self] at hz
  obtain ⟨v,hv,hb⟩ := c.borel hz
  exact ⟨_,hl v.prop,fun e => hv (Subtype.ext e), fun g hg => congrArg Subtype.val (hb g hg)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
