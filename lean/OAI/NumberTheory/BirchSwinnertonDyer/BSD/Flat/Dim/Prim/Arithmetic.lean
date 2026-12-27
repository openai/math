module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim.Logic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BitSeen
import Mathlib.Tactic.Ring

/-!
# Arithmetic primitives

Bit-by-bit add with carry. Comparison/difference via checking equations
with addition, and uniqueness (`Honors.equations`). Width-linear. Multiplication
and division at polynomial cost by schoolbook and checking respectively.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

variable {Ω : Type} {b : ℕ}

lemma readable {x : Ω → ℕ} (h : ∀ ω, x ω < 2^b) : HasReadings x := by
  intro f
  obtain ⟨_,_,hf⟩ := f.sees_nat_exists h
  exact ⟨_,hf⟩

lemma muxN (x : Ω → Bool × ℕ × ℕ)
    (hx : ∀ ω, (x ω).2.1 < 2^b) (hy : ∀ ω, (x ω).2.2 < 2^b) :
    Honors (3*b) x (fun a => if a.1 then a.2.1 else a.2.2) :=
  mux x (Fits.nat (by rintro (ω|ω); exact hx ω; exact hy ω))

lemma eqN (x : Ω → ℕ × ℕ)
    (hx : ∀ ω, (x ω).1 < 2^b) (hy : ∀ ω, (x ω).2 < 2^b) :
    Honors (2*b) x (fun a => decide (a.1 = a.2)) :=
  equals x (Fits.nat (by rintro (ω|ω); exact hx ω; exact hy ω))

private theorem wire_hi : Wired (fun x : ℕ => x / 2) := by
  rintro _ ⟨i,rfl⟩
  exact .inl ⟨i+1,funext (fun _ => Nat.testBit_div_two ..)⟩

private theorem wire_bit : Wired (fun x : Bool × ℕ => Nat.bit x.1 x.2) := by
  rintro _ ⟨_|i,rfl⟩
  · exact .inl (.inl ⟨_,rfl,funext (fun _ => Nat.testBit_bit_zero ..)⟩)
  · exact .inl (.inr ⟨_,⟨i,rfl⟩,funext (fun _ => Nat.testBit_bit_succ ..)⟩)

private lemma half {x : ℕ} (h : x < 2^(b+1)) : x/2 < 2^b :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr h

private lemma parity (x : ℕ) : (x.testBit 0).toNat = x % 2 := by
  rw [Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · simp [h]
  · simp [h]; omega

private lemma adc (x : Ω → ℕ × ℕ × Bool) (hx : ∀ ω, (x ω).1 < 2^b)
    (hy : ∀ ω, (x ω).2.1 < 2^b) :
    Honors (10*b) x (fun a => a.1 + a.2.1 + a.2.2.toNat) := by
  induction b generalizing x with
  | zero =>
    refine (Honors.wired x (wire_bit.comp (Wired.id.snd.snd.pair (.const 0)))).congr_sees ?_
    intro f a h
    have hx' := (h.map Wired.id.fst).lt_two_pow hx
    have hy' := (h.map Wired.id.snd.fst).lt_two_pow hy
    simp only [Nat.bit_val]
    omega
  | succ b ih =>
    let cnt (p : Bool × Bool × Bool) := p.1.toNat + p.2.1.toNat + p.2.2.toNat
    have X := Honors.id x
    have L := X.fst
    have R := X.snd.fst
    have C := X.snd.snd
    have low := (L.map (.bit 0)).pair ((R.map (.bit 0)).pair C)
    have l := low.trans (tri (fun p => (cnt p).testBit 0) _)
    have c := low.trans (tri (fun p => (cnt p / 2).testBit 0) _)
    have h := ((L.map wire_hi).pair ((R.map wire_hi).pair c)).trans
      (ih _ (fun ω => half (hx ω)) (fun ω => half (hy ω)))
    refine (((l.pair h).map wire_bit).congr ?_).mono (by omega)
    rintro ⟨m,n,o⟩
    simp only [Nat.bit_val, parity, cnt]
    have := o.toNat_le
    omega

section Basic

variable (x : Ω → ℕ × ℕ) (hx : ∀ ω, (x ω).1 < 2^b) (hy : ∀ ω, (x ω).2 < 2^b)
include hx hy

lemma addN : Honors (10*b) x (fun a => a.1 + a.2) :=
  Honors.pre x (Wired.id.fst.pair (Wired.id.snd.pair (.const false))) (adc _ hx hy)

/-- Compare/difference by the equation
    if lt then left + diff + 1 = right else right + diff = left.
Both sides are evaluated by the verifier. -/
private lemma cmp :
    Honors (16*b) x (fun a => (decide (a.1 < a.2),
      if a.1 < a.2 then a.2 - a.1 - 1 else a.1 - a.2)) := by
  let y (a : ℕ × ℕ) := (decide (a.1 < a.2), if a.1 < a.2 then a.2 - a.1 - 1 else a.1 - a.2)
  let z ω := (x ω, y (x ω))
  have d ω : (y (x ω)).2 < 2^b := by
    have := hx ω
    have := hy ω
    dsimp [y]
    split <;> omega
  have L := (Honors.id z).fst.fst
  have R := (Honors.id z).fst.snd
  have C := (Honors.id z).snd.fst
  have M := (C.pair (L.pair R)).trans (muxN _ hx hy)
  have N := (C.pair (R.pair L)).trans (muxN _ hy hx)
  have A := (M.pair ((Honors.id z).snd.snd.pair C)).trans
    (adc _ (fun ω => by dsimp only; split; exact hx ω; exact hy ω) d)
  refine Honors.equations
    (.prod (readable hx) (readable hy))
    (.prod (.bool _) (readable d))
    ?_ ?_ ((A.pair N).mono (by omega))
  · intro ω
    by_cases h : (x ω).1 < (x ω).2 <;> simp [h] <;> omega
  · rintro ⟨m,n⟩ ⟨_|_,v⟩ h
    all_goals simp at h
    · simp [show ¬ m < n by omega]; omega
    · simp [show m < n by omega]; omega

lemma ltN : Honors (16*b) x (fun a => decide (a.1 < a.2)) :=
  (cmp x hx hy).fst

lemma leN : Honors (16*b+1) x (fun a => decide (a.1 ≤ a.2)) :=
  ((Honors.pre x (Wired.id.snd.pair Wired.id.fst) (ltN _ hy hx)).trans
    (unary Bool.not _)).congr (fun _ => by simp [← decide_not])

lemma subN : Honors (19*b) x (fun a => a.1 - a.2) := by
  have h := (cmp x hx hy).map (Wired.id.fst.pair ((Wired.const 0).pair Wired.id.snd))
  refine ((h.trans (muxN (b := b) _ (fun _ => Nat.pow_pos (by decide)) ?_)).congr ?_).mono (by omega)
  · intro ω
    have := hx ω
    have := hy ω
    dsimp only; split <;> omega
  · intro a; simp only [decide_eq_true_eq]; split <;> omega

lemma maxN : Honors (19*b) x (fun a => max a.1 a.2) := by
  have h := (ltN x hx hy).pair ((Honors.id x).snd.pair (Honors.id x).fst)
  refine ((h.trans (muxN _ hy hx)).congr ?_).mono (by omega)
  intro a; simp only [decide_eq_true_eq]; split <;> omega

end Basic

private lemma mulSyntax (m n : ℕ) :
    Nat.bit false (m/2*n) + (if m.testBit 0 then n else 0) = m*n := by
  have e := parity m
  rw [Nat.bit_val]
  calc
    _ = (2*(m/2) + (m.testBit 0).toNat)*n := by
      cases m.testBit 0 <;> simp <;> ring
    _ = _ := congrArg (· * n) (by omega)

private lemma widen {t c : ℕ} (h : t < 2^b) (l : b ≤ c) : t < 2^c :=
  h.trans_le (Nat.pow_le_pow_right (by decide) l)

private lemma mul_bound {u v : ℕ} (hu : u < 2^b) (hv : v < 2^b) : u*v < 2^(b+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hu hv

lemma mulN {c : ℕ} (l : c ≤ b) (x : Ω → ℕ × ℕ)
    (hx : ∀ ω, (x ω).1 < 2^c) (hy : ∀ ω, (x ω).2 < 2^b) :
    Honors (c*(3*b+10*(b+b+1))) x (fun a => a.1 * a.2) := by
  induction c generalizing x with
  | zero =>
    rw [zero_mul]
    refine (Honors.const x 0).congr_sees ?_
    intro f a h
    have ha := (h.map Wired.id.fst).lt_two_pow hx
    rw [show a.1 = 0 by omega, zero_mul]
  | succ c ih =>
    have l' : c ≤ b := by omega
    have H := Honors.pre x ((wire_hi.comp Wired.id.fst).pair Wired.id.snd)
      (ih l' _ (fun ω => half (hx ω)) hy)
    have B := H.map (wire_bit.comp ((Wired.const false).pair Wired.id))
    have T := Honors.pre x
      (((Wired.bit 0).comp Wired.id.fst).pair (Wired.id.snd.pair (.const 0)))
      (muxN _ hy (fun _ => Nat.pow_pos (by decide)))
    refine (((B.pair T).trans (addN (b := b+b+1) _ ?_ ?_)).congr
      (fun _ => mulSyntax ..)).mono (by rw [Nat.succ_mul c]; omega)
    · intro ω
      dsimp only
      exact Nat.bit_lt_two_pow_succ_iff.mpr
        (mul_bound (widen (half (hx ω)) l') (hy ω))
    · intro ω
      dsimp only; split
      · exact widen (hy ω) (by omega)
      · exact Nat.pow_pos (by decide)

private def valid (p : Bool × Bool × Bool) := if p.1 then p.2.1 else p.2.2

private lemma unique (x y q r : ℕ) :
    ((r + y*q, valid (decide (y = 0), decide (q = 0), decide (r < y))) = (x, true)) ↔
      (q, r) = (x/y, x%y) := by
  rcases y with _|y
  · simp [valid, and_comm]
  · simp only [valid, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, _root_.ite_false,
      Prod.mk.injEq, decide_eq_true_eq]
    rw [← Nat.div_mod_unique (Nat.succ_pos y), eq_comm (a := q), eq_comm (a := r)]

section Extended

variable (x : Ω → ℕ × ℕ) (hx : ∀ ω, (x ω).1 < 2^b) (hy : ∀ ω, (x ω).2 < 2^b)
include hx hy

lemma divmod :
    Honors (65536*(b+1)^6) x (fun a => (a.1 / a.2, a.1 % a.2)) := by
  let f (a : ℕ × ℕ) := (a.1 / a.2, a.1 % a.2)
  let z ω := (x ω, f (x ω))
  have hq ω : (f (x ω)).1 < 2^b := lt_of_le_of_lt (Nat.div_le_self ..) (hx ω)
  have hr ω : (f (x ω)).2 < 2^b := lt_of_le_of_lt (Nat.mod_le ..) (hx ω)
  have H := Honors.id z
  have X := H.fst.fst
  have Y := H.fst.snd
  have Q := H.snd.fst
  have R := H.snd.snd
  have P := (Y.pair Q).trans (mulN le_rfl _ hy hq)
  have C := (R.pair P).trans (addN (b := b+b) _ (fun ω => widen (hr ω) (by omega))
    (fun ω => mul_bound (hy ω) (hq ω)))
  have zero := Honors.const z (0:ℕ)
  have Z : ∀ _ : Ω, 0 < 2^b := fun _ => Nat.pow_pos (by decide)
  have S := (Y.pair zero).trans (eqN _ hy Z)
  have T := (Q.pair zero).trans (eqN _ hq Z)
  have V := (R.pair Y).trans (ltN _ hr hy)
  have D := (S.pair (T.pair V)).trans (tri valid _)
  refine Honors.equations
    (.prod (readable hx) (readable hy))
    (.prod (readable hq) (readable hr))
    ?_ ?_ (((C.pair D).pair (X.pair (.const _ true))).mono (by ring_nf; omega))
  · exact fun _ => (unique ..).mpr rfl
  · exact fun _ _ => (unique ..).mp

lemma testbit :
    Honors (65536*(b+1)^6) x (fun a => a.1.testBit a.2) := by
  have aux (t) (ht : t ≤ b) : Honors (t*(2*b+5)) x
      (fun a => if a.2 < t then a.1.testBit a.2 else false) := by
    induction t with
    | zero => simpa using Honors.const x false
    | succ t ih =>
      have hl : t ≤ b := by omega
      have M := Honors.pre x (Wired.id.snd.pair (.const t))
        (eqN _ hy (fun _ => hl.trans_lt Nat.lt_two_pow_self))
      have T := Honors.wired x ((Wired.bit t).comp Wired.id.fst)
      refine (((M.pair (T.pair (ih hl))).trans (tri valid _)).congr ?_).mono
        (by rw [Nat.succ_mul t]; omega)
      rintro ⟨m,n⟩
      rcases eq_or_ne n t with rfl|h
      · simp [valid]
      · simp [valid, h, show n < t+1 ↔ n < t by omega]
  refine ((aux b le_rfl).congr_sees ?_).mono (by ring_nf; omega)
  intro f a h
  split
  · rfl
  · exact (Nat.testBit_lt_two_pow (widen ((h.map Wired.id.fst).lt_two_pow hx)
      (by omega))).symm

lemma mulN_full :
    Honors (65536*(b+1)^6) x (fun a => a.1 * a.2) :=
  (mulN le_rfl x hx hy).mono (by ring_nf; omega)

end Extended

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
