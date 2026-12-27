module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period

/-!
# Pinned slots in a coefficient sensor

`STw.width`: width in ordinary duration, viewed as a cut for `STw`.
`Sense.Moored`: pinned at an axis; the condition is word-uniform.
`Sense.Flood`: additionally giving the bound as a power of
the exponent pin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

open LegTwist

namespace STw

/-- Ordinary duration (not exponent); all phases above the distinguished
coefficient place. -/
def width (p : Nat.Primes) (i : I) : NNReal →+o Cut (STw p I) :=
  (dur i).comp
    { toFun x := ⟨Duration.const p x, _root_.map_nonneg _ x.2⟩
      map_zero' := Subtype.ext (map_zero (Duration.const p))
      map_add' x y := Subtype.ext (map_add (Duration.const p) x.val y.val)
      monotone' _ _ h := (Duration.const p).monotone' h }

variable (p) (i : I)

lemma coe_width (d) :
    (width p i d).val =
      unary i (RefinedPole.ofDuration (Duration.const p d)) := rfl

lemma coe_width_ofTT (d) :
    (width p i d).val =
      ofTT p (unary i ((d : ℝ) • Pole.atBase (.finite p))) :=
  (ofTT_uniform ..).symm

lemma width_le {c d} :
    width p i c ≤ width p i d ↔ c ≤ d :=
  (dur_le i).trans Duration.const_le_const

lemma width_le_exp {d x : NNReal} (h : (d : ℝ) ≤ (x : ℝ) / p * Phase.period p) :
    width p i d ≤ exp p i x :=
  (dur_le_exp i).mpr <|
    ((Duration.const p).monotone' h).trans (Duration.const_le_exponent x.coe_nonneg)

lemma exp_le_width {d x : NNReal} (h : (x : ℝ) * Phase.period p ≤ (d : ℝ)) :
    exp p i x ≤ width p i d :=
  (exp_le_dur i).mpr <|
    (Duration.exponent_le_const x.coe_nonneg).trans ((Duration.const p).monotone' h)

end STw

namespace Sense
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs rs : List (Cut (STw p I))} {q r : Cut (STw p I)}

/-- The pin at `i` of exponent `N` kills this slot. -/
def Flood (ps : List (Cut (STw p I))) (i : I) (N : ℕ) :=
  S.Killed ps (STw.exp p i N)

/-- Some pin at `i` kills this slot. -/
def Moored (ps : List (Cut (STw p I))) (i : I) :=
  ∃ N, S.Flood ps i N

variable {S} {i : I} {N N' : ℕ} {d : NNReal}

lemma Flood.killed (h : S.Flood ps i N) :
    S.Killed ps (STw.exp p i N) := h

lemma Flood.res (h : S.Flood ps i N) (k : S.Restr ps qs) :
    S.Flood qs i N :=
  h.killed.res k

lemma Flood.mono (h : S.Flood ps i N) (le : N ≤ N') :
    S.Flood ps i N' :=
  h.killed.mono ((STw.exp_le ..).mpr (Nat.cast_le.mpr le))

lemma Flood.moored (h : S.Flood ps i N) : S.Moored ps i :=
  ⟨_,h⟩

lemma Moored.res (h : S.Moored ps i) (k : S.Restr ps qs) :
    S.Moored qs i :=
  let ⟨_,h⟩ := h
  (h.res k).moored

lemma Flood.net (h : S.Flood ps i N) : S.Killed ps (N • S.net.c i) := by
  rw [S.nsmul_net_c]
  exact h

lemma Killed.flood_net (h : S.Killed ps (N • S.net.c i)) : S.Flood ps i N := by
  rw [S.nsmul_net_c] at h
  exact h

lemma Moored.nil (h : S.Moored ps i) (x) :
    QSlot.Nil (S.slot x ps) (S.net.c i) :=
  let ⟨_,h⟩ := h
  ⟨_, h.net x⟩

lemma Moored.live (h : S.Moored ps i) (x) :
    QSlot.Live (S.X x) [S.net.c i] ps :=
  QSlot.Live.single (h.nil x)

lemma Flood.width (h : S.Flood ps i N) (le : N * Phase.period p ≤ (d : ℝ)) :
    S.Killed ps (STw.width p i d) :=
  h.killed.mono (STw.exp_le_width p i (by rwa [NNReal.coe_natCast]))

lemma Killed.flood_width (h : S.Killed ps (STw.width p i d))
    (le : (d : ℝ) ≤ (N : ℝ) / p * Phase.period p) :
    S.Flood ps i N :=
  h.mono (STw.width_le_exp p i (by rwa [NNReal.coe_natCast]))

lemma Killed.moored_dur {d} (h : S.Killed ps (STw.dur i d)) :
    S.Moored ps i :=
  let ⟨_,l⟩ := STw.exists_dur_le_exp_nat i d
  ⟨_,h.mono l⟩

lemma Killed.moored_width (h : S.Killed ps (STw.width p i d)) :
    S.Moored ps i :=
  Killed.moored_dur h

lemma Killed.moored_exp (h : S.Killed ps (STw.exp p i d)) :
    S.Moored ps i :=
  Killed.moored_dur h

lemma Moored.exists_width (h : S.Moored ps i) :
    ∃ d, S.Killed ps (STw.width p i d) :=
  let ⟨_,h⟩ := h
  ⟨_, h.width (Real.le_coe_toNNReal _)⟩

lemma Moored.eventually (h : S.Moored ps i) :
    ∀ᶠ N in Filter.atTop, S.Flood ps i N :=
  let ⟨N,h⟩ := h
  (Filter.eventually_ge_atTop N).mono (fun _ => h.mono)

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
