module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Market
public import OAI.NumberTheory.Langlands.BlochKato.SW.Mic
public import OAI.NumberTheory.Langlands.BlochKato.SW.Slate.Encore

/-!
# Awarding a ticket through physical tests

Assume microphone rows realize the ticket's badges and the relay,
with the expected pulled blocks. Given monitor responses at the
physical vertices (the truth of the temperatures in those microphones
will be handled by the actual plays), there is a valid wager paying the
ticket amount.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Cal _root_.Matrix Filter
open scoped ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [NeZero n]
variable {p : Nat.Primes} {m : Type} [Fintype m] {P : Type}

namespace Ticket

open Probability.Langlands

variable (k : Ticket H W p P)

/-- The microphones implementing a ticket. `t` at physical temperatures. -/
structure Mics (M : Panel B m) (w : W.Dot p) (t : Bool → RayNoise W p m)
    (U : P → Matrix (Sq n) m ℂ) : Prop where
  player (i) : Mic M w (t (k.hit i)) (k.f.target (k.hit i))
    (k.b i).right (k.song i) (k.b i).m (U i)
  relay : Mic M w (t false) (k.f.target false) (k.b k.a).right
    ((k.b k.c).m • k.song k.a - k.song k.c) (k.b k.c).m (U k.a - U k.c)

def oriented (R : Bool → Herm m) (j : Bool) : Herm m := k.f.mul (k.f.z j) • R j

variable [DecidableEq m] [Fintype P] {L : Leak H W}
    {M : Panel B m} {w : W.Dot p} {t : Bool → RayNoise W p m}
    {U : P → Matrix (Sq n) m ℂ}

/-- There is a wager honoring ticket backing, assuming monitor law.
`Y` already oriented (pull). `R` true (monitor). -/
theorem award {Y R : Bool → Herm m} {v : ℝ}
    (h : k.Valid L w) (hv : k.Backs L w v) (mics : k.Mics M w t U)
    (rows : (k.slate L w).Rows U)
    (paid : (k.slate L w).Paid U Y)
    (tri : ∀ j, SoftTriangle w.f (t j))
    (mon : ∀ j, Monitor M (W.circuit w) (t j) (R j)) :
    ∃ wager : Wager k.toHammer (Herm m), wager.Valid ∧
      v ≤ wager.pay (k.oriented R - Y) - (k.slate L w).twice / 2 := by
  have (j : Bool) :
      ∃ A F, Plays M w (t j) (k.f.target j) (k.f.D j • 1 - (k.oriented R j).val) A F := by
    have d := k.f.mul_pos_of (k.f.z_pos j)
    have e : k.f.mul (k.f.z j) * k.f.target j = k.f.D j := by
      rw [Fork.target, mul_div_cancel₀ _ d.ne']
    simpa only [oriented, Herm.val_smul, smul_sub, smul_smul, e] using
      (mon j).audio d.le (tri j) (k.f.target_pos j).le
  choose A F ha using this
  let σ i := U i * F (k.hit i)
  let δ := (U k.a - U k.c) * F false
  have hd : k.Heard A σ δ :=
    ⟨fun i => (ha _).hear (mics.player i), (ha _).hear mics.relay⟩
  have hr : (k.slate L w).Sounded U (k.oriented R) σ δ := by
    refine ⟨fun i j e => ?_, (ha false).deficit mics.relay mics.relay⟩
    change k.hit j = k.hit i at e
    have hj := mics.player j
    rw [e] at hj
    unfold σ
    rw [e]
    exact (ha _).deficit (mics.player i) hj
  exact ⟨_, rows.valid h.slate,
    le_trans (hv hd) (ge_of_eq (Slate.payout h.slate rows paid hr))⟩

end Ticket

end OAI.NumberTheory.Langlands.BlochKato.SW
