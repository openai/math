module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.DropExact
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wire

/-!
# Pulling a fused generator

To represent a class by `chain`, start with a single catalytic
representation. Use hot inertia to lift to the double PP. Apply
an inverse move there before hauling to a common input. This maneuver
requires some reserve to cover the cost of two extra moves.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Trip

variable {I : ℕ → Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R] {D ι : Type}
variable {U F : Fabric R (HD I G)}
variable {x y z x' : ℕ} {K L : Set (HD I G)} {fee : HD I G}


namespace Fuse

variable [Fintype ι]
variable {s : Fuse I G x y z}
variable {r : Roll F (D × ι)} {w : Roll F MonoT}
variable {can : Admit I G}
variable {d d' e g t : HD I G}

theorem pull
    (good : s.Good F K) (glide : w.Glides can)
    (ok : s.g.Ok can) (rev : s.g.rev.Ok can)
    (nn : 0 ≤ s.g.fee)
    (first : e + (s.b.fee - s.b.flag) = d)
    (second : e + s.g.flag = g)
    (third : g + s.g.fee = t)
    (reserve : d + (s.g.fee + s.g.fee) ≤ d')
    (hot : (F.slot (s.b.add K) g).Van d1)
    {u : ((D × ι) × D) → (F.slot K d).H d2}
    {v : ((D × ι) × D) → (F.slot K d').H d2}
    (post : Lands (unit ((stage F K d2).pow _)) u v)
    {p : ι → (F.slot (s.b.add K) e).H d1}
    (seed : Lands (s.b.pop r K d1) p u) :
    ∃ n : ι → (F.slot (s.both K) t).H 0,
      Lands (s.chain r w K) n v := by
  have arrive : Lands (s.b.pop r K d1) p v := by simpa using seed.seq post
  have lower : g - s.g.flag = e := (sub_eq_iff_eq_add.mpr second.symm)
  choose m h using fun i => drop_lift good.g.monic 0 hot lower (p i)
  have start := lands_coeff (by rw [drop_fee, ← sub_eq_add_neg, lower]) h
  obtain ⟨n, hn⟩ := ((s.g.rev.atom w (s.both K) 0).pow ι).land third.le m
  refine ⟨n, Lands.of_seq_eq ?_ hn third⟩
  apply (start.seq arrive).of_le
  · rw [chain, ← Path.seq_assoc, dose, seq_pow, ← Path.seq_assoc]
    apply postSeq
    have hInv := atom_rev glide rev (by simpa using ok)
      (board_rev.mpr (s.g.added F (s.b.add K))) (add_nonneg nn nn) 0
    rw [Trip.rev_rev] at hInv
    simpa only [unit_pow, unit_seq, seq_pow] using
      postSeq ((drop F (s.b.add K) (s.both K) s.g.flag 0).pow ι) (pow_le hInv)
  · rw [seq_fee, pow_fee, atom_fee, chain_fee, Trip.rev_fee]
    apply Eq.trans_le _ reserve
    rw [← first, ← second]
    abel

end Fuse
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
