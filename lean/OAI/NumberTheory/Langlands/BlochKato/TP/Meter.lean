module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Rank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot

/-! # Rectangle entropy rank -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}

section

variable {E : Point} {T : BellTower E} {A : ProLattice E T.Full} {low : T.Banks}

lemma BellTower.Rungs.index (h : T.Rungs A low) (m) [NeZero m] :
    A.index m = E.length (T.V m) := by
  unfold ProLattice.index Point.length

  have ker : range (fun x : T.Full => m • x) = T.proj m ⁻¹' {0} :=
    Set.ext fun x => by
      rw [mem_preimage,mem_singleton_iff,h.ker]
      exact exists_congr fun _ => eq_comm
  rw [ker,(E.equivar_linearMap (T.proj m)).h_preimage,image_univ,(h.onto m).range_eq]

end

lemma Octave.rank {u : Cadre.Chords} (A : Octave D u) (T : TanShift D.E)
    (he : D.Equipped R) (d) {c : ℝ} (hc : Real.log (Nat.card (u.atM 2)) = Real.log 2 * c) :
    (A.cloud T d).rank = .ofReal (c * boxVol D.b d) := by
  have p := (A.lattice d).rank_mul_log T (m := 2) (by decide)
  rw [(A.ok d).index] at p
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change (A.cloud T d).rank * _ = D.E.length (D.X (u.atM 2) d) at p
  rw [he.box_length,hc,mul_assoc,ENNReal.ofReal_mul hL.le] at p
  norm_num at p
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mp
    (p.trans (mul_comm ..))

namespace Braid

variable {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E) (he : D.Equipped R)
include he

lemma bass_rank (d) : (B.cloud T d).rank = .ofReal (2 * boxVol D.b d) := by
  apply B.strings.rank T he d
  change Real.log (Nat.card (ZMod 2 × ZMod 2)) = _
  rw [Nat.card_prod,Nat.card_zmod,Nat.cast_mul,Real.log_mul] <;> norm_num
  ring

lemma alto_rank (d) : (B.keys.cloud T d).rank = .ofReal (boxVol D.b d) := by
  rw [← one_mul (boxVol _ _)]
  apply B.keys.rank T he d
  change Real.log (Nat.card (ZMod 2)) = _
  rw [Nat.card_zmod]
  norm_num

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
