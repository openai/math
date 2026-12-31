module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Motif
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Rescue

/-! # Costs for β -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {dye : D.Pigment}
namespace Braid
variable (B : Braid D dye) (T : TanShift D.E)


def preVolume (n A : ℕ) : ℕ :=
  2 * (B.C ^ 2 * n ^ A * B.C ^ 4) + 2*A + B.C

def volume (n A : ℕ) : ℕ :=
  let N := B.preVolume n A
  N + ⌈ProLattice.price B.C (2^N) * N⌉₊

lemma C_pre (n A) : B.C ≤ B.preVolume n A :=
  Nat.le_add_left ..

lemma pre_vol (n A) : B.preVolume n A ≤ B.volume n A :=
  Nat.le_add_right ..

namespace Motif
variable {B} {z n A : ℕ} [NeZero n] (s : B.Motif z n A)
variable {d : ℕ →₀ Pole K}

lemma vol_pos (d : ℕ →₀ Pole K) (B : Braid D dye) : 0 ≤ boxVol D.b d := by
  have h := (B.alto d).v_nn
  rw [B.alto_v] at h
  have := B.two_le
  exact nonneg_of_mul_nonneg_right h (by positivity)

lemma forward (hd : d z = 0) {P : ℕ} (hp : B.preVolume n A ≤ P)
    {H : ℝ} (hH : 2 ≤ H) (r) :
    T.target.h ((B.twin T d).ball r)
      (s.beta T d ⁻¹' (B.bass d).disk T (H^P*r)) ≤
        .ofReal (P * boxVol D.b d / H) := by
  unfold preVolume at hp
  refine ((B.alto d).duet_forward (B.bass d) T _ _ (s.lip hd false) (s.lip hd true)
    ?_ ?_ (s.sound hd false hH) (s.sound hd true hH) r).trans (ENNReal.ofReal_le_ofReal ?_)
  · have := s.base
    positivity
  · rw [B.bass_C,B.alto_C,mul_pow]
    let M : ℕ := 2 * (B.C ^ 2 * n ^ A * B.C ^ 4)
    have hm : (M : ℝ) ≤ H ^ M := by
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hH _)
      exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    calc
      _ = (M:ℝ) * H^A := by dsimp [M]; push_cast; ring
      _ ≤ H^(M+A) := by rw [pow_add]; gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by unfold M; omega)
  · have : (2:ℝ)*A ≤ P := by exact_mod_cast (show 2*A ≤ P by omega)
    have := vol_pos d B
    rw [← mul_div_assoc, ← mul_assoc]
    gcongr

theorem backward (hd : d z = 0)
    (rank : (B.keys.cloud T d).rank = .ofReal (boxVol D.b d)) :
    (∀ r, T.target.h ((B.cloud T d).ball r) (s.beta T d '' (B.twin T d).ball r)
      ≤ .ofReal (B.volume n A * boxVol D.b d)) ∧
    ∀ x, (∀ i, x i ∈ (B.keys.cloud T d).tame) → s.beta T d x = 0 → x = 0 := by
  let N := B.preVolume n A
  have hp : B.C ≤ N := B.C_pre ..
  have hn : 1 ≤ N := le_trans (by decide) (B.two_le.trans hp)
  have hv := vol_pos d B
  have both := (B.alto d).rescue (B.bass d) T _ _ (s.lip hd false) (s.lip hd true)
    (s.chord hd) (B.alto_C d).le (B.bass_C d).le
    (L := 2^N) (W := N * boxVol D.b d) ?_ ?_ ?_ ?_
  · obtain ⟨p,q⟩ := both
    refine ⟨fun r => (p r).trans (ENNReal.ofReal_le_ofReal ?_),q⟩
    rw [← mul_assoc]
    gcongr
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  · simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  · rw [B.alto_v]
    gcongr
  · exact rank.le.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hv (by exact_mod_cast hn)))
  · exact fun r => (s.forward T hd le_rfl le_rfl r).trans
      (ENNReal.ofReal_le_ofReal (half_le_self (by positivity)))

end Motif
end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
