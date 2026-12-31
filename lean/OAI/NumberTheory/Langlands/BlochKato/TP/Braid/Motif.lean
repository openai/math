module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Fugue
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Duet

/-! # Ground motif -/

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


/-- Ground interface supplied from Scions. -/
structure Motif (z n A : ℕ) [NeZero n] where
  base : 2 ≤ n
  even : 2 ∣ n
  note (d) (i : Bool) : (D.piano d).Full →ₗ[D.E.R] (D.tower d).Full
  residue {d : ℕ →₀ Pole K} : d z = 0 → ∀ k : ℕ,
    ∃ e : ((D.piano d).V (n^k) × (D.piano d).V (n^k)) ≃ₗ[D.E.R] (D.tower d).V (n^k),
      ∀ x y, e ((D.piano d).proj _ x,(D.piano d).proj _ y) =
        (D.tower d).proj _ (note d false x + note d true y)
  sound {d : ℕ →₀ Pole K} : d z = 0 → ∀ i {H : ℝ}, 2 ≤ H →
    (B.alto d).Bound (B.bass d) (note d i) ((H*n)^A) (A * boxVol D.b d / H)
  boost {d v : ℕ →₀ Pole K} : d z = 0 → v z = 0 → d ≤ v → ∀ i x,
    D.boost .elliptic d v (note d i x) = note v i (D.boost .simple d v x)

namespace Motif
variable {B} {z n A : ℕ} [NeZero n] (s : B.Motif z n A)
variable {d : ℕ →₀ Pole K}

lemma chord (hd : d z = 0) : (B.alto d).Chord (s.note d false) (s.note d true) where
  span k y := by
    obtain ⟨e,h⟩ := s.residue hd k
    obtain ⟨⟨a,b⟩,he⟩ := e.surjective ((D.tower d).proj _ y)
    obtain ⟨a,rfl⟩ := (B.alto_ok d).onto _ a
    obtain ⟨b,rfl⟩ := (B.alto_ok d).onto _ b
    rw [h] at he
    obtain ⟨c,hc⟩ := ((B.bass_ok d).ker (n^k) (y - (s.note d false a + s.note d true b))).mp
      (by rw [map_sub,he,sub_self])
    obtain ⟨t,ht⟩ := pow_dvd_pow_of_dvd s.even k
    exact ⟨a,b,t • c, by rw [← mul_smul,← ht,← hc,add_sub_cancel]⟩
  independent r hr a b ha hb h := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((B.alto d).C * r)
      (show 1 < (n : ℝ) by exact_mod_cast s.base)
    rw [← Nat.cast_pow] at hk
    obtain ⟨e,he⟩ := s.residue hd k
    have p : ((D.piano d).proj (n^k) a,(D.piano d).proj (n^k) b) = 0 :=
      e.injective (by rw [he,h,map_zero,map_zero])
    obtain ⟨a,rfl⟩ := ((B.alto_ok d).ker _ a).mp (congrArg Prod.fst p)
    obtain ⟨b,rfl⟩ := ((B.alto_ok d).ker _ b).mp (congrArg Prod.snd p)
    rw [(B.alto d).detect hr hk ha,(B.alto d).detect hr hk hb]
    simp

lemma lip (hd : d z = 0) (i) : (B.alto d).Lip (B.bass d) (s.note d i) :=
  ProLattice.lip_of_modulus (fun _ hH => ⟨_,
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast NeZero.one_le)),
    s.sound hd i hH⟩)

def beta (d) : (Bool → B.keys.Plot T d) →ₗ[T.target.R] B.Plot T d :=
  (B.alto d).duet (B.bass d) T (s.note d false) (s.note d true)

end Motif
end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
