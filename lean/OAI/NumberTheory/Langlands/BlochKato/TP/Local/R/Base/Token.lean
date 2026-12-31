module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Mint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Matched.Tagging
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Quiet
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.MeshSplit

/-!
# Rank bound on a pure piece
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open scoped ENNReal

variable {I J : Gap p} {i : ℤ} {c c' : TiltO p} {tag : Duet p}
    {L N : ℕ} {F : GField} {σ : F.G} {l h b : ℝ}

private lemma subst (he : Fray e) (d) (ht : 0 ≤ t)
    (ct : TiltO p) (hc : ct.val.sharp = c'.val.sharp)
    (sep : t ≤ I.slow * (ticks L * (N:ℝ) / (p:ℝ)^ticks L - 1)) (o)
    (r : F.G × F.G) :
    B.mass a he 1 d ht (coin I J F r * (tag *
      mesh (Duet.x p) (Duet.y p i) c c' (ticks L) o N)) ≤
    B.mass a he 1 d ht (cents c ct i L * coin I J F r) := by
  obtain ⟨z,u,v,hz,hm⟩ := mesh_split (Duet.x p) (Duet.y p i) c c' ct hc (ticks L) o N
  let x := Duet.gap I J * Duet.x p (WittVector.teichmuller p z)
  have eq : coin I J F r * (tag * mesh (Duet.x p) (Duet.y p i) c c' (ticks L) o N)
      = x * (Duet.tag p F r.1 r.2 * tag) + p * (coin I J F r * tag * u) +
        (cents c ct i L * coin I J F r) * (-(tag*v)) := by
    rw [hm, cents, coin]
    unfold x; ring
  have hp : (p : Module.End B.E.R (B.H a e 1 t d)) = 0 := by simpa using B.kill_op a (e:=e) 1 t d
  have hz : B.op a he 1 d ht x = 0 := by
    rw [op_def, B.x_deep a he 1 d ht I J z hz sep]
    rfl
  rw [eq, mass, map_add, map_add, map_mul, hz, zero_mul, zero_add, map_mul, map_natCast,
    hp,zero_mul,zero_add,map_mul]
  exact mr.right _ _

lemma token (ma : B.Matched) (he : e.Sash l h b) (ht : 0 ≤ t) {err : ℝ≥0∞}
    (hue : e.MonoHue F σ)
    (sm : B.Small a he.fray d ht I J c i L F err)
    (through : ∀ z, e z ≠ 0 → ∀ (r s : F.G) (v : Gp p), σ = label p F r s v →
      tag * Duet.tag p F r s ≠ 0 → v • c.val.sharp = c'.val.sharp)
    (sep : t ≤ I.slow * (ticks L * (N:ℝ) / (p:ℝ)^ticks L - 1)) (o) :
    B.mass a he.fray 1 d ht (film I J i c c' tag L o N) ≤
      err * B.E.length (B.H a e 1 t d) := by
  obtain he' | ⟨z,hz⟩ : e = 0 ∨ ∃ z, e z ≠ 0 := by
    rw [or_iff_not_imp_right]; push Not; exact fun h => DFunLike.ext _ _ h
  · rw [B.mass_dead _ _ _ _ _ (.inr he')]
    exact bot_le
  rw [film, mul_assoc]
  refine mr.coin_test _ I J F _ _ (fun r => ?_)
  by_cases htag : tag * Duet.tag p F r.1 r.2 = 0
  · rw [mr.empty]
    · exact bot_le
    rw [coin, ← mul_assoc, mul_right_comm _ _ tag, mul_assoc _ tag, htag, mul_zero,zero_mul,map_zero]
  by_cases no : ∀ v, label p F r.1 r.2 v ≠ σ
  · rw [mr.empty]
    · exact bot_le
    rw [B.op_def,coin,map_mul,map_mul,ma.tag a he hue no,mul_zero,zero_mul]
    rfl
  push Not at no
  obtain ⟨v,rfl⟩ := no
  obtain ⟨ct,hc,small⟩ := sm.pay r v hue
  have hc := hc.trans (through z hz _ _ v rfl htag)
  exact (B.subst a he.fray d ht ct hc sep o r).trans small

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
