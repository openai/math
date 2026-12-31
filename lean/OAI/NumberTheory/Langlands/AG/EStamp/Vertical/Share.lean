module

public import OAI.NumberTheory.Langlands.AG.StampIso
public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.AG.EStamp.StampPow

/-! # Comparing vertical stamps via VDivR -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EStamp

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}
  {s : EStamp G} {n : ℕ}

namespace Vertical

lemma power (h : s.Vertical t) (n : ℕ) : (s.pow n).Vertical t := by
  cases n with
  | zero =>
    intro A x _
    rw [pow_zero,one_ideal]
    rfl
  | succ n =>
    induction n with
    | zero => exact h
    | succ _ ih => exact ih.mul h

lemma charge_pos (h : s.Vertical t) (p : 0 < n) :
    (h.power n).toVDiv = n • h.toVDiv := by
  cases n with
  | zero => omega
  | succ n =>
    clear p
    induction n with
    | zero => exact (one_smul ℕ h.toVDiv).symm
    | succ n ih => exact ((h.power (n+1)).toVDiv_mul h).trans (by rw [ih, succ_nsmul _ (n+1)])

def share (h : s.Vertical t) : VDivR t :=
  RealCoeff.of h.toVDiv

lemma sharePower (h : s.Vertical t) (p : 0 < n) :
    (h.power n).share = n • h.share := by rw [share,h.charge_pos p,map_nsmul,share]

lemma shareMul {z : EStamp G} (h : s.Vertical t) (j : z.Vertical t) :
    (h.mul j).share = h.share + j.share := by rw [share,h.toVDiv_mul j,map_add]; rfl

lemma comparable {z : EStamp G} (h : s.Vertical t) (j : z.Vertical t) (g : t.Regular)
    (e : h.share = j.share) :
    ∃ n : ℕ, 0 < n ∧ (s.pow n).Same (z.pow n) := by
  obtain ⟨n,p,r⟩ := RealCoeff.of_eq_of.mp e
  refine ⟨n,p,?_⟩
  rwa [← eq_iff (h.power n) (j.power n) g,h.charge_pos p,j.charge_pos p]

lemma get_share {x : VDivR t} (g : t.Good) (e : VDivR.Eff x) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : EStamp G, ∃ v : s.Vertical t,
      v.share = n • x ∧ s.supp ⊆ VDivR.supp x := by
  obtain ⟨n,p,_,h,c⟩ := e
  obtain ⟨a,f,rfl⟩ := h.stamp g
  refine ⟨n,p,a,f,c.symm,?_⟩
  rw [← f.supp g.toRegular]
  exact fun _ t => ⟨_,p,_,h,c,t⟩

end Vertical
end OAI.NumberTheory.Langlands.AG.EStamp
