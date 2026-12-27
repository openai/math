module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.FormalImpl

/-!
# Formal exponential

For smooth G over a local p-adically separated complete, p-torsion-free ring.
We characterize the exponential on `p^n Lie`, for `n ≥ 2`, by contact
congruences after iterated multiplication by p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]
  {G H : GS R} {p : Nat.Primes} {n : ℕ}

theorem IsFormalLog.bc {x : G.pts R} {z : G.Lie}
    (h : G.IsFormalLog p n x z) (f : R →+* S) :
    (G.bc f).IsFormalLog p n (G.map f rfl x) (G.lieBaseChange f z) := by
  exact Neron.Impl.isFormalLog_bc h f

theorem IsFormalLog.app {x : G.pts R} {z : G.Lie}
    (h : G.IsFormalLog p n x z) (u : G ⟶ H) :
    H.IsFormalLog p n (u.app _ x) (u.lie z) := by
  exact Neron.Impl.isFormalLog_app h u

theorem IsFormalLog.add_level {x : G.pts R} {z : G.Lie}
    (h : G.IsFormalLog p n x z) (m : ℕ) :
    G.IsFormalLog p (n+m) (p.val ^ m • x) z := by
  intro k
  rw [← mul_smul, mul_comm (p.val ^ k), ← pow_add]
  let P := fun l => G.reducePow p (2*l - 1) (p.val ^ (m+k) • x) =
    G.contact p l _ (Nat.sub_le _ 1) z
  change P (n + m + k)
  rw [Nat.add_assoc]
  exact h (m+k)

theorem isFormalLog_tangent (G : GS R) (p : Nat.Primes) (n : ℕ)
    (e : DualNumber R →ₐ[R] R) (z : G.Lie) :
    G.IsFormalLog p n (p.val ^ n • G.map e.toRingHom e.comp_algebraMap z.val)
      (e DualNumber.eps • z) := by
  exact Neron.Impl.isFormalLog_tangent G p n e z

variable (G) (p) [FormalBase p R] [G.IsSmooth]

theorem exists_formalExp (hn : 2 ≤ n) :
    ∃ e : G.Lie ≃+ (G.reducePow p n).ker, ∀ x z, (e z).val = x ↔ G.IsFormalLog p n x z := by
  exact Neron.Impl.exists_formalExp G p hn

def formalExpEquiv (hn : 2 ≤ n) : G.Lie ≃+ (G.reducePow p n).ker :=
  (G.exists_formalExp p hn).choose

/-- The formal exponential `z ↦ exp(p^n z)`. -/
def formalExp (hn : 2 ≤ n) : G.Lie →+ G.pts R :=
  ((G.reducePow p n).ker.subtype).comp (G.formalExpEquiv p hn).toAddMonoidHom

theorem formalExp_eq_iff (hn : 2 ≤ n) (x z) :
    G.formalExp p hn z = x ↔ G.IsFormalLog p n x z :=
  (G.exists_formalExp p hn).choose_spec x z

theorem isFormalLog_formalExp (hn : 2 ≤ n) (z) :
    G.IsFormalLog p n (G.formalExp p hn z) z :=
  (G.formalExp_eq_iff p hn _ _).mp rfl

@[simp] theorem reducePow_formalExp (hn : 2 ≤ n) (z) :
    G.reducePow p n (G.formalExp p hn z) = 0 :=
  (G.formalExpEquiv p hn z).prop

theorem formalExp_range (hn : 2 ≤ n) :
    (G.formalExp p hn).range = (G.reducePow p n).ker := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact G.reducePow_formalExp p hn z
  · intro hx
    obtain ⟨z,hz⟩ := (G.formalExpEquiv p hn).surjective ⟨x,hx⟩
    exact ⟨z,congrArg Subtype.val hz⟩

theorem formalExp_injective (hn : 2 ≤ n) :
    Function.Injective (G.formalExp p hn) :=
  fun _ _ h => (G.formalExpEquiv p hn).injective (Subtype.ext h)

theorem pow_nsmul_formalExp (hn : 2 ≤ n) (m : ℕ) (z) :
    p.val ^ m • G.formalExp p hn z = G.formalExp p (n:=n+m) (by omega) z := by
  symm
  rw [formalExp_eq_iff]
  exact (G.isFormalLog_formalExp p hn z).add_level m

theorem formalExp_tangent (hn : 2 ≤ n) (e : DualNumber R →ₐ[R] R) (z : G.Lie) :
    G.formalExp p hn (e DualNumber.eps • z) =
      p.val ^ n • G.map e.toRingHom e.comp_algebraMap z.val :=
  (G.formalExp_eq_iff p hn _ _).mpr (G.isFormalLog_tangent p _ e z)

theorem map_formalExp [FormalBase p S] (hn : 2 ≤ n) (f : R →+* S) (z) :
    G.map (g:=f) f rfl (G.formalExp p hn z) =
      (G.bc f).formalExp p hn (G.lieBaseChange f z) := by
  symm
  apply ((G.bc f).formalExp_eq_iff p hn _ _).mpr
  exact (G.isFormalLog_formalExp p hn z).bc f

variable {G}

theorem NatHom.app_formalExp [H.IsSmooth] (u : G ⟶ H) (hn : 2 ≤ n) (z) :
    u.app _ (G.formalExp p hn z) = H.formalExp p hn (u.lie z) := by
  symm
  rw [formalExp_eq_iff]
  exact (G.isFormalLog_formalExp p hn z).app u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
