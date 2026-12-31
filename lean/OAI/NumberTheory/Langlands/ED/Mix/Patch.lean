module

public import OAI.NumberTheory.Langlands.ED.Mix.Patch.Sound
import OAI.NumberTheory.Langlands.SatArrow

/-! # Invariance and monotonicity of budgets -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix.Patch

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X Y : Patch R}

theorem nonneg (X : Patch R) : 0 ≤ X.rank := (len _).sb_nonneg X.u

namespace Match

theorem of_iso {A B : R.Bundle} (i : IsoA A.inB B.inB) (V : A.Cut) :
    Match ⟨A, V⟩ ⟨B, (R.gen.map i.hom).push V⟩ := ⟨i, rfl⟩

theorem rank (h : X.Match Y) : X.rank = Y.rank := by
  obtain ⟨i,e⟩ := h
  rw [Patch.rank, Patch.rank, ← e]
  exact ((len _).sb_push_monic (R.gen.iso i).hom_monic _).symm

theorem d (h : X.Match Y) : X.d = Y.d := by
  obtain ⟨i,e⟩ := h
  rw [Patch.d, Patch.d, ← e]
  exact (X.V.d_push_sat Y.V (R.obj.iso i).hom_isIso.satMono _).symm

theorem budget {n u d} (h : X.Match Y) (hy : Y.Budget n u d) :
    X.Budget n u d := by
  refine ⟨h.rank.trans_le hy.rank, Bundle.d_ne_bot.mp (ne_of_eq_of_ne h.d
    (Bundle.d_ne_bot.mpr hy.rat)), ?_⟩
  obtain ⟨i,e⟩ := h
  intro V hv
  have q := of_iso i V
  have k := hy.sub _ (((R.gen.map i.hom).push_mono hv).trans_eq e)
  refine q.d.trans_le (k.trans ?_)
  rw [show R.rank V.obj = _ from q.rank]
  exact le_rfl

end Match

theorem Budget.mono {n u d} (h : X.Budget n u d)
    {n' u' d'} (hn : n ≤ n') (hu : u ≤ u') (hd : d ≤ d') (hn' : 0 ≤ n') :
    X.Budget n' u' d' := by
  refine ⟨h.rank.trans hu, h.rat, ?_⟩
  intro V hv
  have hv' : R.rank V.obj ≤ X.rank := (len _).sb_mono hv
  exact (h.sub V hv).trans (EReal.coe_le_coe (add_le_add hd (mul_le_mul hn
    (sub_le_sub_right hu _) (sub_nonneg.mpr (hv'.trans h.rank)) hn')))

theorem Sound.transport {I : Type} {U : UFrame I} {S : I → Arith} {u d : ℝ}
    {X Y : ∀ i, Patch (S i)} (h : Sound U Y u d) (k : ∀ᶠ i in U.f, (X i).Match (Y i)) :
    Sound U X u d where
  rank := h.rank.congr' (k.mono fun _ e => e.rank.symm)
  degree := h.degree.congr' (k.mono fun _ e => e.d.symm)
  budget ε he := by
    obtain ⟨n,hb⟩ := h.budget ε he
    exact ⟨n, (k.and hb).mono fun i ⟨e,b⟩ => by rw [e.rank]; exact e.budget b⟩

end OAI.NumberTheory.Langlands.ED.Mix.Patch
