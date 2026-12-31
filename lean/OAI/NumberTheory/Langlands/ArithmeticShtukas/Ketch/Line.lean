module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Twin
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Lag trajectories

A horizontal leg's timing data. The width and motion are allowed to
depend on the full output index. Admissibility permits us to present the
timing also as an extra (lag-motion, then draw, then arbitrary continuation),
so that under the trial hypothesis the charge is simply reading the tips.
Thus we can apply the extra calculation even if the actual width in a
geometric argument agrees with the desired width only propositionally.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}

structure Line {N : ℕ} (s : Stage N) (U : UFrame I) (V : UFrame J) where
  leg : U.Branch V
  k : J → s.Packet → ℤ
  W : J → ℝ

namespace Line

variable {N : ℕ} {s : Stage N} {M : Type} {Y : UFrame M}

def run (c : I → Multiplier) (b : U.Branch Y) (k : M → s.Packet → ℤ)
    (n : (Draw.frame Y).Branch V) : Line s U V where
  leg := b.trans ((Draw.after _).trans n)
  k := k ∘ Sigma.fst ∘ n.base
  W := Draw.width (c ∘ b.base) ∘ n.base

def Realizes (r : Line s U V) (c : I → Multiplier) : Prop :=
  ∃ (M : Type) (Y : UFrame M) (b : U.Branch Y), ∃ k n, Lags.Fresh b k ∧ r = run c b k n

abbrev before (r : Line s U V) (b : Y.Branch U) : Line s Y V :=
  ⟨b.trans r.leg, r.k, r.W⟩

variable {r : Line s U V}

lemma Realizes.before (b : Y.Branch U) {d : M → Multiplier}
    (h : r.Realizes (d ∘ b.base)) : (r.before b).Realizes d := by
  obtain ⟨_, _, u, k, n, fr, rfl⟩ := h
  exact ⟨_, _, b.trans u, k, n, fr.before, rfl⟩

variable {c : I → Multiplier}

lemma Realizes.fresh (h : r.Realizes c) : Lags.Fresh r.leg r.k := by
  obtain ⟨_, _, u, k, n, fr, rfl⟩ := h
  exact fr.trans ((Draw.after _).trans n)

lemma Realizes.far (h : r.Realizes c) : r.leg.Far r.W := by
  obtain ⟨_, Y, u, k, n, fr, rfl⟩ := h
  have hf : (Draw.after Y).Far (Draw.width (c ∘ u.base)) :=
    Eventually.of_forall (Draw.tendsto Y _)
  exact (hf.post n).pre u

end Line

namespace Twin

variable {N : ℕ} {s : Stage N}

abbrev line (t : Twin s U V) (e : Bool) : Line s U (Draw.frame V) :=
  ⟨t.leg, t.k e ∘ Sigma.fst, t.W⟩

lemma Good.realizes {t : Twin s U V} (h : t.Good) (e : Bool) :
    (t.line e).Realizes t.c :=
  ⟨J, V, t.b, t.k e, .id _, h.fresh e, rfl⟩

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
