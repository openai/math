module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Acute

/-! Pair strengthening of the Acute propagation criterion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Filter
open scoped ENNReal Topology

private lemma pi_detect
    {E : Point} {ι J : Type} [Finite J]
    {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
    (P : Point.Transfer (fun _ => E) u s κ)
    {X : ι → J → Type} [∀ i j, AddCommGroup (X i j)] [∀ i j, Module E.R (X i j)]
    {x : P.Obj (fun i => ∀ j, X i j)}
    (h : ∀ j, P.lin (fun _ => LinearMap.proj j) x = 0) :
    x = 0 := by
  apply P.ext
  have irr (j) : ∀ᶠ w in P.env, P.rep x w j = 0 := by
    have z : ∀ᶠ w in P.env, P.rep (0 : P.Obj (fun i => X i j)) w = 0 := P.rep_zero
    filter_upwards [P.rep_lin (fun _ => LinearMap.proj j) x, z] with w a b
    rw [h,b] at a
    exact a.symm
  filter_upwards [eventually_all.mpr irr,P.rep_zero (X:=fun i => ∀ j, X i j)] with w a b
  rw [b]
  exact funext a


section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

def dayEval (n : ℕ) (j : ↥Q.J) :
    (∀ i, (((Q.vx i).slot Q.day).X n).H 1) →ₗ[A.E.R]
      (((Q.vx j).slot Q.day).X n).H 1 := LinearMap.proj j

def PairAcute : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A.E) u s κ) (k : ι → ℕ),
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    ∀ x ∈ P.submodule (fun i => Q.twice.rawTest.goal (k i)),
    ∀ e : Edge Q.J,
      let prev := P.lin (fun i => Q.shave (k i)) (P.lin (fun i => Q.release (k i)) x)
      P.lin (fun i => Q.dayEval (k i) e.x) prev = 0 →
      P.lin (fun i => Q.dayEval (k i) e.y) prev = 0 →
      P.lin (fun i => Q.twice.dayEval (k i) e.x) (P.lin (fun i => Q.twice.shave (k i)) x) = 0

variable {Q} in
lemma PairAcute.acute (h : Q.PairAcute) (card : Q.J.card=4) : Q.Acute := by
  intro _ _ _ _ P k hk hs x hx hp
  refine pi_detect P fun j => ?_
  obtain ⟨e,rfl,_⟩ := Edge.exists_step card j 1 le_rfl (by decide)
  exact h P k hk hs x hx e (by rw [hp,map_zero]) (by rw [hp,map_zero])

end Bench

namespace Criteria

def PairAcute (A : Stage K) (p : ℕ) [Fact p.Prime] (tier : ENV.Staff (A.spools.warp p) I)
    (S : Finset CMP.VPlace) (J : Finset ℕ) : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop, Bench.PairAcute ⟨⟨J,S,b,D⟩,tier⟩

end Criteria

end

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
