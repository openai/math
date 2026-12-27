module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation

/-!
# Sliding a marker: scale inequalities and probe data

Probes aligning near safe sources are tested on the lifts in a propagation package.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
open Masks Interp Interp.Propagation BSD.Common Filter

structure Param where
  w : ℚ -- table width
  ρ : ℝ -- marker radius
  η : ℝ -- slack
  r : ℝ -- target depth factor
  L : ℝ -- suppression rate
  J : ℕ -- propagation probe radius (quadratic)
  q : ℝ -- rounding accuracy

variable (p : Param)

structure Param.Valid (K : ℝ) : Prop where
  w : 0 < p.w
  ρ : 0 < p.ρ
  ρ1 : p.ρ ≤ 1
  η : 0 < p.η
  η1 : p.η ≤ 1/3
  r : 1 ≤ p.r
  probe : 1 ≤ p.J
  L : 100 ≤ p.L
  gain : 100*p.L ≤ p.J*p.η*p.w
  q : 4 ≤ p.q
  log : K ≤ p.q
  cost : 4*p.q*K*p.r^2*p.w ≤ 1

def choose (N M : ℕ) : Param where
  w := 1 / (M : ℚ)^50
  ρ := radius N
  η := extra N
  r := (N : ℝ)^8
  L := rate N
  J := M^80
  q := precision N

open scoped BSD.Common.Analytic
open CategoryTheory
variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  (P : Package S U u) (σ : Emb) {n : ℕ+}

/-- Probe function calibrated to shared data near non-bad source points. -/
structure Calibrated (bad : Set (S.Index n)) (c : S.Index n → (P.back σ).scene.D → ℂ)
    (g : (P.back σ).scene.D → (T.X n).pt σ)
    (f : (P.back σ).scene.D → ℂ) : Prop where
  lift : (P.access σ).Lift g
  hol : (P.back σ).scene.Hol f
  bound : ∀ x ∈ (P.back σ).scene.explore (P.K * p.J^2), ‖f x‖ ≤ p.ρ
  eqn : ∀ l : (P.back σ).scene.Word, l.length ≤ P.K * p.J^2 →
    ∀ b, (P.back σ).source.Touches (g ∘ (P.back σ).scene.act l) b → b ∉ bad →
      ∀ x, f ((P.back σ).scene.act l x) = c b x

def Accurate {i : ι} (bad : Set (S.Index n)) (c : S.Index n → (P.back σ).scene.D → ℂ)
    (z : (U i).Index n → ℂ) : Prop :=
  ∀ a, ∃ g f, Calibrated p P σ bad c g f ∧ ((P.back σ).dest i).Touches g a ∧
    z a = f (((P.back σ).dest i).d a.base 0)

def Light (p : Param) {S : DivTable T} (bad : Set (S.Index n)) : Prop :=
  ∑ b, bad.indicator (fun b => (b.mult : ℝ)) b ≤ p.η * T.deg n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
