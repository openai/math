module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Plan
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Loss

/-!
# A sample at a plan
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac.{0}} [Scalar C] [Abel C] [Measured C] {Y : C}
variable {I T : Type} [Fintype I]
variable {A : Demand d Y I T} {l : Ultrafilter (Param d)} {P : Packet A l}
variable [Phases] [Tensor C] {p : Plan P} {ζ : ℝ}

/-- The finite requests are the chosen packet images and all fan displacement
coefficients. Store sampling conditions in a structure. -/
structure Site (p : Plan P) (ζ : ℝ) where
  D : C
  g : Grid Y D
  s : ∀ b, Reads d D (g.B b)
  u : ∀ b, (s b).z.Rˣ
  tests : g.J → Finset (Row d I)
  pos : 0 < len C D
  small : len C D ≤ 1
  density (i b) : (len C).rk (P.pick P.c₀ i) * len C D ≤
    (len C).rk (P.pick P.c₀ i ≫ₐ g.first b) * len C Y
  left (c v) : v ∈ A.sol c → ∀ b, ∀ r ∈ tests b,
    (s b).x.Pass c r (fun i => g.first b (proj Y i v))
  right (t c v) : (∀ i, proj Y i v ∈ A.dst t i) →
    (∀ b, ∀ r ∈ tests b, (s b).y.Pass c r (fun i => g.out b (proj Y i v))) →
    v ∈ A.goal t c
  leak_mu (t i) : leak g.mu ((A.support i).tensor (A.input t))
    ((tLeft D).sub (A.dst t i)) ≤ ζ * len C D
  loss_disp (t i k j q) :
    loss (g.diag fun b => (s b).disp (P.W+P.W) (u b) (p.fan.l k j q))
      (A.dst t i) (A.dst t i) ≤ ζ * len C D

theorem Plan.site (p : Plan P) (ha : A.Samples) (hz : 0 < ζ) :
    Nonempty (Site p ζ) := by
  classical
  let F := Finset.univ.image fun t : p.K × p.J × p.fan.B => p.fan.l t.1 t.2.1 t.2.2
  have hF : ∀ f ∈ F, f ∈ gamma (P.W + P.W) := by
    intro f hf
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hf
    exact p.fan.mem_l ..
  obtain ⟨D, g, s, u, tests, pos, small, dens, left, right, mu, disp⟩ :=
    ha (fun i => (P.pick P.c₀ i).range) P.m P.pos F hF ζ hz
  refine ⟨⟨D, g, s, u, tests, pos, small, ?_, left, right, mu, ?_⟩⟩
  · simpa only [Length.rk, Mor.range_seq] using dens
  · exact fun t i k j q => disp t i _ (Finset.mem_image.mpr ⟨(k,j,q),Finset.mem_univ _,rfl⟩)

namespace Site

variable (H : Site p ζ)

abbrev E := Vec p.J H.D

/-- Local step coefficients to the sample. -/
abbrev a (b : H.g.J) (i : I) (k : p.K) : Mor P.O H.D :=
  p.a i k ≫ₐ H.g.first b

theorem eval (b : H.g.J) (i : I) (c : Param d) :
    ∑ k, p.f k c • H.a b i k = P.pick c i ≫ₐ H.g.first b := by
  simp only [a, ← Scalar.smul_seq, ← Mor.sum_seq, p.eval]

end Site

end OAI.ArithmeticGeometry.Langlands.Script.Generic
