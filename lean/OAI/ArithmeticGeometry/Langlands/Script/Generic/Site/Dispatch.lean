module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.RoutePass
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Launch
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Grid.GridDiagonal
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.StackRank

/-!
# Dispatch from a site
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

namespace Site

variable (H : Site p ζ)

open Stack

abbrev volume : ℝ := len C (bip P.O H.E)

variable (Z : C) (n : ℕ)

private abbrev boxObj := box P.O H.E Z n

private def op (c : Param d) (i : I) := run Z n (H.cross c i)

variable [TorsionLaws]

private def subop (c : Param d) (i : I) (b : H.g.J) :=
  run Z n (p.fan.cross (H.s b) (H.u b) (H.a b i) c)

private theorem out (c : Param d) (i : I) (b : H.g.J) :
    H.op Z n c i ≫ₐ H.boxObj Z n ◁ₐ H.g.out b =
      H.boxObj Z n ◁ₐ H.g.out b ≫ₐ H.subop Z n c i b :=
  run_natural _ _ _ (H.cross_out b c i)

variable [TensorScalar C]

private theorem commute (c : Param d) (i k : I) :
    Commute (H.op Z n c i) (H.op Z n c k) := by
  change H.op Z n c k ≫ₐ H.op Z n c i = H.op Z n c i ≫ₐ H.op Z n c k
  refine H.g.eq_of_out fun b => ?_
  rw [Mor.seq_assoc, out, ← Mor.seq_assoc, out, Mor.seq_assoc]
  conv_rhs => rw [Mor.seq_assoc, out, ← Mor.seq_assoc, out, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·)
    (Stack.commute _ _ (p.fan.central_cross ..) (p.fan.central_cross ..))

omit [TorsionLaws] [TensorScalar C] in
private theorem rate (i : I) (hi : A.Live l i) (b : H.g.J) (hy : 0 < len C Y) :
    P.ρ / len C Y * len C H.D ≤ (len C).rk (∑ k, p.f k P.c₀ • H.a b i k) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hy, H.eval]
  exact (mul_le_mul_of_nonneg_right (P.high i hi) H.pos.le).trans (H.density i b)

variable [TensorMeasured C] {δ L : ℝ}

private theorem ker (hy : 0 < len C Y) (uni : Uni l)
    (launch : p.fan.Launch δ L) (hd : 0 ≤ δ)
    (hv : 0 < H.volume) (hn : L * H.volume ≤ n * (P.ρ / len C Y * len C H.D))
    (hz : 0 < len C Z) (one : len C (H.boxObj Z n) = 1)
    (i : I) (hi : A.Live l i) :
    ∀ᶠ c in (l : Filter _), (len C).sb (H.op Z n c i).ker ≤ δ * len C Y := by
  have ev (b : H.g.J) :=
    launch uni (H.s b) (H.u b) (H.a b i) P.c₀ hv Z hz n (hn.trans
      (mul_le_mul_of_nonneg_left (H.rate i hi b hy) (Nat.cast_nonneg _)))
  filter_upwards [eventually_all.mpr ev] with c hc
  have h := H.g.kernel_bound (H.out Z n c i) hd hc
  rwa [len_tObj, one, one_mul] at h

variable [Division.Laws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

private theorem cost_op (one : len C (H.boxObj Z n) = 1) (c : Param d) (t : T) :
    H.volume * loss (wrap (H.op Z n c)) (A.input t) (A.goal t c) ≤
      n * (p.cost * (ζ * len C H.D)) := by
  have e : wrap (H.op Z n c) = run Z n (wrap (H.cross c)) := by
    refine wrap_eq _ fun i => ?_
    rw [← run_post, wrap_proj, op]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.cost_cross c t) (Nat.cast_nonneg n))
  rw [e, cost_eq, cost_eq, ← run_post, ← run_pre]
  refine (Stack.cost ..).trans ?_
  rw [one, mul_one]

theorem dispatch [AllLengths C] {ε : ℝ}
    (hy : 0 < len C Y) (uni : Uni l)
    (launch : p.fan.Launch (ε / len C Y) L) (he : 0 ≤ ε)
    (hv : 0 < H.volume)
    (hn : L * H.volume ≤ n * (P.ρ / len C Y * len C H.D))
    (cost : n * (p.cost * (ζ * len C H.D)) ≤ H.volume * ε) :
    ∀ᶠ c in (l : Filter _), A.Achieves l c ε := by
  obtain ⟨Z,hz,one⟩ := normalize hv n
  have ev := H.ker Z n hy uni launch (div_nonneg he hy.le) hv hn hz one
  rw [div_mul_cancel₀ _ hy.ne'] at ev
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (ev i))] with c hc
  exact ⟨_, _, one, H.commute Z n c, hc, fun t =>
    le_of_mul_le_mul_left ((H.cost_op Z n one c t).trans cost) hv⟩

end Site

end OAI.ArithmeticGeometry.Langlands.Script.Generic
