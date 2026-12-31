module

public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Average
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Hop
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.HopWidth
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Concentration from vanishing excess

As in the manuscript: compare two splittings of one positive-step
width, nearly along a difference of corresponding marks of two
copies. One gives a quotient and the other a subobject. The
difficult degree term is the cost of that difference row; the
hypothesis on excess over external height makes it small. See
`FundamentalCurve.Renewal.HopWidth` and `FundamentalCurve.Renewal.Hop` for the two estimates.
-/

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith FundamentalCurve.Renewal
open scoped Ac

variable [Division] [Division.Laws] [PencilExtension.{0}]

namespace Scalar.Horizontal

variable {R : Arith}
variable {d : Type} [Fintype d]
variable {s : Scalar R} {A : Diagram d R.B}

omit [Division.Laws] in
private theorem step_maps (ha : s.Horizontal A) (hs : s.Valid) (W : Width d)
    (X : R.B) (i : IsoA (A W) X) (x : d → GaussRat) :
    let P := R.obj (A (W + twice x))
    (∃ f : Mor (R.obj X) (bip P P), f.Monic) ∧
      (∃ g : Mor (bip (R.obj X) (R.obj X)) P, g.Epic) := by
  have hf : SendsShort s.target R.obj := fun _ _ _ _ _ h => h
  have mon := (ha.pencil.sq_short hs.effective .univ hf (Set.mem_univ W) x).monic
  have epi := ha.pencil.sq_epic hs.effective .univ hf (Set.mem_univ (W - twice x))
  let j := R.obj.iso i
  exact ⟨⟨_,j.inv_monic.seq mon⟩, ⟨_,(bip.epic_map j.inv_epic j.inv_epic).seq epi⟩⟩

private theorem gram_step [R.Coherent] (ha : s.Horizontal A) (hs : s.Valid)
    {X : Diagram (d ⊕ d) R.B} (h : s.Product A A X)
    (x : d → GaussRat) (a b : ℚ) :
    let z := GaussRat.toComplex ∘ x
    let y : d ⊕ d → ℂ := GaussRat.toComplex ∘ (a • leftRow x - b • rightRow x)
    (gram X y y).re =
      ((a:ℝ)-b)^2 * (gram A z z).re +
      2*a*b * ((gram A z z).re - ‖s.vec A z‖^2) := by
  intro z y
  have eq : y = ((a:ℝ):ℂ) • leftRow z + (((-b:ℝ)):ℂ) • rightRow z := by
    ext1 i
    cases i <;> simp [y,z,Rat.smul_def, sub_eq_add_neg]
  rw [eq, ha.gram_hyperbolic hs h z a (-b)]
  ring

private theorem step [DeviationAPI] [R.Compatible] (ha : s.Horizontal A) (hs : s.Valid)
    (W : Width d) (x : d → GaussRat) (k a b : ℚ) (hk : a^2 - b^2 = k) :
    let z := GaussRat.toComplex ∘ x
    spread (A (W + k • twice x)) ≤ 8 * spread (A W) +
      4 * (2 * (((a:ℝ)-b)^2 * (gram A z z).re +
        2*a*b * ((gram A z z).re - ‖s.vec A z‖^2))) := by
  intro z
  let X := s.cross A A
  let U := W + k • twice x
  let V := W - k • twice x
  let y : d ⊕ d → GaussRat := a • leftRow x - b • rightRow x
  let P := W.sum W + twice y
  have h : s.Product A A X := ha.product_cross hs ha
  have hx := ha.product ha h
  let spl (S T : Width d) : IsoA (X (S.sum T)) (A S ⊗ₒ A T) :=
    h.splitting.isoAt (Set.mem_univ S) (Set.mem_univ T) rfl
  obtain ⟨g,hg⟩ := (hx.step_maps hs _ _ (spl W W) y).2
  have sub := (hx.step_maps hs _ _ (spl U V) (b • leftRow x - a • rightRow x)).1
  have eq : P = U.sum V + twice (b • leftRow x - a • rightRow x) :=
    hyperbolic W x a b k hk
  rw [← eq] at sub
  obtain ⟨f,hf⟩ := sub
  rw [spread, ha.rank hs, spread, ha.rank hs W]
  refine hop (A W) (A U) (A V) (X P) _ _ ha.pos (ha.rank hs W) (ha.rank hs V)
    ?_ ?_ (f := f) (g := g) hf hg
  · unfold U V
    rw [sub_eq_add_neg, ← neg_smul, ha.avg_add_twice hs, ha.avg_add_twice hs, Rat.cast_neg]
    ring
  · have r : Bundle.rank (X P) = brank (A 0) ^ 2 :=
      (hx.rank hs P).trans (h.rank_zero.trans (sq _).symm)
    have pavg := hx.avg_add_twice hs (W.sum W) y 1
    rw [one_smul, ha.avg_sum hs ha h] at pavg
    change Bundle.avg (X P) = _ at pavg
    erw [← Bundle.avg_mul_rank, r, pavg, ha.gram_step hs h x a b, Rat.cast_one, one_mul]
    rw [add_mul, add_sub_cancel_left, mul_comm]

end Scalar.Horizontal

open Filter Topology

public theorem tendsto_spread_from [DeviationAPI]
    {I : Type} {l : Filter I} {R : I → Arith} [∀ i, Compatible (R i)]
    {d : Type} [Fintype d]
    (s : ∀ i, Scalar (R i)) (A : ∀ i, Diagram d (R i).B) (σ : I → ℝ)
    (hv : ∀ᶠ i in l, (s i).Valid ∧ (s i).Horizontal (A i) ∧ 0 ≤ σ i)
    {V : Width d}
    (h0 : Tendsto (fun i => σ i * spread (A i V)) l (𝓝 0))
    (hG : ∀ r : d → GaussRat,
      let x := GaussRat.toComplex ∘ r
      (∃ K : ℝ, ∀ᶠ i in l, σ i * (gram (A i) x x).re ≤ K) ∧
      Tendsto (fun i => σ i * ((gram (A i) x x).re - ‖(s i).vec (A i) x‖^2)) l (𝓝 0))
    (W : Width d) :
    Tendsto (fun i => σ i * spread (A i W)) l (𝓝 0) := by
  obtain ⟨U,rfl⟩ : ∃ U, W = V + U := ⟨W - V, (add_sub_cancel _ _).symm⟩
  induction U using hop_induction with
  | zero => rwa [add_zero]
  | step W x k ih =>
      rw [← add_assoc]
      obtain ⟨bound, excess⟩ := hG x
      apply tendsto_hop k ih excess bound
      · exact hv.mono fun i h => mul_nonneg h.2.2
          (div_nonneg (Bundle.dAbs_nonneg ..) (brank_nonneg _))
      · intro a b hk
        exact hv.mono fun i h =>
          (mul_le_mul_of_nonneg_left (h.2.1.step h.1 (V + W) x k a b hk) h.2.2).trans
            (le_of_eq (by ring))

public theorem Concentration.of_deviation [DeviationAPI] : Concentration where
  tendsto_spread s A σ hv h0 := tendsto_spread_from s A σ hv h0

end OAI.NumberTheory.Langlands.ED
