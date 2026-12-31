module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Zap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Regatta.Quay
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse

/-!
# Projectors adapted individually to wall branches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap ED Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [Algebra K0 R]
variable {B : Budget R U} {X : Shape B ℝ} {d p f : U} {M : ℕ} [Quartic] [Package]
  [B.Scalar] [NeZero M]

theorem free (h : X.Regular) {x : Label B.Trunc (J M)}
    (hx : Color.of B.quiet x ∈ X.pulse (J M) d 1) :
    Under (pipe X d 0 0) (J.tor M _ x) := by
  refine ⟨_, J.caps_reference x, fun i j => ?_⟩
  rw [J.reference_sum]
  refine sum_mem fun a _ => ?_
  have v : Label.cell x a ∈ pipe X d 0 0 := by
    rw [pipe_base]
    exact h.of_mem_pulse.mp hx a
  simpa using pipe_mul h le_rfl le_rfl v
    (pipe_scalar h d (Cap.ref (J.into M a) i j))

theorem combine_fees (h : X.Regular) (hp : 0 ≤ p) {x y : Line B.Trunc}
    (a : Under (pipe X d p 0) x) (b : Under (pipe X d 0 0) y) :
    Under (pipe X d ((10:ℝ) • p) 0) (x+y) := by

  have c := pipe_cost h d hp (r := 0) le_rfl
  have t := Under.add (F := fun t => pipe X d (t • p) (t*0)) (a := 1)
    (a.mono (pipe_mono h le_rfl (one_smul ℝ p).ge (by simp)))
    (b.mono (pipe_mono h le_rfl (smul_nonneg zero_le_one hp) (by simp))) c zero_le_one
  simpa using t

theorem branch (h : X.Regular)
    {n : Label B.Trunc ℤ} {t : ℝ}
    (hn : ∀ k, (Label.cell n k).val ∈ B.ray .unit d)
    (htn : ∀ s, |(n s : ℝ)| ≤ t) (ht : 1 ≤ t)
    {w : Line R} {η : J M}
    (g : Ground X p (w - tor R (J.into M η))) (hp : 0 ≤ p)
    {x : Label B.Trunc (J M)}
    (hx : Color.of B.quiet x - Color.of B.quiet (n.map (· • η)) ∈ X.pulse (J M) d 1)
    (hf : (120*t^2) • p ≤ f) :
    Under (pipe X d f 0)
      (zap n (map B.truncateAlg w) - J.tor M _ x) := by
  have paid : Under (pipe X d ((12*t^2) • p) 0)
      (zap n (map B.truncateAlg (w - tor R (J.into M η)))) := by
    rw [pipe, neg_zero]
    exact g.lookup h hp ht hn htn
  have label := free h (x := n.map (· • η) - x) (by
    rw [map_sub]
    simpa using neg_mem hx)
  rw [map_sub,map_sub,map_tor,zap_tor] at paid
  rw [map_sub] at label
  have c := combine_fees h (smul_nonneg (by positivity) hp) paid label
  rw [sub_add_sub_cancel, smul_smul, ← mul_assoc] at c
  norm_num at c
  exact c.mono (pipe_mono h le_rfl hf le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
