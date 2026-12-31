module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Loan
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.SignalPair
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Loan
import Mathlib.Tactic.Ring

/-!
# Factoring cell masks for sampling

We need quantitative control of a normalized matrix entry on
a double-anchor slot. At critical rectangles this becomes a
quantitative problem on sections. Here we factor the label through
unary labels, reducing the estimate to contributions from unary
errors (small-amplitude arrays) against constants approximating
the two factors. Later we implement the quantitative estimate
via finite-stage unary patching budgets.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open Filter Studio Scale CX
open Real (exp)

/-- Small amplitude, with the threshold we will use for unary errors. -/
def Crumbs {I : ℕ → Type} (x : Aqp I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, |x.val n i| ≤ crumb n

lemma approximate {I : ℕ → Type} (f : ∀ n, I n → ℝ) (r : ℝ)
    (hf : ∀ᶠ n in uf.f, ∀ i, |f n i - r| ≤ crumb n) :
    ∃ x : Aqp I, Crumbs (x - Aqp.const I r) ∧ x.val = f := by
  suffices h : f ∈ Aqp I from ⟨⟨f,h⟩, hf, rfl⟩
  rw [mem_Aqp, Selector.test_qp]
  refine ⟨uf.std (1 + |r|), qp_std _, ?_⟩
  have le : ∀ᶠ n in uf.f, crumb n ≤ 1 := by growth unfold [crumb] [huge_N]
  have eq : ∀ᶠ n in uf.f, (uf.std (1 + |r|)).rep n = 1 + |r| :=
    UFrame.Germ.rep_cls _
  filter_upwards [hf, le, eq] with n h le e i
  rw [e]
  simpa using (abs_add_le (f n i - r) r).trans (add_le_add ((h i).trans le) le_rfl)

/-- QP array for exponential normalization. -/
def speed (I : ℕ → Type) (r : ℝ) : Aqp I :=
  ⟨fun n _ => exp (r * rayLag n), by
    rw [mem_Aqp]
    intro p
    rw [p.eval_uniform (fun n => exp (r * rayLag n))]
    growth unfold [rayLag] [huge_N]⟩

lemma speed_cancel (I : ℕ → Type) (r : ℝ) : speed I (-r) * speed I r = 1 := by
  apply Subtype.ext
  funext n i
  exact (Real.exp_add _ _).symm.trans (by simp)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : ℕ → Type}
  {l : ℕ} [Fact l.Prime] {J : Type} [Fintype J] [DecidableEq J]
  (p : Duo I K) (r : Rotor K l J) (v : K)

/-- Sample condition, on each tooth, at row-dependent centers. -/
def Captures : Prop :=
  ∃ t : RowSeq I ℝ, ∀ᶠ n in uf.f,
    (∀ i : Duo.single p.a p.u n, rayL r n (t n i.1) (Duo.label p.a p.u i)) ∧
    (∀ i : Duo.single p.b p.u n, rayR r n (t n i.1) v (Duo.label p.b p.u i))

private def early (j k : J) (t : ℝ) (z : TimeGroup K) :=
  exp (r.rate * (z.1.toAdd - t)) * r.U z.2 j k

private def late (j k : J) (t : ℝ) (z : TimeGroup K) :=
  exp (-r.rate * (z.1.toAdd - t)) * r.U z.2⁻¹ j k

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma formula (sound : r.Sound) (j k : J) (t u : ℝ) (x y : TimeGroup K) :
    exp (r.rate * u) * (∑ h, early r j h t x * late r h k (t - u) y) =
    r.X (x*y⁻¹) j k := by
  rw [sound.X_time, Prod.snd_mul, Prod.snd_inv, sound.U_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [early, late, mul_mul_mul_comm (exp _) (r.U _ _ _) (exp _),
    ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv]
  ring_nf

theorem factoring (sound : r.Sound) (cap : Captures p r v) (j k : J) :
    ∃ (a : J → Aqp (Duo.single p.a p.u)) (b : J → Aqp (Duo.single p.b p.u))
      (z : Aqp p.cells),
      (∀ h, Crumbs (a h - Aqp.const _ ((1 : Matrix J J ℝ) j h))) ∧
      (∀ h, Crumbs (b h - Aqp.const _ (r.U v h k))) ∧
      (∀ n i, z.val n i = r.X (p.ζ i) j k) ∧
      speed p.cells (-r.rate) * z = ∑ h, p.ofLeft (a h) * p.ofRight (b h) := by
  obtain ⟨t, cap⟩ := cap
  choose a ca ea using fun h => approximate
    (fun n i => early r j h (t n i.1) (Duo.label p.a p.u i))
    ((1 : Matrix J J ℝ) j h)
    (by
      filter_upwards [cap, to_crumb r.rate ((1 : Matrix J J ℝ) j h)] with n cap near i
      exact near _ _ (cap.1 i).1 ((cap.1 i).2 j h))
  choose b cb eb using fun h => approximate
    (fun n i => late r h k (t n i.1 - rayLag n) (Duo.label p.b p.u i))
    (r.U v h k)
    (by
      filter_upwards [cap, to_crumb (-r.rate) (r.U v h k)] with n cap near i
      exact near _ _ (cap.2 i).1 ((cap.2 i).2 h k))
  refine ⟨a, b, speed p.cells r.rate * (∑ h, p.ofLeft (a h) * p.ofRight (b h)),
    ca, cb, ?_, by rw [← mul_assoc, speed_cancel, one_mul]⟩
  intro n i
  let obs : Aqp p.cells →+* ℝ := {
    toFun z := z.val n i
    map_zero' := rfl
    map_one' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
  }
  change obs (speed p.cells r.rate * ∑ h, p.ofLeft (a h) * p.ofRight (b h)) = _
  rw [map_mul, map_sum, Duo.ζ, ← formula r sound j k (t n i.1) (rayLag n)]
  apply congrArg (exp (r.rate * rayLag n) * ·)
  refine Finset.sum_congr rfl fun h _ => ?_
  change (a h).val n (p.left i) * (b h).val n (p.right i) = _
  rw [ea, eb]; rfl

variable {E : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Scale.Transfer E κ}
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (E n).R (V n)]
  {P : ∀ n, ℝ → Set (V n)}
  {Y : Type} [AddCommGroup Y] [Module T.target.R Y]
  {g : Gauge E P} (W : Window (g.ball T) Y)

theorem loss (sound : r.Sound) (cap : Captures p r v)
    (f : Aqp p.cells →+* Module.End T.target.R Y)
    (cheap : ∀ c, Loan W W (f (Aqp.const _ c)) 1)
    (left : ∀ x, Crumbs x → Loan W W (f (p.ofLeft x)) allowance)
    (right : ∀ x, Crumbs x → Loan W W (f (p.ofRight x)) allowance)
    (j k : J) :
    ∃ z : Aqp p.cells, (∀ n i, z.val n i = r.X (p.ζ i) j k) ∧
      Loan W W (f (speed p.cells (-r.rate) * z - Aqp.const _ (r.U v j k))) allowance := by
  obtain ⟨a, b, z, ca, cb, ez, fac⟩ := factoring p r v sound cap j k
  refine ⟨z, ez, ?_⟩
  let δ := (1 : Matrix J J ℝ)
  have e : r.U v j k = ∑ h, δ j h * r.U v h k :=
    (congrArg (fun m => m j k) (one_mul (r.U v))).symm
  rw [fac, e, map_sum, ← Finset.sum_sub_distrib, map_sum]
  apply Loan.sum
  · have h := left _ (ca j)
    simpa using h.sub h
  intro h
  rw [map_sub, map_mul (Aqp.const _), map_mul, map_mul]
  have l := left _ (ca h)
  have r := right _ (cb h)
  rw [map_sub, map_sub] at l r
  exact product_error l r (cheap _) (cheap _)

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
