module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Substitution principle for identifying principal symbols

We have an assignment of symbols on a target phase space to functions of
source variables. To identify it:

* Form the discrepancy D between actual and expected assignment.
* Test multiplication by coordinates: D should intertwine it with
  multiplication by their target counterparts, modulo errors one order lower.
* Divide out (coordinate − point value) on the source side to reduce to
  known cases (e.g., assignment on coefficients independent of frequency).

Here is the formal lemma, at one phase point and for coordinates with
different degrees. **It gives symbolic estimates on the discrepancy**;
the induction on jet order is important for this. We use it for two kinds
of source functions: symbols on torus phase space (chart transport), and
spectral multiplier functions. See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget}

/-- In estimating the jet of a product, a vanishing factor
means we don't need the highest cost of the other factor. -/
private theorem vanishing {A B C : Hy ℝ} {u : Hy (E → ℝ)}
    {x : Hy E} (hu : AllJetAt b A u x) (hz : Ev (u x = 0))
    {k : ℕ} {f : Hy (E → F)} (hf : AllJetAt b C f x)
    (hi : ∀ j : ℕ, j < k → JetAt b j B f x) :
    JetAt b k (A * B) (fun y => u y • f y) x := by
  induction k generalizing F
  all_goals
    have hv : ‖u x • f x‖ ≲[b] A * B :=
      .trans (y := 0) (.of_ev_eq (hz.mono fun he => by
        rw [he, zero_smul, norm_zero])) .zero
  case zero =>
    refine JetAt.of_order_zero ?_ hv
    simpa only [Nat.cast_zero] using (hu.smul hf 0).cd
  case succ k ih _ _ =>
    have h₁ := ih hf.fderiv (fun j hj => (hi (j + 1) (by omega)).fderiv)
    have h₂ := (hu.fderiv k).bilinear (.smulRightL ℝ E F) (hi k (by omega)) (.const k)
    refine JetAt.of_hasFDerivAt (h₁.add h₂) hv ?_
    filter_upwards [(hu 1).cd, (hf 1).cd] with i g₁ g₂
    rw [Nat.cast_one] at g₁ g₂
    filter_upwards [g₁.eventually (by decide), g₂.eventually (by decide)] with y h₁ h₂
    exact (h₁.differentiableAt one_ne_zero).hasFDerivAt.smul
      (h₂.differentiableAt one_ne_zero).hasFDerivAt

variable {n : ℕ} {S ι : Type} [AddCommGroup S] [Module ℝ S] [Fintype ι]

/-- Test strategy at a target phase point `(x, p)`. `D` is the discrepancy,
`G` is the family of source symbol classes. `M i` multiplication by a source
coordinate, `u i` the target symbol representing the coordinate, `d i` its
degree. `L` the phase size (comparable to the target's `brk`). `move`:
D intertwines the multiplications, modulo one order lower than the crude bound.
`divide`: any symbol splits into a term with good estimate (e.g., independent of
the source frequency), plus coordinate differences times symbols.
The two terms `g,h` allow for different orders after subtraction and division. -/
theorem substitution (x p : Hy (V n))
    (D : Hy (S →ₗ[ℝ] PS n → E)) (G : Hy ℝ → ℝ → Hy S → Prop)
    (d : ι → ℝ) (M : Hy (ι → S → S)) (u : Hy (ι → PS n → ℝ))
    {L : Hy ℝ} (hl : Ev (0 < L)) (hL : ∀ r : ℝ, L ^ r ≐[b] brk p ^ r)
    (hu : ∀ i, SymbolAt b 1 (d i) (u i) x p)
    (crude : ∀ (A : Hy ℝ) m (a : Hy S), G A m a → SymbolAt b A m (D a) x p)
    (move : ∀ (A : Hy ℝ) m (a : Hy S), G A m a → ∀ i, SymbolAt b A (m + d i - 1)
      (fun z => D (M i a) z - u i z • D a z) x p)
    (divide : ∀ (A : Hy ℝ) m (a : Hy S), G A m a → ∃ (c : Hy S) (g h : Hy (ι → S)),
      SymbolAt b A (m - 1) (D c) x p ∧
      (∀ i, G (A / L ^ d i) m (g i)) ∧
      (∀ i, G (A * L ^ (m - d i)) 0 (h i)) ∧
      Ev (a = c + ∑ i, (M i (g i) - u i (x, p) • g i + (M i (h i) - u i (x, p) • h i)))) :
    ∀ (A : Hy ℝ) m (a : Hy S), G A m a → SymbolAt b A (m - 1) (D a) x p := by
  unfold SymbolAt at *
  let t : Hy (PS n → PS n) := fun z => (x + z.1, p + brk p • z.2)
  intro A m a ha k
  induction k using Nat.strong_induction_on generalizing A m a with
  | h k ih =>
    -- D on a product with the variable difference. Applying 'move',
    -- the leading term is D f times a factor vanishing at (x,p),
    -- so we can use induction on one fewer derivative.
    have step (i : ι) (B : Hy ℝ) (r : ℝ) (f : Hy S) (hf : G B r f) :
        JetAt b k (B * brk p ^ (r + d i - 1))
          (fun z => D (M i f - u i (x, p) • f) (t z)) 0 := by
      have uu : AllJetAt b (brk p ^ d i) (fun z => u i (t z)) 0 := by
        simpa only [one_mul] using hu i
      have sm := vanishing (uu.sub (.const uu.val)) (.of_forall (sub_self _))
        (crude B r f hf) (k := k) (fun j hj => ih j hj B r f hf)
      have eq : (brk p ^ d i * (B * brk p ^ (r - 1))) ≲[b] B * brk p ^ (r + d i - 1) := by
        refine .of_ev_eq (.of_forall ?_)
        intro
        rw [mul_left_comm, ← Real.rpow_add (brk_pos _)]
        ring_nf
      refine ((move B r f hf i k).add (sm.mono eq)).congr (.of_forall ?_)
      intro
      apply Eventually.of_forall
      intro z
      have ht : t 0 = (x, p) := by simp [t]
      beta_reduce
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ht, sub_smul]
      simp only [t, sub_add_sub_cancel]
    -- So in the splitting, we get the right estimate on each term.
    obtain ⟨c, g, w, hc, hg, hw, he⟩ := divide A m a ha
    have gi (i : ι) : JetAt b k (A * brk p ^ (m - 1))
        (fun z => D (M i (g i) - u i (x, p) • g i) (t z)) 0 := by
      apply (step i _ _ _ (hg i)).mono
      refine .trans (.mul .rfl (hL _).2) (.trans (.of_ev_eq ?_) (.mul .rfl (hL _).1))
      filter_upwards [hl] with _ hp
      rw [show m + d i - 1 = d i + (m - 1) by ring, Real.rpow_add hp, ← mul_assoc,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne']
    have wi (i : ι) : JetAt b k (A * brk p ^ (m - 1))
        (fun z => D (M i (w i) - u i (x, p) • w i) (t z)) 0 := by
      apply (step i _ _ _ (hw i)).mono
      refine .trans (.mul .rfl (hL _).2) (.trans (.of_ev_eq ?_) (.mul .rfl (hL _).1))
      filter_upwards [hl] with _ hp
      rw [mul_assoc, ← Real.rpow_add hp]
      ring_nf
    let s : Hy (ι → PS n → E) := fun i z =>
      D (M i (g i) - u i (x, p) • g i) (t z) + D (M i (w i) - u i (x, p) • w i) (t z)
    refine ((hc k).add (.sum (s := Finset.univ) (f := s)
      fun i _ => (gi i).add (wi i))).congr ?_
    filter_upwards [he] with _ he
    refine Eventually.of_forall fun z => ?_
    simp only [he, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
