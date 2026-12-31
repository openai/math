module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Masked sample bound with endpoint errors from global sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open LinearMap

variable {E : Point}
  {X Y V W Z B L : Type}
  [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  [AddCommGroup V] [Module E.R V] [AddCommGroup W] [Module E.R W]
  [AddCommGroup Z] [Module E.R Z] [AddCommGroup B] [Module E.R B]
  [AddCommGroup L] [Module E.R L]
  {ι : Type} [Fintype ι]

private lemma after (q : Y →ₗ[E.R] W) (g : X →ₗ[E.R] Y)
    (b : B →ₗ[E.R] Y) (h : ker q ≤ range b)
    (hx : E.length X ≠ ⊤) (hb : E.length B ≠ ⊤) :
    E.rk g ≤ E.rk (q ∘ₗ g) + (E.length B).toReal := by
  rw [← E.rk_comp_add q g hx]
  exact add_le_add le_rfl (ENNReal.toReal_mono hb
    ((E.length_mono (inf_le_right.trans h)).trans (E.rk_range_le b)))

private lemma before (r : V →ₗ[E.R] L) (p : X →ₗ[E.R] V)
    (δ : V →ₗ[E.R] Z) (h : ker δ ≤ range p)
    (hv : E.length V ≠ ⊤) (hz : E.length Z ≠ ⊤) :
    E.rk r ≤ E.rk (r ∘ₗ p) + (E.length Z).toReal := by
  have le : (E.length (ker δ)).toReal ≤ E.rk p :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hv (E.length_submodule_le _))
      (E.length_mono h)
  have add := E.rk_sylvester r p hv
  rw [← E.rk_add_length_ker δ hv] at add
  linarith only [add, le, E.rk_le_target δ hz]

/-- A column of readings on the slot V, controlled by finitely many
sample ranks. Lift to X (global sections) with obstruction space Z.
Global sample kernels suffice for killing the readings on V.
Each global sample (target Y) factors the corresponding local sample
up to the cost of kernel controlled by B.

This comparison can be made *on any mask*, by restricting to sections
reducing to the mask. This leads to a bound by a fraction times the
rank of the mask itself, plus endpoint errors. -/
lemma masked_upper
    (hv : E.length V ≠ ⊤) (hx : E.length X ≠ ⊤)
    (hz : E.length Z ≠ ⊤) (hb : E.length B ≠ ⊤)
    (mask : Module.End E.R V)
    (r : V →ₗ[E.R] L)
    (samples : ι → X →ₗ[E.R] Y)
    (localSamples : ι → Module.End E.R V)
    (q : X →ₗ[E.R] V) (q' : Y →ₗ[E.R] W)
    (up : V →ₗ[E.R] W)
    (δ : V →ₗ[E.R] Z) (hδ : ker δ ≤ range q)
    (b : B →ₗ[E.R] Y) (he : ker q' ≤ range b)
    (sq : ∀ i, q' ∘ₗ samples i = up ∘ₗ localSamples i ∘ₗ q)
    (kill : ∀ x, (∀ i, samples i x = 0) → r (q x) = 0)
    {A : ℝ} (ha : 0 ≤ A)
    (tile : ∀ i, A * E.rk (localSamples i ∘ₗ mask) = E.rk mask) :
    A * E.rk (r ∘ₗ mask) ≤ Fintype.card ι * E.rk mask +
        A * ((E.length Z).toReal + Fintype.card ι * (E.length B).toReal) := by
  -- Pullback of q and mask.
  let P := ker (q ∘ₗ fst E.R X V - mask ∘ₗ snd E.R X V)
  let p := snd E.R X V ∘ₗ P.subtype
  let u := fst E.R X V ∘ₗ P.subtype
  have HP := ne_top_of_le_ne_top (E.rk_prod_fin hx hv) (E.length_submodule_le P)
  have square : q ∘ₗ u = mask ∘ₗ p := by
    ext x
    exact sub_eq_zero.mp (mem_ker.mp x.property)
  have hp : ker (δ ∘ₗ mask) ≤ range p := by
    intro v h
    obtain ⟨x,hx'⟩ := hδ (show mask v ∈ ker δ from h)
    refine ⟨⟨(x,v), mem_ker.mpr ?_⟩,rfl⟩
    exact sub_eq_zero.mpr hx'
  have h₀ := before (r ∘ₗ mask) p _ hp hv hz
  rw [comp_assoc, ← square] at h₀
  let g i := samples i ∘ₗ u
  have cmp : E.rk (r ∘ₗ q ∘ₗ u) ≤ ∑ i, E.rk (g i) := by
    refine (E.rk_le_of_ker ?_ HP).trans (E.rk_pi_le g HP)
    intro x h
    exact mem_ker.mpr (kill _ (fun i => congrFun (mem_ker.mp h) i))
  have bound (i) : A * E.rk (g i) ≤ E.rk mask + A * (E.length B).toReal := by
    rw [← tile i, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((after q' _ b he HP hb).trans (add_le_add ?_ le_rfl)) ha
    dsimp only [g]
    rw [← comp_assoc, sq, comp_assoc, comp_assoc, square, ← comp_assoc p mask (localSamples i)]
    exact E.rk_factor up _ p hv
  calc
    _ ≤ A * ((∑ i, E.rk (g i)) + (E.length Z).toReal) :=
      mul_le_mul_of_nonneg_left (h₀.trans (add_le_add cmp le_rfl)) ha
    _ ≤ (∑ _ : ι, (E.rk mask + A * (E.length B).toReal)) + A * (E.length Z).toReal := by
      rw [mul_add, Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun i _ => bound i) le_rfl
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
