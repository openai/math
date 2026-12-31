module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScopeAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ArenaAct
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ArenaInsert
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Images
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TrackTrace

/-!
# Building the cyclic theorem

We obtain `CyclicAction` from realizations and geometric loops.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications MarkCH Step

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {p : Nat.Primes} (l : Atlas F p n)

lemma spherical_map {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ρ : l.J →* Module.End ℂ V) (ρ' : l.J →* Module.End ℂ V')
    (f : V →ₗ[ℂ] V') (hf : ∀ j x, f (ρ j x) = ρ' j (f x))
    {x : V} {roots} (h : Spherical l ρ x roots) : Spherical l ρ' (f x) roots := by
  refine ⟨fun j hj => by rw [← hf, h.stable _ hj], fun v r hr => ?_⟩
  rw [← map_smul, ← h.eigen _ _ hr]
  unfold hecke
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => (hf ..).symm

lemma scope_diagonal (roots : AbovePrime F p → Fin n → ℂˣ) :
    ∃ s, Diagonal l.perm s (roots ∘ l.above) :=
  diagonal_exists fun σ =>
    congrArg roots (l.above_eq_iff.mpr ⟨1, by simp⟩).symm

private lemma circle_card (σ : l.Emb) :
    Nat.card (cycleSet l.perm σ) = Function.minimalPeriod l.perm σ := by
  exact orbit_card ..

private lemma exponent {σ : l.Emb} {r : ℕ} {A : Word n l.Emb}
    (t : Track r (cycleSet l.perm σ) true A) :
    wordDim A = Function.minimalPeriod l.perm σ * (r * (n-r)) := by
  classical
  let := Fintype.ofFinite l.Emb
  rw [wordDim_eq_sum, ← Equiv.sum_comp t.pos]
  simp only [t.get, dim]
  rw [← circle_card, Nat.card_eq_fintype_card]
  simp

private lemma sqrt_pow (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    Real.sqrt (x ^ j) = Real.sqrt x ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Real.sqrt_mul hx, ih, ← pow_succ']

private lemma normalized {σ : l.Emb} {r : ℕ} {A : Word n l.Emb}
    (t : Track r (cycleSet l.perm σ) true A)
    {roots : AbovePrime F p → Fin n → ℂˣ} {s}
    (hs : Diagonal l.perm s (roots ∘ l.above)) :
    tate p.val (wordDim A) * Satake.eigen n (l.above σ).1.Comp
      (Finset.univ.val.map (fun i => (roots (l.above σ) i : ℂ))) r =
      exteriorTrace l.perm σ r s := by
  have hp : (Real.sqrt p.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne'
  rw [hs.exterior, tate, zpow_neg, zpow_natCast, Satake.eigen, l.card, Nat.cast_pow,
    sqrt_pow _ (Nat.cast_nonneg _), Complex.ofReal_pow, ← pow_mul, ← exponent l t,
    inv_mul_cancel_left₀ (pow_ne_zero _ hp)]
  rfl

variable [ChowBM (Base p)] [Biv (Space (Base p))] [Good (pt (Base p))]
  [MarkActionLaws p.val (Base p) n l.Emb]
  [CorrMatrix p.val (Base p) n l.Emb]

theorem GeometricLoops.tracks (h : GeometricLoops l)
    {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : l.J →* Module.End ℂ W} {φ : W}
    {roots} (he : Spherical l ρ φ roots) {s} (hs : Diagonal l.perm s (roots ∘ l.above)) :
    (markArena ρ).TracksEigen (std ρ φ) s := by
  intro σ r A t
  obtain ⟨α, β, ha, hb, act⟩ := h σ r A t
  refine ⟨α, β, ha, hb, ?_⟩
  erw [act ρ φ he.stable, he.eigen _ r t.rank_le, map_smul, smul_smul, normalized l t hs]

variable [ChowPointAPI (Base p)]
  [ChainOrientation p.val (Base p) n l.Emb]
  [ChainOrientationLaws p.val (Base p) n l.Emb]
  [PairProper p.val (Base p) n l.Emb]
  [CorrMatrixLaws p.val (Base p) n l.Emb]
  [Crossing p.val (Base p) n l.Emb]
  [CrossingLaws p.val (Base p) n l.Emb]

theorem buildCyclicAction [NeZero n]
    [CorrMatrixFrob p.val (Base p) n l.Emb]
    [ProperCancel (Space (Base p))]
    (gen : GenerationQ) (ext : ActionExtension.{1}) (sat : SatakeAction.{1})
    (cups : CupSeed p.val (Base p) n l.Emb)
    (flags : RefineSeed p.val (Base p) n l.Emb)
    (loops : GeometricLoops l) :
    CyclicAction l := by
  have images : Images p.val (Base p) n l.Emb :=
    Seeds.images ⟨hasSwapSeed, cups, flags⟩ gen
  exact
    { images := images
      compatible := fun ρ => Arena.compatible_exists (markArena_law ρ) images ext
      generates := @fun _ _ _ _ _ _ _ he hs =>
        Arena.TracksEigen.generates sat (loops.tracks l he hs) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
