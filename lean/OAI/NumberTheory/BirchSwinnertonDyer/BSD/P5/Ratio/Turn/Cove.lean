module
import Mathlib.Analysis.Complex.IsIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Journey
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Unipotent travel via open image
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
open P6.Higher Plate Filter Module
open scoped Topology

variable {ι : Type}

/-- Local conditions on a joint Galois representation. -/
structure Cove (r : GalAbs ℚ → Blocks ι) : Prop where
  one : r 1 = 1
  mul : ∀ᶠ z in 𝓝 ((1, 1) : GalAbs ℚ × GalAbs ℚ), r (z.1*z.2) = r z.1 * r z.2
  turn : ∀ᶠ g in 𝓝 1, r (qbarConj*g*qbarConj⁻¹) = reflect*r g*reflect
  det : ∀ᶠ g in 𝓝 1, ∀ i j, (r g i).det = (r g j).det
  cont : ContinuousAt r 1
  crosses (i) (a b : Fin 2) : a ≠ b → ¬ ∀ᶠ g in 𝓝 1, r g i a b = 0
  apart (i j) (p : Square ℚ_[2]) :
    (∀ᶠ g in 𝓝 1, p * r g i = r g j * p) →
      p = 0 ∨ (i = j ∧ ∃ c : ℚ_[2], p = c • (1 : Square ℚ_[2]))

variable {r : GalAbs ℚ → Blocks ι}

namespace Cove

variable [Finite ι] (h : Cove r)

include h in
/-- Arbitrarily small neighborhoods of identity cover a neighborhood
in the product of special linear groups. -/
theorem cover {P : GalAbs ℚ → Prop} (hp : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), P g) :
    ∀ᶠ x in 𝓝 (1 : Blocks ι), (∀ i, (x i).det = 1) → ∃ g, P g ∧ r g = x := by
  let := Fintype.ofFinite ι
  have tf : Tendsto Prod.fst (𝓝 ((1, 1) : GalAbs ℚ × GalAbs ℚ)) (𝓝 1) := continuous_fst.tendsto _
  obtain ⟨G, o, n, a⟩ := Rzn.exists_small₂ (h.mul.and (tf.eventually (hp.and (h.turn.and h.det))))
  let ρ : G →* Blocks ι := {
    toFun := fun g => r g
    map_one' := h.one
    map_mul' := fun g x => (a g g.2 x x.2).1 }
  have localize {F : Blocks ι → Prop}
      (f : ∀ᶠ x in 𝓝 1, x ∈ MonoidHom.mrange ρ → F x) : ∀ᶠ g in 𝓝 1, F (r g) := by
    rw [← h.one] at f
    filter_upwards [h.cont.eventually f, o.mem_nhds G.one_mem] with g b c
    exact b ⟨⟨g, c⟩, rfl⟩
  have : CompactSpace G := isCompact_iff_compactSpace.mp (G.isClosed_of_isOpen o).isCompact
  have q (g : G) := (a _ g.2 _ g.2).2
  have cρ := continuous_of_continuousAt_one ρ (show ContinuousAt (r ∘ Subtype.val) 1 from
    ContinuousAt.comp (g := r) h.cont continuous_subtype_val.continuousAt)
  have hh : House (MonoidHom.mrange ρ) := {
    closed := (isCompact_range cρ).isClosed
    unit := by rintro _ ⟨g, rfl⟩; exact (Group.isUnit g).map ρ
    inv := by
      rintro _ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      exact (Ring.inverse_unit (Units.map ρ (toUnits g))).symm
    turn := by
      rintro _ ⟨g, rfl⟩
      exact ⟨⟨_, n.conj_mem _ g.2 _⟩, (q g).2.1⟩
    det := by rintro _ ⟨g, rfl⟩; exact (q g).2.2
    crosses := fun i a b ne he => h.crosses i a b ne (localize he)
    apart := fun i j p he => h.apart i j p (localize he)
  }
  filter_upwards [hh.openness] with x b d
  obtain ⟨g, rfl⟩ := b d
  exact ⟨_, (q g).1, rfl⟩

/-- Independent lower shears. -/
def shear (b : ι → ℚ_[2]) : Blocks ι :=
  fun i => 1 + Matrix.single 1 0 (b i)

include h in
theorem lower {P : GalAbs ℚ → Prop} (hp : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ b in 𝓝 (0 : ι → ℚ_[2]), ∃ g, P g ∧ r g = shear b := by
  have c : Continuous (shear : (ι → ℚ_[2]) → Blocks ι) := by
    unfold shear
    apply continuous_pi
    intro i
    apply continuous_const.add
    apply continuous_matrix
    intro a b
    simp [Matrix.single]
    split <;> fun_prop
  have t : Tendsto shear (𝓝 (0 : ι → ℚ_[2])) (𝓝 1) := by
    simpa only [show shear (0 : ι → ℚ_[2]) = 1 by funext; simp [shear]] using c.tendsto 0
  filter_upwards [t.eventually (h.cover hp)] with b hb
  exact hb (by simp [shear, Matrix.det_fin_two])

open MvPolynomial

omit [Finite ι] in
private theorem vanish (p : MvPolynomial ι ℂ)
    (hz : ∀ᶠ b in 𝓝 (0 : ι → ℚ_[2]), eval (dy ∘ b) p = 0) : p = 0 := by
  rw [nhds_pi] at hz
  obtain ⟨_, t, m, k⟩ := mem_pi'.mp hz
  apply funext_set (fun i => dy '' t i) (fun i =>
    (infinite_of_mem_nhds _ (m i)).image dy.injective.injOn)
  intro x hx
  choose b hb e using fun i => hx i (Set.mem_univ _)
  have : dy ∘ b = x := funext e
  rw [←this, map_zero]
  exact k (fun i _ => hb i)

/-- Every tuple of complex shear parameters gives a journey. -/
def journey (h : Cove r) (a : ι → ℂ) : Journey where
  gate f z := ∃ p : MvPolynomial ι ℂ, eval a p = z ∧
    ∀ᶠ g in 𝓝 1, ∀ b, r g = shear b → eval (dy ∘ b) p = f g
  constant c := ⟨C c, by simp, by simp⟩
  add := by
    rintro _ _ _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    refine ⟨p+q, map_add .., ?_⟩
    filter_upwards [hp, hq] with g hp hq b e
    simp [hp b e, hq b e]
  mul := by
    rintro _ _ _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    refine ⟨p*q, map_mul .., ?_⟩
    filter_upwards [hp, hq] with g hp hq b e
    simp [hp b e, hq b e]
  vanish := by
    rintro _ _ ⟨p, rfl, hp⟩ hz
    suffices p = 0 by simp [this]
    apply vanish
    filter_upwards [h.lower (hp.and hz)] with b hb
    obtain ⟨g, ⟨he, hz⟩, e⟩ := hb
    exact (he b e).trans hz

/-- Orbit reading: u and it⋅u are period entries transforming via a block. -/
def Reading (r : GalAbs ℚ → Blocks ι) (i : ι) (t : ℂ) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ v = Complex.I * t * u ∧
    See u (fun g => dy (r g i 0 0)*u + dy (r g i 0 1)*v) ∧
    See v (fun g => dy (r g i 1 0)*u + dy (r g i 1 1)*v)

theorem Reading.travel {i t} (rd : Reading r i t) (a : ι → ℂ) :
    (h.journey a).Travel t (t + a i / Complex.I) := by
  obtain ⟨u, v, ne, e, s, s'⟩ := rd
  have tu : (h.journey a).Travel u u := by
    apply Journey.travel s
    refine ⟨C u, eval_C _, Eventually.of_forall ?_⟩
    intro g b hb
    simp [hb, shear]
  have tv : (h.journey a).Travel v (a i * u + v) := by
    apply Journey.travel s'
    refine ⟨X i * C u + C v, by simp, Eventually.of_forall ?_⟩
    intro g b hb
    simp [hb, shear]
  have hi : Complex.I ∈ alg := mem_alg.mpr (Complex.isIntegral_I ℚ).isAlgebraic
  convert tv.div ((Journey.Travel.alg hi).mul tu) (mul_ne_zero Complex.I_ne_zero ne)
    using 1 <;> rw [e] <;> field_simp
  ring

include h in
theorem independent {t : ι → ℂ} (rd : ∀ i, Reading r i (t i)) :
    AlgebraicIndependent alg t := by
  apply Journey.algebraicIndependent
  intro y
  let a i := (y i - t i)*Complex.I
  refine ⟨h.journey a, Journey.alg_le_stationary _, fun i => ?_⟩
  simpa [a] using (rd i).travel h a

end Cove

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
