module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shapes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum


open Ops
variable {d : Type}

namespace Band

open MeasureTheory

variable [Fintype d]

def weight (x : PacketSpace d) : ℝ := x.1 ^ (-((Fintype.card d : ℤ)+1))

def mass (b : Band d) : ℝ := ∫ x in b.pts, weight x

theorem meas (b : Band d) : MeasurableSet b.pts := b.compact.measurableSet

theorem integ (b : Band d) : IntegrableOn weight b.pts :=
  (continuous_fst.continuousOn.zpow₀ _ (fun x h => .inl (b.pos x h).ne')).integrableOn_compact b.compact

theorem mass_nonneg (b : Band d) : 0 ≤ b.mass :=
  setIntegral_nonneg b.meas (fun x h => zpow_nonneg (b.pos x h).le _)

@[simp] theorem mass_bot : (⊥ : Band d).mass = 0 := by simp [mass]

theorem mass_zero {b : Band d} (h : volume b.pts = 0) : b.mass = 0 := by
  rw [mass, Measure.restrict_eq_zero.mpr h, integral_zero_measure]

theorem mass_union {a b c : Band d} (h : a.pts = b.pts ∪ c.pts) :
    (b ⊓ c).mass + a.mass = b.mass + c.mass := by
  suffices a.mass - c.mass = b.mass - (b ⊓ c).mass by linarith
  unfold mass
  rw [← setIntegral_sdiff c.meas a.integ (h.symm ▸ Set.subset_union_right),
    ← setIntegral_sdiff (b ⊓ c).meas b.integ Set.inter_subset_left,
    h,Set.union_sdiff_right]
  congr 2
  simp

open Filter in
theorem mass_iInter {a : Band d} {b : ℕ → Band d}
    (h : a.pts = ⋂ n, (b n).pts) (hb : Antitone b) :
    Tendsto (fun n => (b n).mass) atTop (nhds a.mass) := by
  rw [mass,h]
  exact tendsto_setIntegral_of_antitone (fun n => (b n).meas) hb ⟨0,(b 0).integ⟩

theorem null_slice {φ : PacketSpace d →L[ℝ] ℝ} (h : φ ≠ 0) (r : ℝ) :
    volume {x | φ x = r} = 0 := by
  let s : AffineSubspace ℝ (PacketSpace d) :=
    ⟨{x | φ x = r}, by
      intro c p q z a b e
      simp_all⟩
  have : Measure.IsAddHaarMeasure (volume : Measure (PacketSpace d)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure (volume.prod volume : Measure (PacketSpace d)))
  refine Measure.addHaar_affineSubspace volume s fun e => h ?_
  have g (x) : φ x = r :=
    show x ∈ s from e.symm ▸ AffineSubspace.mem_top ..
  exact ContinuousLinearMap.ext (fun x => by simpa using (g x).trans (g 0).symm)

theorem null_inf {a b : Band d} {φ : PacketSpace d →L[ℝ] ℝ} (h : φ ≠ 0)
    {r : ℝ} (ha : ∀ x ∈ a.pts, φ x ≤ r) (hb : ∀ x ∈ b.pts, r ≤ φ x) :
    volume (a ⊓ b).pts = 0 :=
  measure_mono_null (fun _ hx => le_antisymm (ha _ hx.1) (hb _ hx.2)) (null_slice h r)

theorem mass_make [Nonempty d] (I : NonemptyInterval ℝ) (hi) (A : Box d) :
    (make I hi A).mass =
    ((I.fst ^ Fintype.card d)⁻¹ - (I.snd ^ Fintype.card d)⁻¹) /
      Fintype.card d * A.vol := by
  let f := fun r : ℝ => r ^ (-((Fintype.card d : ℤ) + 1))
  have hm : 0 < (Fintype.card d : ℤ) := Int.natCast_pos.mpr Fintype.card_pos
  rw [mass, pts_make, Measure.volume_eq_prod,
    show weight = (fun x => f x.1 * (fun _ => 1) x.2) by funext x; rw [mul_one]; rfl,
    setIntegral_prod_mul f (fun _ => 1), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Icc_pi_toReal A.lo_le_hi]
  apply congrArg (· * A.vol)
  dsimp only [f]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le I.fst_le_snd, integral_zpow]
  · rw [show -((Fintype.card d : ℤ)+1)+1 = -(Fintype.card d : ℤ) by ring]
    rw [zpow_neg,zpow_natCast,zpow_neg,zpow_natCast]
    push_cast
    ring
  · refine .inr ⟨by omega,?_⟩
    rw [Set.uIcc_of_le I.fst_le_snd]
    exact fun h => hi.not_ge h.1



end Band

abbrev Term (P : Shifts d) (n : ℕ) :=
  MvPolynomial (P.Letter ⊕ Fin n) ℚ

universe u

/-- Test algebra before specifying which letter equations hold. -/
structure TestAlg (P : Shifts d) where
  A : Type u
  [ring : CommRing A]
  [alg : Algebra ℚ A]
  square {x : A} : x * x = 0 → x = 0
  letter : P.Letter → A
  W : Band d → Submodule ℚ A
  mono : Monotone W
  empty {x : A} : x ∈ W ⊥ → x = 0
  meet {b c : Band d} {x : A} :
    x ∈ W b → x ∈ W c → x ∈ W (b ⊓ c)
  mul {b c : Band d} {x y : A} :
    x ∈ W b → y ∈ W c → x * y ∈ W (b + c)
  shift {b : Band d} {x : A} (l : P.Letter) :
    x ∈ W b → letter l * x ∈ W (b.shift (P.shape l))

attribute [instance] TestAlg.ring TestAlg.alg

variable {P : Shifts d} {n : ℕ}

def TestAlg.coeff (T : TestAlg P) : P.Poly →ₐ[ℚ] T.A :=
  MvPolynomial.aeval T.letter

def TestAlg.eval (T : TestAlg P) (x : Fin n → T.A) : Term P n →ₐ[ℚ] T.A :=
  MvPolynomial.aeval (Sum.elim T.letter x)

variable [Fintype d]

structure Test (P : Shifts d) where
  n : ℕ
  m : ℕ
  src : Fin n → Band d
  dst : Fin m → Band d
  term : Fin m → Term P n
  net : ∑ j, (dst j).mass < ∑ i, (src i).mass

structure Solves (p : Test P) (T : TestAlg P) (x : Fin p.n → T.A) : Prop where
  ne : x ≠ 0
  mem (i) : x i ∈ T.W (p.src i)
  test (j) : T.eval x (p.term j) ∈ T.W (p.dst j) → T.eval x (p.term j) = 0

/-- Every test solvable on every finite fragment of the equations. -/
def Solvable (P : Shifts d) : Prop :=
  ∀ (p : Test P) (E : Finset P.EqIdx),
    ∃ (T : TestAlg.{u} P) (x : Fin p.n → T.A),
      (∀ e ∈ E, T.coeff (P.rel e) = 0) ∧ Solves p T x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
