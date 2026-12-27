module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Tolerance
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Home
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All

/-!
# Applying decision to abelian varieties
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open Abelian BSD.Common
open scoped RepNotation

open Module _root_.Representation Representation
open scoped ComplexConjugate InnerProductSpace

private lemma forget {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ G V) :
    finrank ℂ (ρ →ᵣ ρ) ≤ finrank ℂ V ^ 2 := by
  let f : (ρ →ᵣ ρ) →ₗ[ℂ] (V →ₗ[ℂ] V) :=
    ⟨⟨IntertwiningMap.toLinearMap,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  rw [sq, ← finrank_linearMap]
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective f from IntertwiningMap.toLinearMap_injective ..)

private lemma size_aux (G : AV ℚ) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    G.spec.homDim G.spec ≤ (2 * G.spec.dim)^2 := by
  rw [Trace.Moment.spec_homDim, G.spec_dim,
    ← GS.finrank_intertwiningMap_ρVC _ _ p, ← GS.finrank_VpC _ p]
  exact forget _

private lemma testGap (G F : AV ℚ) :
    G.spec.Isogenous F.spec ↔
      2 * G.spec.homDim F.spec = G.spec.homDim G.spec + F.spec.homDim F.spec := by
  rw [Points.spec_isogenous_iff]
  simp only [Trace.Moment.spec_homDim]
  exact GS.isogenous_iff_finrank_hom ..

variable {I : Type} [Fintype I] [DecidableEq I]
variable (X : I → Voice)

private def key (i : I) (j : I) : ℂ := if j = i then 1 else 0

private lemma mix_key (i) : mix X (key i) = fun z => ((X i).m z : ℂ) := by
  funext z
  simp [mix,key]

variable {i j : I}

private lemma pair_key (hi : (X i).e = 1) (hj : (X j).e = 1) :
    pairing X (key i) (key j) = (X i).A.homDim (X j).A := by
  simp [pairing,key,Choir.multiplicity,hi,hj,gaussian.ordinary _ _ (X i).av (X j).av]

private lemma sq_key (hi : (X i).e = 1) :
    h X (key i) ^ 2 = (X i).A.homDim (X i).A := by
  rw [h_sq, pair_key X hi hi, Complex.natCast_re]

private lemma key_size (hi : (X i).e = 1) :
    h X (key i) ≤ 2*(X i).A.dim := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_key X hi]
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex p
  have h : (X i).A.homDim (X i).A ≤ (2*(X i).A.dim)^2 := size_aux (X i).av.av p
  exact_mod_cast h

private lemma key_diff (hi : (X i).e = 1) (hj : (X j).e = 1) :
    h X (key i-key j) ^ 2 = h X (key i)^2 + h X (key j)^2 - 2 * (X i).A.homDim (X j).A := by
  rw [← h_write,map_sub,norm_sub_rev,norm_sub_sq (𝕜:=ℂ)]
  rw [h_write,h_write,← pairing_write,pair_key X hi hj]
  simp
  ring

private lemma integer_gap {m n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (e : h^2 = (n:ℝ) - m) :
    (m = n ∧ h = 0) ∨ (¬ m = n ∧ 1 ≤ h) := by
  have l : m ≤ n := by exact_mod_cast (by nlinarith : (m:ℝ) ≤ n)
  rcases l.eq_or_lt with rfl|g
  · exact .inl ⟨rfl,by nlinarith⟩
  · have : (m:ℝ)+1 ≤ n := by exact_mod_cast g
    exact .inr ⟨g.ne,by nlinarith⟩

private lemma relation (hi : (X i).e = 1) (hj : (X j).e = 1) :
    Relation X i j (key i) (key j) where
  mix_left := mix_key ..
  mix_right := mix_key ..
  pol := by rw [key_diff X hi hj]; ring
  gap := by
    have iso : (X i).A.Isogenous (X j).A ↔ 2 * (X i).A.homDim (X j).A =
        (X i).A.homDim (X i).A + (X j).A.homDim (X j).A := testGap (X i).av.av (X j).av.av
    rw [iso]
    apply integer_gap (h_nonneg ..)
    rw [key_diff X hi hj, sq_key X hi, sq_key X hj]
    push_cast
    rfl
  left := key_size X hi
  right := key_size X hj

public theorem av_pairs : Pairs := by
  intro J _ Y i j hi hj
  classical
  exact ⟨_, _, relation Y hi hj⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
