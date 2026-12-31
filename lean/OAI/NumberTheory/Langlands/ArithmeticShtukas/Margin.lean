module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Spread
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Charges and bounds for the spread
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {v : EraStock G} {p : Spark g} {A : Face}
variable {i j : G.Pad U}

section Basic
namespace Bonus

omit [Serre.Available] in
lemma diff_charge {C : TriCat} (f : ℂ →L[ℝ] ℝ)
    {u v : C → ℂ} (h : IsCharge u) (k : IsCharge v) :
    IsCharge (fun X => f (u X - v X)) := by
  intro X Y Z e
  dsimp only
  rw [h e, k e, ← map_add, add_sub_add_comm]

variable {B C : Bonus D v} (hb : B.Regular p A) (hc : C.Regular p A)
  (f : ℂ →L[ℝ] ℝ)
include hb hc

lemma spread_charge (d ν : I → Multiplier) (hi : G.Works p A i) :
    IsCharge (C := (v.hub D d p.face i).C.triCat) (B.spread C f d ν p A i) :=
  diff_charge f (hb.honest.choose_spec.charge d ν hi)
    (hc.honest.choose_spec.charge d ν hi)

lemma spread_walk (d ν : I → Multiplier)
    (hi : G.Works p A i) (hj : G.Works p A j) (le : i.tempo ≤ j.tempo) :
    (D.walk (v.years d) (G.workPatch p A) p.face A i j).pull
      (B.spread C f d ν p A j) = B.spread C f d ν p A i := by
  unfold spread
  rw [← hb.walk d ν hi hj le, ← hc.walk d ν hi hj le]
  rfl

lemma spread_echo (g : V.Reindex U) (d ν : I → Multiplier)
    {t : Tempo V} (hi : G.Works p A i) (hj : G.Works p A (i.piece g t))
    (s : i.tempo.Sync g t) :
    (D.echo (v.years d) g p.face i.data).pull
      (B.spread C f (d ∘ g) (ν ∘ g) p A (i.piece g t)) = B.spread C f d ν p A i := by
  unfold spread
  rw [← hb.echo g d ν hi hj s, ← hc.echo g d ν hi hj s]
  rfl

end Bonus
end Basic

variable (l : D.BasicLaw) (s : v.Sound) (hp : p.Short)
include s hp

omit [Serre.Available] in
lemma EraStock.Sound.ground (U : UFrame I) (d : I → Multiplier)
    (ha : p.face ⊆ A) :
    (v.years d).Ground (⊤ : TempoBand U) (v.coupon d) g.dimensions (G.workPatch p A) p.face A :=
  ⟨(s U d hp ha).sunrise _, p.nonempty, ha⟩

include l

lemma EraStock.Sound.bench (d : I → Multiplier) (hi : G.Works p A i) :
    (v.hub D d p.face i).P.Bench (p.face.light g.dimensions) :=
  l.base.bench ((s.ground hp U d (hi.pal.1.trans hi.pal.2)).grown hi)

namespace Bonus
open Lab

variable [Price.InitialAPI] {B C : Bonus D v}

lemma Regular.bound (hb : B.Regular p A) {z} (hz : z ∈ (orth p.face).tube) :
    ∃ K, 0 ≤ K ∧ ∀ {I : Type} {U : UFrame I} (d ν : I → Multiplier)
      {i : G.Pad U}, G.Works p A i →
      (v.hub D d p.face i).Funds z K (B.read d ν p A i) := by
  obtain ⟨k,hk,b⟩ := (mem_tube.mp hz).exists_fitsC ((orth p.face).base - z)
  obtain ⟨M,m⟩ := hb.honest
  have hM : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max M 0 * Real.exp (6*(p.face.light g.dimensions : ℝ)*(1+k)),
    mul_nonneg hM (Real.exp_pos _).le, ?_⟩
  intro I U d ν i hi
  have w := s.bench l hp d hi
  have hw := (orth p.face).tube_subset_ctube (orth p.face).base_mem
  exact ((m.funds d ν hi).mono w hw (le_max_left _ _)).cost w
    ((orth p.face).tube_subset_ctube hz) hw hk.le b hM

lemma spread_bound (hb : B.Regular p A) (hc : C.Regular p A)
    (f : ℂ →L[ℝ] ℝ) {z} (hz : z ∈ (orth p.face).tube) :
    ∃ K, 0 ≤ K ∧ ∀ {I : Type} {U : UFrame I} (d ν : I → Multiplier)
      {i : G.Pad U}, G.Works p A i → ∀ X,
      |B.spread C f d ν p A i X| ≤ K * ((v.hub D d p.face i).P.fare z X).m := by
  obtain ⟨M,hM,u⟩ := hb.bound l s hp hz
  obtain ⟨N,hN,w⟩ := hc.bound l s hp hz
  refine ⟨‖f‖ * (M+N), mul_nonneg (norm_nonneg _) (add_nonneg hM hN), ?_⟩
  intro I U d ν i hi X
  rw [← Real.norm_eq_abs, mul_assoc, add_mul, spread]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans (add_le_add (u d ν hi X) (w d ν hi X))) (norm_nonneg f))

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
