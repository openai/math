module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi

/-!
# Finite sums of controlled lattices
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Lat

variable {P : Probe.{u}} [P.Saturated]

section Costs

variable {I : Type} [Fintype I] (X Y : I → Lat P) (r : ℝ)

private theorem L_pi : (pi X).L = Part.pi (fun i => (X i).L) :=
  RAb.Part.ext (fun _ => (pi_L ..).trans (Part.pi_apply ..).symm)

private theorem ball_pi :
    (pi X).arch.ball r = Part.pi (fun i => (X i).arch.ball r) :=
  RAb.Part.ext (fun _ => (Part.pi_apply ..).symm)

theorem dcost_pi : (pi X).dcost r = ∑ i, (X i).dcost r := by
  simp only [dcost, Ban.dcost, ← h_pi_finite, Part.pi_bot]
  congr 1
  erw [L_pi, ball_pi]
  apply RAb.Part.ext
  intro _ _
  simp [forall_and]

theorem ccost_pi : (pi X).ccost r = ∑ i, (X i).ccost r := by
  simp only [ccost, Ban.ccost, ← h_pi_finite, Part.pi_top]
  erw [L_pi, ball_pi, Part.pi_add_pi]

theorem denom_mapPi (f : ∀ i, X i ⟶ Y i) : (mapPi f).denom = ∑ i, (f i).denom := by
  simp only [Hom.denom, D, mapPi_arch, Ban.mapPi_hom]
  erw [L_pi, L_pi, Part.preimage_piMap, h_pi_finite]

end Costs

variable {J : Type*} {I : J → Type} {u : J → ℝ} {X Y : ∀ j, I j → Lat P} {Z : J → Lat P}

theorem Controlled.pi [∀ j, Fintype (I j)] (hc : Moderate u (fun j => Fintype.card (I j)))
    (hx : Controlled (fun k : Σ j, I j => u k.1) (fun k => X k.1 k.2)) :
    Controlled u (fun j => Lat.pi (X j)) := by
  obtain ⟨R, hr⟩ := hc.bound
  obtain ⟨Q, hq⟩ := hx
  refine ⟨Q.comp (Growth.id + R), fun t ht j hj => ?_⟩
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (R.nonneg t)
  have hb : ((Finset.univ : Finset (I j)).card : ℝ) ≤ Real.exp (R t) := by
    rw [Finset.card_univ]
    exact (le_abs_self _).trans ((hr j).trans (Real.exp_le_exp.mpr (R.mono hj)))
  simp [dcost_pi, ccost_pi, show 0 ≤ t by linarith]
  exact ⟨sum_err_le hb (fun i _ => (hq _ (ht.trans ht') ⟨j, i⟩ (hj.trans ht')).1),
    sum_err_le hb (fun i _ => (hq _ (ht.trans ht') ⟨j, i⟩ (hj.trans ht')).2)⟩

theorem Controlled.of_pi [∀ j, Finite (I j)]
    (hx : Controlled u (fun j => Lat.pi (X j))) :
    Controlled (fun k : Σ j, I j => u k.1) (fun k => X k.1 k.2) := by
  let := fun j => Fintype.ofFinite (I j)
  obtain ⟨Q, hq⟩ := hx
  refine ⟨Q, ?_⟩
  rintro t ht ⟨j, i⟩ hj
  have h := hq t ht j hj
  rw [dcost_pi, ccost_pi] at h
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩ <;>
    apply Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

theorem tame_ι [∀ j, Finite (I j)] (i : ∀ j, I j) :
    Tame u (fun j => ι (X j) (i j)) :=
  .of_integral (.of_ocost_zero fun _ => Ban.ocost_ι ..) (fun _ => integral_ι ..)

theorem tame_π [∀ j, Finite (I j)] (i : ∀ j, I j) :
    Tame u (fun j => π (X j) (i j)) :=
  .of_integral (.of_ocost_zero fun _ => Ban.ocost_π ..) (fun _ => integral_π ..)

variable [∀ j, Fintype (I j)]

theorem tame_pi_iff {f : ∀ j, Z j ⟶ pi (X j)}
    (hc : Moderate u (fun j => Fintype.card (I j))) :
    Tame u f ↔ Tame (fun k : Σ j, I j => u k.1) (fun k => f k.1 ≫ π (X k.1) k.2) := by
  constructor
  · exact fun h => (h.reindex Sigma.fst).comp (tame_π _)
  · intro h
    refine (Tame.sum (f := fun j i => (f j ≫ π _ i) ≫ ι _ i) hc
      (h.comp (tame_ι _))).congr fun j => ?_
    simp [← Preadditive.comp_sum, pi_total]

theorem tame_pi_iff' {f : ∀ j, pi (X j) ⟶ Z j}
    (hc : Moderate u (fun j => Fintype.card (I j))) :
    Tame u f ↔ Tame (fun k : Σ j, I j => u k.1) (fun k => ι (X k.1) k.2 ≫ f k.1) := by
  constructor
  · exact fun h => (tame_ι _).comp (h.reindex Sigma.fst)
  · intro h
    refine (Tame.sum (f := fun j i => π _ i ≫ ι _ i ≫ f j) hc
      ((tame_π _).comp h)).congr fun j => ?_
    simp [← Category.assoc, ← Preadditive.sum_comp, pi_total]

theorem tame_liftPi_iff {f : ∀ j i, Z j ⟶ X j i}
    (hc : Moderate u (fun j => Fintype.card (I j))) :
    Tame u (fun j => liftPi (f j)) ↔
    Tame (fun k : Σ j, I j => u k.1) (fun k => f k.1 k.2) :=
  tame_pi_iff hc

theorem tame_descPi_iff {f : ∀ j i, X j i ⟶ Z j}
    (hc : Moderate u (fun j => Fintype.card (I j))) :
    Tame u (fun j => descPi (f j)) ↔
    Tame (fun k : Σ j, I j => u k.1) (fun k => f k.1 k.2) := by
  rw [tame_pi_iff' hc]; simp

theorem tame_mapPi_iff {f : ∀ j i, X j i ⟶ Y j i}
    (hc : Moderate u (fun j => Fintype.card (I j))) :
    Tame u (fun j => mapPi (f j)) ↔
    Tame (fun k : Σ j, I j => u k.1) (fun k => f k.1 k.2) := by
  rw [tame_pi_iff hc]
  simp only [mapPi_π]
  exact ⟨fun h => by simpa using (tame_ι Sigma.snd).comp h, fun h => (tame_π _).comp h⟩

theorem tame_pi_pi_iff {K : J → Type} [∀ j, Fintype (K j)]
    {Y : ∀ j, K j → Lat P} {f : ∀ j, pi (X j) ⟶ pi (Y j)}
    (hc : Moderate u (fun j => Fintype.card (I j)))
    (hr : Moderate u (fun j => Fintype.card (K j))) :
    Tame u f ↔ Tame (fun k : Σ j, K j × I j => u k.1)
      (fun k => ι (X k.1) k.2.2 ≫ f k.1 ≫ π (Y k.1) k.2.1) := by
  have hc' : Moderate (fun k : Σ j, K j => u k.1) (fun k => Fintype.card (I k.1)) := by
    obtain ⟨Q, h⟩ := hc
    exact ⟨Q, fun _ => h _⟩
  rw [tame_pi_iff hr, tame_pi_iff' hc']
  exact ⟨fun h => h.reindex (fun k : Σ j, K j × I j => ⟨⟨k.1, k.2.1⟩, k.2.2⟩),
    fun h => h.reindex (fun k : Σ j : Σ j, K j, I j.1 => ⟨k.1.1, k.1.2, k.2⟩)⟩

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
