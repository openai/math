module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load.Charge
public import OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy.BoxComplete

/-!
# Box cost for both sources
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load

open scoped NNReal
open _root_.Filter Topology

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma prox_c (f : Concave (Score2 L)) {t} (ht : 0 < t) :
    Continuous (f.prox t) := (LipschitzWith.of_dist_le_mul (K := 1) (by
      simpa using f.dist_prox ht)).continuous

variable [Degree.GridAPI.{0}]

lemma dense : Dense {x : Score2 L | x.FiniteStep} := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨_,C,s,_,_,h⟩ := Degree.GridAPI.samples_point x hε
  exact ⟨_, C.finiteStep_point _, by rwa [dist_comm]⟩

private lemma box {w : Score2 L → H} {B : ℝ → Score2 L → ℝ}
    {f : Score2 L → ℝ} (hw : Continuous w)
    (hb : Continuous (Function.uncurry B)) (hf : Continuous f)
    (h : Gallery.Bound w B)
    (e : ∀ x, B 0 x = 2*f x) :
    BoxEnergy Set.univ w (fun x y => f x ≤ y) :=
  BoxEnergy.complete (Gallery.energy hw hb h fun x y he =>
    (e x).trans_le (by gcongr)) dense hw hf

variable [Degree.EnergyAPI.{0}] [CompleteSpace H] (R : Load L H)

lemma continuous_wz : Continuous (layer R.d ∘ R.z) := by
  rw [continuous_iff_continuousAt]
  intro x
  have u := (prox_c R.F one_pos).tendsto x
  exact R.layer_tendsto u ((tendsto_id.dist u).div_const 1)
    (.of_forall fun _ => R.F.slopeLe_prox one_pos _)

lemma energy :
    BoxEnergy Set.univ (layer R.d ∘ R.z) (fun x e => R.σ x ≤ e) := by
  have zero : (0 : Score2 L).Bounded := Score.finiteStep_constant 0 |>.bounded
  have h := Moving.bound _ one_pos (z := fun x => (R.pack x).z 0 0)
    (fun x hx => R.loc 0 hx.bounded zero) R.first_varies
  simp only [R.peak] at h
  intro n
  refine box R.continuous_wz ?_ R.continuous_σ h ?_
  · unfold Function.uncurry price Pack.speed
    simp only [NNReal.coe_zero,zero_mul]
    have := R.continuous_σ
    fun_prop
  · simp [price,Pack.speed]

private lemma second (ρ : ℝ≥0) (hp : 0 < ρ) (x : Score2 L) (hx : x.Bounded) :
    let γ := (ρ:ℝ)/(1+ρ)
    let P := R.pack x
    let f := fun y => γ^2 * (2 * R.σ x + P.speed ρ y ^ 2 / ((R.a:ℝ)*R.b))/2
    Continuous f ∧ BoxEnergy Set.univ (layer R.d ∘ P.z ρ) (fun y e => f y ≤ e) := by
  intro γ P f
  have cz : Continuous (P.z ρ) := by
    rw [show P.z ρ = _ from funext fun y => P.prox ρ y hp]
    exact prox_c _ (inv_pos.mpr (show (0:ℝ)<ρ from hp))
  have cs : Continuous (P.speed ρ) := by unfold Pack.speed; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have pos : 0 < γ := by have : (0:ℝ) < ρ := hp; unfold γ; positivity
  refine ⟨hf, box ?_ ?_ hf (Moving.bound _ pos
    (fun y hy => R.loc ρ hx hy.bounded) (R.second_varies ρ x)) ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    have u := cz.tendsto y
    exact R.layer_tendsto u
      (((cs.tendsto y).add ((tendsto_const_nhds.dist u).const_mul _)).add (tendsto_const_nhds.dist u))
      (.of_forall fun _ => P.slope ρ _)
  · unfold Function.uncurry price
    unfold P at cs
    fun_prop
  · intro y
    simp only [price, f, P, mul_zero, zero_mul, add_zero]
    ring

lemma secant (x y z : Score2 L) (hx : x.Bounded)
    {s C} (hs : 0 < s)
    (h : ∀ r ∈ Set.Icc (0:ℝ) 1,
      dist (interp y z r) ((R.pack x).obj.prox s (interp y z r)) / s ≤ C) :
    dist (layer R.d ((R.pack x).obj.prox s y))
      (layer R.d ((R.pack x).obj.prox s z)) ^ 2 ≤
      dist y z ^ 2 * ((2 * R.σ x + ((R.a:ℝ)*R.b)⁻¹*C^2)/(1+s)^2) := by
  let ρ : ℝ≥0 := ⟨s⁻¹,(inv_pos.mpr hs).le⟩
  have hp : 0 < ρ := inv_pos.mpr hs
  have p (y) : (R.pack x).obj.prox s y = (R.pack x).z ρ y := by
    rw [Pack.prox _ _ _ hp, show (ρ:ℝ) = s⁻¹ from rfl, inv_inv]
  have γ : (ρ:ℝ)/(1+ρ) = (1+s)⁻¹ := by
    change s⁻¹ / (1+s⁻¹) = _
    field_simp
    ring
  obtain ⟨cf,b⟩ := R.second ρ hp x hx
  let e := ((ρ:ℝ)/(1+ρ))^2 * (2 * R.σ x + C^2 / ((R.a:ℝ)*R.b))/2
  rw [p,p]
  refine le_trans (b.dist_sq cf (Set.mem_univ y) (Set.mem_univ z) (e := e) ?_) ?_

  · intro t ht
    have k : (R.pack x).speed ρ (interp y z t) ≤ C := by
      rw [Pack.speed,mul_comm, ← p]
      exact h t ht
    have nn : 0 ≤ (R.pack x).speed ρ (interp y z t) := by unfold Pack.speed; positivity
    unfold e
    gcongr
  · unfold e
    rw [γ,inv_pow]
    exact le_of_eq (by ring)
