module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction

/-!
# Evolution ingredients for slab stability

* `MaxAPI` — solving the linear Maxwell system with integral gauge;
  weighted estimate; time-strip gain for high-frequency fields.
* `EvolveAPI` — regular continuation principle for the nonlinear
  projected system.

On a slab in the tube setup. These ingredients are used to upgrade the
high-frequency parametrix to an exact continuation; compare ADS, retarded
reduction (aprobe) and a priori estimates (atube).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

namespace Maxwell

variable [Setup] [UIdx]

/-- The first-order equation. -/
def Law (m : Fld Mtx) (u : Fld Pot) (F : Fld MaxA) : Prop :=
  slab.EqOn (fun x => antiAt (m x) (edge₁ u x)) F

/-- The longitudinal mode measured by the retarded kernels. -/
def gauge (u : Fld Pot) : Fld Pot :=
  edge₀ (H₁.send u)

end Maxwell

open Maxwell

class MaxAPI : Prop where
  /-- Solvability on a slab. Includes the sector support property. -/
  solve [Setup] [UIdx] (h : Span)
      {m : Fld Mtx} (hm : Fine m) (hr : ∀ x ∈ slab, m x ∈ port.range)
      {F : Fld MaxA} (hF : Quiet F) :
    ∃ u, Quiet u ∧ Law m u F ∧ slab.EqOn (gauge u) 0 ∧
      ∀ [Load], Sound → (∀ x ∈ slab, dist (m x) (frame x) ≤ sail) →
        ∀ a ∈ Set.Ioc 0 5, ∀ c ∈ Set.Ico 1 2,
        (sector a c).EqOn F 0 → (sector a c).EqOn u 0

  /-- Constant in front of the source and threshold for λ
  both depend only on the setup (including geometric margins). -/
  energy [Setup] :
    ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], Span →
      ∀ (m : Fld Mtx), Fine m → (∀ x ∈ slab, m x ∈ port.range) →
      ∀ (u : Fld Pot), Quiet u →
      ∀ (F : Fld MaxA), Fine F → Law m u F →
      ∀ Λ : ℝ, 0 < Λ → (∀ i x, x ∈ slab → C * ‖pd i m x‖ ≤ Λ) →
      Λ * mass Λ u ≤ Λ * mass Λ (gauge u) + C * mass Λ F

  /-- On an effectively high-frequency field (equal to its short-range
  projection up to a gain), gain in strips even if first derivatives of
  coefficients have subpower losses. -/
  strip [Setup] [Ready]
      {m : HF Mtx} (hm : Ev (Fine m)) (hr : Ev (∀ x ∈ slab, m x ∈ port.range))
      (hd : ∀ i (x : Hy (V 4)), Ev (x ∈ slab) → Size 0 (pd i m x))
      {u : HF Pot} (hu : Ev (Quiet u)) (hb : Sea 0 u)
      {F : HF MaxA} (hF : Sea 0 F) (he : Ev (Law m u F))
      (ht : Sea 0.1 (u - H₂.run (w^(1.8:ℝ)) (edge₁ u)))
      {γ : ℝ} (hg : 0 < γ) (hle : γ ≤ 0.2) (t : Hy ℝ) :
    Surf {x | |x 0 - t| ≤ w^γ} (γ/4) u

lemma Maxwell.bound [MaxAPI] [Setup] (h : Ev Span)
    {m : HF Mtx} (hm : Ev (Fine m)) (hr : Ev (∀ x ∈ slab, m x ∈ port.range))
    (hd : ∀ i (x : Hy (V 4)), Ev (x ∈ slab) → ‖pd i m x‖ ≲ 1)
    {u : HF Pot} (hu : Ev (Quiet u))
    {F : HF MaxA} (hF : Ev (Fine F)) (he : Ev (Law m u F))
    {Λ : Hy ℝ} (hΛ : Ev (0 ≤ Λ)) (hbig : 1 ≺ Λ) :
    Λ * mass Λ u ≲ Λ * mass Λ (gauge u) + mass Λ F := by
  obtain ⟨C,hC,hbound⟩ := MaxAPI.energy
  have hall (i : Fin 4) : Ev (∀ x ∈ slab, C * ‖pd i m x‖ ≤ Λ) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hs : C * ‖pd i m x‖ ≺ Λ := by vgrow [hd i x hx, hbig]
    exact filter_all _ => (le_abs_self _).trans ((¡hs.lt).le.trans (abs_of_nonneg ¡hΛ).le)
  have hb : Ev (∀ i x, x ∈ slab → C * ‖pd i m x‖ ≤ Λ) :=
    eventually_all.mpr hall
  refine le_bound (c := C+1) (filter_all _ => mul_nonneg ¡hΛ mass_nonneg) ?_
  filter_upwards [h,hm,hr,hu,hF,he,hΛ,hbig.lt,hb] with j hj hm hr hu hF he hn hp hb
  have hp : 0 < Λ := by rw [abs_one,abs_of_nonneg hn] at hp; rarith [hp]
  refine (hbound hj _ hm hr _ hu _ hF he _ hp hb).trans ?_
  rarith [hC*hn*mass_nonneg (Λ := Λ) (f := gauge u), mass_nonneg (Λ := Λ) (f := F)]

/-- The condition on a correction during the homotopy.
Here Y is the target minus the background residual. -/
structure Repair [Setup] [UIdx] [Load] (u : Fld Split)
    (Y : Fld Res) (s : ℝ) (v : Fld Split) : Prop where
  quiet : Quiet v
  knownZero : known.EqOn v 0
  reduced : Reduced (Split.cof ∘ (u+v)) (T (u+v) - T u - s • Y) v

/-- No exit during a homotopy from the zero correction:
then there are smooth solutions to the projected equations
at full strength, continuously in parameters.
The smallness assumption only concerns coframe safety;
`burdenC` is the absolute embedding constant in `burden_embed`. -/
class EvolveAPI : Prop where
  finish [Setup] [UIdx] (h : ∀ p, vary Sound p)
      {k : ℕ} (hk : 20 ≤ k) {δ : ℝ} (hδ : 0 < δ)
      {u : Par → Fld Split} (hu : Family u)
      {Y : Par → Fld Res} (hY : Family Y)
      (hz : ∀ p, vary (known.EqOn (Y p) 0) p)
      (safe : ∀ p x, x ∈ slab → ∀ z : Split, ‖z‖ ≤ burdenC * δ →
        dist (u p x + z).cof (vary (frame x) p) < sail)
      (noexit : ∀ p, ∀ s ∈ Set.Icc 0 1, ∀ v, vary (Repair (u p) (Y p) s v) p →
        burden k v ≠ δ) :
    ∃ v, Family v ∧ ∀ p, vary (Repair (u p) (Y p) 1 (v p)) p ∧ burden k (v p) ≤ δ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
