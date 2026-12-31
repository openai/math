module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit

-- internal

/-!
# Symbol estimates for ODEs

Main results:
* `BoxField.drift_flow`, `BoxField.drift_ivp`, `BoxField.drift_ivp_var`.
* `sym_prop`, `drift_prop` for linear systems on Banach spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Function Set Filter Gauge
open scoped Topology

variable {G : Gauge} {k : ℕ∞} {s t : ℋ ℝ} {b τ : ℋ (ℝ → ℝ)}
  {P E ι J : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℋ P} {c : ℋ (ι → ℝ)} {m : Mask ι}

/-! ## Nonlinear transport -/

namespace BoxField

variable [Axes E J] [Fintype J]
  {v : ℋ (P → ℝ → E → E)} {d : ℋ (ℝ → J → ℝ)}
  {z : ℋ (ℝ → E)}

-- begin internal

omit [Axes P ι] [Fintype ι] in
private theorem uc_coord {f : ℋ (P → E)}
    (h : ∀ j, UCAt k (fun x => Axes.coord j (f x)) p) : UCAt k f p := by
  have hh : UCAt k (fun x => Axes.repr E (f x)) p := UCAt.pi h
  simpa using hh.clm (Axes.repr E).symm.toContinuousLinearMap

omit [Fintype ι] in
private theorem reg (h : BoxField G k v p z s t c d τ m)
    {r : ℋ ℝ} (hr : Ev (r ∈ uIcc s t)) :
    UCAt k (fun q : P × ℝ × E => v q.1 q.2.1 q.2.2) (p, r, z r) :=
  uc_coord fun i => (h.joint _ hr i).uc

-- end internal

omit [Fintype ι] [Fintype J] in
theorem mono (h : BoxField G k v p z s t c d τ m)
    {r u : ℋ ℝ} (hr : Ev (r ∈ uIcc s t)) (hu : Ev (u ∈ uIcc s r)) :
    BoxField G k v p z u r c d τ m := /-impl-/ by
  have hu' := mem_of_prefix hr hu
  obtain ⟨b, hb, hs⟩ := h.space
  exact ⟨fun a ha => h.joint a (mem_of_subinterval hu' hr ha),
    ⟨b, hb.mono hu' hr, fun a ha => hs a (mem_of_subinterval hu' hr ha)⟩, h.prop.mono hr hu⟩

section
variable (hk : 1 ≤ k) (hb : Mass G b s t)
  (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → G.Dom (b r) (τ r) ∧ ∀ i : J,
    G.Dom (Axes.coord i (v p r (z r))) (τ r / d r i) ∧
    G.Drift k (fun q : P × ℝ × E => Axes.coord i (v q.1 q.2.1 q.2.2))
      (p, r, z r) (Sum.elim c (Sum.elim (fun _ => τ r) (d r))) (b r / d r i) m.left)

include hb h

/-- Constructor from a single Drift bound and a propagator bound (no lower bound on k). -/
theorem of_drift
    (hprop : BoxProp G (fun r => fderiv ℝ (v p r) (z r)) (fun r i => (d r i)⁻¹) s t) :
    BoxField G k v p z s t c d τ m := /-impl-/ by
  refine ⟨?_, ⟨b, hb, ?_⟩, hprop⟩
  · intro r hr i
    obtain ⟨hv, hd⟩ := (h r hr).2 i
    refine (hd.mono ?_).sym hv
    simp only [div_eq_mul_inv]
    exact (h r hr).1.mul_right _
  · intro r hr
    refine ⟨0, fun i => ?_⟩
    have H := ((h r hr).2 i).2.fiber (g := fun q : P × E => (r, q.2))
      (x := z r) (d := d r) ((Fits.const r).prodMk Fits.snd_proj)
    simpa using! H

include hk

open MeasureTheory in
/-- Constructor from a single Drift bound + unweighted Gronwall. -/
theorem of_gronwall
    (hd : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      ∀ i, G.Dom ((d u i)⁻¹) ((d r i)⁻¹))
    (hz : Ev (COn 0 z (uIcc s t)))
    (hg : G.Dom (Real.exp (∫ r in uIcc s t, ‖fderiv ℝ (v p r) (z r)‖)) 1) :
    BoxField G k v p z s t c d τ m := /-impl-/ by
  have hv (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) (i) := ((h r hr).2 i).2.onFiber
  refine of_drift hb h (BoxProp.of_mass ?_ hg hd hb ?_)
  · refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    have reg : UCAt k (uncurry (v p)) (r, z r) :=
      uc_coord fun i => (hv r hr i).uc
    evt [reg.ev_one hk, hz, hr] with reg hz hr
    exact reg.fderiv (f := v p) (hz _ hr) (by simp)
  · -- Extract the weighted-entry bound from first derivatives.
    intro r hr i j
    have hz' (i) := (hv r hr i).curryRight (n := ⊤) (fun _ _ => trivial)
    have hu : UCAt k (v p r) (z r) := uc_coord fun l => (hz' l).uc
    have H := dom_pds (Axes.coord i) hu (hz' i) [j] (by simp) hk trivial
    apply (H.mul_right ((d r j)⁻¹)).mono
    evt []
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, div_eq_mul_inv, mul_assoc]
    by_cases hj : d r j = 0
    · rw [hj, zero_mul, mul_zero, mul_zero, abs_zero]; exact abs_nonneg _
    rw [mul_inv_cancel₀ hj, mul_one]

end

variable {a : ℋ (P → ℝ)} {x : ℋ (P → E)}

/-- Smooth solution germ with a moving anchor. -/
theorem drift_sol {y : ℋ (P × ℝ → E)}
    (h : BoxField G k v p (fun r => y (p, r)) (a p) t c d τ m)
    (hy : ∀ r : ℋ ℝ, Ev (r ∈ uIcc (a p) t) → UCAt k y (p, r) ∧
      Ev (∀ᶠ q : P × ℝ in 𝓝 (p, r),
        HasDerivAt (fun r => y (q.1, r)) (v q.1 q.2 (y q)) q.2))
    (ha : G.Fits k a p c (fun _ => τ (a p)) m)
    (hx : ∀ i, G.Drift k (fun q => Axes.coord i (y (q, a q))) p c ((d (a p) i)⁻¹) m) (i) :
    G.Drift k (fun q => Axes.coord i (y q)) (p, t)
      (Sum.elim c (fun _ => τ t)) ((d t i)⁻¹) m.left := /-impl-/ by
  obtain ⟨b, hb, hs⟩ := h.space
  have : CompleteSpace E := axes_complete
  suffices Along G k v y p (a p) t c m Axes.coord (fun r i => (d r i)⁻¹) b τ from
    this.drift ha hx i
  refine ⟨⟨fun r hr => (hy r hr).1, fun _ => h.reg, fun r hr => (hy r hr).2, ?_, hb, ?_⟩, ?_⟩
  · intro r hr
    exact (h.prop.mono hr (Ev.all left_mem_uIcc)).carriesTo
  · intro r hr g heg hg
    obtain ⟨L, hL⟩ := hs r hr
    refine ⟨L, fun j => ?_⟩
    have H := ((hL j).repoint (heg.mono fun e => congrArg (Prod.mk p) e)).graph (Fits.of_inv hg)
    simpa only [div_eq_mul_inv] using! H
  · intro r hr l hl hz j
    have H := ((h.joint r hr j).lower hl).fiber (g := fun q => (q.2, y q))
      (Fits.snd_proj.prodMk (Fits.of_inv hz))
    simpa only [div_eq_mul_inv] using! H

/-- IVP, parameter-dependent starting time and state. -/
theorem drift_ivp_var
    (h : BoxField G k v p (fun r => flow (v p) (a p) r (x p)) (a p) t c d τ m)
    (hk : 1 ≤ k) (hf : Ev (Flows (v p) (a p) t (x p)))
    (ha : G.Fits k a p c (fun _ => τ (a p)) m)
    (hx : ∀ i, G.Drift k (fun q => Axes.coord i (x q)) p c ((d (a p) i)⁻¹) m)
    (i) :
    G.Drift k (fun q : P × ℝ => Axes.coord i (flow (v q.1) (a q.1) q.2 (x q.1))) (p, t)
      (Sum.elim c (fun _ => τ t)) ((d t i)⁻¹) m.left := /-impl-/ by
  have : CompleteSpace E := axes_complete
  have : CompleteSpace P := axes_complete
  let y : ℋ (P × ℝ → E) := fun q => flow (v q.1) (a q.1) q.2 (x q.1)
  refine h.drift_sol (y := y) ?_ ha (fun i => by simpa [y] using hx i) i
  intro r hr
  have hf' : Ev (Flows (v p) (a p) r (x p)) := by evt [hf, hr]; exact hf.mono hr
  obtain ⟨hu, hg⟩ := ivp_reg hk ha.uc (Fits.of_inv hx).uc hf'
    (fun _ hu => h.reg (mem_of_prefix hr hu))
  refine ⟨hu, ?_⟩
  evt [hg]
  exact hg.mono fun _ hx => hx.hasDerivAt

/-- IVP, fixed start time. -/
theorem drift_ivp
    (h : BoxField G k v p (fun r => flow (v p) s r (x p)) s t c d τ m)
    (hk : 1 ≤ k) (hf : Ev (Flows (v p) s t (x p)))
    (hx : ∀ i, G.Drift k (fun q => Axes.coord i (x q)) p c ((d s i)⁻¹) m) (i) :
    G.Drift k (fun q : P × ℝ => Axes.coord i (flow (v q.1) s q.2 (x q.1))) (p, t)
      (Sum.elim c (fun _ => τ t)) ((d t i)⁻¹) m.left := /-impl-/ by
  exact h.drift_ivp_var (a := fun _ => s) hk hf (.const _) hx i

-- begin internal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Attach extra parameters without losing the hypotheses. -/
private theorem extend {K : Type} [Axes F K] [Fintype K] (q : ℋ F) (e : ℋ (K → ℝ))
    (h : BoxField G k v p z s t c d τ m) :
    BoxField G k (fun q : P × F => v q.1) (p, q) z s t (Sum.elim c e) d τ m.left := by
  refine ⟨?_, ?_, h.prop⟩
  · intro r hr i
    exact (h.joint r hr i).insert q e
  · obtain ⟨b, hb, hs⟩ := h.space
    refine ⟨b, hb, fun r hr => ?_⟩
    obtain ⟨L, hL⟩ := hs r hr
    exact ⟨L, fun i => (hL i).insert q e⟩

-- end internal

/-- Full two-endpoint flow with parameters. -/
theorem drift_flow {x₀ : ℋ E}
    (h : BoxField G k v p (fun r => flow (v p) s r x₀) s t c d τ m) (hk : 1 ≤ k)
    (hf : Ev (Flows (v p) s t x₀)) (hd : Ev (∀ i, d s i ≠ 0)) (i) :
    G.Drift k (fun q : P × ℝ × ℝ × E =>
        Axes.coord i (flow (v q.1) q.2.1 q.2.2.1 q.2.2.2)) (p, s, t, x₀)
      (Sum.elim c (Sum.elim (fun _ => τ s) (Sum.elim (fun _ => τ t) (d s))))
      ((d t i)⁻¹) m.left := /-impl-/ by
  -- Include both endpoints and the state among the parameters; pull back by the diagonal.
  let e : ℋ (Unit ⊕ Unit ⊕ J → ℝ) := Sum.elim (fun _ => τ s) (Sum.elim (fun _ => τ t) (d s))
  have hx (j) : G.Drift k (fun q : P × ℝ × ℝ × E => Axes.coord j q.2.2.2)
      (p, s, t, x₀) (Sum.elim c e) ((d s j)⁻¹) m.left :=
    Drift.coord_self (E := P × ℝ × ℝ × E) (c := Sum.elim c e) (s := (d s j)⁻¹)
      (.inr (.inr (.inr j)))
      (Dom.refl.congr_right (hd.mono fun hd => (inv_mul_cancel₀ (hd j)).symm))
  have H := (h.extend (s, t, x₀) e).drift_ivp_var (P := P × ℝ × ℝ × E) (x := fun q => q.2.2.2)
    hk hf (a := fun q => q.2.1) Fits.snd_proj.fst hx i
  exact H.graph (g := fun q : P × ℝ × ℝ × E => q.2.2.1) Fits.snd_proj.snd.fst

end BoxField

/-! ## Linear transport -/

section Linear

variable [CompleteSpace E] {A : ℋ (P → ℝ → E →L[ℝ] E)}
  {w : ℋ (ℝ → ℝ)} {σ : ℋ ℝ}
  (hb : Mass G b s t)
  (hw : Ev (∀ r ∈ uIcc s t, w r ≠ 0))
  (hprop : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
    G.Dom (prop (A p) u r) (w r / w u))

include hb hw hprop

/-- Propagator, derivative gain σ. The weight w pays for growth or
decay in value, without affecting derivative costs. -/
theorem drift_prop (hσ : G.Dom σ 1)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (uncurry A) (p, r) (Sum.elim c (fun _ => τ r)) (σ * τ r) m.left ∧
      G.Drift k (fun p => A p r) p c (σ * b r) m) :
    G.Drift k (fun q : P × ℝ × ℝ => prop (A q.1) q.2.1 q.2.2)
      (p, s, t) (Sum.elim c (Sum.elim (fun _ => τ s) (fun _ => τ t)))
      (σ * (w t / w s)) m.left := /-impl-/ by
  -- Again include both endpoint variables among the parameters.
  let d : ℋ (ι ⊕ Unit ⊕ Unit → ℝ) := Sum.elim c (Sum.elim (fun _ => τ s) (fun _ => τ t))
  refine (moving_prop
    (P := P × ℝ × ℝ) (p := (p, s, t)) (A := fun q => A q.1) (a := fun q => q.2.1)
    (m := m.left) (τ := τ) (w := w)
    (c := d) (t := t) hb hw hσ hprop ?_ Fits.snd_proj.fst).graph
      (g := fun q : P × ℝ × ℝ => q.2.2) Fits.snd_proj.snd
  intro r hr
  exact ⟨(h r hr).1.insert _ _, (h r hr).2.extra _ _⟩

/-- Propagator estimate including values. -/
theorem sym_prop
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      G.Sym k (uncurry A) (p, r) (Sum.elim c (fun _ => τ r)) (τ r) m.left ∧
      G.Drift k (fun p => A p r) p c (b r) m) :
    G.Sym k (fun q : P × ℝ × ℝ => prop (A q.1) q.2.1 q.2.2)
      (p, s, t) (Sum.elim c (Sum.elim (fun _ => τ s) (fun _ => τ t)))
      (w t / w s) m.left := /-impl-/ by
  have hd := drift_prop (p := p) (A := A) (τ := τ) (c := c) (m := m) (k := k)
    hb hw hprop (σ := 1) Dom.refl (by simpa)
  simp only [one_mul] at hd
  exact hd.sym (hprop _ (Ev.all right_mem_uIcc) _ (Ev.all left_mem_uIcc))

end Linear

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
