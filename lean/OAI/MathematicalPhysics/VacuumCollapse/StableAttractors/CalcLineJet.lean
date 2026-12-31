module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOfLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Limits of jets

* Recognition via `of_line_jet`.
* Recognition lets us promote convergence of partials to convergence
  of jets: limit field really gives the jet of the limit function.
  Need convergence on halos; for uniform limits on lines we bridge
  to ordinary filters by `cur_prod`.
* Hence a compactness theorem `exists_cvJet`, giving convergent jets
  given ordinary symbol bounds through one additional order, for a
  proper target.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped EO

open Filter Topology Metric
open scoped FastAdditive

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Axes E ι] [Fintype ι] {s : Set E} {k : ℕ∞}

section Diagonal

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]

/-- Also available as `Spillover.uniform` (explicit `p`, `Calc.Spillover`,
which has some related helpers too). -/
theorem ev_follows_uniform {p : ℋ (α → Prop)}
    (h : ∀ x : ℋ α, Follows x l → Ev (p x)) :
    ∃ s ∈ l, Ev (∀ x ∈ s, p x) :=
  Spillover.uniform p h

theorem cur_prod {p : Cur × α → Prop}
    (h : ∀ x : ℋ α, Follows x l → Ev (p (inferInstance, x))) :
    ∀ᶠ z in (curU : Filter Cur) ×ˢ l, p z := by
  obtain ⟨s, hs, he⟩ := ev_follows_uniform (p := fun x => p (inferInstance, x)) h
  exact mem_prod_iff.mpr ⟨_, he, s, hs, fun z hz => hz.1 z.2 hz.2⟩

end Diagonal

section Limits

theorem continuousAt_of_cv {α β : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [PseudoMetricSpace β] {x : α} {f : ℋ (α → β)} {g : α → β}
    (h : ∀ y : ℋ α, Cv y x → Cv (f y) (g x))
    (hc : ∀ᶠ z in 𝓝 x, Cv (f z) (g z)) :
    ContinuousAt g x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, he⟩ := ev_follows_uniform (l := 𝓝 x)
    (p := fun y => f y ∈ closedBall (g x) (ε/2))
    (fun y hy => (h y hy).ev (closedBall_mem_nhds _ (half_pos hε)))
  filter_upwards [hs, hc] with z hz hcz
  have hb := hcz.mem_closed isClosed_closedBall (he.mono fun hi => hi z hz)
  exact lt_of_le_of_lt hb (half_lt_self hε)

theorem hasDeriv_of_cv {f f' : ℋ (ℝ → F)} {g g' : ℝ → F} {t : ℝ}
    (h : ∀ u : ℋ ℝ, Cv u t → Cv (f' u) (g' t) ∧ Ev (HasDerivAt f (f' u) u))
    (hc : ∀ᶠ v in 𝓝 t, Cv (f v) (g v) ∧ Cv (f' v) (g' v)) :
    HasDerivAt g (g' t) t := by
  have ht : ContinuousAt g' t :=
    continuousAt_of_cv (fun u hu => (h u hu).1) (hc.mono fun _ => And.right)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := @f') ?_
    (cur_prod (fun u hu => (h u hu).2)) (hc.mono fun _ => And.left)
  rw [Metric.tendstoUniformlyOnFilter_iff]
  refine fun ε hε => cur_prod fun u hu => ?_
  exact ((Cv.post hu ht).dist (h u hu).1).eventually (gt_mem_nhds (by simpa))

end Limits

theorem cvJet_of_pds_limits {f : ℋ (E → F)} {d : List ι → E → F}
    (hs : IsOpen s)
    (hu : ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ → UCAt k f x)
    (h : ∀ w, w.length ≤ k → ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ → Cv (pds w f x) (d w x₀)) :
    ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ → CvJet k f x (d []) x₀ := by
  have hc (w : List ι) (hw : w.length ≤ k) : ContinuousOn (d w) s :=
    fun x hx => (continuousAt_of_cv (h w hw x hx)
      (eventually_of_mem (hs.mem_nhds hx) fun y hy => h w hw y hy y cv_const)).continuousWithinAt
  have hd (i : ι) (w : List ι) (hw : w.length + (1 : ℕ∞) ≤ k) (x : E) (hx : x ∈ s) :
      HasLineDerivAt ℝ (d w) (d (i :: w) x) x (axis E i) := by
    let L : ℝ → E := fun t => x + t • axis E i
    have he : L 0 = x := by simp [L]
    have hs' : L 0 ∈ s := by rwa [he]
    have ht : ContinuousAt L 0 := by unfold L; fun_prop
    change HasDerivAt (d w ∘ L) _ _
    rw [show d (i :: w) x = d (i :: w) (L 0) by rw [he]]
    apply hasDeriv_of_cv (f := pds w f ∘ L) (f' := pds (i :: w) f ∘ L)
      (g' := d (i :: w) ∘ L)
    · intro u hu'
      refine ⟨h _ (by simpa) _ hs' _ (hu'.post ht), ?_⟩
      have reg := (hu _ hs' _ (hu'.post ht)).pds w (l := 1) (by enat_omega)
      exact (reg.diff le_rfl).mono fun h =>
        line_shift (h.hasFDerivAt.hasLineDerivAt _)
    · filter_upwards [ht.eventually (hs.mem_nhds hs')] with t ht
      exact ⟨h _ (by enat_omega) _ ht _ cv_const, h _ (by simpa) _ ht _ cv_const⟩
  obtain ⟨hr, hp⟩ := of_line_jet hs d hc hd
  intro x₀ hx₀ x hx
  refine ⟨hu x₀ hx₀ x hx, hr _ hx₀, fun w hw => ?_⟩
  rw [hp w hw hx₀]
  exact h w hw _ hx₀ x hx

variable {f : ℋ (E → F)}

theorem exists_cvJet [ProperSpace F] (hs : IsOpen s)
    (hf : ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ →
      ordinary.Sym (k+1) f x (fun _ => 1) 1) :
    ∃ g : E → F, ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ → CvJet k f x g x₀ := by
  have h (w : List ι) (hw : w.length ≤ k) (x₀ : E) (hx₀ : x₀ ∈ s) :
      ∃ d : F, ∀ x : ℋ E, Cv x x₀ → Cv (pds w f x) d := by
    have hu (x : ℋ E) (hx : Cv x x₀) :
        ordinary.Sym 1 (pds w f) x (fun _ => 1) 1 := by
      simpa using (hf _ hx₀ x hx).pds w (l := 1) (by enat_omega)
    obtain ⟨d, hd⟩ := (hu x₀ cv_const).val.exists_cv
    refine ⟨d, fun x hx => ?_⟩
    have hm : ordinary.Dom (pds w f x - pds w f x₀) (1 * ‖x - x₀‖) := by
      refine Gauge.dom_segment fun z hz => ?_
      have h := hu z (cv_segment cv_const hx hz)
      exact ⟨h.uc.diff le_rfl, fun i => by
        simpa using (h.pd i (l := 0) (by simp)).val⟩
    have hm' := hm.cv_zero (by simpa using (hx.sub (cv_const (a := x₀))).norm)
    simpa using hm'.add hd
  choose! d hd using h
  exact ⟨d [], cvJet_of_pds_limits hs
    (fun x₀ hx₀ x hx => (hf x₀ hx₀ x hx).uc.lower (by simp)) hd⟩

theorem cvJet_of_pointwise [ProperSpace F] (hs : IsOpen s)
    (hf : ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ →
      ordinary.Sym (k+1) f x (fun _ => 1) 1)
    {g : E → F} (hg : ∀ x ∈ s, Cv (f x) (g x)) :
    ∀ x₀ ∈ s, ∀ x : ℋ E, Cv x x₀ → CvJet k f x g x₀ := by
  obtain ⟨g', h⟩ := exists_cvJet hs hf
  intro x₀ hx₀ x hx
  refine (h x₀ hx₀ x hx).congr (Ev.all EventuallyEq.rfl) ?_
  filter_upwards [hs.mem_nhds hx₀] with y hy
  exact tendsto_nhds_unique (hg y hy) (h y hy y cv_const).val

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
