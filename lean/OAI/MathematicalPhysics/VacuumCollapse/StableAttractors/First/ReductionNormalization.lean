module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity

-- internal

/-!
# Local limits in punctured-space regularity

These are fields for the Gear API. Relate strip convergence (local
Sobolev convergence at each fixed octave) and convergence of jets on
punctured space. Also a compactness criterion under a high `Ub` bound,
e.g. after scaling. Even if given fields of dyadic periods k varying
to infinity, there is no further loss passing to the limit: take pointwise
limits in an already compact ball allowing nonperiodic fields (membership
at period length 0 means there's *no* periodicity constraint).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Red

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {k : ℋ ℕ} {f : ℋ (X d → E)} {g : X d → E} {n : ℕ} {s C : ℝ}

open Filter Topology -- internal

theorem Gear.StripLim.frost {k' : ℕ}
    (h : StripLim s f g) (hf : Ev (Has k s f)) (hg : Has k' s g)
    (hs : d / 2 + n < s) :
    Frost n f g := /-impl-/ by
  exact fun x₀ hn x hx => DSS.cvJet_of_stripNorm hs (fun i => hf.mono (fun h => h.2.has i))
    hg.2.has h x x₀ hn hx

theorem Red.Frost.stripLim (h : Frost n f g) (hs : s ≤ n) : Gear.StripLim s f g := /-impl-/ by
  exact fun i => (DSS.stripNorm_cv_of_cvJet (fun x y hn hx => h y hn x hx)
    DSS.window_χ i hs).2

theorem Red.Frost.scale {q : ℕ∞} (h : Frost q f g) {a : ℋ ℝ} {b : ℝ}
    (hb : b ≠ 0) (ha : Cv a b) :
    Frost q (Gear.scale a f) (Gear.scale b g) := /-impl-/ by
  intro x₀ hx₀ x hx
  have jet : CvJet q (fun y => a • y) x (fun y => b • y) x₀ :=
    (CvJet.const ha).smul (.id hx)
  exact (h _ (smul_ne_zero hb hx₀) _ jet.val).comp jet

namespace Gear

/-- Strip convergence below an a priori uniform-local bound. -/
theorem stripCompact (h : Ev (Ub s f C)) (hs : d / 2 < s) :
    ∃ g : X d → E, Ub s g C ∧ Has 0 s g ∧ ∀ t < s, StripLim t f g := /-impl-/ by
  obtain ⟨g, ⟨hg0, hg⟩, hc⟩ := exists_cv_mem (DSS.isCompact_ub hs C) (x := f) h
  refine ⟨g, ⟨hg0, hg⟩, ⟨hg0, hg.has (DSS.per_zero_length _)⟩, fun t ht i => ?_⟩
  change Tendsto (fun j => Torus.hnorm t (DSS.loc DSS.χ i (@f j - g))) _ _
  simp_rw [DSS.window_χ.loc_sub]
  refine Torus.tendsto_of_pointwise hs ht (r := C) (h.mono (fun h => h.2 i)) ?_
  exact DSS.window_χ.tendsto_loc (fun x _ => tendsto_pi_nhds.mp hc x) i

/-- Compactness after normalization to *any* scale. -/
theorem normalized (h : Bounded k s f) (hs : d / 2 < s) :
    ∃ C : ℝ, ∀ a : ℋ ℝ, Ev (0 < a) →
      ∃ g : X d → E, Ub s g C ∧ Has 0 s g ∧
        (∀ t < s, StripLim t (scale a f) g) ∧
        (∀ n : ℕ, d / 2 + n < s → Frost n (scale a f) g) := /-impl-/ by
  obtain ⟨M, -, hb⟩ := h
  obtain ⟨C, -, hC⟩ := DSS.ub_dilate (E := E) d s
  refine ⟨C*(M*1), fun a ha => ?_⟩
  have hu : Ev (Ub s (scale a f) (C*(M*1))) := by
    evt [hb, ha]
    refine ⟨?_, hC hb.2.2 ha⟩
    change f (a • (0 : X d)) = 0
    rw [smul_zero]; exact hb.1.1
  obtain ⟨g, hg, hg', hl⟩ := stripCompact hu hs
  refine ⟨g, hg, hg', hl, fun n hn => ?_⟩
  obtain ⟨t, ht, ht'⟩ := exists_between hn
  refine (hl _ ht').frost (k := k) ?_ (k' := 0) ⟨hg'.1, hg'.2.lower ht'.le⟩ ht
  evt [hu, hb, ha]
  exact ⟨hu.1, (hb.1.2.dilate ha).lower ht'.le⟩

end Gear

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
