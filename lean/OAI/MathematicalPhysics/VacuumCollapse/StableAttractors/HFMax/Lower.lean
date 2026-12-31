module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Ext -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff

-- internal

/-!
# Retarded Cauchy solution and uniqueness

Localized uniqueness by outflow energy.
Retarded solve via torus extension; we also use energy to ensure the
solution on the torus stays quiet up to any given quiet time of the
source.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

set_option autoImplicit false

open Wave Torus Set
open Ext -- internal

variable {ι : Type}

lemma Domain.dense_through {D : Set (X 4)} {I : Set ℝ} (hd : Domain D) (hl : IsLowerSet I) :
    {x ∈ D | x 0 ∈ I} ⊆ closure (interior {x ∈ D | x 0 ∈ I}) := /-impl-/
  Ext.dense hd hl

lemma eq_pds {S : Set (X 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : X 4 → E} {x} (hx : x ∈ closure (interior S))
    (he : EqOn f g S) (hf : CAt n f x) (hg : CAt n g x) (w : List (Fin 4)) (hw : w.length ≤ n) :
    pds w f x = pds w g x := /-impl-/
  pds_eq_boundary hx he.eventuallyEq_nhdsWithin w (hf.lower hw) (hg.lower hw)

/-! ## Uniqueness -/

section
variable [Fintype ι]

-- begin internal

private lemma homogeneous {A : LinearEq ι} {u : Field ι}
    {S : Set (X 4)} (ha : COn ⊤ A S) (hg : ∀ x ∈ S, (A x).p.Good)
    (hu : COn ⊤ u S) (he : EqOn (Fourth.Twin.single A u) 0 S) :
    Energy.Quiet A.prin u (pd 0 u) S := by
  exact Energy.Quiet.of_linear
    ⟨fun x hx => ((ha x hx).lower (l := 1) le_top).fst, hg⟩
    ha.continuousOn.snd (hu.lower le_top) (fun _ hx => sub_eq_zero.mp (he hx))

-- end internal

/-- Localized forward uniqueness. Barrier only through target. -/
theorem quiet_upto {D : Set (X 4)} (hd : Domain D) {A : LinearEq ι}
    {u f : Field ι} {a : ℝ}
    (hs : COn ⊤ A (past D a)) (hg : ∀ x ∈ past D a, (A x).p.Good)
    (hb : ∀ x ∈ frontier D, x 0 ≤ a → Barrier D (A x).p.metric x)
    (hu : Solves (past D a) A u f) (hr : Retarded D u) (hq : Quiet D f a) :
    Quiet D u a := /-impl-/ by
  obtain ⟨b, hb'⟩ := hr
  intro x hx ht
  rcases le_or_gt (x 0) b with low | high
  · exact hb' x hx low
  have hba := high.trans_le ht
  -- Apply the energy argument on [b,a] inside D; x is in
  -- the closure by interior density.
  let s := interior D ∩ slab (Icc b a)
  have hc : closure s = D ∩ slab (Icc b a) := Aug.Harbor.closure_window hd.closed hd.cones hba
  have hp : closure s ⊆ past D a := by
    rw [hc]
    exact fun _ h => ⟨h.1, h.2.2⟩
  have hw : Energy.Window (uIcc b a) s := by
    rw [uIcc_of_le hba.le]
    exact Aug.Harbor.window hd.closed hd.sub
  have hh := homogeneous hs hg hu.smooth
    (fun y hy => (hu.eqn hy).trans (hq y hy.1 hy.2))
  have hx' : x ∈ closure s := by
    rw [hc]
    exact ⟨hx, high.le, ht⟩
  refine congrFun ((hh.mono hp).zero hw ?_ ?_ hx') none
  · rw [Real.sign_of_pos (sub_pos.mpr hba)]
    exact Aug.Harbor.escape fun y hy h => hb y h hy.2
  · intro y hy ht
    have hpy := hp (subset_closure hy)
    refine ⟨hb' y hpy.1 ht.le, ?_⟩
    have he : EqOn u (fun _ => 0) (through D (Iic b)) := fun _ h => hb' _ h.1 h.2
    rw [pd_eq_boundary (dense hd (isLowerSet_Iic b) ⟨hpy.1, ht.le⟩) he.eventuallyEq_nhdsWithin
      0 ((hu.smooth y hpy).lower le_top) contDiffAt_const, pd_const]

/-- Uniqueness for quiet solutions. -/
theorem Regular.quiet {D : Set (X 4)} {A : LinearEq ι} {u f : Field ι} {a : ℝ}
    (h : Regular D A) (hu : Solves D A u f) (hr : Retarded D u) (hq : Quiet D f a) :
    Quiet D u a := /-impl-/
  quiet_upto h.domain (fun _ hx => h.smooth _ hx.1)
    (fun _ hx => h.good _ hx.1) (fun _ hx _ => h.barrier _ hx)
    ⟨fun _ hx => hu.smooth _ hx.1, fun _ hx => hu.source _ hx.1, fun _ hx => hu.eqn hx.1⟩ hr hq

/-! ## Retarded solver -/

-- begin internal

private def Soln (D : Set (X 4)) (A : LinearEq ι) (f u : Field ι) : Prop :=
  COn ⊤ u univ ∧ Solves D A u f ∧
  ∀ a, Quiet D f a → Quiet univ u a

private lemma soln {D : Set (X 4)} {A : LinearEq ι} {f : Field ι}
    (h : Regular D A) (hf : COn ⊤ f D) (hr : Retarded D f) :
    ∃ u, Soln D A f u := by
  obtain ⟨B, hd, hper, he, hg⟩ := coeff h.domain h.smooth h.good
  have h := periodic h.domain isClosed_univ isLowerSet_univ
    (show COn ⊤ f _ by simpa)
  rw [through_univ] at h
  obtain ⟨g, gd, gper, ge, gq⟩ := h
  obtain ⟨b, hb⟩ := hr
  obtain ⟨u, ud, -, heq, zero, zero'⟩ := B.exists_smooth_global
    (contDiff_iff_contDiffAt.mpr fun x => hd x trivial) hper hg
    (contDiff_iff_contDiffAt.mpr fun x => gd x trivial) gper
    (d := 0) (v := 0) contDiff_const contDiff_const (per_const _) (per_const _) b
  refine ⟨u, fun _ _ => ud.contDiffAt, ⟨fun _ _ => ud.contDiffAt, hf, ?_⟩, ?_⟩
  · intro x hx
    simp [Fourth.Twin.single, heq, he hx, ge hx]
  -- Quiet even off D: source extension is zero up through both b and a.
  -- Use a cone on the slab between b and the time of observation.
  intro a ha x _ hx
  let T := slab (uIcc b (x 0))
  have hp : ∀ t ∈ uIcc b (x 0), Per (slice B.prin t) :=
    fun t _ => (hper t).comp Coeff.p
  have hc := compact_image_slab isCompact_uIcc
    (u := B.prin) (hd.continuousOn.fst.mono (subset_univ T)) hp
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  have hh : Energy.Quiet B.prin u (pd 0 u) T := by
    refine homogeneous (fun y _ => hd y trivial) (fun y _ => hg y)
      (fun _ _ => ud.contDiffAt) (fun y hy => ?_)
    unfold Fourth.Twin.single
    have hz : g y = 0 := by
      rcases le_max_iff.mp hy.2 with h | h
      · exact gq b hb y trivial h
      · exact gq a ha y trivial (h.trans hx)
    rw [heq, hz, add_zero, sub_self]
    rfl
  let c := 3*max 1 M
  let R := 1 + c * |x 0 - b|
  let S := Energy.cone b (x 0) x.tail R c
  have hm : closure S ⊆ T := fun _ hy => (Energy.cone_closure_bound hy).1
  have hx' : x ∈ S := ⟨right_mem_uIcc, by simp [R]⟩
  refine congrFun ((hh.mono hm).cone_zero ?_ ?_ (subset_closure hx')) none
  · exact fun y hy _ => Energy.speed_timelike (hg y) (le_max_left ..)
      ((hM _ (mem_image_of_mem _ (hm hy))).trans (le_max_right ..))
  · exact fun y _ => ⟨congrFun zero y, congrFun zero' y⟩

-- end internal

end

/-- Retarded Cauchy solver. -/
def ret [Fintype ι] (D : Set (X 4)) (A : LinearEq ι) (f : Field ι) : Field ι := /-impl-/
  Classical.epsilon (Soln D A f)

variable [Fintype ι]

/-- Retarded solve: globally smooth, quiet even off the domain. -/
theorem Regular.retarded {D : Set (X 4)} {A : LinearEq ι} {f : Field ι} {a : ℝ}
    (h : Regular D A) (hf : COn ⊤ f D) (hq : Quiet D f a) :
    COn ⊤ (ret D A f) univ ∧ Solves D A (ret D A f) f ∧
    Quiet univ (ret D A f) a := /-impl-/ by
  have g := Classical.epsilon_spec (soln h hf ⟨a, hq⟩)
  exact ⟨g.1, g.2.1, g.2.2 a hq⟩

/-- Also solve with smooth periodic data on the full spatial slice. -/
theorem Regular.cauchy {D : Set (X 4)} {A : LinearEq ι} (h : Regular D A)
    (s : ℝ) (p q : X 3 → ι → ℝ)
    (hp : COn ⊤ p univ) (hq : COn ⊤ q univ) (pp : Torus.Per p) (pq : Torus.Per q) :
    ∃ u : Field ι, Solves D A u 0 ∧ slice u s = p ∧ slice (pd 0 u) s = q := /-impl-/ by
  obtain ⟨B, hd, hper, he, hg⟩ := coeff h.domain h.smooth h.good
  obtain ⟨u, ud, -, heq, h1, h2⟩ := B.exists_smooth_global
    (contDiff_iff_contDiffAt.mpr fun x => hd x trivial) hper hg
    (f := 0) contDiff_const (fun _ => per_const _)
    (contDiff_iff_contDiffAt.mpr fun x => hp x trivial)
    (contDiff_iff_contDiffAt.mpr fun x => hq x trivial) pp pq s
  refine ⟨u, ⟨fun _ _ => ud.contDiffAt, fun _ _ => contDiffAt_const, fun x hx => ?_⟩, h1, h2⟩
  simp [Fourth.Twin.single, heq, he hx]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
