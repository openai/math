module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.PatchBridge

/-!
# Compactness step

Widen calibration to all limiting pitches by iterating the index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Probability.Langlands.Cov Filter _root_.MeasureTheory
open scoped Topology

private theorem tendsto_prod {I Y : Type} [TopologicalSpace Y] {W : UFrame I}
    {f : ℕ × I → Y} {y : Y} (h : ∀ n, Tendsto (fun i => f (n,i)) (W).f (𝓝 y)) :
    Tendsto f (UFrame.omega.prod W).f (𝓝 y) := by
  intro _ hs
  exact (UFrame.omega.eventually_prod).mpr (.of_forall fun n => h n hs)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {P : Pattern C D} {d : ℕ}
  {r : ℝ}
  {B : ∀ k, Surface (C.G k)}
  {F : ∀ k, Engine (B k)}

local notation "W" => UFrame.omega

section incremental

variable {cs : ℕ → Loom P id (fun k => (F k).X)}

variable {H : Type} {V : UFrame H} {i : H → ℕ × ℕ}

private lemma shows_of_patch
    {Ω : ℕ → Type}
    (e : ∀ k, Eye (F k).X (Ω k)) (w : ∀ s, Ω (i s).2)
    (pos : ∀ s, TimeGroup (C.G (i s).2))
    (hv : P.Valid d)
    (hw : ∀ n, Weighs (W).f r (cs n))
    (hl : ∀ᶠ k in (W).f, GraphLip (D.W k) (e k) r)
    {good : ℕ → UFrame H → Prop}
    (hp : PatchLimit W V good)
    (hm : ∀ n U, good n U →
      (∀ᶠ s in U.f, (i s).1 = n) ∧ Tendsto (fun s => (i s).2) U.f (W).f ∧
      Shows P U (fun s => (i s).2) r (fun s => cs n (i s).2)
        (fun s => e (i s).2) w (Set.Icc (-(n : ℝ)) (n : ℝ)) pos) :
    Shows P V (fun s => (i s).2) r (fun s => cs (i s).1 (i s).2)
      (fun s => e (i s).2) w Set.univ pos := by
  refine hp.shows hv ?_
  intro R
  have hR : ∀ᶠ n in (W).f, R ≤ (↑(n:ℕ) : ℝ) :=
    UFrame.omega_le_atTop (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R))
  filter_upwards [hR] with n hn
  intro U hu
  obtain ⟨hi, hm, hs⟩ := hm n U hu
  have eq : ∀ᶠ s in U.f, cs n (i s).2 = cs (i s).1 (i s).2 :=
    hi.mono fun s h => by simp only [h]
  exact ⟨hm.eventually hl, ((hw n).comp hm).congr eq,
    Shows.congr (hs.mono (Set.Icc_subset_Icc (neg_le_neg hn) hn)) eq⟩

end incremental

/-- Acquisition by patching. On the input side the index is just `k`;
ask for pitch-bounded tests, for any fixed bound. Engine Lip estimates
are also required for graph rewards. -/
theorem acquire (hv : P.Valid d)
    (hr : ∀ᶠ k in (W).f, GraphLip (D.W k) (F k).rel r)
    (hray : ∀ p ∈ C.good, ∀ t : ℝ, 0 < t →
      ∀ᶠ k in (W).f, GraphLip (D.W k) ((F k).ray p t) r)
    (build : ∀ n : ℕ, ∃ pick c, TestsOn P W id r F pick (Set.Icc (-(n : ℝ)) (n : ℝ)) c) :
    Acquired P r F := by
  choose pick cs h using build
  have hw := fun n => (h n).weighs
  refine ⟨ℕ × ℕ, (W).prod W, Prod.snd, (fun j => pick j.1 j.2),
    (fun j => cs j.1 j.2), ?_⟩
  refine {
    wide := ((W).prodSnd W).tendsto.mono_right UFrame.omega_le_atTop
    size S Q := UFrame.eventually_prod .. |>.mpr (.of_forall fun n => (h n).size S Q)
    slope S Q p := UFrame.eventually_prod .. |>.mpr (.of_forall fun n => (h n).slope S Q p)
    weighs := {
      pos := (hw 0).pos
      rate := ((W).prodSnd W).tendsto.eventually (hw 0).rate
      metric S P Q := tendsto_prod fun n => (hw n).metric S P Q
      longitude S P Q := tendsto_prod fun n => (hw n).longitude S P Q
      thermal S Q t := tendsto_prod fun n => (hw n).thermal S Q t
    }
    round_unit j := (h j.1).round_unit j.2
    round_meas j := (h j.1).round_meas j.2
    base := ?_
    rel := ?_
    axis := ?_
    ray := ?_
  }
  · intro H V i hi
    exact PatchLimit.tied (patchLimit_prod hi) (r := r) (.of_forall <| by
      rintro n U ⟨hn, hm⟩
      refine ⟨((hw n).comp hm).congr ?_, Tied.congr ((h n).base U _ hm) ?_ ?_⟩ <;>
        exact hn.mono fun s hs => by rw [hs])
  · intro H V i w hits hL
    obtain ⟨a, ha⟩ := hL
    have hp : PatchLimit .. := PatchLimit.refine
      (hits.patchLimit (μ := fun k => TimeGroup.kappa (C.G k))) ha
    constructor
    · refine hp.weighsAt (.of_forall ?_)
      rintro n U ⟨⟨hn, hm⟩, hz⟩
      exact WeighsAt.congr ((h n).rel U _ w hm ⟨a,hz⟩).1 (hn.mono fun s hs => by rw [hs])
    refine shows_of_patch (fun k => (F k).rel) w w hv hw hr hp ?_
    rintro n U ⟨⟨hn, hm⟩, hz⟩
    exact ⟨hn, hm.tendsto, ((h n).rel U _ w hm ⟨a,hz⟩).2⟩
  · intro b p hp H V i w hits
    have hp' : PatchLimit .. := hits.patchLimit (μ := fun k => phaseMeasure (C.G k) p)
    refine hp'.weighsAt (.of_forall ?_)
    rintro n U ⟨hn, hm⟩
    exact WeighsAt.congr ((h n).axis b p hp U _ w hm) (hn.mono fun s hs => by rw [hs])
  · intro p hp t ht H V i w hits
    have hp' : PatchLimit .. := hits.patchLimit (μ := fun k => legMeasure (C.G k) p)
    constructor
    · refine hp'.weighsAt (.of_forall ?_)
      rintro n U ⟨hn, hm⟩
      exact WeighsAt.congr ((h n).ray p hp t ht U _ w hm).1 (hn.mono fun s hs => by rw [hs])
    intro l
    refine shows_of_patch (fun k => (F k).ray p t) w _ hv hw
      (hray p hp t ht) hp' ?_
    rintro n U ⟨hn, hm⟩
    exact ⟨hn, hm.tendsto, ((h n).ray p hp t ht U _ w hm).2 l⟩

end OAI.NumberTheory.Langlands.BlochKato.Cal
