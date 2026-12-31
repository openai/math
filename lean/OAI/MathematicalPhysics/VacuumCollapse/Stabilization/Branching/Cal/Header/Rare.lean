module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Light
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header

/-!
# Polar exceptions

Only finitely many directions at a vertex are excluded as polar. On the
outgoing side we use uniqueness of emission along a *fixed* sheet generator;
on the incoming side it is enough to use uniqueness in the sky. Nearby
polar directions are safely in the sector.
-/

set_option autoImplicit false
public section
noncomputable section

open SmoothBranching

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Set Filter
open scoped Topology

variable {φ : Farm} {r : ℝ} {s : Shell} {z y : V 4} {p : V 3}

variable [SiteCore] [HeaderFace] (hs : Header φ r s)
include hs

omit [SiteCore] [HeaderFace] hs in
private lemma coord₀ (x : V 3) : |x 0| ≤ rad x :=
  (norm_le_pi_norm x 0).trans (norm_le_rad x)

private lemma near_pole {x : V 3} {u : ℝ}
    (hx : rad (x - s.src u) < 0.5 ∨ rad (x - s.sink u) < 0.5) : 0.4 ≤ |x 0| := by
  rcases hx with hx|hx
  · apply le_trans _ (le_abs_self _)
    have h1 := (abs_lt.mp ((coord₀ _).trans_lt hx)).1
    have h2 := (abs_lt.mp ((coord₀ _).trans_lt (hs.pole.near_src u))).1
    simp [N] at h1 h2
    linarith only [h1, h2]
  · apply le_trans _ (neg_le_abs _)
    have h1 := (abs_lt.mp ((coord₀ _).trans_lt hx)).2
    have h2 := (abs_lt.mp ((coord₀ _).trans_lt (hs.pole.near_sink u))).2
    simp [N] at h1 h2
    linarith only [h1, h2]

private lemma safe {x : V 3} (hz : rad (sp z) ≤ φ.rho) (hp : rad p = 1)
    (hx : 0.4 ≤ |x 0|) (he : rad (x - p) < 0.000001) :
    0 < φ.ok (sp z) (-p) := by
  have hh := (coord₀ _).trans_lt he
  rw [Pi.sub_apply] at hh
  have c : 0.000001 ≤ |p 0| := by linarith only [hx, hh, abs_sub_abs_le_abs_sub (x 0) (p 0)]
  apply hs.farm.sector.safe _ hz _ (by rwa [rad_neg]) <;>
    refine le_trans ?_ (coord₀ _) <;> simpa [Sector.axis]

lemma polar_in (hz : rad (sp z) ≤ φ.rho) (hp : rad p = 1)
    (hx : rad (s.sheet.label s.fi (z 0) (sp z, p) - s.src (z 0)) < 0.5 ∨
      rad (s.sheet.label s.fi (z 0) (sp z, p) - s.sink (z 0)) < 0.5) :
    0 < φ.ok (sp z) (-p) :=
  hs.safe hz hp (hs.near_pole hx) (hs.front.sectors.incoming _ _ hz _ hp)

lemma polar_out (hz : rad (sp z) ≤ φ.rho) (hy : Incidence s.fi Sector.R 1 z p y)
    (hg : s.sheet.gap y = 0)
    (hx : rad (angle (sp y) - s.src (y 0)) < 0.5 ∨ rad (angle (sp y) - s.sink (y 0)) < 0.5) :
    0 < φ.ok (sp z) (-p) := by
  apply hs.safe (x := -angle (sp y)) hz hy.unit (by simpa using hs.near_pole hx)
  rw [← neg_add', rad_neg]
  exact hs.front.sectors.outgoing _ hz _ _ hy hg

variable (hz : rad (sp z) ≤ φ.rho)
include hz

private lemma out_rare [ArenaAPI] {q : ℝ → V 3} (hq : s.sheet.Orbit s.fi q) :
    {p | ∃ y, Incidence s.fi Sector.R 1 z p y ∧ s.sheet.gap y = 0 ∧
      angle (sp y) = q (y 0)}.Finite := by
  have pt {y} (hg : s.sheet.gap y = 0) (he : angle (sp y) = q (y 0)) :
      s.sheet.pt (y 0) (q (y 0)) = y := by
    rw [← he, pt_eq _ _ (rad_angle _)]
    exact RadGraph.proj_eq hg
  apply Set.Subsingleton.finite
  rintro p ⟨y, hi, hg, he⟩ p' ⟨y', hi', hg', he'⟩
  have hu : y 0 = y' 0 := by
    apply (hs.arena_f.emit_orbit (hs.rail hz) hq).injective
    dsimp
    rw [pt hg he, pt hg' he', hs.arena_f.emit_eq (.inl rfl) (hs.rail hz) hi,
      hs.arena_f.emit_eq (.inl rfl) (hs.rail hz) hi']
  have h : y = y' := by rw [← pt hg he, hu, pt hg' he']
  subst y'
  have hn : y ≠ z := by
    rintro rfl
    exact (hs.rail hz).vertex.gap.ne hg
  exact (hs.arena_f.aim_eq (.inl rfl) (hs.rail hz) hi hn).symm.trans
    (hs.arena_f.aim_eq (.inl rfl) (hs.rail hz) hi' hn)

variable [LabelAPI] [BasinAPI]

private lemma in_rare {x : V 3} (hx : rad x = 1) :
    {p | rad p = 1 ∧ s.sheet.label s.fi (z 0) (sp z, p) = x}.Finite := by
  have h := hs.arena_f.labeling.sky (s := z 0) (x := sp z) (fun p hp =>
    ⟨hs.arena_f.approaches _ (hz.trans hs.small)
      (rad_pos_iff.mp (by rw [hp]; exact one_pos)), (hs.rail hz).vertex.rank _ hp⟩) x
  apply (finite_singleton _).subset
  rintro p ⟨hp, he⟩
  exact h.2.2 _ hp (by rwa [angle_eq hx])

omit [SiteCore] [HeaderFace] [LabelAPI] [BasinAPI] hs hz in
private lemma avoiding (hp : p ≠ 0) {B : Set (V 3)} (h : B.Finite) :
    ∃ᶠ q in 𝓝 p, dir q ∉ B := by
  by_contra hf
  rw [not_frequently] at hf
  have he : ∀ᶠ q in 𝓝 p, dir q ∉ B \ {dir p} :=
    (contDiffAt_dir (k := 1) hp).continuousAt.eventually
      ((h.sdiff).isClosed.isOpen_compl.eventually_mem (by simp))
  have hu : ℝ ∙ (dir p) = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨p, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hf, he] with q hq he
    have : dir q = dir p := by_contra fun hn => he ⟨not_not.mp hq, hn⟩
    exact Submodule.mem_span_singleton.mpr ⟨rad q, by rw [← this, rad_smul_dir]⟩
  have hh := finrank_span_singleton (K := ℝ) (dir_eq_zero.not.mpr hp)
  rw [hu] at hh
  simp [V] at hh

lemma polar_frequently [ArenaAPI] (hp : p ≠ 0) :
    ∃ᶠ q in 𝓝 p, Incoming s z q ∧ Outgoing s z q := by
  have hs₁ := hs.ns_f.sourcePole.orbit
  have hs₂ := hs.ns_f.sinkPole.orbit
  have h := avoiding hp
    (((hs.in_rare hz (hs₁.rad (z 0))).union (hs.in_rare hz (hs₂.rad (z 0)))).union
      ((hs.out_rare hz hs₁).union (hs.out_rare hz hs₂)))
  refine (h.and_eventually (eventually_ne_nhds hp)).mono ?_
  rintro q ⟨hq, hn⟩
  exact ⟨⟨fun he => hq (.inl (.inl ⟨rad_dir hn, he⟩)),
      fun he => hq (.inl (.inr ⟨rad_dir hn, he⟩))⟩,
    fun y hi hg => ⟨fun he => hq (.inr (.inl ⟨y, hi, hg, he⟩)),
      fun he => hq (.inr (.inr ⟨y, hi, hg, he⟩))⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header
