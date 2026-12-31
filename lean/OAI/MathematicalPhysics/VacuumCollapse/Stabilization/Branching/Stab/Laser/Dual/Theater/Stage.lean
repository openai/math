module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater.Stage

open scoped Names

open_stabilization_methods

/-!
# Life in the theater
-/

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Life SmoothBranching.Wedge SmoothBranching.Ultra Filter Set

noncomputable section

public section

variable [Cusp.Engine] [Tracks] {e : Cal.Env} {N : Theater e} (h : N.Stage)
include h

lemma clear : Ev (Clear N.τ) :=
  (h.basic.and h.off).mono fun e => ⟨e.1, e.2⟩

omit [Cusp.Engine] [Tracks] h in
private lemma cap_mono {u : ℝ} (hu : |u| ≤ 2) : N.rim.cap (-2) ⊆ N.rim.cap u :=
  fun _ hx => lt_of_lt_of_le hx (abs_le.mp hu).1

variable [MoldAPI]

lemma ward_cap {u : ℝ} (hu : |u| ≤ 2) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (Ward N.τ ε (N.rim.cap u) univ) := by
  obtain ⟨ε, p, f⟩ := h.built.fit
  refine ⟨_, p, ?_⟩
  filter_upwards [h.step_cap hu, h.tip_cap, h.locus_cap] with i s t l
  exact
    { pos := p
      roomy := f.roomy_cap hu
      inside := fun x hx _ => h.chamber_eq.subset <| h.closed_cap_sub hu hx
      step := fun x hx _ => s x hx
      hears := fun _ hx _ => subset_closure (cap_mono hu (l (Or.inl hx)))
      sees := fun a _ => subset_closure (cap_mono hu (t a)) }

lemma ward_wedge : ∃ ε : ℝ, 0 < ε ∧ Ev (Ward N.τ ε N.wedge univ) := by
  obtain ⟨ε, p, r⟩ := h.wedge_room
  refine ⟨_, p, ?_⟩
  filter_upwards [h.step_wedge, h.tip_wedge, h.locus_wedge, h.wedge_cl_sub, r] with i s t l c r
  exact
    { pos := p
      roomy := r
      inside := fun x hx _ => h.chamber_eq.subset <| c hx
      step := fun x hx _ => s x hx
      hears := fun _ hx _ => subset_closure (l (Or.inl hx))
      sees := fun a _ => t a }

lemma ward_move : ∃ δ ∈ Ioc 0 N.rim.d₀, ∃ ε : ℝ, 0 < ε ∧
    Ev (∀ l n p T, |l - N.rim.lo| ≤ 2 → 0 ≤ p → (∀ t ∈ T, p * Real.exp (N.R.r.κ * t) ≤ δ) →
      Ward N.τ ε (N.move l n p) T) := by
  obtain ⟨ε, pos, f⟩ := h.fit
  obtain ⟨δ, d, d', hl⟩ := h.locus
  refine ⟨_, ⟨d, d'⟩, _, pos, ?_⟩
  filter_upwards [h.step_move, h.tip_move, h.move_subset, h.wedge_cl_sub, f, hl]
    with i s t sub c f L l n p T hl hp small
  exact
    { pos := pos
      roomy := (f.moving (by norm_num) (by norm_num) hl hp).toRoomy
      inside := fun _ hx _ => h.chamber_eq.subset <| c (closure_mono (sub l n p hl) hx)
      step := fun x hx a => s _ _ _ _ hl hp ((small _ a).trans d') hx
      hears := fun _ hx a => subset_closure (L _ _ _ hl hp _ (.inl hx) (small _ a))
      sees := fun a _ => t l n p hl hp a }

lemma catch_cap {u : ℝ} (hu : |u| ≤ 2) :
    ∃ n : ℕ, 0 < n ∧ Ev (Catch N.τ (shore (N.rim.cap u) 0) n) := by
  obtain ⟨n, s⟩ := h.spent
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  filter_upwards [s, h.period] with i s period x y hx hy c
  suffices x ∈ N.rim.cap (-2) by
    change tx 0 (sp x) ∈ closure (N.rim.cap u)
    rw [← hx, tx_sp]
    exact subset_closure (cap_mono hu this)
  apply s x y
  · rwa [h.chamber_eq]
  · rw [hy, hx, period, sub_zero]
    gcongr
    · exact h.pos.le
    · omega

omit [Cusp.Engine] [Tracks] h [MoldAPI] in
private lemma shore_plus {P : ℝ} {U : Set (V 4)} (hp : ∀ x, x + tx P 0 ∈ U ↔ x ∈ U)
    (t : ℝ) : shore U (t + P) = shore U t := by
  have hc (x : V 4) : x + tx P 0 ∈ closure U ↔ x ∈ closure U := by
    have s : (Homeomorph.addRight (tx P 0 : V 4)) ⁻¹' U = U := Set.ext hp
    have e := (Homeomorph.addRight (tx P 0 : V 4)).preimage_closure U
    rw [s] at e
    exact Set.ext_iff.mp e x
  ext x
  simpa [shore, ← tx_add] using hc (tx t x)

omit [MoldAPI] in
lemma wedge_shore : Ev (∀ t, shore N.wedge (t + N.P) = shore N.wedge t) :=
  h.wedge_plus.mono fun e => shore_plus e

omit [MoldAPI] in
lemma cap_shore (u t : ℝ) : shore (N.rim.cap u) (t + N.P) = shore (N.rim.cap u) t :=
  shore_plus (fun x => by simp [Mold.cap, h.built.periodic x]) _

lemma trim_wedge [LifeAPI] {j k : ℝ} {t : Hy ℝ} {x : Hy (State e.θ)}
    (high : 100 ≤ j) (jk : j < k) (hx : N.High x k)
    (small : TinyBlank N.poly N.wedge t x) :
    ∃ y : Hy (State e.θ), Ev (Life.Blank N.wedge t (x - y)) ∧ N.High y k ∧
      y ≺₀g[N.poly, stGauge e.θ j] 1 := by
  obtain ⟨_, p, f⟩ := h.wedge_room
  apply LifeAPI.trim f p _ high jk hx small
  filter_upwards [h.wedge_cl_sub] with i s y hy
  simpa using h.mem_chamber.mp (s hy)

lemma wipe_cap [LifeAPI] {u : ℝ} (hu : |u| ≤ 2) :
    ∃ n : ℕ, 0 < n ∧ Ev (∀ x : State e.θ, (stGauge e.θ e.θ.bottom).mem x →
      Life.Blank (N.rim.cap u) 0 x → (N.τ.A ^ n) x = 0) := by
  obtain ⟨n, p, c⟩ := h.catch_cap hu
  obtain ⟨_, _, w⟩ := h.ward_cap hu
  refine ⟨_, p, ?_⟩
  filter_upwards [h.clear, h.ready, w, c] with i cl r w c x hx hb
  exact LifeAPI.wipe cl r p (w.mono (subset_univ _)) c hx hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater.Stage
