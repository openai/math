module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Angular mission at weakly approximating stations

Transfer the step tests from `Listen` in the weak geometry regime.
The angular steps converge in C¹ while multipliers just have to converge
in C⁰ (`TracksWindow`). See also the comments in `Listen`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
public section
noncomputable section

open SmoothBranching SmoothBranching.Ultra.Extensions
open Filter Set SmoothBranching.Ultra SmoothBranching.Geometry SmoothBranching.Geometry.Sheet SmoothBranching.Bichar
open scoped Topology ContDiff SmoothBranching.FastInstances

variable {g : Hy Met} {c : Hy Corr} {h : Hy Sheet} {τ : Hy ℝ}
    {g₀ : Met} {h₀ : Sheet} {U : Set (V 4)}
    {x : Hy (V 3)} {x₀ : V 3} {s t : Hy ℝ} {s₀ t₀ : ℝ} {β A b d : ℝ}

namespace Listen
open SmoothBranching.Extensions

lemma near_facing (hw : TracksWindow g c h τ g₀ h₀ U) (hx₀ : rad x₀ = 1)
    (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.facing s₀ x₀)) (h.facing (s+τ) x) := by
  have hx₀' : x₀ ≠ 0 := rad_pos_iff.mp (hx₀ ▸ zero_lt_one)
  have ha := hx.map_nhds (contDiffAt_angle (k := 0) hx₀').continuousAt
  exact ((hw.near_p hx₀ hs hx).prodMk ha).map_nhds
    (continuous_fst.dotProduct continuous_snd).continuousAt

variable [RayAPI]

lemma near_cost (hw : TracksWindow g c h τ g₀ h₀ U) (hx₀ : rad x₀ = 1)
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hx : Near (𝓝 x₀) x) (hr : Ev (rad x = 1)) :
    Near (𝓝 (cost g₀ h₀ s₀ t₀ x₀)) (cost g h (s+τ) (t+τ) x) := by
  have F := (hw.matches_m hx₀ hs hx hr ht).mul (near_facing hw hx₀ hs hx)
  have y := hw.stepTracks.near_step hx₀ hs hx ht
  have G := near_facing hw (rad_step ..) ht y
  have ne := hw.valid.facing_ne
  exact (F.div G (ne _ _)).map_nhds (Real.continuousAt_log
    (div_ne_zero (mul_ne_zero (hw.valid.raw.m_pos ..).ne' (ne _ _)) (ne _ _)))

omit [RayAPI] in
/-- Uniform convergence estimate. -/
private lemma robust {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {F : Type*} [PseudoMetricSpace F] {D : Set E} (hk : IsCompact D)
    {f : Hy (E → F)} {u r : E → F}
    {δ δ' : ℝ} (hd : δ < δ') (hr : ∀ x ∈ D, dist (u x) (r x) ≤ δ)
    (hc : ∀ x ∈ D, ∀ y : Hy E, Near (𝓝 x) y → Ev (y ∈ D) → Near (𝓝 (u x)) (f y)) :
    Ev (∀ y ∈ D, dist (f y) (r y) ≤ δ') := by
  let ε := (δ'-δ) / 2
  have he := half_pos (sub_pos.mpr hd)
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, h⟩ := hk.exists_near hy
  let B := Metric.closedBall (u x) ε
  have hb : B ∈ 𝓝 (u x) := Metric.closedBall_mem_nhds _ he
  -- Neighbourhoods constrain the limit function, too.
  have ha := (eventually_prod_near (l := 𝓝 x) (fun z => z ∈ D → f z ∈ B)).mpr
    (fun _ hz => ev_imp.mpr fun hm => (hc _ hx _ hz hm).mem hb)
  refine ((hy.and ((hc _ hx _ h hy).mem hb)).and
    (h.eventually ((tendsto_snd.prodMk tendsto_fst).eventually ha).curry)).mono ?_
  rintro i ⟨⟨hy, hfy⟩, hry⟩
  have : u y ∈ B := (hc _ hy _ (Near.const y) (Ev.of_forall hy)).closed
      Metric.isClosed_closedBall (ev_imp.mp hry (Ev.of_forall hy))
  have he' : ε + ε + δ = δ' :=
    (congrArg (·+δ) (add_halves (δ'-δ))).trans (sub_add_cancel ..)
  rw [← he']
  exact (dist_triangle _ (u y) _).trans (add_le_add
    ((dist_triangle_right _ _ (u x)).trans (add_le_add hfy this))
    (hr _ hy))

variable {z : V 2}

omit [RayAPI] in
private lemma small' (hd : d ∈ Ioo 0 (1/2)) (hz : z ∈ Stat.disk) :
    rad (d • z) < 1 := by
  rw [rad_smul, abs_of_pos hd.1]
  exact (mul_le_of_le_one_right hd.1.le hz).trans_lt
    (hd.2.trans (half_lt_self zero_lt_one))

omit [RayAPI] in
private lemma cd (hd : d ∈ Ioo 0 (1/2)) (hz : z ∈ Stat.disk) :
    ContDiffAt ℝ 1 (fun y => Toll.cap (d • y)) z :=
  ((Toll.cd_cap (small' hd hz)).of_le (by simp)).comp z
    (contDiffAt_id.const_smul d)

lemma tends_go (hw : TracksWindow g c h τ g₀ h₀ U)
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hd : d ∈ Ioo 0 (1/2)) (hz : z ∈ Stat.disk) :
    TendsCAt 1 uf (fun _ => (turn β d g h (s+τ) (t+τ)).go) (turn β d g₀ h₀ s₀ t₀).go z := by
  have p := hw.stepTracks.slice (Toll.rad_cap (small' hd hz).le) hs ht
  exact tendsCAt_fixed.smul (((cd hd hz).tendsCAt.andThen p).clm Toll.row)

lemma near_turn_cost (hw : TracksWindow g c h τ g₀ h₀ U)
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hd : d ∈ Ioo 0 (1/2)) (hz : z ∈ Stat.disk)
    {y : Hy (V 2)} (hy : Near (𝓝 z) y) :
    Near (𝓝 ((turn β d g₀ h₀ s₀ t₀).cost z))
      ((turn β d g h (s+τ) (t+τ)).cost y) := by
  refine (near_cost hw (Toll.rad_cap (small' hd hz).le) hs ht
    (hy.map_nhds (cd hd hz).continuousAt) ?_).tendsto.div_const β
  have r := ((Near.const d).smul hy).map_nhds continuous_rad.continuousAt
  exact (r.ev_lt (Near.const _) (small' hd hz)).mono fun hr => Toll.rad_cap hr.le

lemma turn_ev (hw : TracksWindow g c h τ g₀ h₀ U)
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hd : d ∈ Ioo 0 (1/2)) {r : Stat.Turn (V 2)} {ε a ε' : ℝ}
    (hn : (turn β d g₀ h₀ s₀ t₀).Near r ε a) (he : ε < ε') :
    Ev ((turn β d g h (s+τ) (t+τ)).Near r ε' a) := by
  have k : IsCompact Stat.disk := isCompact_rad_le _
  let f := turn β d g₀ h₀ s₀ t₀
  have hd' : ∀ z ∈ Stat.disk, dist (fderiv ℝ f.go z) (fderiv ℝ r.go z) ≤ ε :=
    fun z hz => by rw [dist_eq_norm]; exact hn.deriv z hz
  have hc : ∀ z ∈ Stat.disk, dist (f.cost z) (r.cost z + a) ≤ ε :=
    fun z hz => by rw [Real.dist_eq, ← sub_sub]; exact hn.cost z hz
  let F : Hy _ := turn β d g h (s+τ) (t+τ)
  have a₁ := robust k (f := F.go) (u := f.go) (r := r.go) he hn.map fun _ hx _ hy _ =>
    (tends_go (β := β) hw hs ht hd hx).uf_near hy
  have a₂ := robust k (f := fderiv ℝ F.go)
      (u := fderiv ℝ f.go) (r := fderiv ℝ r.go) he hd' fun _ hx _ hy _ =>
      tends_prod_iff.mp ((tends_go (β := β) hw hs ht hd hx).tendsto_fderiv le_rfl) _ hy
  have a₃ := robust k (f := F.cost) (u := f.cost) (r := fun z => r.cost z + a) he hc fun _ hx _ hy _ =>
    near_turn_cost hw hs ht hd hx hy
  refine ((a₁.and a₂).and a₃).mono ?_
  rintro i ⟨⟨x, y⟩, z⟩
  exact ⟨x, fun u hu => by rw [← dist_eq_norm]; exact y u hu,
    fun u hu => by rw [sub_sub, ← Real.dist_eq]; exact z u hu⟩

end Listen
open Listen

variable [RayAPI]

lemma Hit.ev {Q : Stat.Target} (hh : Hit Q β A d b g₀ h₀ s₀ t₀)
    (hw : TracksWindow g c h τ g₀ h₀ U)
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t)
    (hd : d ∈ Ioo 0 (1/2)) :
    Ev (Hit Q β A d b g h (s+τ) (t+τ)) := by
  obtain ⟨hA, hp⟩ := hh.price
  have j : Ev (∀ x, rad x = 1 →
      (x 2 ≤ b → ‖h.jac g (t+τ) x (s+τ)‖ < 1/100) ∧
      (cost g h (s+τ) (t+τ) x ∈ Ioo (0.9 * A) (1.1 * A) ∧
        ‖h.jac g (s+τ) x (t+τ)‖ < Real.exp (A / 1000)) ∧
      (b ≤ x 2 → min (x 2) (height d) < h.step g (s+τ) x (t+τ) 2)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨x, hx, h⟩ := (isCompact_rad_eq _).exists_near hy
    have rep := (hw.stepTracks.near_jac hx ht h hs).norm
    have fee := (near_cost hw hx hs ht h hy).open isOpen_Ioo (hp x hx).1
    have jac := (hw.stepTracks.near_jac hx hs h ht).norm.ev_lt (Near.const _) (hp x hx).2
    refine Ev.and (ev_imp.mpr fun hb =>
      rep.ev_lt (Near.const _) (hh.repels x hx ((h.apply 2).le (Near.const _) hb)))
      ((fee.and jac).and (ev_imp.mpr fun hb => ?_))
    exact ((h.apply 2).min (Near.const _)).ev_lt
      ((hw.stepTracks.near_step hx hs h ht).apply 2)
      (hh.rises x hx ((Near.const _).le (h.apply 2) hb))
  obtain ⟨ε, he, a, hn⟩ := hh.disk
  obtain ⟨ε', hε, hε'⟩ := exists_between he
  have k := turn_ev hw hs ht hd hn hε
  filter_upwards [j, k] with i hi hk
  exact ⟨⟨fun x hx => (hi x hx).1, hA, fun x hx => (hi x hx).2.1⟩,
    ⟨ε', hε', a, hk⟩, fun x hx => (hi x hx).2.2⟩

omit [RayAPI] in
/-- Resolve a hyper turn into a fixed turn shifted by a hyper number of periods. -/
lemma Listen.divide (k : Hy ℤ) {T P : ℝ} (hd : ∃ n : ℕ, 0 < n ∧ P = n * T) :
    ∃ (m : ℤ) (j : Hy ℤ), Ev (
      -(m * T) + j * P = -(k * T) ∧
      -(((m+1 : ℤ) : ℝ) * T) + j * P = -(((k+1 : ℤ) : ℝ) * T)) := by
  obtain ⟨n, hn, rfl⟩ := hd
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : Ev (k % n ∈ Ico 0 (Int.natAbs (n:ℤ) : ℤ)) :=
    Ev.of_forall ⟨Int.emod_nonneg _ hn', Int.emod_lt _ hn'⟩
  obtain ⟨m, _, hm⟩ := (finite_Ico _ _).isCompact.exists_near hf
  refine ⟨m, -(k / n), (hm.open (isOpen_discrete {m}) rfl).mono ?_⟩
  intro i hi
  have hm' : m + n * (k / n) = k :=
    (congrArg (·+_) (mem_singleton_iff.mp hi).symm).trans (Int.emod_add_mul_ediv ..)
  dsimp only
  generalize k / (n : ℤ) = j at *
  rw [← hm']
  push_cast
  rw [neg_mul, ← mul_assoc, mul_comm (j : ℝ) (n : ℝ),
    add_right_comm (m:ℝ) (_*_) 1]
  constructor <;> rw [← neg_add, ← add_mul]

lemma Listen.ev {z : Tune} {Q : Stat.Target} {T P : ℝ} (hl : Listen Q z d b T g₀ h₀)
    (hd : ∃ n : ℕ, 0 < n ∧ P = n * T)
    (hw : ∀ j : Hy ℤ, TracksWindow g c h (j * P) g₀ h₀ U) :
    Ev (Listen Q z d b T g h) := by
  have : Ev (∀ n : ℤ, Hit Q z.β (z.χ * T) d b g h (-(n * T)) (-(((n+1 : ℤ) : ℝ) * T))) := by
    refine ev_forall.mpr fun k => ?_
    obtain ⟨m, j, e⟩ := divide k hd
    have w := (hl.hit m).ev (hw j) (Near.const _) (Near.const _) hl.small
    exact (e.and w).mono fun ⟨⟨h₁, h₂⟩, hh⟩ => h₁ ▸ h₂ ▸ hh
  exact this.mono fun hh => ⟨hl.small, hl.south, hl.pos, hl.valid, hh⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
