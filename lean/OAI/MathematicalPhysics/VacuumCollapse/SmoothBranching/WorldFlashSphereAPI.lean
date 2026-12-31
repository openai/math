module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Signal tests: construction in models

Two further ingredients for arranging the signal tests (`World.Flash`).

* `Geometry.FlashLensAPI`: criterion for Flash using closeness to the ideal
  stationary neck in a core region, cf. Xa1.3, Xc. And a simple Release
  criterion for an outgoing model.
* `HasFlash.track` and `HasRelease.track`: transfer when tracking models on
  arbitrary windows, with no global uniformity assumption besides tube
  geometry. For instance, this lets us keep signal tests during a slow
  cycle (Xe).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

open Set Filter Ultra Geometry Bichar World World.Signal Graph
open scoped Matrix.Norms.Elementwise

namespace Geometry

class FlashLensAPI : Prop where
  /-- Radial outgoing rays release the disk. -/
  radial {g : Met} (s : SteadyMetric g) (t : Setup g 0 rim)
    (h : ∀ θ : V 3, rad θ = 1 → ∀ r ∈ Icc 0 rim, ∃ u,
      (Lor.ofSlice g).time (tx 0 (r • θ)) (tx u θ)) :
    HasRelease g

  /-- There is sufficient angular budget in the lens [0.16,0.18]. -/
  lens (H K : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∃ ε > 0, ∀ {n : Neck} {δ : ℝ} {creased : Bool},
      n.Valid H δ creased → ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, |w| ≤ 1 →
      ∀ {g : Met}, SteadyMetric g → Setup g rim stop →
      (∀ z ∈ shell rim stop, K ≤ |Neck.X C (sp z)| → RadialAt g z) →
      ∀ μ : ℝ, 0 < μ →
      (∀ x : V 3, rad x ∈ Icc 0.16 0.18 →
        let z := tx 0 x
        ∃ a : ℝ, 0 < a ∧
          dist (a • Clock.back (-1 / μ) 0 g z) (n.metric C s w z) < ε) →
      HasFlash g 0.137 0.183

end Geometry

namespace World.Signal

variable {g : Met} {I J : Set ℝ} {D low high : ℝ}

private lemma zero_shift (g : Met) : shift 0 g = g := by
  funext z
  have : tx 0 0 = (0 : V 4) := map_zero (txCLE 3)
  simp only [shift, this, add_zero]

private lemma uni (P : Hy (ℝ → ℝ → Prop))
    (h : ∀ s : Hy ℝ, ∃ d > 0, Ev (P s d)) :
    ∃ D > 0, Ev (∀ s : ℝ, ∃ d ∈ Ioc 0 D, P s d) := by
  let Q : Hy (ℕ → ℝ → Prop) := fun n s => ∃ d ∈ Ioc (0 : ℝ) (n + 1), P s d
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Ev (∀ s : ℝ, Q n s) := by
    apply uniformize
    · apply Ev.of_forall
      rintro _ s m n hm ⟨d, hd, hq⟩
      exact ⟨d, ⟨hd.1, hd.2.trans (by gcongr)⟩, hq⟩
    · intro s
      obtain ⟨d, hd, he⟩ := h s
      obtain ⟨n, hn⟩ := exists_nat_gt d
      exact ⟨n, he.mono fun hy => ⟨d, ⟨hd, hn.le.trans (le_add_of_nonneg_right zero_le_one)⟩, hy⟩⟩
  exact ⟨n + 1, by positivity, hn⟩

variable [FlashAPI]

lemma Flash.subset (f : Flash g I D low high) (t : TubeE g I) (hJ : J.OrdConnected)
    (h : J ⊆ I) : Flash g J D low high := by
  rw [← zero_shift g]
  exact f.shift t hJ (fun u hu => by simpa using h hu)

lemma Release.subset (r : Release g I D) (t : TubeI g I) (hJ : J.OrdConnected)
    (h : J ⊆ I) : Release g J D := by
  rw [← zero_shift g]
  exact r.shift t hJ (fun u hu => by simpa using h hu)

variable [TubeAPI] {G : Hy Met}

/-- Persistence by tracking *some* model on the window around each time
shift; delay need not be uniform among the models. -/
theorem HasFlash.track (t : Ev (TubeE G univ))
    (lim : ∀ s : Hy ℝ, ∃ g, TubeE g univ ∧ HasFlash g low high ∧
      TendstoLocallyUniformlyOn (fun _ : UIdx => shift s G) g uf (chamber univ)) :
    ∃ D > 0, Ev (Flash G univ D low high) := by
  let P : Hy (ℝ → ℝ → Prop) := fun s d => Flash (shift s G) (Icc (-d) d) d low high
  have loc (s : Hy ℝ) : ∃ d > 0, Ev (P s d) := by
    obtain ⟨g, t₀, ⟨d, hd, f⟩, h⟩ := lim s
    refine ⟨d, hd, ?_⟩
    have sub := subset_univ (Icc (-d) d)
    exact (f.subset t₀ ordConnected_Icc sub).persists (t₀.mono sub) hd isCompact_Icc
      ordConnected_Icc (t.mono fun hi => hi.shift fun _ _ => trivial) (h.mono (tube_mono sub))
  obtain ⟨D, hD, ev⟩ := uni P loc
  refine ⟨D, hD, ?_⟩
  filter_upwards [ev, t] with i hi ti
  exact Flash.localize ti ordConnected_univ hD fun s _ _ => hi s

theorem HasRelease.track (t : Ev (TubeI G univ))
    (lim : ∀ s : Hy ℝ, ∃ g, TubeI g univ ∧ HasRelease g ∧
      TendstoLocallyUniformlyOn (fun _ : UIdx => shift s G) g uf (txDisk univ)) :
    ∃ D > 0, Ev (Release G univ D) := by
  let P : Hy (ℝ → ℝ → Prop) := fun s d => Release (shift s G) (Icc 0 d) d
  have loc (s : Hy ℝ) : ∃ d > 0, Ev (P s d) := by
    obtain ⟨g, t₀, ⟨d, hd, f⟩, h⟩ := lim s
    refine ⟨d, hd, ?_⟩
    have sub := subset_univ (Icc 0 d)
    exact (f.subset t₀ ordConnected_Icc sub).persists (t₀.mono sub) hd isCompact_Icc
      ordConnected_Icc (t.mono fun hi => hi.shift fun _ _ => trivial)
      (h.mono (fun _ hx => ⟨trivial, hx.2⟩))
  obtain ⟨D, hD, ev⟩ := uni P loc
  refine ⟨D, hD, ?_⟩
  filter_upwards [ev, t] with i hi ti
  exact Release.localize ti ordConnected_univ hD fun s _ _ => hi s

end World.Signal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
