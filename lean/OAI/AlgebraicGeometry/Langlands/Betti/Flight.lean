module

public import OAI.AlgebraicGeometry.Langlands.Betti.Run.Race
public import OAI.AlgebraicGeometry.Langlands.Betti.Pull

/-! Invariance of smooth cohomology along a holomorphic homotopy,
by integrating on augmented plots. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Run Form

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]

/-- Homotopy, holomorphic using a complex parameter near the real interval. -/
structure Flight (f g : X → Y) where
  move : ℂ × X → Y
  holo (t : ℝ) : t ∈ Set.Icc (0:ℝ) 1 → ∀ x, HoloAt move (t,x)
  start (x) : move (0,x) = f x
  finish (x) : move (1,x) = g x

namespace Flight

variable {f g : X → Y} (H : Flight f g) {m n : ℕ}

def step (p : V n → X) (z : V (n+1)) := H.move (time z, p (space z))

variable {p : V n → X} {z : V n}

lemma plot (hp : Plot p z) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Plot (H.step p) (lane t z) := by
  let q := fun u => (time u, p (space u))
  have hm : HoloAt H.move (q (lane t z)) := by
    simp only [q, time_lane, space_lane]
    exact H.holo t ht _
  refine hm.plot ⟨time.analyticAt _, ?_⟩
  exact (show Plot p (space (lane t z)) by rwa [space_lane]).comp (space.analyticAt _)

lemma step_switch {q : V m → X} {h : V m → V n} {w : V m}
    (hq : q =ᶠ[𝓝 w] p ∘ h) (t : ℂ) :
    H.step q =ᶠ[𝓝 (lane t w)] H.step p ∘ switch h := by
  have e : q =ᶠ[𝓝 (space (lane t w))] p ∘ h := by rwa [space_lane]
  filter_upwards [space.continuous.continuousAt.eventually e] with u hu
  simp only [Function.comp_apply, step, switch, time_lane, space_lane, hu]

def raw (a : Form Y) : Raw X :=
  fun _ p => sprint (a.ev (H.step p))

lemma onLane (a : Form Y) (hp : Plot p z) : OnLane (a.ev (H.step p)) z := by
  intro t ht
  rw [advance]
  exact (H.plot hp ht).eventually.mono fun _ hy => a.cd hy

lemma regular (a : Form Y) (x) : (H.raw a).Regular x where
  cd _ _ _ _ hp := sprint_cd (H.onLane a hp)
  rule := by
    intro m n p q h w _ hp hh hq
    apply sprint_rule hh (H.onLane a hp)
    intro t ht
    exact a.rule (by rw [switch_lane]; exact H.plot hp ht) (switch_analytic hh t)
      (H.step_switch hq t)

def path (a : Form Y) : Form X :=
  (H.raw a).form (H.regular a)

lemma ev_path (a : Form Y) (hp : Plot p z) :
    (H.path a).ev p z = sprint (a.ev (H.step p)) z :=
  (H.raw a).form_ev _ hp

lemma ev_endpoint (a : Form Y) (hp : Plot p z)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {u : X → Y} (hu : Holo u) (e : ∀ x, H.move (t,x) = u x) :
    (pull hu a).ev p z = Blade.subst (lane t) (a.ev (H.step p)) z := by
  rw [ev_pull _ _ hp]
  exact a.rule (H.plot hp ht) (lane_analytic ..) (Eventually.of_forall fun _ => by
    simp [step,e])

lemma d_path (hf : Holo f) (hg : Holo g) {a : Form Y} (ha : d a = 0) :
    d (H.path a) = pull hg a - pull hf a := by
  apply Form.ext
  intro n p z hp
  rw [ev_sub,
    H.ev_endpoint a hp (Set.right_mem_Icc.mpr zero_le_one) hg (by simpa using H.finish),
    H.ev_endpoint a hp (Set.left_mem_Icc.mpr zero_le_one) hf (by simpa using H.start),
    Complex.ofReal_one, Complex.ofReal_zero, ev_d _ hp,
    Blade.δ_congr _ (hp.eventually.mono fun _ => H.ev_path a),
    d_sprint (H.onLane a hp)]
  intro t ht
  rw [← ev_d _ (H.plot hp ht), ha, ev_zero]

end Flight
end OAI.AlgebraicGeometry.Langlands.Betti
