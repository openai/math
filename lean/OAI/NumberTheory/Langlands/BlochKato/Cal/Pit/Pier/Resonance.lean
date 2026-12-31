module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Breakout

/-!
# Resonance on a single screen

A coarse camera snap with enough mass still admits a scene
test using its own thinner relative-arc profile. The expense
tab bound after conditioning then suffices for a broadcast
at a single tone.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Grant _root_.MeasureTheory Topology Set Pump Surface

abbrev stretchCost := EE 0.404
abbrev zoom (k) := (stretchCost k)⁻¹

lemma zoom_pos (k) : 0 < zoom k := inv_pos.mpr (EE_pos ..)

lemma zoom_use :
    ∀ᶠ k in home.f, 8 * allowance k * (2 * (zoom k * 2)) ≤ 1/2 := by
  have p : home.N 0.4039 zoom := Run.N.inv (by norm_num) (by norm_num : (0.4039:ℝ)<0.404)
  exact ((((Run.M.const 8).mul (.yardstick 1)).mn
    ((Run.M.const 2).mn (p.nm (.const 2))))).below (by norm_num)

variable {μ : Mission} {k : ℕ}

abbrev codes (d : Screen μ k) := coarse μ ⁻¹' {d}

namespace Arc

open Analysis.Langlands

variable (b : Arc μ k)

abbrev dusk := zoom k * (2 * b.depth b.x)

lemma dusk_pos : 0 < b.dusk := mul_pos (zoom_pos _) (mul_pos (by norm_num) (b.depth_pos _))

abbrev zoomAge (d) := zoom k • b.age (codes d)
abbrev film (d) := b.window (codes d)
abbrev law (d) := frame (b.film d)

def Heavy (d) := stretchCost k < (b.film d).real univ

lemma depth_ratio {x y} (h : |x-y| ≤ 1/25) :
    b.depth x ≤ 2 * b.depth y := by
  simpa [density,tint] using b.ratio h false

variable {b} (h : b.Framed)
include h

lemma Framed.dusk_open (p : 8 * allowance k * (2 * (zoom k * 2)) ≤ 1/2) :
    b.Opens (2*b.dusk) := by
  refine ⟨h,mul_pos (by norm_num) b.dusk_pos,fun z m => ?_⟩
  have q := b.depth_ratio (x := b.x) (y := pitch μ z)
    (by rw [abs_sub_comm]; exact (b.r.diff m.1).trans b.r.small)
  unfold dusk
  linarith [mul_le_mul_of_nonneg_right p (b.depth_pos b.x).le]

lemma Framed.zoom_max (d z) : b.zoomAge d z ≤ b.dusk := by
  rw [zoomAge,Age.smul_apply]
  refine mul_le_mul_of_nonneg_left ?_ (zoom_pos k).le
  by_cases m : z ∈ b.patch (codes d)
  · rw [h.hit m]
    exact b.depth_ratio ((b.r.diff m.1.1).trans b.r.small)
  · rw [h.zero m]
    exact (mul_pos (by norm_num : (0:ℝ)<2) (b.depth_pos _)).le

lemma Framed.film_eq (d) :
    b.film d = b.measure.restrict (snap μ ⁻¹' {d}) :=
  h.window_eq _

lemma Framed.snap_ae (d) :
    ∀ᵐ z ∂b.law d, snap μ z = d :=
  (frame_ac _).ae_le ((h.patch_ae (codes d)).mono fun _ m => m.2)

lemma Framed.zoom_law {d} (g : b.Heavy d) :
    0 ≤ b.zoomAge d ∧ Short (b.zoomAge d) ∧
      visor k (-1) ≤ Surface.moment (b.zoomAge d) b.i ∧
      b.law d = frame (iris b.i (b.zoomAge d)) := by
  refine ⟨smul_nonneg (zoom_pos _).le (h.nn _),?_,?_,?_⟩
  · refine ⟨_,_,b.short,fun z p => ?_⟩
    rw [zoomAge,Age.smul_apply,h.inPitch (codes d) z p,mul_zero]
  · unfold Heavy film window Measure.real at g
    rw [iris_mass _ (h.nn _), ENNReal.toReal_ofReal (moment_nn _ (h.nn _))] at g
    rw [zoomAge,map_smul]
    change _ ≤ (stretchCost k)⁻¹ * _
    refine ((visor k).mono.trans_eq (visor k).zero).trans ?_
    rw [le_inv_mul_iff₀ (EE_pos ..),mul_one]
    exact g.le
  · rw [zoomAge,iris_smul _ _ (zoom_pos k).le,frame_smul (zoom_pos k)]

end Arc

lemma live_spot {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
    {ν : ∀ k, Measure (Ω k)}
    (h : ∀ᶠ k in home.f, IsProbabilityMeasure (ν k)) :
    Nonempty (home.U.Spot ν) := by
  by_contra! e
  have q := (UFrame.tail_iff_spot (U := home.U) (μ := ν) (P := fun _ => False)).mpr
    (fun w => by exact isEmptyElim w)
  have z : Tendsto (fun k => ν k univ) home.f (𝓝 0) := by
    simpa using UFrame.eventually_tail.mp q
  have y : Tendsto (fun k => ν k univ) home.f (𝓝 1) :=
    tendsto_const_nhds.congr' (h.mono fun _ e => e.measure_univ.symm)
  exact zero_ne_one (tendsto_nhds_unique z y)

abbrev bump := EE 0.39
lemma bump_pos (k) : 0 < bump k := EE_pos ..
lemma bump_M : home.M 0.39 bump := .self

lemma saving : Tendsto (fun k => (bump k ^ 2)⁻¹) home.f (𝓝 0) := by
  have a := Run.N.inv (p := home) (by norm_num) (by norm_num : (0.38:ℝ)<0.39)
  simpa only [inv_pow,zero_pow (by decide : 2 ≠ 0)] using! a.limit.pow 2

/-- Tiny spot cost from an RMS tab. -/
lemma tab_tiny {I : Type} {p : Run I}
    {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
    {ν : ∀ k, Measure (Ω k)} {v : ∀ i, Ω (p.k i)}
    (l : Lives p ν v)
    {a} (t : home.N 0.39 a) (pos : ∀ k, 0 < a k)
    {f : ∀ k, Ω k → ℝ}
    (e : ∀ᶠ k in home.f, IsFiniteMeasure (ν k) ∧
      Tab (ν k) (a k ^ 2) (fun z => f k z ^ 2)) :
    (tiny p).Pays (fun i => f _ (v i)) := by
  refine (pays_small (p.n_pull.mpr (t.nm bump_M))).pay
    (l.via_tab (P := fun k z => f k z ≤ a k * bump k)
      (fun k => a k ^ 2) (fun k => (a k * bump k)^2) ?_ ?_)
  · exact saving.congr (fun k => by
      have := pos k
      field_simp)
  · filter_upwards [e] with k h
    have p := mul_pos (pos k) (bump_pos k)
    exact ⟨pow_pos p _,h.1,_,h.2,fun _ d => le_of_sq_le_sq d p.le⟩

variable (K : Keyboard μ) (g : ArcPath μ) {A T : Line}
    (x : Carton K.toKit.drum A) (y : Carton K.toKit.drum T)
    (f : Cells (g.hoop K).band A T)

structure Fund (k) (budget : ℝ) (d : Screen μ k) : Prop where
  frame : (g.run k).Framed
  heavy : (g.run k).Heavy d
  tab : Tab ((g.run k).law d) (budget ^ 2)
    (fun z => charge K x y (2*(g.run k).dusk) (f k) z ^ 2)

lemma resonate {a} (t : home.N 0.39 a) (pos : ∀ k, 0 < a k)
    {d : ∀ k, Screen μ k}
    (h : ∀ᶠ k in home.f, Fund K g x y f k (a k) (d k)) :
    Broadcast (g.hoop K) x y f (fun k => tap μ g.bias (d k)) := by
  let ν := fun k => (g.run k).law (d k)
  let r := fun k => (g.run k).dusk
  have rpos k : 0 < r k := Arc.dusk_pos _
  have un (u) (l : ∀ k, r k ≤ u k) : Unwarped μ.deck.rel ν u := by
    refine μ.rel_unwarp (h.mono fun k e => ?_)
    obtain ⟨m,n,p,w⟩ := e.frame.zoom_law e.heavy
    exact ⟨(rpos k).trans_le (l k),_,_,m,n,
      fun z => (e.frame.zoom_max _ z).trans (l k), p,w⟩
  have e1 := un r fun _ => le_rfl
  have e2 := un (fun k => 2*r k) fun k => by linarith [rpos k]
  obtain ⟨w⟩ := live_spot (ν := ν) (e1.mono fun _ z => z.2.1)
  let p : Run (Sigma (Step μ)) := ⟨w.u, Sigma.fst, w.fst⟩
  have lv : Lives p ν (fun i => i.2) := tendsto_id'.mpr w.le_tail
  refine ⟨_,p,fun i => shoot μ i.2,_,_, μ.deck.rel_looks.scene e1 e2 lv,
    tab_tiny lv t pos (f := fun k => charge K x y (2*r k) (f k)) ?_, ?_⟩
  · filter_upwards [h,e1] with k h e
    have := e.2.1
    exact ⟨inferInstance,h.tab⟩
  · exact w.of_ae (h.mono fun k h => (h.frame.snap_ae (d k)).mono fun _ m =>
      congrArg (tap μ g.bias) m)

def voltage (k) := 2 * noise K x y (g.run k) (f k) + zoom k

lemma voltage_le (k) : 2 * noise K x y (g.run k) (f k) ≤ voltage K g x y f k :=
  le_add_of_nonneg_right (zoom_pos _).le

lemma voltage_pos (k) : 0 < voltage K g x y f k :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hiss_nn ..)) (zoom_pos _)

def stake (k) := voltage K g x y f k * bump k

lemma stake_pos (k) : 0 < stake K g x y f k :=
  mul_pos (voltage_pos ..) (bump_pos _)

lemma stake_tiny (h : Sounds (tiny home) x y (g.hoop K).band f) :
    home.N 0.39 (stake K g x y f) :=
  Run.N.nm (Run.N.add
    ((Run.M.const 2).mn (Pays.n h (.of_forall fun _ => hiss_nn ..)))
    (Run.N.inv (by norm_num) (by norm_num : (0.39:ℝ)<0.404))) bump_M

def cutoff (b : Arc μ k) :=
  Fintype.card (Screen μ k) * stretchCost k + (bump k ^ 2)⁻¹ * b.T

lemma pick_screen {k}
    (o : (g.run k).Opens (2 * (g.run k).dusk)) (u : Fit K x y k)
    {s} (m : cutoff (g.run k) < (g.run k).measure.real s) :
    ∃ z ∈ s, Fund K g x y f k (stake K g x y f k) (snap μ z) := by
  let b := g.run k
  let v := voltage K g x y f k
  have bill : Tab b.measure (v ^ 2 * b.T)
      (fun z => charge K x y (2*b.dusk) (f k) z ^ 2) :=
    (assessment u o (f k)).weaken (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hiss_nn ..)) (voltage_le ..) _)
      (b.mass_pos _).le)
  have eq : v ^ 2 * b.T / (stake K g x y f k) ^ 2 = (bump k ^ 2)⁻¹ * b.T := by
    have : 0 < v := voltage_pos ..
    change _ / (v * bump k)^2 = _
    field_simp
  have := o.frame.finite
  obtain ⟨d,⟨z,h,rfl⟩,q,r⟩ := select_tab (s := s) (snap μ)
    (fun _ => Arc.selection (codes _)) bill
    (pow_pos (stake_pos K g x y f k) 2) (show 0 ≤ stretchCost k from (EE_pos ..).le)
    (by rw [eq]; exact m)
  refine ⟨z,h,o.frame,?_,?_⟩
  · rw [Arc.Heavy,o.frame.film_eq]
    exact q
  · rw [Arc.law,o.frame.film_eq]
    exact r


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
