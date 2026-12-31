module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Chronology near a plane chart

A phase of a sufficiently local plane wave can be used as a strict
chronological test. Small chronological paths stay local by finite speed.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

section

structure Test (g : Met) (f : V 4 → ℝ) (x : V 4) : Prop where
  diff : DifferentiableAt ℝ f x
  pos (v : V 4) : (Lor.ofSlice g).time x v → 0 < fderiv ℝ f x v

variable {g : Met} {f : V 4 → ℝ} {p : ℝ → V 4} {t : ℝ} {I : Set ℝ}

lemma Test.germ (k : Test g f (p t)) (h : (Lor.ofSlice g).TimelikeGerm p I t) (ht : t ∈ I) :
    ∀ᶠ s in 𝓝 t, s ∈ I → (s < t → f (p s) < f (p t)) ∧ (t < s → f (p t) < f (p s)) := by
  obtain ⟨q,e,c,b,hb,hq⟩ := h
  rw [e.eq_of_nhdsWithin ht] at k ⊢
  rw [cdAt_iff_contDiffAt] at c
  rw [vel_eq_deriv] at hq
  have pos : 0 < fderiv ℝ f (q t) (deriv q t) :=
    pos_of_mul_pos_right (by simpa only [map_smul,smul_eq_mul] using! k.pos _ hq) hb.le
  have l := hasDerivAt_iff_tendsto_slope.mp
    (k.diff.hasFDerivAt.comp_hasDerivAt t c.differentiableAt_one.hasDerivAt)
  filter_upwards [eventually_nhdsWithin_iff.mp e,
      eventually_nhdsWithin_iff.mp (l.eventually (lt_mem_nhds pos))] with s e l hs
  simp only [slope_def_field,Function.comp_apply] at l
  rw [e hs]
  exact ⟨fun h => by linarith [ (lt_div_iff_of_neg (by linarith)).mp (l h.ne) ],
         fun h => by linarith [ (lt_div_iff₀ (by linarith)).mp (l h.ne') ]⟩

lemma test_lt {a b : ℝ} (h : (Lor.ofSlice g).TimelikeOn p I) (l : a < b)
    (s : Icc a b ⊆ I) (k : ∀ t ∈ I, Test g f (p t)) :
    f (p a) < f (p b) := by
  refine Lor.chain_Icc (fun x y => f (p x) < f (p y)) l (fun h => h.trans) fun t ht => ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(k t (s ht)).germ (h.left t (s ht)) ⟨s ht,le_refl t⟩,
      (k t (s ht)).germ (h.right t (s ht)) ⟨s ht,le_refl t⟩] with _ l r m
  exact ⟨fun lt => (l ⟨s m,lt.le⟩).1 lt,fun lt => (r ⟨s m,lt.le⟩).2 lt⟩

lemma time_test (g : Met) (x : V 4) : Test g (fun x => x 0) x := by
  let p : V 4 →L[ℝ] ℝ := .proj 0
  show Test g p x
  exact ⟨p.differentiableAt,fun v t => by rw [p.fderiv]; exact ((Cone.ofSlice_time ..).mp t).2⟩

lemma chron_time {x y : V 4} (h : (Lor.ofSlice g).Chron X x y) :
    x 0 < y 0 := by
  obtain ⟨p,h,_,rfl,rfl⟩ := h
  exact test_lt h zero_lt_one Subset.rfl (fun _ _ => time_test ..)

lemma chron_speed {C : ℝ} (cp : 0 < C)
    (v : ∀ x ∈ X, ∀ u, bil (g x) u u ≤ 0 → ‖u‖ ≤ C * |u 0|)
    (h : (Lor.ofSlice g).TimelikeOn p (Icc 0 1)) (m : MapsTo p (Icc 0 1) X) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖p t - p 0‖ ≤ (C+1) * ‖p 1 - p 0‖ := by
  have r : p t 0 ≤ p 1 0 := by
    rcases ht.2.eq_or_lt with rfl | l
    · exact le_rfl
    exact le_of_lt (test_lt h l (Icc_subset_Icc ht.1 le_rfl) (fun _ _ => time_test ..))
  rcases ht.1.eq_or_lt with rfl | l
  · rw [sub_self,norm_zero]; positivity
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have a (b : ℝ) (hb : |b| = 1) : b * (p t - p 0) i ≤ (C+1) * (p t 0 - p 0 0) := by
    let f : V 4 →L[ℝ] ℝ := (C+1) • .proj 0 - b • .proj i
    have k : f (p 0) < f (p t) := by
      refine test_lt h l (Icc_subset_Icc le_rfl ht.2) fun x hx =>
        ⟨f.differentiableAt, fun u d => ?_⟩
      rw [f.fderiv]
      have ⟨neg,pos⟩ := (Cone.ofSlice_time ..).mp d
      have n := v _ (m hx) u neg.le
      rw [abs_of_pos pos] at n
      have w : b * u i ≤ ‖u‖ := (le_abs_self _).trans
        (by rw [abs_mul,hb,one_mul]; exact norm_le_pi_norm u i)
      show 0 < (C+1)*(u 0) - b * u i
      linarith only [w,n,pos]
    have k' : 0 < (C+1)*(p t 0 - p 0 0) - b * (p t - p 0) i := by
      show 0 < f (p t - p 0)
      rw [map_sub]
      exact sub_pos.mpr k
    exact (sub_pos.mp k').le
  have k := (sub_le_sub r (le_refl (p 0 0))).trans ((le_abs_self _).trans (norm_le_pi_norm (p 1 - p 0) 0))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ C+1))
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [a 1 (by simp),a (-1) (by simp)]

end

def Desk.phase (D : Desk) (n : V 3) (y : V 4) :=
  tx 1 (-dir n) ⬝ᵥ D.locate n y

namespace Station
open scoped SmoothBranching.TangentTactic Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI] {n : Hy (V 3)} (bn : Ev (n ∈ bearings))
include bn

lemma phase_test {y : Hy (V 4)} (l : Local light h.D.v.x y) :
    Ev (Test h.D.g (h.D.phase n) y) := by
  obtain ⟨_,m⟩ := h.locate bn l
  filter_upwards [h.locate_c1 bn l,h.image (z:=h.D.locate n y)
      (by rigrow [m,low_light]) (bearing_band bn).2] with _ g i
  have t (v) : HasTan y v (h.D.phase n)
      (tx 1 (-dir n) ⬝ᵥ fderiv ℝ (h.D.locate n) y v) := by
    unfold Desk.phase
    tangent_deriv
    simp
    exact g.1
  refine ⟨(t 0).diff,fun v d => ?_⟩
  rw [(t v).eq]
  have e : h.D.plane (dir n) ∘ h.D.locate n =ᶠ[𝓝 y] id := g.2
  have k := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ i.diff g.1,fderiv_id] at k
  apply i.timelike
  rw [← ContinuousLinearMap.comp_apply,k]
  exact (show h.D.plane (dir n) (h.D.locate n y) = y from e.self_of_nhds).symm ▸ d

lemma phase_chron {x y : Hy (V 4)}
    (lx : Local light h.D.v.x x) (ly : Local light h.D.v.x y) :
    Ev ((Lor.ofSlice h.D.g).Chron X x y → h.D.phase n x < h.D.phase n y) := by
  refine ev_imp.mpr fun c => ?_
  obtain ⟨p,q⟩ := ev_exists.mp c
  obtain ⟨C,fee,vel⟩ := h.bank.model.velocity
  have k : Ev (∀ t ∈ Icc (0:ℝ) 1, Test h.D.g (h.D.phase n) (p t)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun m => h.phase_test bn (lx.trans ⟨?_⟩)
    have a : Ev (‖p t - x‖ ≤ (C+1) * ‖y-x‖) := by
      filter_upwards [vel,q,m] with _ v q m
      rw [← q.2.2.1,← q.2.2.2]
      exact chron_speed v.1 v.2 q.1 q.2.1 m
    rigrow [a,(lx.symm.trans ly).tiny,fee,spare_low,low_light]
  filter_upwards [q,k] with _ q k
  rw [← q.2.2.1,← q.2.2.2]
  exact test_lt q.1 zero_lt_one Subset.rfl k

lemma page_local {z : Hy (V 4)} (gz : ‖z‖ ≺[light] 1) :
    Local light h.D.v.x (h.D.page n z) := by
  have q := (h.head_page bn).chord (x:=z) (y:=0) (by rigrow [low_light,gz]) (by rigrow [])
  simp only [Desk.page,Desk.plane_zero,sub_zero] at q
  refine ⟨?_⟩
  simp only [Desk.page]
  rigrow [q,gz,low_light,h.length]

omit bn

lemma no_chron {z : Hy (V 4)} (gz : ‖z‖ ≺[light] 1) {w : Hy (V 3)} (ow : Ev (rad w = 1)) :
    Ev (¬ (Lor.ofSlice h.D.g).Chron X (h.D.N (Desk.screen w z)) (h.D.plane w z) ∧
        ¬ (Lor.ofSlice h.D.g).Chron X (h.D.plane w z) (h.D.N (Desk.screen w z))) := by
  have gy : ‖Desk.screen w z‖ ≺[light] 1 := by unfold Desk.screen; rigrow [ow,gz]
  have b : Ev (w ∈ bearings) :=
    ow.mono fun e => (show rad w ∈ Ioo _ _ from by rw [e]; constructor <;> norm_num)
  have p := h.page_local b gy
  have q := h.page_local b gz
  filter_upwards [h.phase_chron b p q,h.phase_chron b q p,ow,h.locate_page,b,h.door gy,h.door gz]
    with _ a c o l b y g
  have e : dir w = w := by simp [dir,o]
  rw [← h.D.plane_mem (Desk.screen_mem o z),show h.D.plane w = h.D.page w from by rw [Desk.page,e]]
  unfold Desk.phase at a c
  rw [l w b g,l w b y,e] at a c
  have d : tx 1 (-w) ⬝ᵥ Desk.screen w z = tx 1 (-w) ⬝ᵥ z := by
    simp [Desk.screen,dotProduct_sub,dotProduct_smul,Desk.null o]
  exact ⟨fun j => (a j).ne d,fun j => (c j).ne d.symm⟩

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
