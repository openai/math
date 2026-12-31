module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Waver
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Short haul transport

Exact laws for the primitives `Front.along`, `start`, `send`.
Also continuity and joint-cell estimates on ray domains.
`Route` is for journeys of bounded length in these coordinates
and with the area scale constant-order, but frame scale need not be
(e.g., far part of a long patch). For estimates on rays going
arbitrarily deep we will need a different integration argument.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

namespace Front

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : Front) {τ : X → ℝ}

def Times (τ : X → ℝ) (z : X) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), τ (f.flow z t) = t + τ z

lemma along_eq (g : X → E) (z : X) :
    f.along τ g z =
      τ z • ∫ t in Icc (0:ℝ) 1, g (f.flow z (-τ z * t)) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => g (f.flow z t)) (-τ z)
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,neg_smul] at e
  rw [along,intervalIntegral.integral_symm,← e,neg_neg]

variable {f} {z : X}

lemma deriv_along [CompleteSpace E] (hf : f.Good z) (ht : f.Times τ z) {g : X → E}
    (hg : ∀ t ∈ uIcc (-τ z) 0, ContDiffAt ℝ 0 g (f.flow z t)) :
    HasDerivAt (fun t => f.along τ g (f.flow z t)) (g z) 0 := by
  let k (t : ℝ) := g (f.flow z t)
  have hc (t) (e : t ∈ uIcc (-τ z) 0) : ContDiffAt ℝ 0 k t :=
    (hg t e).comp t (by unfold flow; fun_prop)
  have hi : ContinuousOn k (uIcc (-τ z) 0) :=
    fun t e => (hc t e).continuousAt.continuousWithinAt
  have h0 := hc 0 right_mem_uIcc
  obtain ⟨s,h,ho,hs⟩ := mem_nhds_iff.mp (h0.eventually (by simp))
  have m : ContinuousOn k s := fun _ e =>
    (show ContDiffAt ℝ 0 k _ from h e).continuousAt.continuousWithinAt
  have d := intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (m.stronglyMeasurableAtFilter ho 0 hs) h0.continuousAt
  rw [show k 0 = g z from congrArg _ (f.flow_zero z)] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [hf.straight,ht] with t e a
  have hk : (fun u => g (f.flow (f.flow z t) u)) = fun u => k (t+u) := by
    funext u
    dsimp only [k]
    rw [flow,e]
    simp only [flow,add_smul,add_assoc]
  rw [along,hk,intervalIntegral.integral_comp_add_left,a,
    show t + -(t + τ z) = -τ z by ring, add_zero]

end

def angle (f : Front) (S : Co) (τ : X → ℝ) : X → ℝ :=
  f.along τ (f.twist S)

def letter (f : Front) (S : Co) (τ : X → ℝ) : Fabric → Fabric :=
  f.postmark S (f.angle S τ)

lemma start_eq (f : Front) (S : Co) (τ : X → ℝ) (a : H) :
    f.start S τ a = f.play S (f.angle S τ) (fun _ => a) := rfl

lemma send_eq (f : Front) (S : Co) (τ : X → ℝ) (q : Fabric) :
    f.send S τ q = f.play S (f.angle S τ) (f.along τ (f.letter S τ q)) := rfl

section

variable [Gravity.API] {f : Front} {S : Co} {τ : X → ℝ} {z : X}
  (h : f.Ride S z) (ht : f.Times τ z)
  (ha : ∀ t ∈ uIcc (-τ z) 0, ContDiffAt ℝ 0 (f.twist S) (f.flow z t))

include h ht ha

lemma start_exact {a : H} (hd : DifferentiableAt ℝ (f.start S τ a) z) :
    TT (f.w z) (f.start S τ a z) ∧
    tt (f.w z) *ᵥ TOp S f.phase (f.start S τ a) z = 0 := by
  rw [start_eq] at hd ⊢
  refine ⟨play_tt h.unit, ?_⟩
  have r := h.solution (θ := f.angle S τ) (deriv_along h.good ht ha) (q := 0)
    (by simp only [postmark,Pi.zero_apply,smul_zero,mulVec_zero]; exact hasDerivAt_const ..) hd
  simpa only [Pi.zero_apply,mulVec_zero] using r

lemma send_exact {q : Fabric}
    (hq : ∀ t ∈ uIcc (-τ z) 0, ContDiffAt ℝ 0 (f.letter S τ q) (f.flow z t))
    (hd : DifferentiableAt ℝ (f.send S τ q) z) :
    TT (f.w z) (f.send S τ q z) ∧
    tt (f.w z) *ᵥ TOp S f.phase (f.send S τ q) z = tt (f.w z) *ᵥ q z := by
  rw [send_eq] at hd ⊢
  exact ⟨play_tt h.unit,h.solution (deriv_along h.good ht ha) (deriv_along h.good ht hq) hd⟩

end

end Front

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {p : Hy P} {z : Hy X} {A l : Hy ℝ}
  {f : Hy (P → Front)} {S : Hy (P → Co)} {τ : Hy (P → X → ℝ)}

private lemma blend_mem {t : ℝ} (a : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
    a * t ∈ uIcc a 0 := by
  rw [← segment_eq_uIcc]
  exact ⟨t,1-t,h.1,sub_nonneg.mpr h.2,by ring,by simp [mul_comm]⟩

lemma cell_along {g : Hy (P → X → E)}
    (hl : Ev (0 < l)) (hw : Cell b l 1 (fun q => (f q).w) p z)
    (ht : Cell b l l τ p z)
    (hg : ∀ t : Hy ℝ, Ev (t ∈ uIcc (-τ p z) 0) → Cell b l A g p ((f p).flow z t)) :
    Cell b l (l * A) (fun q => (f q).along (τ q) (g q)) p z := by
  let x : Hy ((P × X) → X) := fun y => z + l • y.2
  let d : Hy ((P × X) × ℝ → X) := fun y =>
    (-τ y.1.1 (x y.1) * y.2) • ray ((f y.1.1).w (x y.1))
  let F : Hy ((P × X) → ℝ → E) := fun y t => g y.1 (x y + d (y,t))
  have h (t : Hy ℝ) (e : Ev (t ∈ Icc (0:ℝ) 1)) :
      AllJetAt b A (Function.uncurry F) ((p,0),t) := by
    have j : AllJetAt b 1 (fun u => u) t :=
      AllJetAt.id (by change Ev (0 ≤ t ∧ t ≤ 1) at e; ugrow [e])
    have hd : AllJetAt b l d ((p,0),t) := by
      unfold d x ray
      pjet [Joint.first ht t,Joint.first hw t,Joint.second j (p,(0:X))]
    refine (hg _ (e.mono fun h => blend_mem _ h)).probe
      (u := fun y => y.1.1) (v := fun y => x y.1 + d y) hl
      (.of_forall rfl) (.of_forall (by simp [x,d,Front.flow]))
      (jet_center_fst b (p,(0:X)) t).fst ?_
    have ee : Ev ((f p).flow z (-τ p z * t) = z + d ((p,0),t)) := .of_forall (by
      simp [Front.flow,x,d])
    have v : AllJetAt b l (fun y => l • y.1.2 + d y - d ((p,0),t)) ((p,(0:X)),t) := by
      pjet [Joint.first (jet_snd_zero (E := X) b p) t,hd,hd.val]
    exact v.congr (ee.mono fun h => .of_forall fun _ => by
      dsimp only [x]
      rw [h,add_assoc,add_sub_add_left_eq_sub])
  have hi := AllJetAt.setIntegral_compact (μ := volume) (K := Icc (0:ℝ) 1)
    (.of_forall (fun {i} => isCompact_Icc)) h
  change Cell b l _ (fun q y => (f q).along (τ q) (g q) y) p z
  simp only [Front.along_eq]
  exact (AllJetAt.smul ht hi).mono (by ugrow [])

def PathBox (f : Front) (τ : X → ℝ) (D : Set X) : Prop :=
  ∀ z ∈ D, ∀ t ∈ uIcc (-τ z) 0, f.flow z t ∈ D

/-- Uniform journeys with variable frame weight. -/
structure Route (b : Budget) (f : Hy (P → Front)) (S : Hy (P → Co))
    (τ : Hy (P → X → ℝ)) (α : Hy (X → ℝ)) (p : Hy P) (D : Hy (Set X)) : Prop where
  box : Ev (PathBox (f p) (τ p) D)
  ride {z : Hy X} (hz : Ev (z ∈ D)) : RideCell b 1 (α z) 1 f S p z
  time {z : Hy X} (hz : Ev (z ∈ D)) : Cell b 1 1 τ p z
  law {z : Hy X} (hz : Ev (z ∈ D)) : Ev ((f p).Times (τ p) z)

namespace Route

variable {α : Hy (X → ℝ)} {D : Hy (Set X)} (h : Route b f S τ α p D)
include h

lemma inside (hz : Ev (z ∈ D)) {t : Hy ℝ} (e : Ev (t ∈ uIcc (-τ p z) 0)) :
    Ev ((f p).flow z t ∈ D) := by
  filter_upwards [h.box,hz,e] with i a b c using a _ b _ c

lemma along (hz : Ev (z ∈ D)) {g : Hy (P → X → E)}
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Cell b 1 A g p y) :
    Cell b 1 A (fun q => (f q).along (τ q) (g q)) p z := by
  exact (cell_along (.of_forall one_pos) (h.ride hz).w (h.time hz)
    (fun _ e => hg _ (h.inside hz e))).mono (by ugrow [])

lemma regular (hz : Ev (z ∈ D)) {g : Hy (P → X → E)}
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Cell b 1 A g p y) :
    Ev (∀ t ∈ uIcc (-τ p z) 0, ContDiffAt ℝ 0 (g p) ((f p).flow z t)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun e =>
    (hg _ (h.inside hz e)).fix.cd (.of_forall one_pos) 0

variable [Calibrated]

lemma angle (hz : Ev (z ∈ D)) :
    Cell b 1 1 (fun q => (f q).angle (S q) (τ q)) p z :=
  h.along hz fun _ e => (h.ride e).twist.mono (by ugrow [])

lemma letter (hz : Ev (z ∈ D)) {g : Hy (P → Fabric)}
    (hg : Cell b 1 (A / α z ^ 3) g p z) :
    Cell b 1 A (fun q => (f q).letter (S q) (τ q) (g q)) p z :=
  ((h.ride hz).postmark (h.angle hz) hg).mono (by ugrow [(h.ride hz).size])

lemma start (hz : Ev (z ∈ D)) {a : Hy (P → H)} (ha : AllJetAt b A a p) :
    Cell b 1 (A / α z) (fun q => (f q).start (S q) (τ q) (a q)) p z := by
  simp only [Front.start_eq]
  exact ((h.ride hz).play (h.angle hz) (.first ha z)).mono (by ugrow [])

lemma send [Gravity.API] (hz : Ev (z ∈ D)) {g : Hy (P → Fabric)}
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Cell b 1 (A / α y ^ 3) g p y) :
    Cell b 1 (A / α z) (fun q => (f q).send (S q) (τ q) (g q)) p z ∧
    Ev (TT ((f p).w z) ((f p).send (S p) (τ p) (g p) z) ∧
      tt ((f p).w z) *ᵥ TOp (S p) (f p).phase ((f p).send (S p) (τ p) (g p)) z =
      tt ((f p).w z) *ᵥ g p z) := by
  have m := h.ride hz
  have r (y : Hy X) (e : Ev (y ∈ D)) := h.letter e (hg y e)
  have a : Cell b 1 (A / α z) (fun q => (f q).send (S q) (τ q) (g q)) p z := by
    simp only [Front.send_eq]
    exact (m.play (h.angle hz) (h.along hz r)).mono (by ugrow [])
  refine ⟨a,?_⟩
  filter_upwards [m.ride,h.law hz,h.regular hz (fun _ e => (h.ride e).twist),
    h.regular hz r,a.fix.cd m.width 1] with i m ht ha hq d
  exact Front.send_exact m ht ha hq (d.differentiableAt (by simp))

lemma start_exact [Gravity.API] (hz : Ev (z ∈ D)) {a : Hy (P → H)}
    (ha : AllJetAt b A a p) :
    Ev (TT ((f p).w z) ((f p).start (S p) (τ p) (a p) z) ∧
      tt ((f p).w z) *ᵥ TOp (S p) (f p).phase ((f p).start (S p) (τ p) (a p)) z = 0) := by
  filter_upwards [(h.ride hz).ride,h.law hz,h.regular hz (fun _ e => (h.ride e).twist),
    (h.start hz ha).fix.cd (h.ride hz).width 1] with i m ht ha d
  exact Front.start_exact m ht ha (d.differentiableAt (by simp))

lemma send_short (hz : Ev (z ∈ D)) (hl : l ≲[b] 1)
    (m : RideCell b l (α z) 1 f S p z) (ht : Cell b l l τ p z)
    {g : Hy (P → Fabric)}
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Cell b 1 (A / α y ^ 3) g p y) :
    Cell b l (A*l / α z) (fun q => (f q).send (S q) (τ q) (g q)) p z := by
  simp only [Front.send_eq]
  have v : Ev ((0:ℝ) < 1) := .of_forall one_pos
  have r (y : Hy X) (e : Ev (y ∈ D)) := (h.letter e (hg y e)).shrink v hl
  exact (m.play ((h.angle hz).shrink v hl) (cell_along m.width m.w ht fun _ e =>
    r _ (h.inside hz e))).mono (by ugrow [])

end Route

/-! ## Continuity -/

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}
  {f : Hy (I → P → Front)} {S : Hy (I → P → Co)} {τ : Hy (I → P → X → ℝ)}

lemma both_along {g : Hy (I → P → X → E)}
    (hw : Both K (fun u q => (f u q).w) t p z)
    (ht : Both K τ t p z)
    (hg : ∀ s : Hy ℝ, Ev (s ∈ uIcc (-τ t p z) 0) →
      Both K g t p ((f t p).flow z s)) :
    Both K (fun u q => (f u q).along (τ u q) (g u q)) t p z := by
  refine ht.neg.integral .zero (r := fun u y => g u y.1.1 ((f u y.1.1).flow y.1.2 y.2)) ?_
  intro s e
  have a := Arrives.id (K := K) (t := t) (x := ((p,z),s))
  exact (hg s e).probe (y := ((p,z),s))
    (u := fun _ y => y.1.1) (v := fun u y => (f u y.1.1).flow y.1.2 y.2)
    a.fst.fst (a.fst.snd.add (a.snd.smul (a.fst.andThen hw.ray_map)))

structure Sailing (K : Hy (Set I)) (f : Hy (I → P → Front)) (S : Hy (I → P → Co))
    (τ : Hy (I → P → X → ℝ)) (t : Hy I) (p : Hy P) (D : Hy (Set X)) : Prop where
  box : Ev (PathBox (f t p) (τ t p) D)
  ride {z : Hy X} (hz : Ev (z ∈ D)) : RideBoth K f S t p z
  time {z : Hy X} (hz : Ev (z ∈ D)) : Both K τ t p z

namespace Sailing

variable {D : Hy (Set X)} (h : Sailing K f S τ t p D)
include h

lemma along (hz : Ev (z ∈ D)) {g : Hy (I → P → X → E)}
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Both K g t p y) :
    Both K (fun u q => (f u q).along (τ u q) (g u q)) t p z := by
  refine both_along (h.ride hz).w (h.time hz) fun s e => hg _ ?_
  filter_upwards [h.box,hz,e] with i a b c using a _ b _ c

variable [Calibrated]

lemma angle (hz : Ev (z ∈ D)) :
    Both K (fun u q => (f u q).angle (S u q) (τ u q)) t p z :=
  h.along hz fun _ e => (h.ride e).twist

lemma start (hz : Ev (z ∈ D)) {a : Hy (I → P → H)} (ha : Arrives K a t p) :
    Both K (fun u q => (f u q).start (S u q) (τ u q) (a u q)) t p z := by
  simp only [Front.start_eq]
  exact (h.ride hz).play (h.angle hz) (.first ha z)

lemma send (hz : Ev (z ∈ D)) {g : Hy (I → P → Fabric)}
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Both K g t p y) :
    Both K (fun u q => (f u q).send (S u q) (τ u q) (g u q)) t p z := by
  simp only [Front.send_eq,Front.letter]
  exact (h.ride hz).play (h.angle hz) (h.along hz fun y e =>
    (h.ride e).postmark (h.angle e) (hg y e))

end Sailing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
