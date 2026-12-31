module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Propagate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts

/-!
# Playback lemmas

Compatibility of the leg-wise solutions. We expose the pieces of geometry
needed here. In particular the convenience of the framed equations: on an
overlap of two leg charts, there is just one Eulerian equation to test;
no comparing derivatives of solutions on the rim is needed.

Both phase and wave matching use these lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK (WaveFn PhaseFn)
open Optic
open Ultra Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Ordinary

def far (i : UnitID) : Leg := ⟨!i.origin, i, .back⟩

variable (s : Site)

def road (p : Leg) (l : Label) : Set ℝ := {t | Clear s p l t}

structure Fits (i : UnitID) (l : Label) : Prop where
  has : s.has i
  size : s.way.size i l < 12

def trace (u : Fabric) (p : Leg) (l : Label) (t : ℝ) : Ten ℝ :=
  u (cart s p l t)

/-- The single equation to test. The phase case acts on ten parallel
copies for convenience. -/
def test (v : Voice) (u : Fabric) (x : V 4) : Ten ℝ :=
  match v with
  | .wave => s.transport u x
  | .phase => fun j => s.D (fun z => u z j) x

def marks (p : Leg) (x : V 4) : Label × ℝ :=
  let y := getAt p.c x
  (s.way.label p.c y, y 0)

structure Aligned : Prop where
  net (v p l) : Network (line s v p l) (road s p l)
  cont {p l t} : Clear s p l t → ContinuousAt (cart s p l) t
  play {p l t} : Clear s p l t → ∀ v u, ContDiffAt ℝ ∞ u (cart s p l t) → ∀ f,
    Signal (line s v p l) (trace s u p l) f t ↔ test s v u (cart s p l t) = f
  seam {i l} : Fits s i l → ∀ h, Clear s (here i h) l (s.way.seam i h)
  meet_clear {i l} : Fits s i l → ∀ cue c, let p : Leg := ⟨c, i, .back⟩
    Clear s p l (meet s cue p l)
  meet_eq {i l} : Fits s i l → ∀ cue,
    cart s (far i) l (meet s cue (far i) l) =
      cart s (here i .back) l (meet s cue (here i .back) l)
  read {p l t} : Clear s p l t → marks s p (cart s p l t) = (l, t)
  switch {p q l m t u} : Clear s p l t → Clear s q m u →
    cart s p l t = cart s q m u →
    p.i = q.i ∧ p.h = q.h ∧ l = m ∧ (∀ v, taper s v p l t = taper s v q m u)
  collar {i l t u} : Clear s (far i) l t → Clear s (here i .back) l u →
    cart s (far i) l t = cart s (here i .back) l u →
      ∀ cue, ∀ t' ∈ uIcc (meet s cue (far i) l) t, ∃ u', Clear s (here i .back) l u' ∧
        cart s (far i) l t' = cart s (here i .back) l u'

variable {s} {p q : Leg} {i : UnitID} {l : Label} {t : ℝ}

lemma Clear.fits (h : Clear s p l t) : Fits s p.i l :=
  ⟨h.has, h.size⟩

lemma Clear.cartesian (h : Clear s p l t) : cart s p l t ∈ s.exterior :=
  ⟨p.c, _, h.ext, rfl⟩

lemma Clear.out (h : Clear s p l t) (ho : p.h = .out) : s.way.Out p.c p.i l t := by
  have e := h.leg.trans ho
  rw [wayHalf] at e
  split at e
  · assumption
  · cases e

lemma Clear.here_far (h : Clear s p l t) :
    (∃ i k, p = here i k) ∨ ∃ i, p = far i := by
  rcases p with ⟨c, i, k⟩
  by_cases e : c = i.origin
  · exact .inl ⟨i, k, by rw [e]; rfl⟩
  · cases k
    · exact (e (h.out rfl).1).elim
    · have hf : c = (!i.origin) := by
        revert e; generalize i.origin = d; cases c <;> cases d <;> decide
      exact .inr ⟨i, by rw [hf]; rfl⟩

@[simp] lemma here_c (k : Half) : (here i k).c = i.origin := rfl
@[simp] lemma here_i (k : Half) : (here i k).i = i := rfl
@[simp] lemma here_h (k : Half) : (here i k).h = k := rfl
@[simp] lemma far_c : (far i).c = (!i.origin) := rfl
@[simp] lemma far_i : (far i).i = i := rfl
@[simp] lemma far_h : (far i).h = .back := rfl

section
variable (s) (a : Plan)

lemma born_here {k : Half} (e : k = .out ∨ a.rim = false) :
    born s a (here i k) l = s.way.seam i k := ite_eq_left ⟨rfl, e⟩

lemma born_brim (e : a.rim) : born s a (here i .back) l = meet s a.cue (here i .back) l :=
  ite_eq_right (by simp [e])

lemma born_far : born s a (far i) l = meet s a.cue (far i) l := ite_eq_right (by simp)

variable (g : WaveFn) (d : Start)

lemma initial_here (k : Half) (θ : ℝ) :
    initial s a g d (here i k) l θ = d i k l θ := ite_eq_left rfl

lemma initial_far (θ : ℝ) :
    initial s a g d (far i) l θ =
      raw s a g d (here i .back) l θ (meet s a.cue (here i .back) l) := by
  rw [raw, initial_here, initial, ite_eq_right (by simp)]
  rfl

/-- The untapered solution in leg `p`, locally read in Cartesian coordinates. -/
def clearPane (p : Leg) : WaveFn := fun z =>
  raw s a g d p (marks s p z.1).1 z.2 (marks s p z.1).2

/-- The data regularity used for comparing the solutions. No compatibility
between leg readings is assumed. -/
structure Casting : Prop extends Aligned s where
  source_sm : ∀ x ∈ s.exterior, ∀ θ, ContDiffAt ℝ ∞ g (x, θ)
  pane_sm {p : Leg} {l : Label} {t : ℝ} : Clear s p l t →
    ∀ θ, ContDiffAt ℝ ∞ (clearPane s a g d p) (cart s p l t, θ)

end

variable {a : Plan} {g : WaveFn} {d : Start}

namespace Aligned

variable (hs : Aligned s)
include hs

lemma pane (a : Plan) (g : WaveFn) (d : Start) (h : Clear s p l t) (θ : ℝ) :
    clearPane s a g d p (cart s p l t, θ) = raw s a g d p l θ t := by
  simp only [clearPane, hs.read h]

lemma road_open (p l) : IsOpen (road s p l) :=
  (hs.net .wave p l).op

lemma seg {r} (hr : Clear s p l r) (ht : Clear s p l t) :
    uIcc r t ⊆ road s p l :=
  (hs.net .wave p l).conn.ordConnected.uIcc_subset hr ht

lemma meet_here (h : Fits s i l) (cue) :
    Clear s (here i .back) l (meet s cue (here i .back) l) :=
  hs.meet_clear h cue _

lemma meet_far (h : Fits s i l) (cue) :
    Clear s (far i) l (meet s cue (far i) l) :=
  hs.meet_clear h cue _

lemma born_clear_here (h : Fits s i l) (a : Plan) (k : Half) :
    Clear s (here i k) l (born s a (here i k) l) := by
  by_cases e : k = .out ∨ a.rim = false
  · rw [born_here _ _ e]
    exact hs.seam h k
  · cases k <;> simp at e
    rw [born_brim _ _ e]
    exact hs.meet_here h _

lemma born_clear (h : Clear s p l t) (a : Plan) :
    Clear s p l (born s a p l) := by
  rcases h.here_far with ⟨i, k, rfl⟩ | ⟨i, rfl⟩
  · exact hs.born_clear_here h.fits a k
  · rw [born_far]
    exact hs.meet_far h.fits _

lemma reach (h : Clear s p l t) (a : Plan) : uIcc (born s a p l) t ⊆ road s p l :=
  hs.seg (hs.born_clear h a) h

end Aligned

namespace Casting

variable (hs : Casting s a g d)
include hs

lemma start (h : Clear s p l t) (θ : ℝ) :
    raw s a g d p l θ (born s a p l) = initial s a g d p l θ :=
  (hs.net ..).start (hs.born_clear h a) _

lemma start_here (h : Fits s i l) (k : Half) (θ : ℝ) :
    raw s a g d (here i k) l θ (born s a (here i k) l) = d i k l θ :=
  (hs.start (hs.seam h k) θ).trans (initial_here ..)

lemma handoff (h : Fits s i l) (θ : ℝ) :
    raw s a g d (far i) l θ (meet s a.cue (far i) l) =
      raw s a g d (here i .back) l θ (meet s a.cue (here i .back) l) := by
  have h₁ := hs.start (hs.meet_far h a.cue) θ
  rw [born_far, initial_far] at h₁
  exact h₁

lemma signal (h : Clear s p l t) (θ : ℝ) :
    Signal (line s a.voice p l) (raw s a g d p l θ) (g (cart s p l t, θ)) t := by
  have hc : ContinuousOn (source s g p l θ) (road s p l) := by
    intro u hu
    have hg := hs.source_sm _ (Clear.cartesian hu) θ
    exact (hg.continuousAt.comp (f := fun t => (cart s p l t, θ))
      ((hs.cont hu).prodMk_nhds continuousAt_const)).continuousWithinAt
  exact (hs.net ..).deriv hc _ (hs.born_clear h a) h

lemma test_of_eq (h : Clear s p l t) {u : Fabric} (hu : ContDiffAt ℝ ∞ u (cart s p l t))
    (θ : ℝ) (eq : trace s u p l =ᶠ[𝓝 t] raw s a g d p l θ) :
    test s a.voice u (cart s p l t) = g (cart s p l t, θ) :=
  (hs.play h _ _ hu _).mp ((hs.signal h θ).congr eq)

lemma sm (h : Clear s p l t) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun x => clearPane s a g d p (x, θ)) (cart s p l t) :=
  (hs.pane_sm h θ).fun_comp (cart s p l t) (contDiffAt_id.prodMk contDiffAt_const)

lemma test_pane (h : Clear s p l t) (θ : ℝ) :
    test s a.voice (fun x => clearPane s a g d p (x, θ)) (cart s p l t) =
      g (cart s p l t, θ) :=
  hs.test_of_eq h (hs.sm h θ) θ (eventually_of_mem ((hs.road_open p l).mem_nhds h)
    fun _ hr => hs.pane _ _ _ hr θ)

/-- Equality on the collar, by uniqueness in the far chamber,
starting at the common point on the brim. -/
lemma near_far {u : ℝ} (ff : Clear s (far i) l t) (nn : Clear s (here i .back) l u)
    (e : cart s (far i) l t = cart s (here i .back) l u) (θ : ℝ) :
    raw s a g d (far i) l θ t = raw s a g d (here i .back) l θ u := by
  let v : Fabric := fun x => clearPane s a g d (here i .back) (x, θ)
  have f : Fits s i l := nn.fits
  have br := hs.meet_far f a.cue
  have sub := hs.seg br ff
  rw [← hs.pane _ _ _ nn, ← e]
  refine (hs.net a.voice (far i) l).unique (f := source s g (far i) l θ)
    (w := trace s v (far i) l) br ff (fun r hr => hs.signal (sub hr) θ) ?_ ?_
  · intro r hr
    obtain ⟨_, h, eq⟩ := hs.collar ff nn e a.cue r hr
    apply (hs.play (sub hr) a.voice v (eq.symm ▸ hs.sm h θ) _).mpr
    rw [source, eq]
    exact hs.test_pane h θ
  · rw [hs.handoff f, trace, hs.meet_eq f]
    exact (hs.pane _ _ _ (hs.meet_here f a.cue) _).symm

lemma same_leg {u : ℝ} (h : Clear s p l t) (k : Clear s p l u)
    (e : cart s p l t = cart s p l u) : t = u :=
  congrArg Prod.snd ((hs.read h).symm.trans ((congrArg _ e).trans (hs.read k)))

lemma raw_eq {m : Label} {u : ℝ} (h : Clear s p l t) (k : Clear s q m u)
    (e : cart s p l t = cart s q m u) (θ : ℝ) :
    raw s a g d p l θ t = raw s a g d q m θ u := by
  obtain ⟨ei, eh, rfl, -⟩ := hs.switch h k e
  rcases h.here_far with ⟨i, v, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases k.here_far with ⟨j, w, rfl⟩ | ⟨j, rfl⟩ <;>
    change i = j at ei <;> subst j
  · change v = w at eh
    subst w
    rw [hs.same_leg h k e]
  · change v = .back at eh
    subst v
    exact (hs.near_far k h e.symm θ).symm
  · change _ = w at eh
    subst w
    exact hs.near_far h k e θ
  · rw [hs.same_leg h k e]

end Casting

theorem at_aim {x : V 4} {e : Shot} (he : aim s x = some e) :
    Clear s e.p e.l e.t ∧ cart s e.p e.l e.t = x := by
  rw [aim] at he
  split at he
  · rename_i h
    cases he
    exact h.choose_spec
  · cases he

theorem Clear.aim (h : Clear s p l t) : ∃ e, Light.aim s (cart s p l t) = some e := by
  unfold Light.aim
  rw [dite_eq_left (by exact ⟨⟨p, l, t⟩, h, rfl⟩)]
  exact ⟨_, rfl⟩

lemma paint_of_ne_zero {x : V 4} {θ : ℝ} (h : paint s a g d (x, θ) ≠ 0) :
    ∃ p l t, Clear s p l t ∧ cart s p l t = x ∧ taper s a.voice p l t ≠ 0 ∧
      raw s a g d p l θ t ≠ 0 := by
  rw [paint] at h
  split at h
  · exact (h rfl).elim
  · rename_i p l t he
    obtain ⟨hc, hx⟩ := at_aim he
    exact ⟨p, l, t, hc, hx, (smul_ne_zero_iff.mp h)⟩

namespace Casting

variable (hs : Casting s a g d)
include hs

lemma painted (h : Clear s p l t) (θ : ℝ) :
    paint s a g d (cart s p l t, θ) = taper s a.voice p l t • raw s a g d p l θ t := by
  obtain ⟨⟨q, m, u⟩, he⟩ := h.aim
  obtain ⟨k, e⟩ := at_aim he
  rw [(hs.switch h k e.symm).2.2.2, hs.raw_eq h k e.symm]
  simp only [paint, he]

end Casting

def limitAge (s : Site) (v : Voice) (i : UnitID) : ℝ :=
  match v with
  | .wave => s.H i
  | .phase => 2 * s.H i + 2

lemma fade_one {v : Voice} (ht : i.age t < limitAge s v i) :
    fade s v i t = 1 := by
  cases v with
  | phase =>
    apply Real.smoothTransition.one_of_one_le
    simp only [limitAge] at ht
    linarith only [ht]
  | wave =>
    simp only [limitAge, Site.H, UnitID.age] at ht
    apply Replay.veil_one
    rw [shift_add]
    linarith only [ht]

lemma taper_eq {v : Voice} (hm : s.way.size p.i l < 10) :
    taper s v p l t = fade s v p.i t := by
  rw [taper, Real.smoothTransition.one_of_one_le (by linarith only [hm]), one_mul]

namespace Casting
variable (hs : Casting s a g d)
include hs

lemma bright (h : Clear s p l t) (hm : s.way.size p.i l < 10)
    (ht : p.i.age t < limitAge s a.voice p.i) (θ : ℝ) :
    paint s a g d (cart s p l t, θ) = raw s a g d p l θ t := by
  rw [hs.painted h, taper_eq hm, fade_one ht, one_smul]

lemma solves (h : Clear s p l t) (hm : s.way.size p.i l < 10)
    (ht : p.i.age t < limitAge s a.voice p.i) (θ : ℝ)
    (cd : ContDiffAt ℝ ∞ (fun x => paint s a g d (x, θ)) (cart s p l t)) :
    test s a.voice (fun x => paint s a g d (x, θ)) (cart s p l t) =
      g (cart s p l t, θ) := by
  apply hs.test_of_eq h cd
  have e : ∀ᶠ u in 𝓝 t, p.i.age u < limitAge s a.voice p.i :=
    (continuousAt_id.sub continuousAt_const).eventually (gt_mem_nhds ht)
  filter_upwards [(hs.road_open p l).mem_nhds h, e] with u hu ht
  exact hs.bright hu hm ht _

/-! ## Musical, zeros, locality -/

lemma silent (h : Clear s p l t) (θ : ℝ) (he : initial s a g d p l θ = 0)
    (hf : ∀ u ∈ uIcc (born s a p l) t, g (cart s p l u, θ) = 0) :
    raw s a g d p l θ t = 0 := by
  refine (hs.net a.voice p l).zero (hs.born_clear h a) h ?_ ((hs.start h θ).trans he)
  intro u hu
  rw [← hf u hu]
  exact hs.signal (hs.reach h a hu) θ

end Casting

/-- Two-step induction for propagation arguments. Prove the claim at
each launch point in the packet's own chamber; show it transfers to
the far chamber at a handoff; then just show propagation on one leg. -/
lemma Aligned.walk (hs : Aligned s) (a : Plan) {P : Leg → ℝ → Prop}
    (home : ∀ i k, Fits s i l → P (here i k) (born s a (here i k) l))
    (give : ∀ i, Fits s i l → P (here i .back) (meet s a.cue (here i .back) l) →
      P (far i) (meet s a.cue (far i) l))
    (step : ∀ p t, Clear s p l t → P p (born s a p l) → P p t) (h : Clear s p l t) :
    P p t := by
  apply step _ _ h
  rcases h.here_far with ⟨i, k, rfl⟩ | ⟨i, rfl⟩
  · exact home i k h.fits
  · rw [born_far]
    exact give i h.fits (step _ _ (hs.meet_here h.fits a.cue) (home i .back h.fits))

namespace Casting
variable (hs : Casting s a g d)
include hs

lemma music_raw {m n : ℕ}
    (hg : ∀ x ∈ s.exterior, Musical m n (fun θ => g (x, θ)))
    (hd : ∀ i k, Fits s i l → Musical m n (d i k l))
    (h : Clear s p l t) : Musical m n (fun θ => raw s a g d p l θ t) := by
  refine hs.walk a (P := fun p t => Musical m n (fun θ => raw s a g d p l θ t)) ?_ ?_ ?_ h
  · intro i k hi
    exact (hd i k hi).congr fun θ => (hs.start_here hi k θ).symm
  · exact fun i hi hm => hm.congr fun θ => (hs.handoff hi θ).symm
  · intro p t h
    exact (hs.net ..).music (hs.born_clear h a) h
      (fun _ hu => hs.signal hu) (fun _ hu => hg _ (Clear.cartesian hu))

lemma music {m n : ℕ}
    (hg : ∀ x ∈ s.exterior, Musical m n (fun θ => g (x, θ)))
    (hd : ∀ i k l, Fits s i l → Musical m n (d i k l))
    (x : V 4) : Musical m n (fun θ => paint s a g d (x, θ)) := by
  cases he : aim s x with
  | none =>
    simp only [paint, he]
    exact .zero
  | some e =>
    obtain ⟨h, rfl⟩ := at_aim he
    simp only [hs.painted h]
    exact (hs.music_raw hg (fun i k => hd i k _) h).const_smul _

/-- No signal on the half-ray if neither launch datum nor source. -/
lemma dry (h : Clear s p l t) (θ : ℝ) (hd : d p.i p.h l θ = 0)
    (hg : ∀ c u, Clear s ⟨c, p.i, p.h⟩ l u → g (cart s ⟨c, p.i, p.h⟩ l u, θ) = 0) :
    raw s a g d p l θ t = 0 := by
  -- separate handoff if needed
  apply hs.silent h θ _ (fun _ hu => hg _ _ (hs.reach h a hu))
  rcases h.here_far with ⟨i, k, rfl⟩ | ⟨i, rfl⟩
  · rw [initial_here]; exact hd
  · rw [initial_far]
    have r := hs.meet_here h.fits a.cue
    apply hs.silent r θ _ (fun _ hu => hg _ _ (hs.reach r a hu))
    rw [initial_here]
    exact hd

end Casting

end Ordinary

section
open scoped Ultra.Grow

/-! ## Kernel and weight bookkeeping -/

def Voice.delta : Voice → ℝ
  | .phase => 0
  | .wave => 0.8

def Voice.cost (v : Voice) (duration : ℝ) : ℝ := Real.exp (-v.delta * duration)

def rowCost (s : Site) (z : ℂ) (i : UnitID) : ℝ :=
  Real.exp (s.bias z * shift i.slot)

def toll (s : Site) (v : Voice) (z : ℂ) (i : UnitID) (t : ℝ) : ℝ :=
  Real.exp (s.bias z * t) * v.cost (i.age t)

/-- Abbreviation for "bounded independently of age", i.e. limited at
level one (strictly stronger than at WKB subpower budget). -/
local notation:max "Short " r:max => (r ≲[Budget.level 1] 1)

lemma exp_bound {x y r : Hy ℝ} (hr : Short r) (h : Ev ((x : ℝ) ≤ r + y)) :
    Real.exp x ≲[Budget.level 1] Real.exp y := by
  obtain ⟨c, sc, hc⟩ := Budget.ok_level_iff.mp (Budget.bound_one _ |>.mp hr)
  refine Budget.bound_level_iff.mpr
    ⟨Real.exp c, sc.map Real.exp, .of_forall (Real.exp_pos _), ?_⟩
  filter_upwards [h, hc] with _ h hc
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, Real.exp_le_exp]
  exact h.trans (add_le_add_left ((le_abs_self _).trans hc) _)

lemma exp_comparable {x y : Hy ℝ} (h : Short (x - y)) :
    Real.exp x ≐[Budget.level 1] Real.exp y := by
  have h' : Short (y - x) := by
    simpa only [neg_sub] using (show Short (-(x - y)) by ugrow [h])
  exact ⟨exp_bound h (.of_forall (by intro; rw [sub_add_cancel])),
    exp_bound h' (.of_forall (by intro; rw [sub_add_cancel]))⟩

variable {w : Theater} {v : Voice} {z : Hy ℂ}
variable {i : Hy UnitID} {t : Hy ℝ}

structure Windy (w : Theater) (z : Hy ℂ) : Prop where
  bias : Short (w.site.bias z)
  nonneg : Ev (0 ≤ w.site.bias z)

lemma Windy.early (hw : Windy w z) (v : Voice) (h : Short (i.age t)) :
    toll w.site v z i t ≐[w.scale.sub] rowCost w.site z i := by
  simp only [toll, rowCost, Voice.cost, ← Real.exp_add]
  apply Budget.SameOrder.mono _ w.toLoc.level_le_sub
  apply exp_comparable
  have e : Ev (w.site.bias z * t + -v.delta * i.age t - w.site.bias z * shift i.slot =
      (w.site.bias z - v.delta) * i.age t) :=
    .of_forall (by intro; rw [UnitID.age]; ring)
  ugrow [e, h, hw.bias]

lemma Windy.proceed (hw : Windy w z) {r : Hy ℝ} (h : Short (max (r - t) 0)) :
    v.cost (t - r) * toll w.site v z i r ≲[w.scale.sub] toll w.site v z i t := by
  simp only [toll, Voice.cost, ← Real.exp_add]
  apply Budget.Bound.mono _ w.toLoc.level_le_sub
  refine exp_bound (r := w.site.bias z * max (r - t) 0) (by ugrow [h, hw.bias]) ?_
  filter_upwards [hw.nonneg] with _ hz
  unfold UnitID.age
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left (r - t) 0) hz) _)
  exact le_of_eq (by ring)

/-- The underlying thermal estimate package needed to propagate
regularity. `amp` is only needed forwards or a short distance backwards. -/
structure Lit (w : Theater) : Prop where
  aligned : Ev (Aligned w.site)
  young {p : Hy Leg} {l : Hy Label} {t : Hy ℝ} (h : Ev (Clear w.site p l t)) :
    Short (max (-p.i.age t) 0)
  time {p : Hy Leg} {l : Hy Label} {t : Hy ℝ} (h : Ev (Clear w.site p l t)) :
    p.i.age t ≲[w.scale.sub] 1
  seam {i : Hy UnitID} (h : Ev (w.site.has i)) (k : Hy Half) :
    Short (i.age (w.site.way.seam i k))
  meet (cue : Cue) (p : Hy Leg) (l : Hy Label) (h : Ev (Fits w.site p.i l)) :
    Short (p.i.age (Light.meet w.site cue p l)) ∧
      Slide w.scale.sub (Light.meet w.site cue p) l
  line (v : Voice) {p : Hy Leg} {l : Hy Label} {t : Hy ℝ} (h : Ev (Clear w.site p l t)) :
    Cable w.scale.sub (Function.uncurry (Light.line w.site v p)) (l, t)
  amp (v : Voice) {p : Hy Leg} {l : Hy Label} {r t : Hy ℝ}
      (hr : Ev (Clear w.site p l r)) (ht : Ev (Clear w.site p l t))
      (h : Short (max (r - t) 0)) :
    SmoothJetAt w.scale.sub (v.cost (t - r))
      (fun y : Label × ℝ × ℝ =>
        Micro.ampAlong (fun u => (Light.line w.site v p y.1 u).A) y.2.1 y.2.2)
      (l, r, t)

lemma Slide.congr {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {x : Hy E} {f g : Hy (E → F)}
    (hf : Slide b f x) (h : Ev (g =ᶠ[𝓝 x] f)) : Slide b g x :=
  ⟨hf.center.congr (h.mono fun e => e.sub (.of_forall fun _ => e.self_of_nhds))⟩

variable {p : Hy Leg} {l : Hy Label}

lemma Lit.birth (hs : Lit w) (a : Plan) (h : Ev (Fits w.site p.i l)) :
    Short (p.i.age (born w.site a p l)) ∧ Slide w.scale.sub (born w.site a p) l := by
  suffices e : ∃ f : Hy (Label → ℝ), Ev (born w.site a p = f) ∧
      Short (p.i.age (f l)) ∧ Slide w.scale.sub f l by
    obtain ⟨_, he, hb, hf⟩ := e
    refine ⟨.trans (.of_ev_eq ?_) hb,
      hf.congr (he.mono fun e => Filter.EventuallyEq.of_eq e)⟩
    exact he.mono fun e => by rw [e]
  by_cases hb : Ev (p.c = p.i.origin ∧ (p.h = .out ∨ a.rim = false))
  · refine ⟨_, hb.mono fun he => funext fun _ => ite_eq_left he,
      hs.seam (h.mono fun k => k.has) p.h, Slide.const _⟩
  · exact ⟨_, (ev_not.mpr hb).mono fun he => funext fun _ => ite_eq_right he,
      hs.meet a.cue p l h⟩

lemma Lit.trip (hs : Lit w) (h : Ev (Clear w.site p l t)) (a : Plan) :
    (t - born w.site a p l ≲[w.scale.sub] 1) ∧
      ∀ r : Hy ℝ, Ev (r ∈ uIcc (born w.site a p l) t) →
        Ev (Clear w.site p l r) ∧ Short (max (r - t) 0) := by
  have g := (hs.birth a (h.mono fun k => k.fits)).1
  constructor
  · have e : Ev (t - born w.site a p l = p.i.age t - p.i.age (born w.site a p l)) :=
      .of_forall (by intro; rw [UnitID.age, UnitID.age, sub_sub_sub_cancel_right])
    ugrow [hs.time h, e, g.mono w.toLoc.level_le_sub]
  · intro r hr
    constructor
    · filter_upwards [hs.aligned, h, hr] with _ ha ht hr using ha.reach ht a hr
    have le : Ev (|max (r - t) 0| ≤ |(|p.i.age (born w.site a p l)|) + max (-p.i.age t) 0|) := by
      filter_upwards [hr] with _ hr
      refine (le_abs_self _).trans' ?_
      rw [abs_of_nonneg (le_max_right _ _)]
      have nn := add_nonneg (abs_nonneg (p.i.age (born w.site a p l))) (le_max_right (-p.i.age t) 0)
      refine max_le ?_ nn
      rcases le_max_iff.mp hr.2 with ge | ge
      · refine (sub_le_sub_right ge t).trans ?_
        refine (add_le_add (le_abs_self _) (le_max_left _ _)).trans' ?_
        unfold UnitID.age
        exact le_of_eq (by ring)
      · exact (sub_nonpos.mpr ge).trans nn
    ugrow [le, g, hs.young h]

abbrev Frame := Label × ℝ
abbrev Station := Frame × ℝ

/-- Prices of source restricted to the working legs and of launch data. -/
structure Supplied (w : Theater) (z : Hy ℂ) (a : Plan) (g : Hy WaveFn) (d : Hy Start) : Prop
    extends Windy w z, Lit w where
  source_sm : Ev (∀ x ∈ w.site.exterior, ∀ θ, ContDiffAt ℝ ∞ g (x, θ))
  source_jet (p : Hy Leg) (l : Hy Label) (θ t : Hy ℝ) : Ev (Clear w.site p l t) →
    SmoothJetAt w.scale.sub (toll w.site a.voice z p.i t)
      (fun y : Station => source w.site g p y.1.1 y.1.2 y.2) ((l, θ), t)
  d_jet (i : Hy UnitID) (k : Hy Half) (l : Hy Label) (θ : Hy ℝ) : Ev (Fits w.site i l) →
    SmoothJetAt w.scale.sub (rowCost w.site z i) (Function.uncurry (d i k)) (l, θ)

variable {a : Plan} {g : Hy WaveFn} {d : Hy Start}

namespace Supplied
variable (hs : Supplied w z a g d)
include hs

private lemma pulled (h : Ev (Clear w.site p l t)) (θ : Hy ℝ)
    (hd : SmoothJetAt w.scale.sub (rowCost w.site z p.i)
      (Function.uncurry (initial w.site a g d p)) (l, θ)) :
    SmoothJetAt w.scale.sub (toll w.site a.voice z p.i t)
      (fun y : Station => raw w.site a g d p y.1.1 y.1.2 y.2) ((l, θ), t) := by
  obtain ⟨age, be⟩ := hs.birth a (h.mono fun k => k.fits)
  obtain ⟨duration, seg⟩ := hs.trip h a
  have id : Slide w.scale.sub (fun y : Station => y) ((l, θ), t) := .id
  have Id (r : Hy ℝ) : Slide w.scale.sub (fun y : Station × ℝ => y) (((l, θ), t), r) := .id
  unfold raw
  refine send_jet (p := fun r => a.voice.cost (t - r)) (w := toll w.site a.voice z p.i)
    (id.fst.fst.thenDo be) id.snd duration ?_ ?_ ?_ ?_ ?_
  · exact fun r hr => ((Id r).fst.fst.fst.pair (Id r).snd).preCable
      (hs.line a.voice (seg r hr).1)
  · exact fun r hr => ((Id r).fst.fst.fst.pair ((Id r).snd.pair (Id r).fst.snd)).pre
      (hs.amp a.voice (seg r hr).1 h (seg r hr).2)
  · exact fun r hr => hs.proceed (seg r hr).2
  · exact fun r hr => ((Id r).fst.fst.pair (Id r).snd).pre
      (hs.source_jet _ _ θ _ (seg r hr).1)
  · exact id.fst.pre (hd.mono (hs.early a.voice age).2)

private lemma home_data (h : Ev (Fits w.site p.i l)) (θ : Hy ℝ) (he : Ev (p.c = p.i.origin)) :
    SmoothJetAt w.scale.sub (rowCost w.site z p.i)
      (Function.uncurry (initial w.site a g d p)) (l, θ) :=
  (hs.d_jet p.i p.h l θ h).congr (he.mono fun e => .of_forall fun _ => ite_eq_left e)

lemma raw_jet (h : Ev (Clear w.site p l t)) (θ : Hy ℝ) :
    SmoothJetAt w.scale.sub (toll w.site a.voice z p.i t)
      (fun y : Station => raw w.site a g d p y.1.1 y.1.2 y.2) ((l, θ), t) := by
  have k := h.mono fun r => r.fits
  apply hs.pulled h θ
  by_cases he : Ev (p.c = p.i.origin)
  · exact hs.home_data k θ he
  let q : Hy Leg := here p.i .back
  have hk : Ev (Fits w.site q.i l) := k
  have m : Ev (Clear w.site q l (meet w.site a.cue q l)) := by
    filter_upwards [hs.aligned, k] with _ ha hk using ha.meet_here hk _
  have v := hs.pulled m θ (hs.home_data hk _ (.of_forall rfl))
  obtain ⟨age, hm⟩ := hs.meet a.cue q l hk
  have id : Slide w.scale.sub (fun y : Frame => y) (l, θ) := .id
  apply ((id.pair (id.fst.thenDo hm)).pre (v.mono (hs.early a.voice age).1)).congr
  exact (ev_not.mpr he).mono fun e => .of_forall fun y => by
    simp only [Function.uncurry, initial, raw, q, here_c, here_i, here_h, ite_eq_right e, ↓reduceIte]

lemma raw_sm :
    Ev (∀ p l t, Clear w.site p l t → ∀ θ, ContDiffAt ℝ ∞
      (fun y : Station => raw w.site a g d p y.1.1 y.1.2 y.2) ((l, θ), t)) := by
  refine ev_forall.mpr fun p => ev_forall.mpr fun l => ev_forall.mpr fun t =>
    ev_imp.mpr fun h => ev_forall.mpr fun θ => (hs.raw_jet h θ).sm

lemma casting (hm : Ev (∀ p l t, Clear w.site p l t →
    ContDiffAt ℝ ∞ (marks w.site p) (cart w.site p l t))) :
    Ev (Casting w.site a g d) := by
  filter_upwards [hs.aligned, hs.source_sm, hs.raw_sm, hm] with _ ha hg hr hm
  refine ⟨ha, hg, ?_⟩
  intro p l t h θ
  have mm : ContDiffAt ℝ ∞ (fun y : V 4 × ℝ => marks w.site p y.1)
      (cart w.site p l t, θ) :=
    (hm _ _ _ h).fun_comp (f := Prod.fst) (cart w.site p l t, θ) contDiffAt_fst
  refine ContDiffAt.fun_comp
    (f := fun y : V 4 × ℝ => (((marks w.site p y.1).1, y.2), (marks w.site p y.1).2))
    (g := fun y : Station => raw w.site a g d p y.1.1 y.1.2 y.2) _ ?_
    ((mm.fst.prodMk contDiffAt_snd).prodMk mm.snd)
  simp only [ha.read h]
  exact hr p l t h θ

end Supplied

end

section

/-! ## Echoing -/

def again (s : Site) (p : Leg) : Leg :=
  ⟨p.c, p.i.shift s.ticks, p.h⟩

structure Loops (s : Site) : Prop where
  fits_next {i l} : Fits s i l → Fits s (i.shift s.ticks) l
  next {p l t} : Clear s p l t → Clear s (again s p) l (t + s.period)
  cart_next {p l t} : Clear s p l t →
    cart s (again s p) l (t + s.period) = dy s.ticks (cart s p l t)
  aim_next {x} : aim s x = none → aim s (dy s.ticks x) = none
  born_next {p l} : Fits s p.i l → ∀ a,
    born s a (again s p) l = born s a p l + s.period
  meet_next {p l} : Fits s p.i l → ∀ u,
    meet s u (again s p) l = meet s u p l + s.period
  taper_next {p l t} : Clear s p l t → ∀ v,
    taper s v (again s p) l (t + s.period) = taper s v p l t
  line_next {p l t} : Clear s p l t → ∀ v,
    line s v (again s p) l (t + s.period) = line s v p l t

variable {s : Site} {z : ℂ} {a : Plan} {g : Duo WaveFn} {d : Duo Start}
variable {p : Leg} {l : Label} {t : ℝ}

lemma again_here (i k) : again s (here i k) = here (i.shift s.ticks) k := rfl
lemma again_far (i) : again s (far i) = far (i.shift s.ticks) := rfl

/-- Twisting of launch data. -/
def StartTwist (s : Site) (z : ℂ) (d : Duo Start) : Prop :=
  ∀ i k l, Fits s i l → ∀ θ b, d b (i.shift s.ticks) k l θ = rotate z (fun c => d c i k l θ) b

variable (hs : Loops s) (ok : ∀ c, Casting s a (g c) (d c))
  (hg : ∀ θ, Twist s z s.exterior (fun c x => g c (x, θ)))
  (hd : StartTwist s z d)

include hs ok hg hd

lemma twist_raw (h : Clear s p l t) (θ : ℝ) (b : Bool) :
    raw s a (g b) (d b) (again s p) l θ (t + s.period) =
      rotate z (fun c => raw s a (g c) (d c) p l θ t) b := by
  refine (ok b).walk a (P := fun p t => raw s a (g b) (d b) (again s p) l θ (t + s.period) =
      rotate z (fun c => raw s a (g c) (d c) p l θ t) b) ?_ ?_ ?_ h
  · intro i k hi
    rw [← hs.born_next (p := here i k) hi, again_here,
      (ok b).start_here (hs.fits_next hi)]
    simp only [(ok _).start_here hi]
    exact hd i k l hi θ b
  · intro i hi eq
    rw [← hs.meet_next (p := here i .back) hi] at eq
    rw [← hs.meet_next (p := far i) hi, again_far, (ok b).handoff (hs.fits_next hi)]
    simp only [(ok _).handoff hi]
    exact eq
  · intro p t h hb
    let f := fun r => rotate z (fun c => g c (cart s p l r, θ)) b
    refine ((ok b).net a.voice p l).unique (f := f) (v := fun r =>
      raw s a (g b) (d b) (again s p) l θ (r + s.period))
      (w := fun r => rotate z (fun c => raw s a (g c) (d c) p l θ r) b)
      ((ok b).born_clear h a) h ?_ ?_ hb
    · intro r hr
      have hc : Clear s p l r := (ok b).reach h a hr
      have e : f r = g b (cart s (again s p) l (r + s.period), θ) := by
        rw [hs.cart_next hc]
        exact (hg θ _ hc.cartesian b).symm
      rw [e]
      exact ((ok b).signal (hs.next hc) θ).shift (eventually_of_mem
        (((ok b).road_open p l).mem_nhds hc) fun _ hu => hs.line_next hu _)
    · intro r hr
      have hc := (ok b).reach h a hr
      exact (((ok false).signal hc θ).smul _).sub (((ok true).signal hc θ).smul _)

lemma twist_paint (θ : ℝ) :
    Twist s z s.exterior (fun b x => paint s a (g b) (d b) (x, θ)) := by
  intro x _ b
  dsimp only
  cases he : aim s x with
  | none =>
    simp [paint, he, hs.aim_next he, rotate]
  | some e =>
    obtain ⟨h, rfl⟩ := at_aim he
    rw [← hs.cart_next h, (ok b).painted (hs.next h), hs.taper_next h, twist_raw hs ok hg hd h]
    simp only [(ok _).painted h, rotate]
    rw [smul_sub, smul_comm, smul_comm (taper s a.voice _ _ _)]

end

/-! ## Forcing on the angle derivative -/

section
variable {x : V 4} {s : Site}

private lemma jangle {y : V 4} (c : Bool) (v : WaveFn) (θ : ℝ)
    (hv : ContDiffAt ℝ ∞ v (putAt c y, θ)) :
    (jFast (fun z => v (putAt c z.1, z.2)) (y, θ)).2.1 =
      j1 ((fun x => dTheta v (x, θ)) ∘ putAt c) y := by
  let a := fun z : V 4 × ℝ => v (putAt c z.1, z.2)
  have hp : ContDiff ℝ ∞ (fun z : V 4 × ℝ => (putAt c z.1, z.2)) :=
    ((contDiff_putAt c).comp contDiff_fst).prodMk contDiff_snd
  have ha : ContDiffAt ℝ ∞ a (y, θ) :=
    hv.fun_comp (f := fun z : V 4 × ℝ => (putAt c z.1, z.2)) (y, θ) hp.contDiffAt
  have hb : ContDiffAt ℝ 1 (dTheta a) (y, θ) := cd_dTheta ha (by decide)
  trans j1 (fun y => dTheta a (y, θ)) y
  · exact Prod.ext rfl (funext fun i => dSpace_slice (hb.differentiableAt (by decide)) i)
  apply j1_congr
  have h : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 1 v (putAt c y', θ) :=
    ((contDiff_putAt c).continuous.continuousAt.prodMk_nhds continuousAt_const).eventually
      ((hv.of_le (by decide)).eventually (by decide))
  filter_upwards [h] with y' hy
  have d := hy.differentiableAt (by decide)
  have b : DifferentiableAt ℝ a (y', θ) :=
    d.comp (f := fun z : V 4 × ℝ => (putAt c z.1, z.2)) (y', θ) (hp.differentiable (by decide) _)
  exact (dTheta_slice b).unique (dTheta_slice d)

lemma angle (s : Site) {v : WaveFn} (hx : x ≠ 0)
    (hv : ∀ θ, ContDiffAt ℝ ∞ v (x, θ)) (θ : ℝ) :
    HasDerivAt (fun t => s.transport (fun x => v (x, t)) x) (s.W v (x, θ)) θ := by
  let c := chart x
  let y := getAt c x
  have e : putAt c y = x := putAt_getAt (zone_port (Classical.epsilon_spec (zone_cover hx)))
  have b (t : ℝ) : ContDiffAt ℝ ∞ v (putAt c y, t) := by rw [e]; exact hv t
  have ha (t : ℝ) : ContDiffAt ℝ ∞ (fun z => v (putAt c z.1, z.2)) (y, t) :=
    (b t).fun_comp (f := fun z : V 4 × ℝ => (putAt c z.1, z.2)) (y, t)
      (((contDiff_putAt c).comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have h := transport_angle (s.mint.localOp c y) (jCov (s.carrier ∘ putAt c) y) ha θ
  rw [jangle _ _ _ (b θ)] at h
  exact h

/-- Forcing term used to solve `W v = -g`. -/
def sound (g : WaveFn) : WaveFn :=
  fun z => -circlePrim (fun θ => g (z.1, θ)) z.2

lemma sound_dry {g : WaveFn} (h : ∀ θ, g (x, θ) = 0) (θ) : sound g (x, θ) = 0 := by
  simp [sound, h, circlePrim_zero]

lemma sound_zero : sound 0 = 0 := funext fun _ => sound_dry (fun _ => rfl) _

variable {m n : ℕ}

lemma sound_solves {g v : WaveFn} (hx : x ≠ 0) (hg : Musical m n (fun θ => g (x, θ)))
    (hv : ∀ θ, ContDiffAt ℝ ∞ v (x, θ))
    (e : ∀ θ, s.transport (fun x => v (x, θ)) x = sound g (x, θ)) (θ : ℝ) :
    s.W v (x, θ) = -g (x, θ) := by
  have h := angle s hx hv θ
  simp only [e] at h
  exact h.unique (primitive_deriv hg θ).neg

lemma sound_twist {z : ℂ} {g : Duo WaveFn}
    (hg : ∀ x ∈ s.exterior, ∀ b, Musical m n (fun θ => g b (x, θ)))
    (h : ∀ θ, Twist s z s.exterior (fun b x => g b (x, θ))) (θ : ℝ) :
    Twist s z s.exterior (fun b x => sound (g b) (x, θ)) := by
  intro x hx b
  have e t : g b (dy s.ticks x, t) = _ := h t x hx b
  simp only [sound, e, rotate]
  have c (b : Bool) (r : ℝ) : Continuous (fun t => r • g b (x, t)) :=
    (hg x hx b).trig.continuous.const_smul r
  rw [circlePrim_sub (c false _) (c true _), circlePrim_smul, circlePrim_smul]
  rw [smul_neg, smul_neg, neg_sub_neg, neg_sub]

end

lemma sound_jet {B : Budget} {W : Hy ℝ} {g : Hy WaveFn} {x : Hy (V 4)}
    (h : ∀ θ : Hy ℝ, CJfast B W g x θ) (θ : Hy ℝ) :
    CJfast B W (sound g) x θ :=
  (primitive_jet h θ).neg

lemma sound_wave {w : Theater} {r : Ask} {n : ℕ} {g : Hy (Duo WaveFn)}
    (h : Wave w r n g) : Wave w r n (fun b => sound (g b)) := by
  obtain ⟨m, hm⟩ := h.music
  refine {
    twist := ?_
    support := ?_
    jets := fun b x θ hx => sound_jet (fun t => h.jets b x t hx) _
    lane := ?_
    decay := fun b c i y θ hy => sound_jet (fun t => h.decay b c i y t hy) _
    music := ⟨m, hm.mono fun hg x hx b => (primitive_music (hg x hx b)).neg⟩
  }
  · filter_upwards [hm, h.twist] with _ hm ht using sound_twist hm ht
  · exact h.support.mono fun hg x hx he b => sound_dry (hg x hx he b)
  · exact fun d hd => (h.lane d hd).mono fun hg x hx he =>
      (hg x hx he).mono fun _ h b => sound_dry (h b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
