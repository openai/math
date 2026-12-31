module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Ray flights on the macroscopic stage

A `Trail` is a ray whose events remain on stage; in a `Trip` also
the momentum stays of order one. We collect basic estimates about
them, and an interface for applying our comparison estimates.
In `embark`, `tandem` we give continuation principles: it will
suffice to prove estimates in a tube around a guide.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
namespace Ultra.Budget
open SmoothBranching SmoothBranching.Ultra SmoothBranching.Ultra.Budget

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {β : Budget} {A : Hy ℝ} {x y z : Hy E}

namespace Bound
open SmoothBranching.Ultra.Budget.Bound

lemma vsymm (h : ‖x-y‖ ≲[β] A) : ‖y-x‖ ≲[β] A := by
  have eq : Ev (‖y-x‖ = ‖x-y‖) := .of_forall (norm_sub_rev ..)
  ugrow [h,eq]

lemma vtrans (h : ‖x-y‖ ≲[β] A) (g : ‖y-z‖ ≲[β] A) : ‖x-z‖ ≲[β] A := by
  have e : Ev (‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [h,g,e]

@[elab_without_expected_type]
lemma vleft (h : ‖x-y‖ ≲[β] A) (e : Ev (z = x)) : ‖z-y‖ ≲[β] A := by
  have eq : Ev (‖z-y‖ = ‖x-y‖) := e.mono fun h => by rw [h]
  ugrow [h,eq]

@[elab_without_expected_type]
lemma vright (h : ‖x-y‖ ≲[β] A) (e : Ev (y = z)) : ‖x-z‖ ≲[β] A :=
  (h.vsymm.vleft (e.mono Eq.symm)).vsymm

lemma vpair {p q : Hy (E × F)}
    (hf : ‖p.1-q.1‖ ≲[β] A) (hs : ‖p.2-q.2‖ ≲[β] A) : ‖p-q‖ ≲[β] A := by
  change ‖(p.1-q.1,p.2-q.2)‖ ≲[β] A
  vgrow [hf,hs]

@[elab_without_expected_type]
lemma vfst {p q : Hy (E × F)} (h : ‖p-q‖ ≲[β] A) : ‖p.1-q.1‖ ≲[β] A := by
  change ‖(p-q).1‖ ≲[β] A
  vgrow [h]

@[elab_without_expected_type]
lemma vsnd {p q : Hy (E × F)} (h : ‖p-q‖ ≲[β] A) : ‖p.2-q.2‖ ≲[β] A := by
  change ‖(p-q).2‖ ≲[β] A
  vgrow [h]

end Bound

namespace StrictBound
open SmoothBranching.Ultra.Budget.StrictBound

lemma vsymm (h : ‖x-y‖ ≺[β] A) : ‖y-x‖ ≺[β] A := by
  have eq : Ev (‖y-x‖ = ‖x-y‖) := .of_forall (norm_sub_rev ..)
  ugrow [h,eq]

lemma vtrans (h : ‖x-y‖ ≺[β] A) (g : ‖y-z‖ ≺[β] A) : ‖x-z‖ ≺[β] A := by
  have e : Ev (‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [h,g,e]

@[elab_without_expected_type]
lemma vleft (h : ‖x-y‖ ≺[β] A) (e : Ev (z = x)) : ‖z-y‖ ≺[β] A := by
  have eq : Ev (‖z-y‖ = ‖x-y‖) := e.mono fun h => by rw [h]
  ugrow [h,eq]

@[elab_without_expected_type]
lemma vright (h : ‖x-y‖ ≺[β] A) (e : Ev (y = z)) : ‖x-z‖ ≺[β] A :=
  (h.vsymm.vleft (e.mono Eq.symm)).vsymm

lemma vpair {p q : Hy (E × F)}
    (hf : ‖p.1-q.1‖ ≺[β] A) (hs : ‖p.2-q.2‖ ≺[β] A) : ‖p-q‖ ≺[β] A := by
  change ‖(p.1-q.1,p.2-q.2)‖ ≺[β] A
  vgrow [hf,hs]

@[elab_without_expected_type]
lemma vfst {p q : Hy (E × F)} (h : ‖p-q‖ ≺[β] A) : ‖p.1-q.1‖ ≺[β] A := by
  change ‖(p-q).1‖ ≺[β] A
  vgrow [h]

@[elab_without_expected_type]
lemma vsnd {p q : Hy (E × F)} (h : ‖p-q‖ ≺[β] A) : ‖p.2-q.2‖ ≺[β] A := by
  change ‖(p-q).2‖ ≺[β] A
  vgrow [h]

end StrictBound

end Ultra.Budget
end

namespace Rig.Optic
open SmoothBranching.Rig.Optic.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Rig.Zoom SmoothBranching.Billing Branching.Ultra SmoothBranching.Ultra Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {cap s t u : Hy ℝ} {e p q : Hy Phase} {g : Hy Met} {z : Hy (V 4)}

/-- At an event: through all standard orders, with controlled slice geometry
(not necessarily controlled derivatives). -/
structure Lit (g : Hy Met) (z : Hy (V 4)) : Prop where
  sound : Sound (g z)
  reg : Ev (Regular g z)
  cd (k : ℕ) : Ev (ContDiffAt ℝ k g z)

def Arena (cap : Hy ℝ) (g : Hy Met) : Prop :=
  ∀ ⦃z : Hy (V 4)⦄, Stage cap z → Lit g z

structure Station (cap : Hy ℝ) (g : Hy Met) : Prop where
  arena : Arena cap g
  jet {z : Hy (V 4)} : Stage cap z → AllJetAt mac 1 g z

/-- To infer regularity at a point, it suffices to know sliced on
all tinier-than-macro offsets. -/
lemma arena_of
    (hs : ∀ z : Hy (V 4), Stage cap z → Sound (g z))
    (hc : ∀ z : Hy (V 4), Stage cap z → ∀ k : ℕ, Ev (ContDiffAt ℝ k g z)) :
    Arena cap g := by
  intro z hz
  refine ⟨hs z hz, ?_, hc z hz⟩
  obtain ⟨M, hp, huge⟩ := mac.proper'
  have pos : Ev (0 < M⁻¹) := by ugrow [hp]
  have h : Ev (∀ y ∈ Metric.ball z M⁻¹, Sliced (g y)) := by
    simp only [Metric.mem_ball, dist_eq_norm, ev_forall, ev_imp]
    intro y hy
    exact (hs y (hz.perturb (by ugrow [hy,huge]))).sliced
  filter_upwards [h,pos,hc z hz 2] with i h pos cd using
    ⟨cd,Eventually.mono (Metric.ball_mem_nhds z pos) h⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {A r : Hy ℝ} {f : Hy (V 4 → E)}

lemma RawJet.boost (h : RawJet β A r f z) (hb : mac ≤ β) (hz : Solid z) (hr : Ev (r ≠ 0)) :
    BJet β A r f z :=
  (show BJet β A (r * rad z) f z from h).restrict
    (by ugrow [hr,hz.rpos]) (by ugrow [hb,hz.radius])

lemma RawJet.back (h : RawJet β A 1 f z) (hb : mac ≤ β) (hz : Solid z) :
    AllJetAt β A f z :=
  (h.boost hb hz (.of_forall one_ne_zero)).back .rfl

end

open SmoothBranching.Cyl (Fabric met)

lemma Background.station {p : Hy ℕ} {g : Hy Fabric} (h : Background p g)
    (cap : Hy ℝ) : Station cap (met g) := by
  have j (z : Hy (V 4)) (hz : Stage cap z) : AllJetAt mac 1 (met g) z :=
    ((h.jet z hz.mem).back le_rfl hz.solid).map EAlg.mat
  exact ⟨arena_of (fun _ hz => h.sound _ hz.mem) (fun z hz k => (j z hz k).cd), j _⟩

lemma tx_dif (s : ℝ) (x y : V 3) : ‖tx s x - tx s y‖ = ‖x-y‖ := by
  rw [← tx_sub,norm_tx,sub_self,norm_zero,max_eq_right (norm_nonneg _)]

lemma Stage.time {x : Hy (V 3)} (h : Stage cap (tx t x)) : t ≲[mac] 1 := by
  have e : Ev (|t| ≤ ‖tx t x‖) := .of_forall fun [_i : UIdx] => by
    rw [norm_tx]; exact le_max_left ..
  ugrow [e,h.bound]

lemma Stage.space {x : Hy (V 3)} (h : Stage cap (tx t x)) : ‖x‖ ≲[mac] 1 := by
  have e : Ev (‖x‖ ≤ ‖tx t x‖) := .of_forall fun [_i : UIdx] => by
    rw [norm_tx]; exact le_max_right ..
  ugrow [e,h.bound]

structure Mark (cap t : Hy ℝ) (p : Hy Phase) : Prop where
  stage : Stage cap (tx t p.1)
  solid : Solid p.2

lemma Mark.time (h : Mark cap t p) : t ≲[mac] 1 := h.stage.time
lemma Mark.bound (h : Mark cap t p) : ‖p‖ ≲[mac] 1 := by
  vgrow [h.stage.space,h.solid.bound]

lemma Mark.perturb (h : Mark cap t p) (hd : ‖q-p‖ ≺[mac] 1) : Mark cap t q :=
  ⟨h.stage.perturb (by simp_rw [tx_dif]; exact hd.vfst), h.solid.perturb hd.vsnd⟩

lemma on_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y z : Hy E}
    (h : Ev (z ∈ segment ℝ x y)) (hd : ‖x-y‖ ≺[mac] 1) :
    ‖z-y‖ ≺[mac] 1 := by
  have e : Ev (‖z-y‖ ≤ ‖x-y‖) :=
    h.mono fun h => by
      rw [←dist_eq_norm,←dist_eq_norm]
      exact convex_closedBall y (dist x y) |>.segment_subset (Metric.mem_closedBall.mpr le_rfl)
        (Metric.mem_closedBall_self dist_nonneg) h
  ugrow [e,hd]

lemma Mark.domain (h : Mark cap t p) (hg : Arena cap g) : Ev ((t,p) ∈ domain g) :=
  ((hg h.stage).reg).and h.solid.nz

/-! We use full and projected ray flows. Parameter `proj` selects
the projected version. -/

def reset (proj : Bool) : Phase → Phase :=
  if proj then normed else id

def run (proj : Bool) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Phase :=
  reset proj (ray g s e t)

def drift (proj : Bool) (g : Met) : Drift :=
  if proj then Function.curry (pField g) else Function.curry (field g)

lemma reset_fst (proj : Bool) (p : Phase) : (reset proj p).1 = p.1 := by cases proj <;> rfl

lemma Mark.reset (h : Mark cap t p) (proj : Bool) : Mark cap t (reset proj p) := by
  cases proj
  · exact h
  · exact ⟨h.stage, .direction h.solid.nz⟩

lemma reset_cd (proj : Bool) {k : WithTop ℕ∞} {p : Phase} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ k (reset proj) p := by
  cases proj
  · exact contDiffAt_id
  · exact cd_normed hp

lemma Mark.resetJet (h : Mark cap t p) (proj : Bool) :
    AllJetAt mac 1 (Optic.reset proj) p :=
  ((Halo.univ_of_norm h.stage.space).prod h.solid.halo).allJetAt fun _ a => reset_cd _ a.2

lemma Mark.resetLip (h : Mark cap t p) (hd : ‖q-p‖ ≺[mac] 1) (proj : Bool) :
    ‖Optic.reset proj q - Optic.reset proj p‖ ≲[mac] ‖q-p‖ := by
  simpa only [one_mul] using lip_bridge fun _ hu =>
    (h.perturb (on_segment hu hd)).resetJet proj

/-! ## Drift and Hamiltonian -/

abbrev State := ℝ × Phase

def scene : State →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap ∘L
    ((ContinuousLinearMap.fst ℝ ℝ Phase).prod
      ((ContinuousLinearMap.fst ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ _ _)))

def symbol (g : Met) (w : State) : ℝ := ham (g (scene w)) w.2.2

/-- The Hamilton vector from the differential. -/
def canonical : (State →L[ℝ] ℝ) →L[ℝ] Phase :=
  (ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.apply ℝ ℝ ((0,0,Pi.single i 1) : State)).prod
    (ContinuousLinearMap.pi fun i =>
      -ContinuousLinearMap.apply ℝ ℝ ((0,Pi.single i 1,0) : State))

lemma canonical_eq {L : State →L[ℝ] ℝ} {p : Phase}
    (h : ∀ x q : V 3, L (0,x,q) = q ⬝ᵥ p.1 - p.2 ⬝ᵥ x) :
    p = canonical L := by
  apply Prod.ext
  · funext i
    change _ = L (0,0,Pi.single i 1)
    rw [h]; simp
  · funext i
    change _ = -L (0,Pi.single i 1,0)
    rw [h]; simp

lemma horizontal {g : Met} {w : State} (hw : w ∈ domain g) (x q : V 3) :
    fderiv ℝ (symbol g) w (0,x,q) = q ⬝ᵥ (field g w).1 - (field g w).2 ⬝ᵥ x := by
  let P : State →L[ℝ] V 3 := (ContinuousLinearMap.snd ℝ _ _) ∘L ContinuousLinearMap.snd ℝ _ _
  have hd : DifferentiableAt ℝ g (scene w) := hw.1.cd.differentiableAt (by simp)
  have eq := fderiv_ham_apply (hd.comp w scene.differentiableAt) P.differentiableAt
    (scene.continuous.continuousAt.eventually hw.1.sliced_near) hw.2 (0,x,q)
  rw [fderiv_comp w hd scene.differentiableAt, scene.hasFDerivAt.fderiv, P.hasFDerivAt.fderiv] at eq
  refine eq.trans ?_
  simp only [field,hw.1.force hw.2,sub_neg_eq_add]
  exact add_comm ..

lemma field_symbol {g : Met} {w : State} (hw : w ∈ domain g) :
    field g =ᶠ[𝓝 w] fun y => canonical (fderiv ℝ (symbol g) y) :=
  (eventually_mem_set.mpr ((isOpen_domain g).mem_nhds hw)).mono fun _ h =>
    canonical_eq (horizontal h)

lemma Mark.selfJet (h : Mark cap t p) :
    AllJetAt mac 1 (fun w : State => w) (t,p) :=
  .id (by vgrow [h.time,h.bound])

lemma Sound.hamJet {M : Hy (Mat 4 4)} {q : Hy (V 3)}
    (h : Sound M) (hq : Solid q) :
    AllJetAt mac 1 (fun a : Mat 4 4 × V 3 => ham a.1 a.2) (M,q) := by
  refine (h.halo.prod hq.halo).allJetAt ?_
  rintro ⟨_,_⟩ hm
  exact cd_ham hm.1 hm.2

lemma Station.symbolJet (hg : Station cap g) (h : Mark cap t p) :
    AllJetAt mac 1 (symbol g) (t,p) := by
  have hm := (hg.arena h.stage).sound.hamJet h.solid
  have j := (hg.jet h.stage).after (h.selfJet.map scene).osc
  exact hm.after (j.prodMk h.selfJet.snd.snd).osc

lemma Station.easy (hg : Station cap g) (h : Mark cap t p) (proj : Bool) :
    Easy (drift proj g) t p := by
  have base : AllJetAt mac 1 (field g) (t,p) :=
    ((hg.symbolJet h).fderiv.map canonical).congr ((h.domain hg.arena).mono field_symbol)
  cases proj
  · exact base
  · exact (((h.resetJet true).fderiv.after h.selfJet.snd.osc).clm_apply base).mono (by ugrow [])

lemma Station.bridge (hg : Station cap g) (h : Mark cap t p)
    (hd : ‖q-p‖ ≺[mac] 1) (proj : Bool) :
    Bridge (drift proj g) t q p :=
  fun _ hu => hg.easy (h.perturb (on_segment hu hd)) proj

lemma Lit.field_cd (h : Lit g (tx t p.1)) (hp : Ev (p.2 ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (field g) (t,p)) :=
  filter_all _ => cd_field (by simpa using ¡(h.cd (k+1))) ¡(h.sound.sliced) ¡hp

lemma Lit.drift_cd (h : Lit g (tx t p.1)) (hp : Ev (p.2 ≠ 0)) (proj : Bool) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Function.uncurry (drift proj g)) (t,p)) := by
  cases proj
  · exact h.field_cd hp k
  filter_upwards [h.field_cd hp k,hp] with i hd hp
  have j : ContDiffAt ℝ k (fderiv ℝ normed) p :=
    (cd_normed hp).fderiv_right le_rfl
  exact (contDiffAt_snd.opticThen j).clm_apply hd

/-! ## Trails -/

structure Trail (cap : Hy ℝ) (g : Hy Met) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop where
  lives : Ev (Lives g s e t)
  stage {u : Hy ℝ} : Stop s t u → Stage cap (event g s e u)

structure Trip (cap : Hy ℝ) (g : Hy Met) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ)
    : Prop extends Trail cap g s e t where
  solid {u : Hy ℝ} : Stop s t u → Solid (ray g s e u).2

namespace Trail

variable (h : Trail cap g s e t)
include h

lemma sub (hu : Stop s t u) : Trail cap g s e u :=
  ⟨filter_all _ => (¡(h.lives)).sub ¡hu, fun hv => h.stage (stop_of_left hu hv)⟩

lemma start : Stage cap (tx s e.1) := by simpa [event] using h.stage stop_left
lemma finish : Stage cap (event g s e t) := h.stage stop_right

lemma length : t-s ≲[mac] 1 := by ugrow [h.start.time,h.finish.time]

lemma through : Ev (Through g Cyl.X s e t) :=
  filter_all _ => ⟨¡(h.lives), ¡(around fun _ hu => (h.stage hu).mem)⟩

lemma nz : Ev ((ray g s e t).2 ≠ 0) :=
  h.lives.mono fun h => h.finish.2

lemma deriv : Ev (HasDerivAt (ray g s e) (field g (t,ray g s e t)) t) :=
  h.lives.mono (·.deriv)

lemma cts : Ev (ContinuousOn (ray g s e) (uIcc s t)) :=
  on_route fun _ hu => (h.sub hu).deriv.mono (·.continuousAt)

lemma back : Ev (ray g t (ray g s e t) s = e) :=
  h.lives.mono (·.back)

lemma comp (hu : Trail cap g s e u) : Ev (ray g t (ray g s e t) u = ray g s e u) :=
  filter_all _ => (¡(h.lives)).comp ¡(hu.lives)

lemma part {v : Hy ℝ} (hu : Stop s t u) (hv : Stop s t v) :
    Trail cap g u (ray g s e u) v :=
  ⟨filter_all _ => (¡((h.sub hu).lives)).changeStart ¡((h.sub hv).lives),
    fun hw =>
      let r := h.sub (stop_part hu hv hw)
      r.finish.congr (((h.sub hu).comp r).mono fun e => by unfold event; rw [e])⟩

lemma rev : Trail cap g t (ray g s e t) s :=
  h.part stop_right stop_left

lemma along_cd (hg : Arena cap g) (k : ℕ) :
    Ev (Along g s e t (ContDiffAt ℝ k g)) :=
  around fun _ hu => (hg (h.stage hu)).cd k

lemma cd (hg : Arena cap g) (k : ℕ) :
    Ev (ContDiffAt ℝ k (inputs (ray g)) (s,e,t)) := by
  filter_upwards [h.lives,h.along_cd hg (k+1+1)] with i h he
  exact (h.cd (k := ↑(k+1 : ℕ)) (by simp) (by simp) (by simpa using he)).of_le (by simp)

lemma run_cd (hg : Arena cap g) (proj : Bool) (k : ℕ) :
    Ev (ContDiffAt ℝ k (inputs (run proj g)) (s,e,t)) :=
  filter_all _ => (¡(h.cd hg k)).opticThen (reset_cd _ ¡(h.nz))

lemma routes (hg : Arena cap g) (proj : Bool) :
    Routes s t (drift proj g) (fun u y => run proj g s y u) e := by
  constructor
  · intro u hu k
    have r := h.sub hu
    cases proj
    · exact (hg r.finish).drift_cd r.nz false k
    · exact Lit.drift_cd (p := run true g s e u) (hg r.finish)
        (r.lives.mono fun h => h.p_finish.2) true k
  · intro u hu k
    exact ((h.sub hu).run_cd hg proj k).mono fun h =>
      h.comp (u,e) (f := fun p => (s,p.2,p.1))
        (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
  · intro u hu
    exact (h.sub hu).lives.mono fun h =>
      h.eventually_end_phase.mono fun _ h => by
        cases proj
        · exact h.deriv
        · exact h.p_deriv

end Trail

namespace Trip

variable (h : Trip cap g s e t)
include h

lemma sub (hu : Stop s t u) : Trip cap g s e u :=
  ⟨h.toTrail.sub hu, fun hv => h.solid (stop_of_left hu hv)⟩

lemma part {v : Hy ℝ} (hu : Stop s t u) (hv : Stop s t v) :
    Trip cap g u (ray g s e u) v :=
  ⟨h.toTrail.part hu hv, fun hw =>
    let r := h.sub (stop_part hu hv hw)
    (r.solid stop_right).congr (((h.sub hu).comp r.toTrail).mono fun e => by rw [e])⟩

lemma rev : Trip cap g t (ray g s e t) s := h.part stop_right stop_left

lemma mark (hu : Stop s t u) : Mark cap u (ray g s e u) :=
  ⟨h.stage hu,h.solid hu⟩

lemma initial : Mark cap s e := by simpa using h.mark stop_left
lemma terminal : Mark cap t (ray g s e t) := h.mark stop_right

lemma mark_run (hu : Stop s t u) (proj : Bool) : Mark cap u (run proj g s e u) :=
  (h.mark hu).reset proj

end Trip

lemma Station.forceBound {p : Hy (V 3)} {x : Hy (V 3)} (hg : Station cap g)
    (hz : Stage cap (tx t x)) (hp : Ev (p ≠ 0)) :
    ‖force g (tx t x) p‖ ≲[mac] ‖p‖ := by
  have h : Mark cap t (x,dir p) := ⟨hz,.direction hp⟩
  have h' : ‖force g (tx t x) (dir p)‖ ≲[mac] 1 := (hg.easy h false).snd.val
  have r : Ev (0 < rad p) := hp.mono rad_pos_iff.mpr
  have eq : Ev (‖force g (tx t x) (dir p)‖ = (rad p)⁻¹ * ‖force g (tx t x) p‖) :=
    r.mono fun h => by
      rw [dir, force_smul _ _ _ (inv_pos.mpr h).le, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le]
  ugrow [eq,h',r,rad_norm p]

private lemma mom_bound (hg : Station cap g) (h : Trail cap g s e t) :
    ‖(ray g s e t).2‖ ≲[mac] ‖e.2‖ := by
  have r := (h.routes hg.arena false).route
  have run : Ev (Runs s t ‖e.2‖ (fun u => ‖(ray g s e u).2‖)
      (fun u => ‖(field g (u,ray g s e u)).2‖)) := by
    filter_upwards [r.derivs,r.velocity] with i d c
    have k := Down.runs_norm (f := fun u => (ray g s e u).2)
      (g := fun u => (field g (u,ray g s e u)).2) (fun u hu => (d u hu).snd) c.snd
    simpa using k
  refine gronwall_bound run .rfl ((Weight.one h.length).coeff le_rfl) bill_zero ?_ stop_right
  intro u hu
  left
  simp only [inv_one,one_mul]
  exact hg.forceBound (h.stage hu) (h.sub hu).nz

lemma Station.trip (hg : Station cap g) (h : Trail cap g s e t) (he : Solid e.2) :
    Trip cap g s e t := by
  refine ⟨h, fun {u} hu => ?_⟩
  have eq : Ev (‖(ray g u (ray g s e u) s).2‖ = ‖e.2‖) :=
    (h.sub hu).back.mono fun h => by rw [h]
  unfold Solid
  ugrow [mom_bound hg (h.sub hu), mom_bound hg (h.sub hu).rev, eq, he.size]

lemma Station.runJet (hg : Station cap g) (h : Trip cap g s e t) (proj : Bool) :
    AllJetAt mac 1 (fun y => run proj g s y t) e := by
  intro k
  have ini : AllJetAt mac 1 (fun y => run proj g s y s) e := by
    simpa [run] using h.initial.resetJet proj
  have j := (h.routes hg.arena proj).easy
    (fun _ hu => hg.easy (h.mark_run hu proj) proj) h.length (ini k).osc stop_right
  exact j.jet (h.mark_run stop_right proj).bound

lemma Sound.velBound {G : Hy (Mat 4 4)} {p : Hy (V 3)} (h : Sound G) (hp : Ev (p ≠ 0)) :
    ‖Bichar.vel G p‖ ≲[mac] 1 := by
  have j : AllJetAt mac 1 (fun a : Mat 4 4 × V 3 => Bichar.vel a.1 a.2) (G, dir p) := by
    refine (h.halo.prod (Solid.direction hp).halo).allJetAt ?_
    rintro ⟨_,_⟩ hm; exact cd_vel hm.1 hm.2
  simpa only [vel_dir] using j.val

lemma displacement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x f : Hy (ℝ → E)} {β : Budget} {A : Hy ℝ}
    (hd : Ev (∀ u ∈ uIcc s t, HasDerivAt x (f u) u))
    (hc : Ev (ContinuousOn f (uIcc s t)))
    (hb : Settles β A s t (fun u => ‖f u‖)) :
    ‖x t - x s‖ ≲[β] A := by
  have e : Ev (‖x t - x s‖ ≤ charge s t (fun u => ‖f u‖)) :=
    filter_all _ => norm_sub_le_charge ¡hd ¡hc
  ugrow [e,(hb (hc.mono Rate.norm)).bound]

lemma settles_unit {β : Budget} {f : Hy (ℝ → ℝ)}
    (hf : ∀ u : Hy ℝ, Stop s t u → f u ≲[β] 1) :
    Settles β (t-s) s t f :=
  fun rate => (Bill.const (.of_forall zero_le_one) (by ugrow [])).of_bound rate hf

lemma Trail.disp (h : Trail cap g s e t) (hg : Arena cap g) :
    ‖(ray g s e t).1 - e.1‖ ≲[mac] t-s := by
  have r := (h.routes hg false).route
  have d : ‖(ray g s e t).1 - (ray g s e s).1‖ ≲[mac] t-s :=
    displacement (f := fun u => (field g (u,ray g s e u)).1)
      (x := fun u => (ray g s e u).1)
      (r.derivs.mono fun d u hu => (d u hu).fst) (r.velocity.mono (·.fst))
      (settles_unit fun _ hu => (hg (h.stage hu)).sound.velBound (h.sub hu).nz)
  simpa using d

lemma Trail.lip {v : Hy ℝ} (h : Trail cap g s e t) (hg : Arena cap g)
    (hu : Stop s t u) (hv : Stop s t v) :
    ‖event g s e v - event g s e u‖ ≲[mac] v-u := by
  have d : ‖(ray g s e v).1 - (ray g s e u).1‖ ≲[mac] v-u :=
    ((h.part hu hv).disp hg).vleft (((h.sub hu).comp (h.sub hv)).mono fun e => by rw [e])
  simp only [event, ← tx_sub, norm_tx]
  have b : ‖(v-u,(ray g s e v).1 - (ray g s e u).1)‖ ≲[mac] v-u := by vgrow [d]
  exact b

/-! ## Continuing a trail in a phase-space tube -/

section Internal

variable {g : Met} {s t X Y : ℝ} {p q e : Phase} {guide : ℝ → Phase}

def Fits (X Y : ℝ) (p q : Phase) : Prop :=
  ‖p.1-q.1‖ ≤ X ∧ ‖p.2-q.2‖ ≤ Y

def Loose (X Y : ℝ) (p q : Phase) : Prop :=
  ‖p.1-q.1‖ < X ∧ ‖p.2-q.2‖ < Y

lemma Fits.symm (h : Fits X Y p q) : Fits X Y q p :=
  ⟨(norm_sub_rev ..).trans_le h.1,(norm_sub_rev ..).trans_le h.2⟩

lemma Loose.symm (h : Loose X Y p q) : Loose X Y q p :=
  ⟨(norm_sub_rev ..).trans_lt h.1,(norm_sub_rev ..).trans_lt h.2⟩

private def tension (X Y : ℝ) (p q : Phase) : ℝ :=
  max (‖p.1-q.1‖ - X) (‖p.2-q.2‖ - Y)

private lemma fits_iff : Fits X Y p q ↔ tension X Y p q ≤ 0 := by
  simp [Fits,tension]

private lemma loose_iff : Loose X Y p q ↔ tension X Y p q < 0 := by
  simp [Loose,tension]

private lemma continue_fits
    (hc : ContinuousOn guide (uIcc s t))
    (hr : ∀ u ∈ uIcc s t, ∀ x, ‖x-(guide u).1‖ ≤ X → Regular g (tx u x))
    (he : e.2 ≠ 0)
    (hi : Fits X Y e (guide s))
    (hb : ∀ u ∈ uIcc s t, Lives g s e u →
      (∀ v ∈ uIcc s u, Fits X Y (ray g s e v) (guide v)) →
      Loose X Y (ray g s e u) (guide u)) :
    Lives g s e t ∧ ∀ u ∈ uIcc s t, Fits X Y (ray g s e u) (guide u) := by
  have ok u (hu : u ∈ uIcc s t) (hl : Lives g s e u) : Fits X Y (ray g s e u) (guide u) := by
    have hg := hc.mono (uIcc_subset_uIcc_left hu)
    have hz : ContinuousOn (ray g s e) (uIcc s u) :=
      fun _ h => (hl.sub h).deriv.continuousAt.continuousWithinAt
    have hd : ContinuousOn (fun v => tension X Y (ray g s e v) (guide v)) (uIcc s u) :=
      by unfold tension; fun_prop
    rw [fits_iff]
    by_contra! bad
    obtain ⟨v,hv,he,h⟩ := first_hit hd (by simpa using fits_iff.mp hi) bad.le
    exact (loose_iff.mp (hb v (uIcc_subset_uIcc_left hu hv) (hl.sub hv)
      (fun w hw => fits_iff.mpr (h w hw)))).ne he
  let K := (fun p : ℝ × V 3 => tx p.1 ((guide p.1).1+p.2)) ''
    ((uIcc s t) ×ˢ Metric.closedBall 0 X)
  have hk : IsCompact K :=
    (isCompact_uIcc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((txCLE 3).continuous.comp_continuousOn (continuousOn_fst.prodMk
        ((hc.comp continuousOn_fst (fun _ h => h.1)).fst.add continuousOn_snd)))
  suffices h : Through g univ s e t from ⟨h.lives, fun u hu => ok u hu (h.lives.sub hu)⟩
  refine trap_compact hk ?_ isOpen_univ (subset_univ _) isPreconnected_uIcc
    left_mem_uIcc right_mem_uIcc ⟨hr s left_mem_uIcc _ hi.1,he⟩ (mem_univ _) ?_
  · rintro _ ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
    exact hr u hu _ (by simpa using hx)
  · intro u hu h
    exact ⟨(u,(ray g s e u).1 - (guide u).1),
      ⟨hu,by simpa using (ok u hu h.lives).1⟩, by simp⟩

end Internal

structure Gauge (X Y : Hy ℝ) : Prop where
  pos : Ev (0 < X ∧ 0 < Y)
  tiny : X ≺[mac] 1 ∧ Y ≺[mac] 1

variable {X Y : Hy ℝ}

lemma Gauge.near (h : Gauge X Y) (hp : Ev (Fits X Y p q)) :
    ‖p-q‖ ≺[mac] 1 :=
  .vpair (by ugrow [hp.left,h.tiny]) (by ugrow [hp.right,h.tiny])

lemma Gauge.loose (h : Gauge X Y)
    (hx : ‖p.1-q.1‖ ≺[mac] X) (hy : ‖p.2-q.2‖ ≺[mac] Y) :
    Ev (Loose X Y p q) := by
  unfold Loose
  ugrow [h.pos,hx,hy]

def Tube (s t X Y : Hy ℝ) (z z₀ : Hy (ℝ → Phase)) : Prop :=
  ∀ ⦃u : Hy ℝ⦄, Stop s t u → Ev (Fits X Y (z u) (z₀ u))

lemma Tube.symm {z z₀ : Hy (ℝ → Phase)} (h : Tube s t X Y z z₀) :
    Tube s t X Y z₀ z :=
  fun _ hu => (h hu).mono (·.symm)

lemma embark {guide : Hy (ℝ → Phase)}
    (hg : Arena cap g)
    (hc : Ev (ContinuousOn guide (uIcc s t)))
    (hs : ∀ u : Hy ℝ, Stop s t u → Stage cap (tx u (guide u).1))
    (he : Ev (e.2 ≠ 0))
    (hw : Gauge X Y) (hi : Ev (Fits X Y e (guide s)))
    (hb : ∀ u : Hy ℝ, Stop s t u → Trail cap g s e u →
      Tube s u X Y (ray g s e) guide →
      Ev (Loose X Y (ray g s e u) (guide u))) :
    Trail cap g s e t ∧ Tube s t X Y (ray g s e) guide := by
  have st (u : Hy ℝ) (hu : Stop s t u) (x : Hy (V 3)) (hx : Ev (‖x-(guide u).1‖ ≤ X)) :
      Stage cap (tx u x) :=
    (hs u hu).perturb (by simp_rw [tx_dif]; ugrow [hx,hw.tiny])
  have hr : Ev (∀ u ∈ uIcc s t, ∀ x, ‖x-(guide u).1‖ ≤ X → Regular g (tx u x)) :=
    around fun u hu => ev_forall.mpr fun x => ev_imp.mpr fun hx => (hg (st u hu x hx)).reg
  have step (u : Hy ℝ) (hu : Stop s t u)
      (h : Ev (Lives g s e u ∧ ∀ v ∈ uIcc s u, Fits X Y (ray g s e v) (guide v))) :
      Trail cap g s e u ∧ Tube s u X Y (ray g s e) guide := by
    have j : Tube s u X Y (ray g s e) guide :=
      fun _ hv => filter_all _ => (¡(h.right)) _ ¡hv
    exact ⟨⟨h.left, fun hv => st _ (stop_of_left hu hv) _ (j hv).left⟩,j⟩
  have b : Ev (∀ u ∈ uIcc s t, Lives g s e u →
      (∀ v ∈ uIcc s u, Fits X Y (ray g s e v) (guide v)) →
      Loose X Y (ray g s e u) (guide u)) :=
    around fun u hu => ev_imp.mpr fun hl => ev_imp.mpr fun hf =>
      let ⟨a,b⟩ := step u hu (hl.and hf)
      hb u hu a b
  exact step t stop_right (filter_all _ => continue_fits ¡hc ¡hr ¡he ¡hi ¡b)

/-- Continue two flights in tandem. One flight is known to exist
on stage throughout, the second metric is a smooth station.
To keep within the tube, it suffices to get a strict improvement
assuming both flights are under full control, including momentum. -/
lemma tandem {g₀ : Hy Met} {e₀ : Hy Phase}
    (hg : Arena cap g) (hg₀ : Station cap g₀)
    (known : Trail cap g s e t ∨ Trail cap g₀ s e₀ t)
    (he : Solid e₀.2)
    (hw : Gauge X Y) (hi : Ev (Fits X Y e e₀))
    (hb : ∀ u : Hy ℝ, Stop s t u → Trip cap g s e u → Trip cap g₀ s e₀ u →
      Tube s u X Y (ray g s e) (ray g₀ s e₀) →
      Ev (Loose X Y (ray g s e u) (ray g₀ s e₀ u))) :
    Trip cap g s e t ∧ Trip cap g₀ s e₀ t ∧ Tube s t X Y (ray g s e) (ray g₀ s e₀) := by
  have both {u : Hy ℝ} (h : Trail cap g s e u) (h₀ : Trail cap g₀ s e₀ u)
      (tube : Tube s u X Y (ray g s e) (ray g₀ s e₀)) :
      Trip cap g s e u ∧ Trip cap g₀ s e₀ u :=
    let j := hg₀.trip h₀ he
    ⟨⟨h, fun hv => (j.solid hv).perturb (hw.near (tube hv)).vsnd⟩,j⟩
  rcases known with h|h₀
  · obtain ⟨h₀,tube⟩ := embark hg₀.arena h.cts (fun _ hu => h.stage hu)
      he.nz hw (by simpa using hi.mono (·.symm)) fun u hu h₀ tube =>
        let ⟨j,j₀⟩ := both (h.sub hu) h₀ tube.symm
        (hb u hu j j₀ tube.symm).mono (·.symm)
    obtain ⟨j,j₀⟩ := both h h₀ tube.symm
    exact ⟨j,j₀,tube.symm⟩
  · obtain ⟨h,tube⟩ := embark hg h₀.cts (fun _ hu => h₀.stage hu)
      (he.perturb (hw.near hi).vsnd).nz hw (by simpa) fun u hu h tube =>
        let ⟨j,j₀⟩ := both h (h₀.sub hu) tube
        hb u hu j j₀ tube
    obtain ⟨j,j₀⟩ := both h h₀ tube
    exact ⟨j,j₀,tube⟩

lemma room_one {A : Hy ℝ} (h : A ≺[mac] 1) :
    ∃ X : Hy ℝ, Gauge X X ∧ A ≺[mac] X := by
  obtain ⟨M,pos,huge⟩ := mac.proper'
  exact ⟨Real.sqrt (|A| + M⁻¹), ⟨by ugrow [pos], by ugrow [pos,huge,h]⟩, by ugrow [pos,h]⟩

lemma Gauge.both (h : Gauge X X) (hd : ‖p-q‖ ≺[mac] X) :
    Ev (Loose X X p q) :=
  h.loose hd.vfst hd.vsnd

lemma fits_of_loose (h : Ev (Loose X Y p q)) : Ev (Fits X Y p q) :=
  h.mono fun h => ⟨h.1.le,h.2.le⟩

namespace Station

lemma compare {W : Hy (ℝ → ℝ)} (hg : Station cap g)
    (hw : Weight s t W)
    (hp : Trip cap g s p t) (hq : Trip cap g s q t)
    (hd : ∀ u : Hy ℝ, Stop s t u → ‖ray g s p u - ray g s q u‖ ≺[mac] 1) :
    price (W t) (ray g s p t - ray g s q t) ≲[mac] price (W s) (p-q) := by
  have hi : price (W s) (run false g s p s - run false g s q s) ≲[mac] price (W s) (p-q) := by
    simp only [run,reset, Bool.false_eq_true, ↓reduceIte,id_eq]
    simpa using (Budget.Bound.refl (b := mac) (price (W s) (p-q)))
  refine Route.compare le_rfl hw (hp.routes hg.arena false).route
    (hq.routes hg.arena false).route (fun u hu => hg.bridge (hq.mark hu) (hd u hu) false)
    hi ?_ stop_right
  intro _
  simpa [price] using (bill_zero (a := s) (b := t) (β := mac) (A := price (W s) (p-q)))

lemma nearby (hg : Station cap g) (hq : Trip cap g s q t)
    (hd : ‖p-q‖ ≺[mac] 1) :
    Trip cap g s p t ∧ ‖ray g s p t - ray g s q t‖ ≲[mac] ‖p-q‖ := by
  obtain ⟨X,hx,d⟩ := room_one hd
  have b {u : Hy ℝ} (hp : Trip cap g s p u) (hq : Trip cap g s q u)
      (tube : Tube s u X X (ray g s p) (ray g s q)) :
      ‖ray g s p u - ray g s q u‖ ≲[mac] ‖p-q‖ :=
    price_one.mp ((hg.compare (.one hp.length) hp hq (fun _ h => hx.near (tube h))).trans
      (price_one.mpr .rfl))
  obtain ⟨hp,hq',tube⟩ := tandem hg.arena hg (.inr hq.toTrail) hq.initial.solid
    hx (fits_of_loose (hx.both d)) (fun _ _ hp hq tube => hx.both (by ugrow [b hp hq tube,d]))
  exact ⟨hp, b hp hq' tube⟩

lemma weighted {W : Hy (ℝ → ℝ)} (hg : Station cap g)
    (hw : Weight s t W) (hq : Trip cap g s q t) (hd : ‖p-q‖ ≺[mac] 1) :
    price (W t) (ray g s p t - ray g s q t) ≲[mac] price (W s) (p-q) :=
  hg.compare hw (hg.nearby hq hd).1 hq fun _ hu => by ugrow [(hg.nearby (hq.sub hu) hd).2,hd]

lemma runSegment (hg : Station cap g) (hq : Trip cap g s q t) (hd : ‖p-q‖ ≺[mac] 1)
    (proj : Bool) (z : Hy Phase) (hz : Ev (z ∈ segment ℝ p q)) :
    AllJetAt mac 1 (fun y => run proj g s y t) z :=
  hg.runJet (hg.nearby hq (on_segment hz hd)).1 proj

end Station

/-! ## All-input first derivatives -/

variable {β : Budget} {c R : Hy ℝ}

lemma op_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Hy (E →L[ℝ] F)}
    (h : ∀ x : Hy E, ‖x‖ ≲[β] 1 → ‖L x‖ ≲[β] c) : ‖L‖ ≲[β] c := by
  obtain ⟨C,hC,hp,h'⟩ := β.uniform (fun x => ‖x‖ = 1) (fun x => ‖L x‖) (fun _ => c)
    (fun x hx => h x (by ugrow [hx]))
  have e : Ev (‖L‖ ≤ C * |c|) :=
    filter_all _ => L.opNorm_le_of_unit_norm (mul_nonneg (¡hp).le (abs_nonneg c))
      (fun x hx => (le_abs_self _).trans ((¡h') x hx))
  ugrow [e,hC]

abbrev Stream := ℝ → Phase → ℝ → Phase

/-- Time-endpoint derivatives in terms of evolution. -/
def Law (f : Stream) (s : ℝ) (e : Phase) (t : ℝ) (v w : Phase) : Prop :=
  ∀ ds de dt, fderiv ℝ (inputs f) (s,e,t) (ds,de,dt) =
    phaseD f s e t (de - ds • v) + dt • w

variable {f : Hy Stream} {v w : Hy Phase} {proj : Bool}

lemma Trail.law (h : Trail cap g s e t) (proj : Bool) :
    Ev (Law (run proj g) s e t (field g (s,e))
      (drift proj g t (run proj g s e t))) := by
  cases proj
  · exact h.lives.mono (·.fderiv_ray)
  · exact h.lives.mono (·.fderiv_pRay)

lemma Station.phase_bound (hg : Station cap g) (h : Trip cap g s e t) (proj : Bool) :
    ‖phaseD (run proj g) s e t‖ ≲[mac] 1 :=
  (hg.runJet h proj).fderiv.val

private lemma law_diff {f₀ : Hy Stream} {v₀ w₀ : Hy Phase}
    (hl : Ev (Law f s e t v w)) (hl₀ : Ev (Law f₀ s e t v₀ w₀))
    (hp : ‖phaseD f s e t - phaseD f₀ s e t‖ ≲[β] c)
    (hp₀ : ‖phaseD f₀ s e t‖ ≲[β] 1)
    (hb : ‖v‖ ≲[β] 1) (hv : ‖v-v₀‖ ≲[β] c) (hw : ‖w-w₀‖ ≲[β] c) :
    ‖fderiv ℝ (inputs f) (s,e,t) - fderiv ℝ (inputs f₀) (s,e,t)‖ ≲[β] c := by
  apply op_bound
  intro x hx
  let d : Hy Phase := x.2.1 - x.1 • v
  have hd : ‖d‖ ≲[β] 1 := by unfold d; vgrow [hb,hx]
  have eq : Ev ((fderiv ℝ (inputs f) (s,e,t) - fderiv ℝ (inputs f₀) (s,e,t)) x =
      (phaseD f s e t - phaseD f₀ s e t) d -
      phaseD f₀ s e t (x.1 • (v-v₀)) + x.2.2 • (w-w₀)) := by
    filter_upwards [hl,hl₀] with i hl hl₀
    have e' : x.2.1 - x.1 • v₀ = d + x.1 • (v-v₀) := by
      unfold d
      rw [smul_sub]; abel
    have l := hl x.1 x.2.1 x.2.2
    have l' := hl₀ x.1 x.2.1 x.2.2
    rw [Prod.mk.eta] at l l'
    rw [sub_apply, sub_apply, l, l', e',
      map_add, smul_sub x.2.2]
    unfold d
    abel
  vgrow [eq,hd,hx,hp,hp₀,hv,hw]

private lemma phase_probe {g : Hy Met}
    (hp : Ev (0 < R))
    (hf : Ev (ContDiffAt ℝ 1 (fun y => f s y t) e))
    (hg : Ev (ContDiffAt ℝ 1 (fun y => run proj g s y t) e))
    (ho : OJet β 1 (R*c) (probe R (fun y => f s y t - run proj g s y t) e) 0) :
    ‖phaseD f s e t - phaseD (run proj g) s e t‖ ≲[β] c := by
  have h : Ev (‖fderiv ℝ (probe R (fun y => f s y t - run proj g s y t) e) 0‖ =
      |R| * ‖phaseD f s e t - phaseD (run proj g) s e t‖) := by
    filter_upwards [hf,hg] with i hf hg
    rw [probe_fder,Pi.smul_apply,probe_zero,fderiv_fun_sub
      (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),norm_smul,Real.norm_eq_abs]
    rfl
  ugrow [h,hp,ho.deriv_value]

lemma Station.all_inputs
    (hb : mac ≤ β) (hp : Ev (0 < R)) (hc : c ≲[β] 1)
    (hg : Station cap g) (hq : Trip cap g s e t)
    (hl : Ev (Law f s e t v w))
    (hv : ‖v - field g (s,e)‖ ≲[β] c)
    (hw : ‖w - drift proj g t (run proj g s e t)‖ ≲[β] c)
    (hf : Ev (ContDiffAt ℝ 1 (fun y => f s y t) e))
    (ho : OJet β 1 (R*c) (probe R (fun y => f s y t - run proj g s y t) e) 0) :
    ‖fderiv ℝ (inputs f) (s,e,t) - fderiv ℝ (inputs (run proj g)) (s,e,t)‖ ≲[β] c := by
  refine law_diff hl (hq.law proj)
    (phase_probe hp hf ((hg.runJet hq proj) 1).cd ho)
    ((hg.phase_bound hq proj).mono hb) ?_ hv hw
  have : ‖field g (s,e)‖ ≲[β] 1 := (hg.easy hq.initial false).val.mono hb
  vgrow! [this,hv,hc]

end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
