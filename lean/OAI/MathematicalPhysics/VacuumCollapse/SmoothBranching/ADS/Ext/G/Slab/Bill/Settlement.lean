module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Account
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Integrated identities
* AF energy split into two flat energy calculations, integrals with freely
  chosen dressings by scalar and vector fields.
* Ward identity around an **off-shell** metric: the phase residual tested on
  a gauge deformation is determined by the time derivative of the constraint
  residual, plus explicit errors. This is `Scene.settle`; it will be used to
  pay for tests on the full phase space instead of just its projected part.
  We also record testing on a stationary deformation in `Scene.stationary`.
* Spacetime residual recovered from the reduced equation residual dynamically
  (`Scene.Venue.receipt`). The latter residual `Scene.obligation` is a
  spatial integral on one slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator TensorRing.Gen
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

section
variable {U : Set X3}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X3 → E}

theorem blank (h : Test U f) {x} (hx : x ∉ U) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun e => hx (h.sub e)

theorem testify (h : Test U f) (op : IsOpen U) {g : X3 → F}
    (s : ∀ x ∈ U, SmoothNear f x → SmoothNear g x)
    (z : ∀ x, f =ᶠ[𝓝 x] 0 → g x = 0) : Test U g := by
  have k := ((Safe.of_test op h).through s (fun x _ => z x)).test
  have i : U.indicator g = g := by
    funext x
    by_cases hx : x ∈ U
    · exact Set.indicator_of_mem hx _
    · exact (Set.indicator_of_notMem hx _).trans (z _ (blank h hx)).symm
  exact i ▸ k

theorem test_book {g : X3 → ℝ} (h : Test U g) :
    book U g = ∫ x, g x := by
  rw [← book_narrow (Set.subset_univ _) (fun _ _ hx => (blank h hx).self_of_nhds)]
  exact book_full (h.smooth.continuous.integrable_of_hasCompactSupport h.cpt)

end

/-! ## Schwarzschild as difference of two flat energies -/

open Mass (punctured far)
open Iso
namespace Split
variable {x : X3}

theorem far_open : IsOpen far := isOpen_lt continuous_const rad_cont

theorem of_far (h : x ∈ far) : 1.5 < rad x :=
  lt_trans (b := (1.85 : ℝ)) (by norm_num) h

theorem punct_pos (h : x ∈ punctured) : 0 < rad x :=
  (norm_pos_iff.mpr (show x ≠ 0 from h)).trans_le (norm_le_rad _)

theorem punct_open : IsOpen punctured := isClosed_singleton.isOpen_compl

theorem far_sub : far ⊆ punctured := by
  intro x hx e
  have a := of_far hx
  rw [show x = 0 from e] at a; norm_num [rad] at a

theorem side_one : Side Set.univ 1 :=
  ⟨isOpen_univ,fun x _ => still_one x,fun _ _ => zero_lt_one⟩

theorem side_q : Side punctured q :=
  ⟨punct_open,fun _ h => still_q (punct_pos h),fun _ h => q_pos (punct_pos h)⟩

variable {u : FieldPair}

theorem strip_test (h : PairTest far u) : Test far (Mass.strip u) :=
  testify h.toTest far_open
    (fun x hx s => by
      have p := smooth_ψ (of_far hx)
      unfold Mass.strip; bill_track; exact pow_ne_zero _ (pos_ψ (of_far hx)).ne')
    (fun _ e => by simp [Mass.strip,e.self_of_nhds])

private theorem qz (a : Scalar) : Iso.Q 0 a a 0 = 0 := by
  simp [Iso.Q,invpp,vpp,surface2,surface,gradTrace,dotProduct,EE.christ,cross,divTerm,mdot]

theorem Side.trim [EE.Theory] {U : Set X3} {f} (h : Side U f) (sub : far ⊆ U)
    (hu : PairTest far u) {s} (hs : Test U s)
    {Y} (ty : Test U Y) {ν} (e : ∀ x ∈ U, ν x = f x * s x) :
    Mass.flatEnergy f (fun y => bump (Mass.strip u) s y + stretchY f Y y) =
    book far (fun x => value f (Mass.strip u) x + linkJ f (Mass.strip u) ν x)
      - book U (gradSq ν) := by
  have st := strip_test hu
  have t : Test U (Mass.strip u) := { st with sub := st.sub.trans sub }
  have hv : Input U (Mass.strip u) :=
    ⟨Safe.of_test h.op t,fun x _ => (hu.sym x).1.smul _⟩
  refine (h.test hv (Safe.of_test h.op hs) (fun _ => blank t)
    (fun _ => blank hs) ty e).trans ?_
  rw [book_add]
  congr 1
  refine book_narrow sub (fun x _ hx => ?_)
  rw [value,linkJ,j_vanish (blank st hx),qz]
  simp [Iso.J,mdot,dotProduct,divJet,gradTrace]

variable {ξ : Smearing}

def down (ξ : Smearing) (x : X3) := -(ξ x).1
def across (ξ : Smearing) (x : X3) := (ξ x).1 / q x

theorem D_down (s : SmoothNear ξ x) (i) :
    D (down ξ) x i = -(D ξ x i).1 := (s.track _).fst.neg.slope

def kinetic (u : FieldPair) (x : X3) :=
  2 * (1 - q x ^ 2) * (mdot (u x).2 (u x).2 - (u x).2.trace ^ 2 / 2)

def shift (u : FieldPair) (ξ : Smearing) (x : X3) :=
  ψ x ^ 4 * mdot (u x).2 (stretchY ψ (fun x => (ξ x).2) x)

theorem kinetic_book (hu : PairTest far u) :
    book far (kinetic u) = Mass.kinetic u :=
  test_book <| testify hu.toTest far_open
    (fun x hx s => by
      have p := smooth_q (punct_pos (far_sub hx))
      unfold kinetic mdot; bill_track)
    (fun _ e => by simp [kinetic,e.self_of_nhds,mdot])

theorem shift_book (hu : PairTest far u) (r : ContDiff ℝ ∞ ξ) :
    book far (shift u ξ) = Mass.shift u (fun x => (ξ x).2) :=
  test_book <| testify hu.toTest far_open
    (fun x hx s => by
      have p := smooth_ψ (of_far hx)
      have b : SmoothNear ξ x := .of_contDiff r
      unfold shift mdot stretchY dotProduct
      bill_track; exact (pos_ψ (of_far hx)).ne')
    (fun _ e => by simp [shift,e.self_of_nhds,mdot])

private theorem splitQ (hx : 1.5 < rad x) (v) :
    Iso.Q (-3*0^2) (j1 ψ x) (j1 (fun x => 2 - ψ x) x) (j1 v x) =
    value 1 v x - value q v x := by
  simp only [value,show (1 : X3 → ℝ) = fun _ => 1 from rfl,j_const]
  bill_entries [Iso.Q,A,T,Iso.B,C,dotProduct,mdot,j1,D_ψ hx,D_partner hx,ψ_eq hx]
  tensor_ring!

theorem charge_af (hu : PairTest far u) (hx : x ∈ far) (t) :
    af.charge t u x =
    value 1 (Mass.strip u) x - value q (Mass.strip u) x + kinetic u x := by
  refine ((exact_af (of_far hx) t).charge (.of_contDiff hu.smooth)
    (.of_forall fun y => (hu.sym y).1)).trans ?_
  rw [← splitQ (of_far hx)]
  exact congrArg (_ + ·) (show 2 * ψ x * (2-ψ x) * z 0 x ^ 2 * _ = kinetic u x by
    rw [ψ_eq (of_far hx),z_flat,kinetic]; tensor_ring)

private theorem splitJ (hx : 1.5 < rad x) (s : SmoothNear ξ x) (v) :
    Iso.J (-3*0^2) (j1 ψ x) (j1 (timepart ξ) x) (j1 v x) =
    linkJ q v (timepart ξ) x - linkJ 1 v (down ξ) x := by
  simp only [linkJ,show (1 : X3 → ℝ) = fun _ => 1 from rfl,j_const]
  bill_entries [Iso.J,T,Iso.B,C,dotProduct,mdot,j1,D_ψ hx,ψ_eq hx,D_down s,D_timepart s]
  unfold timepart; tensor_ring!

theorem credit_af (hu : PairTest far u) (hx : x ∈ far) (s : SmoothNear ξ x) (t) :
    af.credit t u ξ x =
    linkJ q (Mass.strip u) (timepart ξ) x - linkJ 1 (Mass.strip u) (down ξ) x +
      shift u ξ x := by
  refine ((exact_af (of_far hx) t).credit (.of_contDiff hu.smooth)
    (.of_forall fun y => (hu.sym y).1) s).trans ?_
  rw [nu_af,← splitJ (of_far hx) s]
  apply congrArg
  have e : schwarzModel.Y ξ = fun x => (ξ x).2 := by
    funext; simp [Model.Y,show schwarzModel.m = 0 from rfl]
  rw [e,show schwarzModel.m = 0 from rfl,z_flat,one_smul,
    show schwarzModel.w = ψ from rfl]
  bill_entries [shift,stretchY,dotProduct,mdot,stretch,lie,castNet,idJet,scale,j1]
  tensor_ring! [mul_inv_cancel₀ (pos_ψ (of_far hx)).ne']

/-- The exact energy split used in the AF positivity test. -/
theorem schwarzschild [EE.Theory] (hu : PairTest far u) (s : Test punctured ξ)
    {Y Z} (hy : Test Set.univ Y) (hz : Test punctured Z) (t : ℝ) :
    Mass.value u ξ Y Z =
    book far (af.charge t u) - book far (af.credit t u ξ) := by
  have td : Test Set.univ (down ξ) :=
    testify ⟨s.smooth,s.cpt,Set.subset_univ _⟩ isOpen_univ
      (fun _ _ r => by unfold down; bill_track)
      (fun _ e => by simp [down,e.self_of_nhds])
  have ta : Test punctured (across ξ) :=
    testify s punct_open
      (fun x hx r => by
        have p := punct_pos hx
        have sf := smooth_q p
        unfold across; bill_track; exact (q_pos p).ne')
      (fun _ e => by simp [across,e.self_of_nhds])
  have a := side_one.trim (Set.subset_univ _) hu td hy (ν := down ξ) (by simp)
  have b := side_q.trim far_sub hu ta hz (ν := timepart ξ) (by
    intro x hx; have p := q_pos (punct_pos hx)
    unfold across timepart; field_simp)
  have g : book Set.univ (gradSq (down ξ)) = book punctured (gradSq (timepart ξ)) := by
    have e : gradSq (down ξ) = gradSq (timepart ξ) := by
      funext x
      have r : SmoothNear ξ x := .of_contDiff s.smooth
      simp [gradSq,dotProduct,D_down r,D_timepart r]
    rw [e]
    refine book_narrow (Set.subset_univ _) (fun x _ hx => ?_)
    have v : timepart ξ =ᶠ[𝓝 x] 0 := (blank s hx).mono fun _ e => congrArg Prod.fst e
    simp [gradSq,show D (timepart ξ) x = 0 from congrArg Prod.snd (j_vanish v)]
  unfold Mass.value
  rw [← kinetic_book hu,← shift_book hu s.smooth]
  have e (x : X3) :
      Mass.strip u x - (ξ x).1 • (1 : M3) = bump (Mass.strip u) (down ξ) x := by
    simp [bump,down,sub_eq_add_neg]
  simp only [e]
  change Mass.flatEnergy 1 (fun y => bump (Mass.strip u) (down ξ) y + stretchY 1 Y y) -
      Mass.flatEnergy q (fun y => bump (Mass.strip u) (across ξ) y + stretchY q Z y) +
      _ - _ = _
  rw [a,b,g,sub_sub_sub_cancel_right]
  book_in
  exact book_eq fun x hx => by
    rw [charge_af hu hx,credit_af hu hx (.of_contDiff s.smooth)]
    tensor_ring

end Split

/-! ## Reduced equation and off-shell Ward identity -/

def omegaD (u v : Duo) :=
  mdot u.1.2 v.1.1 - mdot u.1.1 v.1.2

namespace Scene

variable (s : Scene)

def pairing (u v : Script) (y : X4) :=
  form s.Λ (canonB s.b y) (s.slot u y) (s.slot v y)

def curve (u v : Script) (y : X4) :=
  EE.pair (ein s.Λ s.g y) (second (s.b y) (s.vary u y) (s.vary v y))

def forceCost (f : X4 → M4) (v : Script) (y : X4) :=
  EE.pair (f y) (s.change v y) / 2

def debt (f : X4 → M4) (u v : Script) (y : X4) :=
  omegaD (tick u y) (v y) + s.pairing u v y - s.forceCost f v y

abbrev voice (ξ : Smearing) := s.generate (flat ξ)

def toll (u : Script) (ξ : Smearing) (y : X4) :=
  EE.pair (advect (jet (s.voice ξ) y) (jet (ein s.Λ s.g) y)) (s.change u y) +
    s.curve (s.send ξ) u y

def escrow (u : Script) (ξ : Smearing) (y : X4) :=
  EE.pair (push0 (s.voice ξ y) (ein s.Λ s.g y)) (s.change u y) +
    s.curve (announce ξ) u y

def fine (f : X4 → M4) (ξ : Smearing) (y : X4) :=
  EE.Spot.divDen s.g f y ⬝ᵥ (s.g y).mulVec (s.voice ξ y)

def line (f : X4 → M4) (ξ : Smearing) (y : X4) :=
  (f y).mulVec ((s.g y).mulVec (s.voice ξ y))

def due (f : X4 → M4) (u : Script) (ξ : Smearing) (y : X4) :=
  s.escrow u ξ y - omegaD (s.send ξ y) (u y) - s.line f ξ y 0

def flux (v u : Script) := current s.Λ s.b (s.slot v) (s.vary u)

/-! Currents and support -/

variable {s} {u v : Script} {f : X4 → M4} {ξ : Smearing} {y : X4}

theorem jet_blank {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X4 → E}
    (h : g =ᶠ[𝓝 y] 0) : jet g y = 0 := by rw [jet_congr h]; simp [jet]; rfl

theorem encode_blank (s : Scene) (h : f =ᶠ[𝓝 y] 0) : s.encode f y = 0 := by
  simp [encode,readB,h.self_of_nhds,packet,jet_blank h,mom]

theorem vary_zero (s : Scene) (h : u y = 0) : s.vary u y = 0 := by
  simp [vary,h,wrap]

theorem slot_blank (s : Scene) (h : u =ᶠ[𝓝 y] 0) : s.slot u y = 0 := by
  rw [slot,jet_blank (h.mono fun _ e => s.vary_zero e),h.self_of_nhds]
  simp [setup]; exact ⟨rfl,rfl⟩

theorem announce_blank (h : ξ =ᶠ[𝓝 (sp y)] 0) : announce ξ =ᶠ[𝓝 y] 0 := by
  filter_upwards [(track_sp y 0).smooth.continuousAt.eventually h] with _ e
  rw [announce,e]; rfl

theorem voice_blank (s : Scene) (h : ξ =ᶠ[𝓝 (sp y)] 0) : s.voice ξ =ᶠ[𝓝 y] 0 := by
  filter_upwards [(track_sp y 0).smooth.continuousAt.eventually h] with _ e
  simp [voice,generate,flat,e]

theorem send_blank (s : Scene) (h : ξ =ᶠ[𝓝 (sp y)] 0) : s.send ξ =ᶠ[𝓝 y] 0 := by
  have g : s.slide (s.voice ξ) =ᶠ[𝓝 y] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr (s.voice_blank h)] with _ e
    rw [slide,jet_blank e]; ext; simp [drag,EE.lieCov]
  exact (eventually_eventually_nhds.mpr g).mono fun _ e => s.encode_blank e

theorem line_zero (s : Scene) (f) (h : ξ =ᶠ[𝓝 (sp y)] 0) : s.line f ξ y = 0 := by
  simp [line,(s.voice_blank h).self_of_nhds]

theorem due_zero (s : Scene) (f u) (h : ξ =ᶠ[𝓝 (sp y)] 0) : s.due f u ξ y = 0 := by
  have p (A) : push0 0 A = 0 := by ext; simp [push0,advect,EE.lieDen,kick]
  simp [due,escrow,curve,(s.voice_blank h).self_of_nhds,p,(s.send_blank h).self_of_nhds,
    s.vary_zero (announce_blank h).self_of_nhds,s.line_zero _ h,omegaD,mdot,EE.pair]

theorem tick_omegaD (a : SmoothNear u y) (b : SmoothNear v y) :
    tick (fun z => omegaD (u z) (v z)) y =
    omegaD (tick u y) (v y) - omegaD (tick v y) (u y) := by
  change step _ _ _ = _
  unfold omegaD mdot tick
  bill_diff
  tensor_ring!

namespace OpenAt

variable (h : s.OpenAt y)
include h

theorem swap (u v) : s.pairing u v y = s.pairing v u y :=
  form_symm (w := canonB s.b y) s.Λ h.chart.ne _ _

theorem omega_eq (u v) : omega (s.slot u y) (s.slot v y) = omegaD (u y) (v y) := by
  bill_entries [slot,vary,jet,setup,omega,seat,mom,EE.pair,omegaD,mdot]
  tensor_ring [mul_inv_cancel₀ h.pos.ne']

theorem omega_tick (a : SmoothNear u y) (v) :
    omega (tick (s.slot u) y) (s.slot v y) = omegaD (tick u y) (v y) := by
  have b := (h.smoothSlot a).track (axis 0)
  have z0 : sp (axis 0) = 0 := by funext; simp [sp,axis]
  have m : mom (tick (s.slot u) y) = s.Z y • (tick u y).1.2 := by
    refine b.fst.snd.snd.slope.symm.trans ?_
    change step (fun z => _ • (u z).1.2) _ _ = _
    unfold Z; bill_diff
    simp [z0,tick]
  have r : (seat (tick (s.slot u) y)).1 = (s.Z y)⁻¹ • (tick u y).1.1 := by
    refine b.fst.fst.slope.symm.trans ?_
    change step (fun z => _ • (u z).1.1) _ _ = _
    unfold Z; bill_diff
    · simp [z0,tick]
    · exact h.pos.ne'
  rw [omega,m,r]
  bill_entries [slot,vary,jet,setup,seat,mom,EE.pair,omegaD,mdot]
  tensor_ring [mul_inv_cancel₀ h.pos.ne']

theorem ein_eq :
    ein s.Λ (fun y => metric (s.b y)) =ᶠ[𝓝 y] ein s.Λ s.g :=
  h.near.mono fun _ k => ein_congr _ k.regular.metric.smooth (k.near.mono fun _ g => g.recover)

theorem smooth_escrow (a : Actor u y) (r : SmoothNear ξ (sp y)) :
    SmoothNear (s.escrow u ξ) y := by
  have e := smooth_ein s.Λ h.goodG
  have X : SmoothNear (s.voice ξ) y := (h.send_gauge r).vector
  have b := (h.test_change a).smooth
  have c := h.smoothV a.smooth
  have d := h.regular.smooth
  have p := h.smoothV (smooth_announce r)
  unfold escrow curve push0 advect EE.lieDen second EE.pair; bill_track

theorem smooth_line (b : SmoothNear f y) (r : SmoothNear ξ (sp y)) :
    SmoothNear (s.line f ξ) y := by
  have X : SmoothNear (s.voice ξ) y := (h.send_gauge r).vector
  have c := h.smoothG
  unfold line Matrix.mulVec dotProduct; bill_track

theorem smooth_due (a : Actor u y) (b : SmoothNear f y) (r : SmoothNear ξ (sp y)) :
    SmoothNear (s.due f u ξ) y := by
  have g := (h.send_actor r).smooth
  have e := h.smooth_escrow a r
  have l := h.smooth_line b r
  have k := a.smooth
  unfold due omegaD mdot; bill_track

theorem announceCost (b : TestG f y) (ξ) :
    s.forceCost f (announce ξ) y = s.line f ξ y 0 := by
  rw [forceCost,Scene.change,changeG,← h.send_boost ξ,line,← h.recover]
  bill_entries [EE.pair,metric_d,boost,Bill.smears,metric,Matrix.mulVec,dotProduct,sum4]
  tensor_ring! [(show (s.b y).1.IsSymm from h.regular.jet.sym).apply,b.sym.self_of_nhds.apply]

end OpenAt
variable {t : ℝ} {x : X3}

private theorem splitDiv {X : X4 → X4} (k : SmoothNear X (tx t x)) :
    EE.Spot.div X (tx t x) =
    tick (fun y => X y 0) (tx t x) + div3 (fun z => sp (X (tx t z))) x := by
  have e (i : I3) : tx 0 (ax i) = axis i.succ := by
    funext j; cases j using Fin.cases <;> simp [axis,ax,Pi.single_apply]
  rw [EE.Spot.div,dv_jet k,sum4,div_step]
  congr 1
  · symm; change step _ _ _ = _
    bill_diff; rfl
  · bill_diff; simp only [e]; rfl

namespace OpenAt
variable (h : s.OpenAt (tx t x)) [EE.Theory]
include h

theorem sendCost (b : TestG f (tx t x)) (r : SmoothNear ξ (sp (tx t x))) :
    s.forceCost f (s.send ξ) (tx t x) =
    tick (fun y => s.line f ξ y 0) (tx t x) +
      div3 (fun z => sp (s.line f ξ (tx t z))) x - s.fine f ξ (tx t x) := by
  have k : SmoothNear (s.voice ξ) (tx t x) := (h.send_gauge r).vector
  have e : s.change (s.send ξ) (tx t x) =
      EE.Spot.lieCov (s.voice ξ) s.g (tx t x) := by
    rw [lieCov_eq k h.smoothG]; exact h.encode_change (h.slide_test k)
  rw [forceCost,e,h.goodG.spot.pair_lieCov ⟨Cal.niceM_real.mpr b.smooth,b.sym⟩
    (Cal.niceV_real.mpr k),mul_div_cancel_left₀ _ two_ne_zero,
    ← splitDiv (h.smooth_line b.smooth r)]
  rfl

omit [EE.Theory] in
theorem flux_div (c : SmoothNear v (tx t x)) (a : Actor u (tx t x))
    {w} (e : w =ᶠ[𝓝 (tx t x)] s.slot v) :
    div3 (s.flux v u t) x =
    ∑ i, fderiv ℝ (fun y => form s.Λ (canonB s.b y) (w y)
      (delta i (s.vary u y))) (tx t x) (axis i.succ) := by
  rw [flux,current_div _ h.regular (h.smoothSlot c) (h.probe a).smooth]
  exact Finset.sum_congr rfl fun _ _ => step_congr (e.mono fun _ h => by simp only [h])

theorem send_here (a : Actor u (tx t x)) (r : SmoothNear ξ (sp (tx t x))) :
    omegaD (tick (s.send ξ) (tx t x)) (u (tx t x)) +
      s.pairing (s.send ξ) u (tx t x) =
    s.toll u ξ (tx t x) + div3 (s.flux (s.send ξ) u t) x := by
  have c := h.send_actor r
  have e : tangent s.b (s.vary (s.send ξ)) =ᶠ[𝓝 (tx t x)] s.slot (s.send ξ) := by
    filter_upwards [h.near,(track_sp _ 0).smooth.continuousAt.eventually r.eventually]
      with y k b using k.send_tangent b
  have g : tick _ _ = tick _ _ := step_congr (v := axis 0) e
  have q := second_euler s.Λ h.regular (h.probe c) (h.probe a) (s.Z (tx t x) • (u (tx t x)).1.2)
  rw [lin_gauge _ (h.send_gauge r) h.regular,jet_congr h.ein_eq,h.ein_eq.self_of_nhds,g,
    e.self_of_nhds] at q
  rw [← h.omega_tick c.smooth,h.flux_div c.smooth a e]
  exact q

theorem announce_here (a : Actor u (tx t x)) (r : SmoothNear ξ (sp (tx t x))) :
    omegaD (s.send ξ (tx t x)) (u (tx t x)) + s.pairing (announce ξ) u (tx t x) =
    s.escrow u ξ (tx t x) + div3 (s.flux (announce ξ) u t) x := by
  have q := ward s.Λ (h.send_gauge r) h.regular (h.probe a)
    (s.Z (tx t x) • (u (tx t x)).1.2)
  rw [h.send_tangent r,h.send_boostSlot,h.send_boost,h.ein_eq.self_of_nhds] at q
  rw [← h.omega_eq,h.flux_div (smooth_announce r) a
    (h.near.mono fun _ k => k.send_boostSlot ξ)]
  exact q

theorem announce_debt (a : Actor u (tx t x)) (b : TestG f (tx t x))
    (r : SmoothNear ξ (sp (tx t x))) :
    s.debt f u (announce ξ) (tx t x) =
    s.due f u ξ (tx t x) + div3 (s.flux (announce ξ) u t) x := by
  have e (w y) : omegaD w (announce ξ y) = 0 := by simp [omegaD,announce,mdot]
  rw [debt,e,h.swap,h.announceCost b,due]
  linear_combination h.announce_here a r

theorem send_debt (a : Actor u (tx t x)) (b : TestG f (tx t x))
    (r : SmoothNear ξ (sp (tx t x))) :
    s.debt f u (s.send ξ) (tx t x) =
    tick (s.due f u ξ) (tx t x) +
      (s.toll u ξ (tx t x) + s.fine f ξ (tx t x) - tick (s.escrow u ξ) (tx t x)) +
      div3 (s.flux (s.send ξ) u t) x - div3 (fun z => sp (s.line f ξ (tx t z))) x := by
  have c := (h.send_actor r).smooth
  have o : SmoothNear (fun z => omegaD (s.send ξ z) (u z)) (tx t x) := by
    have p := a.smooth; unfold omegaD mdot; bill_track
  have l : SmoothNear (fun z => s.line f ξ z 0) (tx t x) := by
    have k := h.smooth_line b.smooth r; bill_track
  have e : tick (s.due f u ξ) (tx t x) = tick _ _ - tick _ _ - tick _ _ :=
    ((((h.smooth_escrow a r).track _).sub (o.track _)).sub (l.track _)).slope
  rw [debt,h.swap,h.sendCost b r,e,tick_omegaD c a.smooth]
  linear_combination h.send_here a r

end OpenAt

def obligation (s : Scene) (U : Set X3) (f : X4 → M4) (u v : Script) (t : ℝ) :=
  book U (fun x => s.debt f u v (tx t x))

structure Stage (s : Scene) (U : Set X3) (f : X4 → M4) (u : Script) (t : ℝ) : Prop where
  op : IsOpen U
  here : ∀ x ∈ U, s.OpenAt (tx t x)
  src : ∀ x ∈ U, TestG f (tx t x)
  act : ∀ x ∈ U, Actor u (tx t x)

variable {U : Set X3}

private theorem blank_support (t) (h : x ∉ tsupport ξ) :
    ξ =ᶠ[𝓝 (sp (tx t x))] 0 := by rw [sp_tx]; exact notMem_tsupport_iff_eventuallyEq.mp h

namespace Stage

variable (h : s.Stage U f u t)
include h

private theorem flux_zero (r : Test U ξ)
    (a : ∀ x ∈ U, SmoothNear v (tx t x))
    (b : ∀ x, ξ =ᶠ[𝓝 (sp (tx t x))] 0 → v =ᶠ[𝓝 (tx t x)] 0) :
    book U (div3 (s.flux v u t)) = 0 :=
  Safe.div_book
    ⟨h.op, fun x hx => smooth_current _ (h.here x hx).regular
      ((h.here x hx).smoothSlot (a x hx)) ((h.here x hx).probe (h.act x hx)).smooth,
      _,r.cpt,r.sub,fun _ _ hk =>
        current_zero (.inl (s.slot_blank (b _ (blank_support _ hk))))⟩

variable [EE.Theory]

theorem due (r : Test U ξ) :
    s.obligation U f u (announce ξ) t =
    book U (fun x => s.due f u ξ (tx t x)) := by
  have e := h.flux_zero r (fun _ _ => smooth_announce (.of_contDiff r.smooth))
    (fun _ => announce_blank)
  conv_rhs => rw [← add_zero (book _ _),← e,book_add]
  exact book_eq fun x hx =>
    (h.here x hx).announce_debt (h.act x hx) (h.src x hx) (.of_contDiff r.smooth)

theorem now (r : Test U ξ) :
    s.obligation U f u (s.send ξ) t =
    book U (fun x => tick (s.due f u ξ) (tx t x)) +
    book U (fun x => s.toll u ξ (tx t x) + s.fine f ξ (tx t x) -
      tick (s.escrow u ξ) (tx t x)) := by
  have e := h.flux_zero r
    (fun x hx => ((h.here x hx).send_actor (.of_contDiff r.smooth)).smooth)
    (fun _ => s.send_blank)
  have j : Safe U (fun x => sp (s.line f ξ (tx t x))) := by
    refine ⟨h.op, fun x hx => ?_, _,r.cpt,r.sub,fun x _ hk => ?_⟩
    · have g := (h.here x hx).smooth_line (h.src x hx).smooth (.of_contDiff r.smooth)
      bill_track
    · rw [s.line_zero f (blank_support _ hk)]
      rfl
  conv_rhs => rw [← add_zero (_ + _), ← e, ← sub_zero (_ + _), ← j.div_book]
  book_in
  exact book_eq fun x hx =>
    (h.here x hx).send_debt (h.act x hx) (h.src x hx) (.of_contDiff r.smooth)

end Stage

/-- Off-shell constraint propagation in the weak formulation. -/
theorem settle [EE.Theory] (h : ∀ᶠ t in 𝓝 t, s.Stage U f u t) (r : Test U ξ) :
    s.obligation U f u (s.send ξ) t =
    deriv (s.obligation U f u (announce ξ)) t +
    book U (fun x => s.toll u ξ (tx t x) + s.fine f ξ (tx t x) -
      tick (s.escrow u ξ) (tx t x)) := by
  rw [h.self_of_nhds.now r]
  congr 1; symm
  exact ((tick_book r.cpt r.sub (h.mono fun _ k x hx =>
      ⟨(k.here x hx).smooth_due (k.act x hx) (k.src x hx).smooth (.of_contDiff r.smooth),
        fun hk => s.due_zero _ _ (blank_support _ hk)⟩)).congr_of_eventuallyEq
          (h.mono fun _ k => k.due r)).deriv

/-! ## Stationary test -/

theorem frozen_send (h : Frozen s.bar) (ξ) : Frozen (s.send ξ) := by
  have i : Frozen s.ink := by intro y z e; unfold ink; rw [e,h e]
  have g : Frozen s.g := by intro y z e; unfold Scene.g; rw [i e]
  have v : Frozen (s.voice ξ) := by intro y z e; unfold voice generate flat; rw [e,i e]
  have k : Frozen (s.slide (s.voice ξ)) := by intro y z e; unfold slide; rw [v.jet e,g.jet e]
  intro y z e
  change s.encode (s.slide (s.voice ξ)) y = s.encode (s.slide (s.voice ξ)) z
  unfold encode Z packet readB
  rw [g e,i e,e,g.jet e,k e,k.jet e]

/-- Testing the Hessian against stationary gauge. Here compact support is
placed on the probe-gauge overlap. -/
theorem stationary [EE.Theory] (h : Frozen s.bar)
    (k : ∀ x ∈ U, s.OpenAt (tx t x))
    (a : ∀ x ∈ U, Actor u (tx t x))
    (r : ∀ x ∈ U, SmoothNear ξ x)
    (o : IsOpen U)
    (w : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, x ∉ K → ξ =ᶠ[𝓝 x] 0 ∨ u (tx t x) = 0) :
    book U (fun x => s.pairing (s.send ξ) u (tx t x)) =
    book U (fun x => s.toll u ξ (tx t x)) := by
  have rr x (hx : x ∈ U) : SmoothNear ξ (sp (tx t x)) := by simpa using r x hx
  have c x hx := ((k x hx).send_actor (rr x hx)).smooth
  obtain ⟨K,b,g,e⟩ := w
  have z : Safe U (s.flux (s.send ξ) u t) := by
    refine ⟨o,(fun x hx => smooth_current _ (k x hx).regular
      ((k x hx).smoothSlot (c x hx)) ((k x hx).probe (a x hx)).smooth),K,b,g,?_⟩
    intro x hx f
    rcases e x hx f with i | i
    · exact current_zero (.inl (s.slot_blank (s.send_blank (by simpa using i))))
    · exact current_zero (.inr (s.vary_zero i))
  conv_rhs => rw [← add_zero (book _ _),← z.div_book,book_add]
  refine book_eq fun x hx => ?_
  rw [← (k x hx).send_here (a x hx) (rr x hx),(frozen_send h ξ).tick (c x hx)]
  simp [omegaD,mdot]

/-! ## Test by a spacetime variation -/

variable {k H : X4 → M4}

abbrev ideal (s : Scene) (u : Script) := tangent s.b (s.vary u)

def late (s : Scene) (u v : Script) (y : X4) :=
  omega (s.slot u y) (s.slot v y) - omega (s.ideal u y) (s.slot v y)

def bad (s : Scene) (f H k : X4 → M4) (y : X4) :=
  EE.pair (lin s.Λ s.g H y - (2 : ℝ)⁻¹ • f y) (k y)

def pipe (s : Scene) (u v : Script) := current s.Λ s.b (s.ideal u) (s.vary v)

private theorem tick_omega {p q : X4 → Net} (a : SmoothNear p y) (b : SmoothNear q y) :
    tick (fun z => omega (p z) (q z)) y =
    omega (tick p y) (q y) - omega (tick q y) (p y) := by
  change step _ _ _ = _
  unfold omega seat mom tick; bill_diff; tensor_ring!

private theorem smooth_omega {p q : X4 → Net} (a : SmoothNear p y) (b : SmoothNear q y) :
    SmoothNear (fun z => omega (p z) (q z)) y := by
  unfold omega seat mom; bill_track

namespace OpenAt

section
variable (h : s.OpenAt y)
include h

theorem ideal_smooth (a : Actor u y) : SmoothNear (s.ideal u) y :=
  smooth_tangent h.regular (h.probe a).smooth

theorem track_late (a : Actor u y) (b : Actor v y) :
    Track (s.late u v) y (axis 0) (s.late u v y)
      (omegaD (tick u y) (v y) - omega (tick (s.slot v) y) (s.slot u y) -
        (omega (tick (s.ideal u) y) (s.slot v y) - omega (tick (s.slot v) y) (s.ideal u y))) := by
  have c := h.smoothSlot a.smooth
  have d := h.smoothSlot b.smooth
  have e := h.ideal_smooth a
  rw [← h.omega_tick a.smooth, ← tick_omega c d, ← tick_omega e d]
  exact ((smooth_omega c d).track _).sub ((smooth_omega e d).track _)

private theorem reverse (a : Actor u y) (b : Actor v y) (g : s.ideal v =ᶠ[𝓝 y] s.slot v) :
    omega (tick (s.slot v) y) (s.slot u y) + s.pairing u v y =
    omega (tick (s.slot v) y) (s.ideal u y) +
      form s.Λ (canonB s.b y) (s.ideal u y) (s.slot v y) := by
  have j : tick (s.ideal v) y = tick _ _ := step_congr g
  have k : (canonB s.b y).1.1.det ≠ 0 := h.chart.ne
  rw [h.swap,pairing,form_symm _ k (s.ideal ..),
    ← j,← g.self_of_nhds]
  unfold ideal; rw [tangent_eq h.regular (s.vary u),slot]
  have r := second_euler s.Λ h.regular (h.probe b) (h.probe a)
  rw [r,r]

end
variable (h : s.OpenAt (tx t x))
include h

private theorem unfold_debt (a : Actor u (tx t x)) (b : Actor v (tx t x))
    (g : s.ideal v =ᶠ[𝓝 (tx t x)] s.slot v) (f)
    (e : s.change u =ᶠ[𝓝 (tx t x)] H) (c : s.change v (tx t x) = k (tx t x)) :
    s.debt f u v (tx t x) =
    s.bad f H k (tx t x) + s.curve u v (tx t x) +
      div3 (s.pipe u v t) x + tick (s.late u v) (tx t x) := by
  have r :
      omega (tick (s.ideal u) (tx t x)) (s.slot v (tx t x)) +
        form s.Λ (canonB s.b (tx t x)) (s.ideal u (tx t x)) (s.slot v (tx t x)) =
      EE.pair (lin s.Λ s.g H (tx t x)) (s.change v (tx t x)) +
        s.curve u v (tx t x) + div3 (s.pipe u v t) x := by
    rw [pipe,current_div _ h.regular (h.ideal_smooth a) (h.probe b).smooth,
      curve, ← h.ein_eq.self_of_nhds,
      ← lin_congr _ h.regular.metric.smooth (h.test_change a).smooth
        (h.near.mono fun _ d => d.recover) e]
    exact second_euler _ h.regular (h.probe a) (h.probe b) _
  have p : s.bad f H k (tx t x) = EE.pair (lin s.Λ s.g H (tx t x)) (s.change v (tx t x)) -
      s.forceCost f v (tx t x) := by
    bill_entries [bad,forceCost,c,EE.pair]; tensor_ring
  have j : tick (s.late u v) (tx t x) = _ := (h.track_late a b).slope
  rw [j,p,debt]
  linear_combination r + h.reverse a b g

theorem encode_debt (a : Actor u (tx t x)) (c : TestG k (tx t x)) (f)
    (e : s.change u =ᶠ[𝓝 (tx t x)] H) :
    s.debt f u (s.encode k) (tx t x) =
    s.bad f H k (tx t x) + s.curve u (s.encode k) (tx t x) +
      div3 (s.pipe u (s.encode k) t) x + tick (s.late u (s.encode k)) (tx t x) :=
  h.unfold_debt a (h.encode_actor c) ((h.near.and c.near).mono fun _ j =>
    (j.1.encode_tangent j.2.smooth).trans (j.1.encode_slot j.2.smooth).symm)
    f e (h.encode_change c)

end OpenAt
end Scene

private theorem fubini {α β} [MeasureSpace α] [MeasureSpace β] [SFinite (volume : Measure α)]
    [SFinite (volume : Measure β)] {f : α × β → ℝ}
    (h : Integrable f (volume.prod volume)) :
    (∫ p, f p) = book Set.univ (fun t => book Set.univ (fun x => f (t,x))) := by
  have a := h.integral_prod_left
  have e : (fun t => ∫ x, f (t,x)) =ᵐ[volume] (fun t => book Set.univ (fun x => f (t,x))) :=
    h.prod_right_ae.mono fun _ g => (book_full g).symm
  rw [book_full (a.congr e)]
  exact (integral_prod f h).trans (integral_congr_ae e)

private theorem whole {f : X4 → ℝ} (h : Integrable f) :
    book Set.univ f = book Set.univ (fun t => book Set.univ (fun x => f (tx t x))) := by
  let e : (ℝ × X3) ≃ᵐ X4 := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have p : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
  rw [book_full h,← p.integral_comp' f]
  have i : Integrable (fun q => f (e q)) := (p.integrable_comp h.aestronglyMeasurable).mpr h
  have j : ∀ q, e q = tx q.1 q.2 := by
    intro q; simp [e]
    rfl
  refine (fubini i).trans ?_
  simp_rw [j]

abbrev box (U : Set X3) (I : Set ℝ) := { y : X4 | y 0 ∈ I ∧ sp y ∈ U }

variable {U : Set X3} {I : Set ℝ}

@[simp] theorem tx_box (t x) : tx t x ∈ box U I ↔ t ∈ I ∧ x ∈ U := by simp [box]

theorem open_box (u : IsOpen U) (i : IsOpen I) : IsOpen (box U I) :=
  (i.preimage (continuous_apply _)).inter <| u.preimage
    (continuous_iff_continuousAt.mpr fun y => (track_sp y 0).smooth.continuousAt)

theorem Safe.split {f : X4 → ℝ} (h : Safe (box U I) f) :
    book (box U I) f = book I (fun t => book U (fun x => f (tx t x))) := by
  rw [book_cut,whole h.ig]
  conv_rhs => rw [book_cut]
  refine book_eq (fun t _ => ?_)
  by_cases ht : t ∈ I
  · rw [Set.indicator_of_mem ht]
    conv_rhs => rw [book_cut]
    exact book_eq fun x _ => by
      by_cases g : x ∈ U
      · rw [Set.indicator_of_mem ((tx_box ..).mpr ⟨ht,g⟩),Set.indicator_of_mem g]
      · rw [Set.indicator_of_notMem (fun h => g ((tx_box ..).mp h).2),
          Set.indicator_of_notMem g]
  · rw [Set.indicator_of_notMem ht]
    exact book_zero fun x _ => by simp [Set.indicator,ht]

def halve (k : X4 → M4) (y : X4) : M4 := Matrix.of (fun i j => (k y i j + k y j i)/2)

/-- Compactly supported spacetime test. -/
structure Exam (U : Set X3) (I : Set ℝ) (k : X4 → M4) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  sub : tsupport k ⊆ box U I

variable {k : X4 → M4} {s : Scene}

theorem Exam.test (e : Exam U I k) (y) : Scene.TestG (halve k) y := by
  have j : SmoothNear k y := .of_contDiff e.smooth
  refine ⟨?_,.of_forall (fun _ => .ext (fun _ _ => by simp [halve,add_comm]))⟩
  unfold halve; bill_track

theorem encode_halt (s : Scene) {y} (h : k =ᶠ[𝓝 y] 0) :
    s.encode (halve k) =ᶠ[𝓝 y] 0 :=
  (eventually_eventually_nhds.mpr h).mono fun _ b =>
    s.encode_blank (b.mono fun _ c => by ext; simp [halve,c])

theorem Exam.safe (e : Exam U I k) (o : IsOpen (box U I)) : Safe (box U I) k :=
  ⟨o,fun _ _ => .of_contDiff e.smooth,_,e.compact,e.sub,fun _ _ h =>
    (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds⟩

section
variable {t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Exam.slice_safe (e : Exam U I k) (o : IsOpen U)
    {g : X3 → E} (a : ∀ x ∈ U, SmoothNear g x)
    (b : ∀ x, k =ᶠ[𝓝 (tx t x)] 0 → g x = 0) : Safe U g := by
  have c : Continuous (@sp 3) :=
    continuous_iff_continuousAt.mpr fun y => (track_sp y 0).smooth.continuousAt
  refine ⟨o,a,_,e.compact.image c,Set.image_subset_iff.mpr (fun _ h => (e.sub h).2),
    fun x _ hx => b _ (notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hx ⟨_,h,sp_tx _ _⟩))⟩
end

namespace Scene

structure Venue (s : Scene) (U : Set X3) (I : Set ℝ) (f H : X4 → M4)
    (u : Script) : Prop where
  spatial : IsOpen U
  temporal : IsOpen I
  here : ∀ y ∈ box U I, s.OpenAt y
  script : ∀ y ∈ box U I, Actor u y
  source : ∀ y ∈ box U I, TestG f y
  eq : ∀ y ∈ box U I, s.change u y = H y

namespace Venue

variable {f H : X4 → M4} {u : Script} {y : X4}
  (h : s.Venue U I f H u)
include h

theorem op : IsOpen (box U I) := open_box h.spatial h.temporal

theorem stage {t} (ht : t ∈ I) : s.Stage U f u t :=
  ⟨h.spatial,fun _ hx => h.here _ ((tx_box ..).mpr ⟨ht,hx⟩),
    fun _ hx => h.source _ ((tx_box ..).mpr ⟨ht,hx⟩),
    fun _ hx => h.script _ ((tx_box ..).mpr ⟨ht,hx⟩)⟩

theorem near (hy : y ∈ box U I) : s.change u =ᶠ[𝓝 y] H :=
  (h.op.eventually_mem hy).mono fun _ => h.eq _

theorem test (hy : y ∈ box U I) : TestG H y := by
  have t := (h.here y hy).test_change (h.script y hy)
  refine ⟨t.smooth.congr (h.near hy), ?_⟩
  filter_upwards [h.near hy,t.sym] with z e g
  exact e ▸ g

theorem safe_bad (e : Exam U I k) : Safe (box U I) (s.bad f H (halve k)) :=
  (e.safe h.op).through
    (fun y hy _ => by
      have c := (h.here y hy).goodG.spot
      have l := Cal.niceM_real.mp (c.nice_linDensity s.Λ c.nice_vol
        (Cal.niceM_real.mpr (h.test hy).smooth))
      have a := (e.test y).smooth
      have b := (h.source y hy).smooth
      unfold bad lin; bill_track)
    (fun _ _ g => by simp [bad,halve,g.self_of_nhds,EE.pair])

theorem calculate (e : Exam U I k) :
    (∫ y, EE.pair (EE.Spot.linDensity s.Λ (EE.Spot.vol s.g) s.g H y - f y) (k y)) =
    2 * book (box U I) (s.bad f H (halve k)) := by
  rw [book_cut,book_full (h.safe_bad e).ig, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp
  by_cases hy : y ∈ box U I
  · rw [Set.indicator_of_mem hy]
    have g := h.test hy
    have a := (h.here y hy).goodG
    have b : EE.Spot.IsSymmAt H y := ⟨Cal.niceM_real.mpr g.smooth,g.sym⟩
    have d : EE.Spot.IsSymmAt s.g y := ⟨Cal.niceM_real.mpr a.smooth,a.sym⟩
    have c := d.linDensity_isSymm s.Λ (EE.Spot.vol s.g) b
    bill_entries [bad,lin,EE.pair,halve]
    tensor_ring! [c.apply,(h.source y hy).sym.self_of_nhds.apply]
  · rw [Set.indicator_of_notMem hy,(notMem_tsupport_iff_eventuallyEq.mp
      (fun g => hy (e.sub g))).self_of_nhds]
    simp [EE.pair]

theorem safe_late (e : Exam U I k) : Safe (box U I) (s.late u (s.encode (halve k))) :=
  (e.safe h.op).through
    (fun y hy _ => ((h.here y hy).track_late (h.script y hy)
      ((h.here y hy).encode_actor (e.test y))).smooth)
    (fun _ _ g => by
      rw [late,s.slot_blank (encode_halt s g)]
      simp [omega,seat,mom,EE.pair])

omit h in
theorem late_zero {p : X4 → ℝ} (g : Safe (box U I) p) :
    book I (fun t => book U (fun x => tick p (tx t x))) = 0 := by
  have j : Safe (box U I) (tick p) :=
    g.through (fun _ _ _ => by unfold tick; bill_track)
      (fun _ _ a => by unfold tick; rw [a.fderiv_eq]; simp)
  rw [← j.split]; exact g.step_book _

theorem pipe_zero (e : Exam U I k) {t} (ht : t ∈ I) :
    book U (div3 (s.pipe u (s.encode (halve k)) t)) = 0 := by
  have a := h.stage ht
  exact Safe.div_book (e.slice_safe h.spatial
    (fun x hx => smooth_current _ (a.here x hx).regular
      ((a.here x hx).ideal_smooth (a.act x hx))
      ((a.here x hx).smoothV ((a.here x hx).encode_actor (e.test _)).smooth))
    (fun _ g => current_zero (.inr (s.vary_zero (encode_halt s g).self_of_nhds))))

theorem receipt (e : Exam U I k) :
    (∫ y, EE.pair (EE.Spot.linDensity s.Λ (EE.Spot.vol s.g) s.g H y - f y) (k y)) =
    2 * book I (fun t =>
      s.obligation U f u (s.encode (halve k)) t -
      book U (fun x => s.curve u (s.encode (halve k)) (tx t x))) := by
  rw [h.calculate e,(h.safe_bad e).split]
  congr 1
  conv_lhs => rw [← add_zero (book _ _), ← late_zero (h.safe_late e),book_add]
  refine book_eq fun t ht => ?_
  conv_lhs => rw [← add_zero (_ + _), ← h.pipe_zero e ht]
  unfold obligation
  book_in
  refine book_eq fun x hx => ?_
  have z := (tx_box ..).mpr ⟨ht,hx⟩
  rw [(h.here _ z).encode_debt (h.script _ z) (e.test _) _ (h.near z)]
  tensor_ring

end Venue
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
