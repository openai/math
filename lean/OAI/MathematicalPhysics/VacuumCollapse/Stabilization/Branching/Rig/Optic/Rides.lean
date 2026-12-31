module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticCarton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Corr
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

open scoped Names

open_stabilization_methods

/-!
# Rides

Corrected ray trips and the use of the comparison engine.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Rig.Zoom SmoothBranching.Billing Branching.Ultra SmoothBranching.Ultra Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open ContinuousLinearMap
open SmoothBranching.Geometry.Kernel

local notation "X" => V 4
local notation "P" => V 3

/-- A valid fiber with a small displacement. -/
structure Seat (c : Hy Corr) (x : Hy X) : Prop where
  reg (k : ℕ) : Ev (c.Regular k x)
  bwd {p : Hy P} : Solid p → ‖c.bwd x p - p‖ ≺[mac] 1

variable {β : Budget} {A : Hy ℝ} {x : Hy X} {c : Hy Corr} {p : Hy P}
  {cap s t u : Hy ℝ} {e f : Hy Phase}

/-- Control on the displacement. -/
def Slip (β : Budget) (A : Hy ℝ) (c : Hy Corr) (x : Hy X) :=
  ∀ ⦃p : Hy P⦄, Solid p → ‖c.bwd x p - p‖ ≲[β] A

namespace Seat

lemma fiber (h : Seat c x) : Ev (c.Fiber x) := (h.reg 0).mono (·.fiber)

lemma bwd_solid (h : Seat c x) (hp : Solid p) : Solid (c.bwd x p) :=
  hp.perturb (h.bwd hp)

lemma reg_one (h : Seat c x) : Ev (c.Regular 1 x) := h.reg 1

lemma symm (h : Seat c x) : Seat c.symm x := by
  refine ⟨fun k => (h.reg k).mono (·.symm), ?_⟩
  intro p hp
  let q : Hy P := c.fwd x p
  have hq : Ev (q ≠ 0) := filter_all _ => (¡h.fiber).ne ¡hp.nz
  have hb := h.bwd_solid (Solid.direction hq)
  have he : Ev (‖c.bwd x (dir q)‖ = |(rad q)⁻¹| * ‖p‖) := by
    filter_upwards [h.fiber] with i h
    rw [dir,h.bwd_smul (inv_nonneg.mpr (rad_nonneg _)),h.left p,norm_smul,Real.norm_eq_abs]
  have hq' : Solid q := .of_radius (by ugrow [hb.size,he,hp.size])
  exact ((h.bwd hq').vleft (h.fiber.mono fun h => (h.left p).symm)).vsymm

lemma fwd (h : Seat c x) (hp : Solid p) : ‖c.fwd x p - p‖ ≺[mac] 1 := h.symm.bwd hp

lemma dress (h : Seat c (tx s e.1)) (hp : Solid e.2) :
    ‖c.dress s e - e‖ ≺[mac] 1 :=
  .vpair (by simp [Corr.dress]; ugrow []) (h.fwd hp)

lemma congr {y : Hy X} (h : Seat c x) (he : Ev (x = y)) : Seat c y :=
  ⟨fun k => filter_all _ => ¡he ▸ ¡(h.reg k),
    fun hp => (h.bwd hp).vleft (filter_all _ => by rw [¡he])⟩

end Seat

lemma Slip.fwd (h : Slip β A c x) (hs : Seat c x) (hp : Solid p) :
    ‖c.fwd x p - p‖ ≲[β] A :=
  ((h (hs.symm.bwd_solid hp)).vleft (hs.fiber.mono fun h => (h.left p).symm)).vsymm

lemma Slip.dress (h : Slip β A c (tx s e.1)) (hs : Seat c (tx s e.1)) (hp : Solid e.2) :
    ‖c.dress s e - e‖ ≲[β] A :=
  .vpair (by simp [Corr.dress]; ugrow []) (h.fwd hs hp)

lemma Slip.undress (h : Slip β A c (tx s e.1)) (hp : Solid e.2) :
    ‖c.undress s e - e‖ ≲[β] A :=
  .vpair (by simp [Corr.undress,Corr.dress]; ugrow []) (h hp)

def cRun (proj : Bool) (g : Met) (c : Corr) : Stream :=
  fun s e t => reset proj (cRay g c s e t)

/-- A corrected trip. `e` initial corrected state, `f` initial raw. -/
structure Ride (cap : Hy ℝ) (g : Hy Met) (c : Hy Corr) (s : Hy ℝ)
    (e f : Hy Phase) (t : Hy ℝ) extends Trip cap g s f t where
  start : Ev (c.undress s e = f)
  seated {u : Hy ℝ} : Stop s t u → Seat c (event g s f u)

variable {g : Hy Met}

lemma Trip.ride (h : Trip cap g s f t)
    (hs : ∀ u : Hy ℝ, Stop s t u → Seat c (event g s f u)) :
    Ride cap g c s (c.dress s f) f t := by
  have h₀ : Seat c (tx s f.1) := by simpa using hs _ stop_left
  exact ⟨h,h₀.fiber.mono (·.undress_dress),hs _⟩

namespace Ride
open SmoothBranching.Rig.Optic.Extensions

variable (h : Ride cap g c s e f t)
include h

lemma sub (hu : Stop s t u) : Ride cap g c s e f u :=
  ⟨h.toTrip.sub hu,h.start,fun hv => h.seated (stop_part stop_left hu hv)⟩

lemma undress : Ev (ray g s (c.undress s e) t = ray g s f t) :=
  h.start.mono fun h => by rw [h]

lemma dress : Ev (cRay g c s e t = c.dress t (ray g s f t)) :=
  h.undress.mono fun h => by rw [cRay,h]

lemma place (proj : Bool) :
    Ev (tx t (cRun proj g c s e t).1 = event g s f t) :=
  h.dress.mono fun h => by rw [cRun,h,reset_fst]; rfl

lemma clives : Ev (CLives g c s e t) := by
  have hreg : Ev (∀ u ∈ uIcc s t, c.Regular 1 (event g s f u)) :=
    around (fun u hu => (h.seated hu).reg_one)
  filter_upwards [h.start,h.lives,hreg] with i he hl hr
  rw [CLives,he]
  exact ⟨hl,hr⟩

lemma self : Ev (cRay g c s e s = e) :=
  h.clives.mono (·.self_eq)

lemma seat (proj : Bool) : Seat c (tx t (cRun proj g c s e t).1) :=
  (h.seated stop_right).congr ((h.place proj).mono Eq.symm)

lemma near : ‖cRay g c s e t - ray g s f t‖ ≺[mac] 1 :=
  ((h.seated stop_right).dress h.terminal.solid).vleft h.dress

lemma slip (hs : Slip β A c (event g s f t)) :
    ‖cRay g c s e t - ray g s f t‖ ≲[β] A :=
  (hs.dress (h.seated stop_right) h.terminal.solid).vleft h.dress

lemma mark : Mark cap t (cRay g c s e t) :=
  h.terminal.perturb h.near

lemma corrected (proj : Bool) : Mark cap t (cRun proj g c s e t) := h.mark.reset proj

lemma origin : Seat c (tx s e.1) :=
  ((h.sub stop_left).seat false).congr (h.self.mono fun h => congrArg (fun z => tx s z.1) h)

lemma reg_start (k : ℕ) : Ev (c.Regular k (tx s e.1)) := h.origin.reg k
lemma reg_finish (k : ℕ) : Ev (c.Regular k (tx t (cRay g c s e t).1)) :=
  (h.seat false).reg k

lemma cRay_cd (hg : Arena cap g) (k : ℕ) :
    Ev (ContDiffAt ℝ k (inputs (cRay g c)) (s,e,t)) := by
  filter_upwards [h.clives,h.start,h.along_cd hg (k+1+1),h.reg_start (k+1),h.reg_finish (k+1)]
    with i hl he ha hs ht
  apply ContDiffAt.of_le _ (show (k : WithTop ℕ∞) ≤ ↑(k+1 : ℕ) from by simp)
  refine hl.cd (by simp) (by simp) ?_ hs ht
  rw [he]
  simpa using ha

lemma corrected_cd (hg : Arena cap g) (proj : Bool) (k : ℕ) :
    Ev (ContDiffAt ℝ k (inputs (cRun proj g c)) (s,e,t)) :=
  filter_all _ => (¡(h.cRay_cd hg k)).opticThen (reset_cd _ (¡h.clives).ne)

lemma field_cd (hg : Arena cap g) (proj : Bool) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Function.uncurry (cDrift proj g c)) (t,cRun proj g c s e t)) := by
  have hm := h.corrected proj
  filter_upwards [hm.domain hg,(hg hm.stage).cd (k+1),(h.seat proj).reg (k+1)]
    with i hd hc hr
  rw [Nat.cast_add, Nat.cast_one] at hc hr
  have hb := cd_cField hd hc hr
  cases proj
  · exact hb
  · exact cd_pcField hd.2 hb

lemma routes (hg : Arena cap g) (proj : Bool) :
    Routes s t (cDrift proj g c) (fun u y => cRun proj g c s y u) e := by
  refine ⟨fun hu => (h.sub hu).field_cd hg proj, ?_, ?_⟩
  · intro u hu k
    exact ((h.sub hu).corrected_cd hg proj k).mono fun h =>
      h.comp (u,e) (f := fun p => (s,p.2,p.1))
        (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
  · intro u hu
    exact (h.sub hu).clives.mono fun h =>
      h.eventually_end_phase.mono fun _ h => by
        cases proj
        · exact h.deriv
        · exact h.pc_deriv

lemma law (proj : Bool) :
    Ev (Law (cRun proj g c) s e t (cField g c (s,e))
      (cDrift proj g c t (cRun proj g c s e t))) := by
  cases proj
  · exact h.clives.mono (·.fderiv_cRay)
  · exact h.clives.mono (·.fderiv_pcRay)

/-- Input germs for oscillation comparisons. -/
lemma germ (proj : Bool) :
    Ev ((fun y => cRun proj g c s y s) =ᶠ[𝓝 e] reset proj) := by
  filter_upwards [h.clives] with i hi
  exact hi.eventually_phase.mono fun y hy => congrArg (reset proj) hy.self_eq

omit h in
lemma run_self (proj : Bool) (g : Met) (s : ℝ) (e : Phase) :
    run proj g s e s = reset proj e := by rw [run,ray_self]

variable {g₀ : Hy Met} {e₀ : Hy Phase} {W : Hy (ℝ → ℝ)}

/-- Weighted C⁰ comparison, given coarse closeness in raw coordinates. -/
lemma compare (hb : mac ≤ β) (hg : Arena cap g) (hg₀ : Station cap g₀)
    (h₀ : Trip cap g₀ s e₀ t)
    (close : ∀ u : Hy ℝ, Stop s t u → ‖ray g s f u - ray g₀ s e₀ u‖ ≺[mac] 1)
    (hw : Weight s t W)
    (hi : price (W s) (e-e₀) ≲[β] A)
    (error : Settles β A s t (fun u => price (W u)
      (cDrift false g c u (cRay g c s e u) - drift false g₀ u (cRay g c s e u)))) :
    price (W t) (cRay g c s e t - ray g₀ s e₀ t) ≲[β] A := by
  refine Route.compare hb hw (h.routes hg false).route (h₀.routes hg₀.arena false).route ?_ ?_ error
    stop_right
  · intro u hu
    exact hg₀.bridge (h₀.mark hu) ((h.sub hu).near.vtrans (close u hu)) false
  · refine (Budget.Bound.of_ev_eq ?_).trans hi
    exact h.self.mono fun he => by
      change price _ (cRay g c s e s - ray g₀ s e₀ s) = _
      rw [he,ray_self]

lemma unweighted (hb : mac ≤ β) (hg : Arena cap g) (hg₀ : Station cap g₀)
    (h₀ : Trip cap g₀ s e₀ t)
    (close : ∀ u : Hy ℝ, Stop s t u → ‖ray g s f u - ray g₀ s e₀ u‖ ≺[mac] 1)
    (hi : ‖e-e₀‖ ≲[β] A)
    (error : Settles β A s t (fun u => price 1
      (cDrift false g c u (cRay g c s e u) - drift false g₀ u (cRay g c s e u)))) :
    ‖cRay g c s e t - ray g₀ s e₀ t‖ ≲[β] A :=
  price_one.mp (h.compare hb hg hg₀ h₀ close (Weight.one h.length) (price_one.mpr hi) error)

omit h in
lemma reset_comparison (hb : mac ≤ β) (hm : Mark cap t e₀) (hd : A ≺[β] 1)
    (h : ‖e-e₀‖ ≲[β] A) (proj : Bool) :
    ‖reset proj e - reset proj e₀‖ ≲[β] A :=
  ((hm.resetLip (by ugrow [h,hb,hd]) proj).mono hb).trans h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : Hy E}
  {p p₀ : Hy (E → Phase)} {R δ : Hy ℝ} {k : ℕ} {proj : Bool}

abbrev toll (proj : Bool) (k : ℕ) (R : ℝ) (W : ℝ → ℝ) (g g₀ : Met) (c : Corr)
    (s : ℝ) (e : Phase) :=
  tariff k R W (cDrift proj g c - drift proj g₀) (cRun proj g c s e)

omit h in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Settles.congr {f g : Hy (ℝ → ℝ)} (h : Settles β A s t f)
    (he : Ev (g = f)) : Settles β A s t g :=
  fun hg => ⟨hg,(Budget.Bound.of_ev_eq (he.mono fun he => congrArg (charge s t) he)).trans
    (h (filter_all _ => Eq.mp (congrArg (Rate s t) ¡he) ¡hg)).bound⟩

lemma oscillation (hb : mac ≤ β) (hg : Arena cap g) (hg₀ : Station cap g₀)
    (h₀ : Trip cap g₀ s e₀ t)
    (hw : Weight s t W)
    (hscale : ∀ u : Hy ℝ, Stop s t u → R ≲[β] W u)
    (pos : Ev (0 < R ∧ 0 < δ)) (hd : δ ≺[β] 1)
    (close : ∀ u : Hy ℝ, Stop s t u → ‖cRay g c s e u - ray g₀ s e₀ u‖ ≲[β] δ)
    (error : Settles β (R*δ) s t (toll proj k R W g g₀ c s e))
    (hp : ∀ k : ℕ, Ev (ContDiffAt ℝ k p y)) (he : Ev (p y = e))
    (hp₀ : ∀ k : ℕ, Ev (ContDiffAt ℝ k p₀ y)) (he₀ : Ev (p₀ y = e₀))
    (hi : OJet mac k 1 (fun z => reset proj (p₀ z)) y)
    (hi' : Fee β k R (W s) (fun z => reset proj (p₀ z)) y)
    (init : Fee β k (R*δ) (W s) (fun z => reset proj (p z) - reset proj (p₀ z)) y) :
    Fee β k (R*δ) (W t)
      (fun z => cRun proj g c s (p z) t - run proj g₀ s (p₀ z) t) y := by
  have near (u : Hy ℝ) (hu : Stop s t u) :
      ‖cRun proj g c s (p y) u - run proj g₀ s (p₀ y) u‖ ≲[β] δ :=
    ((reset_comparison hb (h₀.mark hu) hd (close u hu) proj).vleft
      (filter_all _ => by rw [¡he]; rfl)).vright (filter_all _ => by rw [¡he₀]; rfl)
  refine Routes.compare hb hw pos hd hscale ((h.routes hg proj).plot hp he)
    ((h₀.routes hg₀.arena proj).plot hp₀ he₀) ?_ near ?_ ?_ ?_ ?_ stop_right
  · intro u hu
    refine hg₀.bridge ((h₀.mark hu).reset proj |>.perturb ?_) (by ugrow [near u hu,hd,hb]) proj
    have : Ev (‖run proj g₀ s (p₀ y) u - run proj g₀ s e₀ u‖ = 0) :=
      filter_all _ => by rw [¡he₀,sub_self,norm_zero]
    change ‖run proj g₀ s (p₀ y) u - run proj g₀ s e₀ u‖ ≺[mac] 1
    ugrow [this]
  · simpa only [run_self] using hi
  · simpa only [run_self] using hi'
  · refine init.congr ?_
    filter_upwards [he,h.germ proj,hp 0] with i he hc hp
    rw [← he] at hc
    exact (hp.continuousAt.tendsto.eventually hc).mono fun z hz =>
      congrArg₂ (·-·) hz (run_self ..)
  · refine error.congr ?_
    exact he.mono fun he => by rw [he]

end Ride

/-! ## Through an implicit variable -/

section

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace D] [CompleteSpace F]
  {p : Hy (D → F)} {m : Hy (D → E)} {f : Hy (E → F)} {y : Hy D}

/-- Pull back an oscillation bound through a regular germ. -/
lemma AllOsc.lift
    (hp : AllOsc β A p y) (hf : AllOsc β A f (m y))
    (hu : UnitOn β (A⁻¹ • fderiv ℝ f (m y)))
    (hm : Ev (ContinuousAt m y)) (he : Ev (∀ᶠ z in 𝓝 y, f (m z) = p z)) :
    AllOsc β 1 m y := by
  let R : Hy (D × E → F) := fun z => A⁻¹ • (f z.2 - p z.1)
  have hfr : AllOsc β A (fun z => f z.2) (y,m y) :=
    (AllOsc.of_clm (L := .snd ℝ D E) (.const _)).thenOsc hf
  have hpr : AllOsc β A (fun z => p z.1) (y,m y) :=
    (AllOsc.of_clm (L := .fst ℝ D E) (.const _)).thenOsc hp
  have hr : Ev (∀ᶠ z in 𝓝 y, R (z,m z) = 0) :=
    he.mono fun h => h.mono fun z hz => by dsimp [R]; rw [hz,sub_self,smul_zero]
  have hz : Ev (‖R (y,m y)‖ = 0) := hr.mono fun h => norm_eq_zero.mpr h.self_of_nhds
  have jr : AllJetAt β 1 R (y,m y) := (((hfr.sub hpr).const_smul
    (c := A⁻¹) (.refl _)).mono (by ugrow [])).jet (show ‖R (y,m y)‖ ≲[β] 1 by ugrow [hz])
  have hd : UnitOn β (fderiv ℝ R (y,m y) ∘L .inr ℝ D E) := by
    refine hu.congr ?_
    filter_upwards [(jr 1).cd,(hf 1).cd] with i hr hf
    ext v
    rw [comp_apply,inr_apply,prod_right (hr.differentiableAt (by simp))]
    dsimp [R]
    rw [fderiv_fun_const_smul
      ((hf.differentiableAt (by simp)).sub_const _),fderiv_sub_const]
  intro k
  exact (OJet.of_center ((jr (k+1)).implicit (by omega) hd hm hr)).of_le (by omega)

lemma AllOsc.lift_scaled
    (hp : AllOsc β A p y) (hf : AllOsc β A (probe A f (m y)) 0) (ha : Ev (A ≠ 0))
    (hu : UnitOn β (fderiv ℝ f (m y)))
    (hm : Ev (ContinuousAt m y)) (he : Ev (∀ᶠ z in 𝓝 y, f (m z) = p z)) :
    AllOsc β A m y := by
  let n : Hy (D → E) := fun z => A⁻¹ • (m z - m y)
  have hn : Ev (n y = 0) := .of_forall (by simp [n])
  have eqn : Ev (∀ z, m y + A • n z = m z) :=
    ha.mono fun ha z => by dsimp [n]; rw [smul_inv_smul₀ ha,add_sub_cancel]
  have ho : AllOsc β 1 n y := by
    refine hp.lift (hf.congr_point (hn.mono Eq.symm)) (hu.congr ?_) ?_ ?_
    · filter_upwards [ha,hn] with i ha hn
      rw [hn, probe_fder,Pi.smul_apply,probe_zero,inv_smul_smul₀ ha]
    · exact hm.mono fun h => continuousAt_const.smul (h.sub continuousAt_const)
    · exact filter_all _ => (¡he).mono fun z hz => by rw [probe,¡eqn,hz]
  exact ((AllOsc.const (m y)).add ((ho.const_smul (.refl A)).mono (by simp; ugrow []))).congr
    (eqn.mono fun h => Eventually.of_forall fun z => (h z).symm)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
