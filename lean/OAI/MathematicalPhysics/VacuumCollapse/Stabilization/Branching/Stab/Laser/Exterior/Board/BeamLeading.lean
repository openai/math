module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamEnamel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamFilm
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# The term carrying a signal

Basic properties such as support and periodicity (of the TT part before
lifting), and formulas on sleeves.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {θ : Turf} {B : Board θ} {i : Fin B.count} {s : Half} {k : ℤ}
variable {x y : Sp} {w : ℝ} {l : Ray.Label}

lemma leading_apply (J P) (x t) :
    B.leading J P (x, t) = J (x 0) *ᵥ B.chimeIn P (x, t) := rfl

namespace Globe

variable (G : B.Globe) (P : B.Signal) (J : ℝ → Mat 10 2)
include G

lemma chimeIn_back (he : B.fleet.Echo i k .back l x) (t) :
    B.chimeIn P (x, t) =
      B.lamp x • (B.tag.r.msg (x 0 - k * B.P) *ᵥ P i (l, t)) := by
  have h : ∃ q, B.Address x q := ⟨(i, k, l), he⟩
  obtain ⟨hi, hk, -, hl⟩ := G.fleet_core.unique (h.choose_spec) he
  simp only [chimeIn, dite_eq_left h, hi, hk, hl]

lemma chimeIn_out (he : B.fleet.Echo i k .out l x) (t) :
    B.chimeIn P (x, t) = 0 := by
  unfold chimeIn
  rw [dite_eq_right]
  rintro ⟨_, h⟩
  cases (G.fleet_core.unique he h).2.2.1

omit G in
lemma chimeIn_bare (hx : x ∉ B.fleet.lanes) (t) :
    B.chimeIn P (x, t) = 0 := by
  unfold chimeIn
  rw [dite_eq_right]
  rintro ⟨⟨i,k,l⟩, h⟩
  exact hx ⟨i, k, .back, l, h⟩

lemma chimeIn_map_back (hy : y ∈ B.sleeve i .back w) (t) :
    B.chimeIn P (B.fleet.map i y, t) =
      B.lamp (B.fleet.map i y) • (B.tag.r.msg (y 0) *ᵥ P i (Label.unpack y, t)) := by
  simpa [deploy_zero] using G.chimeIn_back P (deploy_echo hy 0) t

lemma chimeIn_map_out (hy : y ∈ B.sleeve i .out w) (t) :
    B.chimeIn P (B.fleet.map i y, t) = 0 := by
  simpa [deploy_zero] using G.chimeIn_out P (deploy_echo hy 0) t

lemma chimeIn_per (x : Sp) (t) :
    B.chimeIn P (x + tx B.P 0, t) = B.chimeIn P (x, t) := by
  rw [← G.step_one]
  by_cases hx : x ∈ B.fleet.lanes
  · obtain ⟨i, k, s, l, he⟩ := hx
    cases s with
    | out => rw [G.chimeIn_out P (he.add 1), G.chimeIn_out P he]
    | back =>
      rw [G.chimeIn_back P (he.add 1), G.chimeIn_back P he,
        G.step_one, G.lamp_per, Pi.add_apply]
      congr 3
      push_cast
      change x 0 + B.P - _ = _
      ring
  have hx' : x + B.fleet.step 1 ∉ B.fleet.lanes := by
    intro h; apply hx
    simpa using B.fleet.add_mem_lanes h (-1)
  rw [chimeIn_bare P hx, chimeIn_bare P hx']

lemma leading_per (hp : Function.Periodic J B.P) (x : Sp) (t) :
    B.leading J P (x + tx B.P 0, t) = B.leading J P (x, t) := by
  rw [leading_apply, leading_apply, G.chimeIn_per, Pi.add_apply]
  exact congrArg (· *ᵥ _) (hp (x 0))

lemma chimeIn_support (hs : ∀ i l, w ≤ B.fleet.size l → ∀ t, P i (l, t) = 0)
    (hx : x ∈ B.E) (hn : x ∉ B.rays w) (t) :
    B.chimeIn P (x, t) = 0 := by
  by_cases hl : x ∈ B.fleet.lanes
  · obtain ⟨i, k, s, l, he⟩ := hl
    cases s with
    | out => exact G.chimeIn_out P he t
    | back =>
      have hw : w ≤ B.fleet.size (B.fleet.label x) :=
        not_lt.mp fun h => hn ⟨hx, he.lanes, h⟩
      rw [G.fleet_core.echo_label he] at hw
      rw [G.chimeIn_back P he t, hs _ _ hw t, Matrix.mulVec_zero, smul_zero]
  exact chimeIn_bare P hl t

variable {a : AmpRaw B.count}

lemma leading_zero (h : B.Duty w a) (hx : x ∈ B.E) (hn : x ∉ B.rays w) (t) :
    B.leading J a.2 (x, t) = 0 := by
  rw [leading_apply, G.chimeIn_support _ h.signal hx hn t, Matrix.mulVec_zero]

lemma carrierFilm_zero (l : Lilt θ) (h : B.Duty w a)
    (hx : x ∈ B.E) (hn : x ∉ B.rays w) (t) :
    B.carrierFilm l a (x, t) = 0 := by
  rw [carrierFilm_apply, Pi.add_apply, h.field hx hn, G.leading_zero _ h hx hn, add_zero]

end Globe

lemma chime_map {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →ₗ[ℝ] G) {f : ℝ → F} (h : Chime f) :
    Chime (fun t => L (f t)) := by
  let L' := L.toContinuousLinearMap
  refine ⟨fun t => congrArg L (h.per t), L'.continuous.comp h.continuous,
    (circleMean_clm L' h.continuous).trans ?_⟩
  rw [h.mean, map_zero]

namespace AmpRule

variable {a : AmpRaw B.count} {silent : Bool} {z : ℂ}

lemma chime_leading (h : B.AmpRule silent z a) (J) (x) :
    Chime (fun t => B.leading J a.2 (x, t)) := by
  refine chime_map (Matrix.mulVecLin (J (x 0))) (f := fun t => B.chimeIn a.2 (x, t)) ?_
  by_cases e : ∃ q, B.Address x q
  · simp only [chimeIn, dite_eq_left e]
    exact Chime.stable.smul _ (chime_map
      (Matrix.mulVecLin (B.tag.r.msg (x 0 - e.choose.2.1 * B.P))) (h.signal ..))
  · simp only [chimeIn, dite_eq_right e]
    exact Chime.stable.zero

lemma chime_carrierFilm (h : B.AmpRule silent z a) (l x) :
    Chime (fun t => B.carrierFilm l a (x, t)) :=
  Chime.stable.add (h.field x) (h.chime_leading _ x)

end AmpRule

namespace Globe

variable (G : B.Globe) {z : ℂ} {l : Lilt θ}
include G

lemma carrierFilm_repeats {a : Duo (AmpRaw B.count)} {silent : Bool}
    (hp : Function.Periodic (B.stem l).J B.P)
    (ha : ∀ j, B.AmpRule silent z (a j))
    (he : Repeats z (tx B.P 0, 0) (padded B.E) (fun j => (a j).1)) :
    Repeats z (tx B.P 0, 0) (padded B.E) (fun j => B.carrierFilm l (a j)) := by
  rintro ⟨x, t⟩ hx
  refine (he (x,t) hx).add ?_
  by_cases hz : z = 1
  · subst z
    rw [Prod.mk_add_mk, add_zero]
    exact turns_one.mpr fun j => G.leading_per _ _ hp x t
  · simp only [LinearMap.comp_apply, LinearMap.snd_apply,
      fun j => (ha j).silent' (.inr hz), map_zero]
    exact Turns.zero

lemma leading_repeats (P : B.Signal) {J : Duo (ℝ → Mat 10 2)}
    (hp : Repeats z B.P univ J) :
    Repeats z (tx B.P 0, 0) (padded B.E) (fun j => B.leading (J j) P) := by
  rintro ⟨x, t⟩ hx j
  dsimp only
  rw [Prod.mk_add_mk, add_zero, leading_apply, G.chimeIn_per, Pi.add_apply]
  change J j (x 0 + B.P) *ᵥ _ = _
  rw [show J j (x 0 + B.P) = _ from hp (x 0) trivial j]
  simp only [zMix_def, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rfl
end Globe

/-! ## Grade -/

attribute [local irreducible] AllJetAt

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : Hy X}
  {β : Budget} {a b : Hy ℝ}

def clmBil {E F H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] H) : E →L[ℝ] F →L[ℝ] H :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

/-- Multiplying a matrix and a column. -/
lemma jet_mulVec {n m : ℕ} {f : Hy (X → Mat n m)} {g : Hy (X → V m)}
    (hf : AllJetAt β a f x) (hg : AllJetAt β b g x) :
    AllJetAt β (a*b) (fun v => f v *ᵥ g v) x :=
  hf.bilinear (clmBil (Matrix.mulVecBilin (m := Fin n) (n := Fin m) (A := ℝ) ℝ ℝ)) hg

lemma jet_matrix_mul {n : ℕ} {f g : Hy (X → Mat n n)}
    (hf : AllJetAt β a f x) (hg : AllJetAt β b g x) :
    AllJetAt β (a*b) (fun v => f v * g v) x :=
  hf.bilinear (clmBil (LinearMap.mul ℝ (Mat n n))) hg
end

variable {β : Budget}
open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame SmoothBranching.Frame.Rates Branching.Frame.Rates

lemma msg_jet (r : Rates) (hr : 0 < r.κ) (t : Hy ℝ) :
    AllJetAt β ((r.d 0 t)^r.m) r.msg t := by
  have e : r.κ * r.m = r.drift := by
    simp only [m,s,mean,Rates.α,drift,add_sub_cancel_right]
    field_simp
  have a : AllJetAt β ((r.d 0 t)^r.m) (fun _ => r.msg t) t := by
    refine .const (β.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)))
    intro
    rw [d_eq, sub_zero, ← Real.exp_mul, mul_assoc, e, mul_comm]
    exact r.norm_msg_le t
  have b : AllJetAt β 1 r.msg 0 :=
    .of_near ((Rates.contDiff_msg.comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt) (.const 0)
  have c : JetRoute (fun v => v - t) t 0 :=
    (JetRoute.id.plus (-t)).target (.of_forall (add_neg_cancel _))
  have g := jet_matrix_mul (c.pull b) a
  simpa only [Function.comp_apply, ← msg_add, sub_add_cancel, one_mul] using g

lemma route_time (y : Hy Sp) : JetRoute (fun x : Sp => x 0) y (y 0) :=
  JetRoute.clm (ContinuousLinearMap.proj (φ := fun _ : Fin 4 => ℝ) 0)

namespace Globe

variable (G : B.Globe)
include G

lemma lamp_sleeve {y : Hy Sp} (hy : Ev (y ∈ B.sleeve i s 12)) :
    AllJetAt β 1 (B.lamp ∘ B.fleet.map i) y := by
  obtain ⟨ℓ, hl, -, -, h⟩ := G.sleeve_lens (by norm_num) hy
  exact h.pull ((G.route_cam hl).pull (G.lamp_jet ..))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {A : Hy ℝ} {z : Hy ℂ}
  {silent : Bool} {f : Hy (X → Duo (AmpRaw B.count))}

lemma chime_sound (ho : IsOpen U)
    (h : B.AmpBounds β A z U silent f) (j) :
    B.SoundA β A 1 U B.tag.r.m
      (fun p => B.chimeIn (f p j).2) := by
  refine G.soundA_of_heard (f := fun _ p => B.chimeIn (f p j).2)
    ho (by norm_num) (.of_forall one_ne_zero) ?_ ?_ (show (1:ℝ) < 12 by norm_num) true ?_
  · refine .of_forall ?_
    rintro _ p _ ⟨x,t⟩ _
    exact turns_one.mpr (fun _ => by simp only [Prod.mk_add_mk, add_zero, G.chimeIn_per])
  · intro _ p hp i s y hy t
    have near : Ev (∀ᶠ q : X × Pad in 𝓝 (p,y,t), q.2.1 ∈ B.sleeve i s 12) :=
      hy.mono fun hy => (continuous_snd.fst.tendsto (p,y,t)).eventually
        (G.isOpen_sleeve.eventually_mem hy)
    cases s with
    | out =>
      exact AllJetAt.zero.congr (near.mono fun n =>
        n.mono fun _ hy => G.chimeIn_map_out _ hy _)
    | back =>
      have yR : JetRoute (fun q : X × Pad => q.2.1) (p,y,t) y :=
        JetRoute.snd.trans JetRoute.fst
      have tR : JetRoute (fun q : X × Pad => q.2.1 0) (p,y,t) (y 0) :=
        yR.trans (route_time y)
      have lamp := yR.pull (G.lamp_sleeve (β := β) hy)
      have msg := tR.pull (msg_jet (β := β) B.tag.r G.κ_pos _)
      have signal := (((route_unpack y).withRight t).withLeft p).pull
        (h.signal j i hp _)
      refine ((lamp.smul (jet_mulVec msg signal)).mono (.of_ev_eq ?_)).congr ?_
      · exact .of_forall (by simp only [rayFee, fee, fare_one, one_mul, rayD]; intro; rw [mul_comm])
      · exact near.mono fun n => n.mono fun _ hy => G.chimeIn_map_back _ hy _
  · exact (h.rule j).mono fun h p hp _ hx hn => G.chimeIn_support _ (h p hp).duty.signal hx hn

lemma leading_sound (ho : IsOpen U)
    (h : B.AmpBounds β A z U silent f) (j)
    {J : Hy (X → ℝ → Mat 10 2)} {z' : Hy ℂ}
    (hJ : B.Times β 1 z' U J) :
    B.SoundA β A z' U B.tag.r.m
      (fun p => B.leading (J p) (f p j).2) := by
  apply soundA_of_uses
  intro p hp ℓ hl t
  have r : JetRoute
      (fun q : X × Pad => (q.1, ℓ.cam q.2.1 0)) (p,ℓ.dot,t) (p, ℓ.x 0) :=
    ((JetRoute.fst.trans (G.route_cam hl)).trans (route_time _)).withLeft p
  have c := (G.chime_sound ho h j).uses hp hl t
  refine (jet_mulVec (r.pull (hJ p hp _)) c).mono (.of_ev_eq (.of_forall ?_))
  intro
  rw [fee, fare_one, fee]
  ring

lemma soften {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Hy (X → Pad → F)} {d d' : ℝ}
    (h : B.SoundA β A z U d g) (le : d' ≤ d) :
    B.SoundA β A z U d' g :=
  soundA_of_uses fun _ hp _ hl t => (h.uses hp hl t).mono
    (β.of_bound (.mul .rfl (.mul .rfl
      (rpow_reduce (G.r_bound hl) (hl.mono G.r_pos) le))))

lemma carrier_sound {l : Hy (X → Lilt θ)}
    (ho : IsOpen U) (hz : Ev (z ≠ 0))
    (h : B.AmpBounds β A z U silent f)
    (hJ : B.Times β 1 1 U (fun p => (B.stem (l p)).J))
    (j) :
    B.SoundA β A z U B.tag.r.m (fun p => B.carrierFilm (l p) (f p j)) := by
  apply soundA_of_uses
  intro p hp ℓ hl t
  have a := G.soften (h.sound G ho hz j)
    (show B.tag.r.m ≤ B.beamRemainder from le_add_of_nonneg_right B.beamGain_pos.le)
  simp only [carrierFilm_apply, Pi.add_apply]
  refine (a.uses hp hl t).add ?_
  by_cases he : Ev (z = 1)
  · exact ((G.leading_sound ho h j hJ).uses hp hl t).mono
      (.of_ev_eq (he.mono fun he => by rw [he]))
  refine AllJetAt.zero.congr ?_
  filter_upwards [hp,h.rule j,ev_not.mpr he] with _ hp hr he
  exact ((continuous_fst.tendsto (p,ℓ.dot,t)).eventually (ho.eventually_mem hp)).mono
    fun q hq => by simp only [(hr _ hq).silent' (.inr he), map_zero, Pi.zero_apply]

lemma dCarrier_sound {l dl : Hy (X → Lilt θ)} {g : Hy (X → AmpRaw B.count)}
    (ho : IsOpen U) (hz : Ev (z ≠ 0))
    (h : B.AmpBounds β A z U silent f)
    (hg : B.AmpBounds β A 1 U false (fun p _ => g p))
    (hJ : B.Times β 1 1 U (fun p => (B.stem (l p)).J))
    (hdJ : B.Times β 1 z U (fun p => (B.stem (l p)).dJ (B.dStem (dl p))))
    (j) :
    B.SoundA β A z U B.tag.r.m (fun p => B.dCarrierFilm (l p) (dl p) (g p) (f p j)) :=
  soundA_of_uses fun _ hp _ hl t =>
    ((G.carrier_sound ho hz h hJ j).uses hp hl t).add
      ((G.leading_sound ho hg j hdJ).uses hp hl t)

end Globe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
