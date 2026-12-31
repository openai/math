module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamLeading
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Reading the incoming radio

Raw phases have a built-in limit correction; amplitudes carry their
leading signal on the limiting label page. Thus we can read both off
on the remote tail with a decay gain.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local irreducible] AllJetAt

open scoped VacuumCollapse.Extensions.Matrix

variable {θ : Turf} {B : Board θ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Regularity of the limit data -/

section
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

variable {U : Set X}
variable {pin silent : Bool} {z : Hy ℂ} {A : Hy ℝ}

private lemma limit_low {z : ℂ} {f : X → Duo (FlashRaw B.count)}
    (h : B.WeakFlashStd pin silent z U f)
    (j p) (hp : p ∈ U) (i l) :
    ContDiffAt ℝ ∞ (fun q : X × Label => (f q.1 j).1.2 i q.2) (p,l) ∧
      ∀ t, ContDiffAt ℝ ∞ (fun q : X × Label × ℝ => (f q.1 j).2.2 i q.2) (p,l,t) := by
  obtain ⟨a,b⟩ := flash_bounds h.hi
  exact ⟨jet_cd_const (a.limit j i (.of_forall hp) l),
    fun t => jet_cd_const (b.signal j i (.of_forall hp) (l,t))⟩

lemma frequency_of_bounds {f : Hy (X → Duo (FlashRaw B.count))}
    (h : (B.weakFlash pin silent z).FamilyOk .base A U f) (b : A ≲ 1) (j) :
    B.Frequency U (fun p => (f p j).1.2) where
  cd := (weak_flash_std h).mono fun h p hp i l _ => (limit_low h j p hp i l).1
  jet _ hp i l _ :=
    (((flash_bounds h.hi).1.limit j i hp l).mono (Budget.base.of_bound b)).mono_budget (Budget.base_le _)

lemma pinned_of_bounds {f : Hy (X → Duo (FlashRaw B.count))}
    (h : (B.weakFlash true silent z).FamilyOk .base A U f) :
    Ev (∀ p ∈ U, ∀ i, (f p i).1.2 = 0) := by
  filter_upwards [eventually_all.mpr (flash_bounds h.hi).1.rule] with _ hr
  exact fun p hp i => (hr i p hp).pinned (.inl rfl)

lemma Globe.radio (G : B.Globe) {f : Hy (X → FlashRaw B.count)}
    (h : (B.weakFlash false false 1).FamilyOk .base A U (fun p _ => f p)) (b : A ≺ 1) :
    B.Radio U (fun p => B.limitsOf (f p)) (fun p => (f p).2.2) := by
  have eb : A ≲[Budget.base] 1 := Budget.base.of_bound (by ugrow [b])
  obtain ⟨a,g⟩ := flash_bounds h.hi
  have fr := frequency_of_bounds h (by ugrow [b]) false
  constructor
  · constructor
    · exact fr.cd.mono fun hc p hp i l hs =>
        contDiffAt_snd.fst.add (hc p hp i l hs)
    · intro p hp i l hl
      refine AllJetAt.add ?_ (fr.jet p hp i l hl)
      obtain ⟨u,-,nu⟩ := (B.fleet.compact_labels G.fleet_core.width_pos 5).exists_near
        (hl.mono fun h => h.le)
      exact JetRoute.snd.pull (g := Prod.fst) (.of_near contDiffAt_fst nu)
  · intro p hp i l _
    have u : AllJetAt .base A ((f p).1.2 i) l :=
      (JetRoute.const.prodMk JetRoute.id).pull (a.limit false i hp l)
    intro hn
    refine b ((hn.trans ?_).trans (Budget.bound_base.mp u.fderiv.val))
    apply Bound.of_ev_eq
    filter_upwards [all_cd u 1] with _ hc
    change ‖fderiv ℝ (Prod.fst + (f p).1.2 i) l - _‖ = _
    rw [fderiv_add differentiableAt_fst
      (hc.differentiableAt (by simp)), add_sub_cancel_left]
  · exact (weak_flash_std h).mono fun h p hp i l _ => (limit_low h false p hp i l).2
  · exact fun p hp i l _ t =>
      ((g.signal false i hp (l,t)).mono eb).mono_budget (Budget.base_le _)
  · exact (g.rule false).mono fun h p hp i l _ =>
      ⟨((h p hp).signal i l).per, ((h p hp).signal i l).mean⟩
  · exact (g.rule false).mono fun h p hp i l _ => (h p hp).duty.signal i l

end

/-! ## Past tail reading -/

open Branching.WJ SmoothBranching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {i : Fin B.count} {r : Hy Label} {x : Hy Sp}
variable (h : B.Tuning i r x)

namespace Tuning

include h

lemma sleeve :
    Ev (r.pack (x 0) ∈ B.sleeve i .back 12) ∧ Ev (B.fleet.map i (r.pack (x 0)) = x) := by
  apply ev_and.mp
  filter_upwards [h.lane, h.size, h.exterior] with _ lane s hx
  simp only [Board.sleeve, mem_ofPred, Label.unpack_pack, Label.pack_time, Fleet.map_pack, lane.eq]
  exact ⟨⟨s.trans (by norm_num), lane.toPass, hx⟩, trivial⟩

lemma lamp (G : B.Globe) : Ev (B.lamp x = 1) := by
  have t : B.rayD (r.pack (x 0)) ≺ 1 :=
    fun b => h.tiny (B.ω.poly.of_bound b)
  have hc := (G.rayD_iff_coord h.sleeve.1
    (k := 0) (x := x) (by simpa only [deploy_zero] using h.sleeve.2)).mp t
  filter_upwards [G.tiny_sector (h.exterior.left) hc] with _ hx
  exact (G.lamp_on (subset_closure (G.mem_sector.mpr hx))).self_of_nhds

lemma jacket (G : B.Globe) {j : Beam} (W : Wears B.fleet j) :
    Ev (j.φ x = r.1) := by
  filter_upwards [h.sleeve.1,h.sleeve.2] with _ hy e
  simpa only [deploy_zero,e] using! G.phase_deploy W (by norm_num) hy 0

lemma read_leading (G : B.Globe) :
    Ev (∀ J P t, B.leading J P (x,t) = B.send J (x 0) (P i (r,t))) := by
  filter_upwards [h.sleeve.1,h.sleeve.2,h.lamp G] with _ hy e l
  intro J P t
  have c := G.chimeIn_map_back P hy t
  rw [e,l,one_smul,Label.pack_time,Label.unpack_pack] at c
  rw [leading_apply,c]
  rfl

private lemma discount (G : B.Globe) {z : Hy ℂ} {p q : ℝ} (le : q ≤ p) :
    B.rayFee z p (r.pack (x 0)) ≲[Budget.base] B.fee z x * B.S.r.d 0 (x 0) ^ q :=
  Budget.base.of_bound (.mul .rfl
    (rpow_reduce (G.rayD_bound h.sleeve.1) (.of_forall (B.rayD_pos _)) le))

omit h in
private lemma discount_gain : 0.17 * θ.α ≤ B.beamGain := by
  unfold beamGain Turf.α
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma phase_cost (G : B.Globe) {pin} {z : Hy ℂ} {p : Hy (PhRaw B.count)}
    (s : B.PhaseStamp pin .base z p) :
    p.1 x - p.2 i r ≲[B.ω.poly] B.fee z x * B.S.r.d 0 (x 0) ^ (0.17 * θ.α) := by
  have v := ((s.sleeve i _).hi _ h.sleeve.1).val.trans (h.discount G discount_gain)
  refine B.ω.poly.of_bound (Bound.trans (.of_abs_le ?_) (Budget.bound_base.mp v))
  exact h.sleeve.2.mono fun e => by simp [phaseTail,e]

lemma amp_cost (G : B.Globe) {silent} {z : Hy ℂ} {a : Hy (AmpRaw B.count)}
    (s : B.AmpStamp silent .base z a) (t : Hy ℝ) :
    AllJetAt B.ω.poly (B.fee z x * B.S.r.d 0 (x 0) ^ (B.S.r.m + 0.17 * θ.α))
      (fun v => a.1 (x,v)) t :=
  have v := ((s.sleeve i .back).hi (r.pack (x 0),t) h.sleeve.1).mono
    (h.discount G (add_le_add_right discount_gain _))
  (((JetRoute.const.prodMk JetRoute.id).pull v).mono_budget (Budget.base_le _)).congr
    (h.sleeve.2.mono fun e => .of_forall fun u => by simp [ampTail,e])

end Tuning

private def sendL (B : Board θ) (J : ℝ → Mat 10 2) (t : ℝ) :
    V 2 →L[ℝ] V 10 :=
  ((Matrix.mulVecLin (J t)).comp (Matrix.mulVecLin (B.S.r.msg t))).toContinuousLinearMap

private lemma listen_angle {r : Label} {x : Sp} {J : ℝ → Mat 10 2}
    {P : B.Airwaves} {A : Carrier} {t}
    (hA : DifferentiableAt ℝ A (x,t)) (hP : DifferentiableAt ℝ (P i) (r,t)) :
    fderiv ℝ (fun v => A (x,v) - B.send J (x 0) (P i (r,v))) t 1 =
      dTheta A (x,t) - B.send J (x 0) (B.theta P i (r,t)) := by
  have g : HasDerivAt (fun v => P i (r,v)) (B.theta P i (r,t)) t :=
    hP.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))
  exact (dTheta_slice hA |>.sub
    ((B.sendL J (x 0)).hasFDerivAt.comp_hasDerivAt t g)).deriv

namespace Globe

variable (G : B.Globe)
include G

lemma listens {j : Beam} (W : Wears B.fleet j)
    {f : Hy (FlashRaw B.count)} {φ : Hy Scalar} {A : Hy Carrier} {l : Hy (Lilt θ)}
    (p : B.PhaseStamp false .base 1 f.1) (a : B.AmpStamp false .base 1 f.2)
    (ep : Ev (φ = j.φ + f.1.1)) (eA : Ev (A = B.carrierFilm l f.2))
    (diff : Ev (∀ q ∈ padded B.E, DifferentiableAt ℝ A q)) :
    B.Hears (B.limitsOf f) f.2.2 φ A (B.stem l).J := by
  have angle {i} {r : Hy Label} {x : Hy Sp} (h : B.Tuning i r x) (t : Hy ℝ) :
      AllJetAt B.ω.poly (B.S.r.d 0 (x 0) ^ (B.S.r.m + 0.17 * θ.α))
        (fun v => A (x,v) - B.send (B.stem l).J (x 0) (f.2.2 i (r,v))) t := by
    have v := h.amp_cost G a t
    simp only [fee, fare_one, one_mul] at v
    refine v.congr ?_
    filter_upwards [eA,h.read_leading G] with _ e m
    exact .of_forall fun t => by simp only [e, carrierFilm_apply, Pi.add_apply, m, add_sub_cancel_right]
  constructor
  · intro i r x h
    have v := h.phase_cost G p
    simp only [fee, fare_one, one_mul] at v
    refine Budget.Bound.trans (.of_ev_eq ?_) v
    filter_upwards [ep,h.jacket G W] with _ e j
    simp [limitsOf,e,j]
  · intro _ _ _ h t
    exact (angle h t).val
  · intro i r x h t
    have k := ((angle h t).fderiv.clm_apply
      (AllJetAt.const (.const ‖(1 : ℝ)‖))).val
    simp only [mul_one] at k
    refine Budget.Bound.trans (.of_ev_eq ?_) k
    filter_upwards [diff,h.exterior,(a.signal i).cd] with _ d hx cd
    exact congrArg _ (listen_angle (d _ hx)
      ((cd _ trivial).differentiableAt (by simp))).symm

lemma listens_pair {f df : Hy (FlashRaw B.count)}
    {φ : Hy Scalar} {A : Hy Carrier} {l dl : Hy (Lilt θ)}
    {pin} {z : Hy ℂ}
    (p : B.PhaseStamp pin .base z df.1) (a : B.AmpStamp true .base z df.2)
    (ep : Ev (φ = df.1.1)) (eA : Ev (A = B.dCarrierFilm l dl f.2 df.2)) :
    B.HearsPair z df.1.2 f.2.2 φ A ((B.stem l).dJ (B.dStem dl)) := by
  constructor
  · intro i r x h
    exact Budget.Bound.trans (.of_ev_eq (ep.mono fun e => by rw [e])) (h.phase_cost G p)
  · intro i r x h t
    refine Budget.Bound.trans (.of_ev_eq ?_) (h.amp_cost G a t).val
    filter_upwards [eA,a.rule,h.read_leading G] with _ e s m
    simp [e,dCarrierFilm,carrierFilm_apply,s.silent' (.inl rfl),m]

end Globe

lemma weakFlash_stamp {pin silent} {z : Hy ℂ} {U : Set X} {p : Hy X}
    {f : Hy (X → Duo (FlashRaw B.count))}
    (h : (B.weakFlash pin silent z).FamilyOk .base 1 U f) (hp : Ev (p ∈ U)) (j) :
    B.PhaseStamp pin .base z (f p j).1 ∧ B.AmpStamp silent .base z (f p j).2 := by
  obtain ⟨a,b⟩ := Screen.ok_and.mp ((B.weakFlash_valid ..).slice h hp)
  exact ⟨(phase_ok.mp (Screen.ok_pull.mp a)).1 j, (weak_amp_ok.mp (Screen.ok_pull.mp b)).1 j⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
