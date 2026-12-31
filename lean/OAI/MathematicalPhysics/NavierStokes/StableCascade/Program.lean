module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Screening.Synch
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Main.Phrasing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Conjugate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Packet

private lemma payable_add {p : LocalizedVorticity.ControlBudget} {a b c : ℝ} {u v w z}
    (h : p.PaidBy a b u w) (g : p.PaidBy b c v z) :
    p.PaidBy a c (u + v) (w + z) := by
  obtain ⟨F, rfl, f, s⟩ := h
  obtain ⟨G, rfl, k, t⟩ := g
  exact ⟨F.trans G, (f.vel_add k).symm, f.seq k,
    s.seq t f.order k.order f.toIsMove k.toIsMove⟩

end StableCascade.Packet

namespace StableCascade.Main

open Set Filter Analysis.AsymptoticField StableCascade Program NominalLaunch Downbeat
open scoped FastCol FastVJet

/-! ## Combining pulses on the guard annulus

We can splice the protective motions by adding displacements:
each returns to rest.
-/

section Guard

open Guard Metric

variable [Scale] [Params]

/-- Conditions on a guarded pulse. -/
structure Guarded (a b : 𝓡) (u : Wave 2) : Prop where
  order : a ≤ b
  active : TwoRegionControl.Active a b u (TwoRegionControl.e 212)
  vest : Vest a b u

def splice (f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) :=
  f t x + g t x - x

theorem splice_ok [FarApart] {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (hf : BandMap f)
    (hg : BandMap g)
    (h : ∀ t, EqOn (splice f g t) (f t) band ∨ EqOn (splice f g t) (g t) band) :
    BandMap (splice f g) where
  maps t x hx := by
    rcases h t with h | h
    · exact h hx ▸ hf.maps t hx
    · exact h hx ▸ hg.maps t hx
  reg := (hf.reg.add hg.reg).sub RegularOn.id.snd
  jet t x hx := by
    have hm : PositiveOrderJetBound (closedBall 0 bandRate⁻¹) Prod.snd (t, x) {v | ‖v‖ ≤ bandRate} :=
      positiveOrderJetBound_snd (norm_zero.trans_le (by tfast)) (fun v hv =>
        (norm_snd_le v).trans ((mem_closedBall_zero_iff.mp hv).trans (by tfast)))
    have hj := hm.cjet (le_trans (le_of_eq hx) (by tfast))
    exact (((hf.jet t hx).add (hg.jet t hx)).sub hj).mono (by simp)

theorem splice_first {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {t} (hg : EqOn (g t) id band) :
    EqOn (splice f g t) (f t) band := by
  intro x hx
  simp [splice, hg hx]

theorem splice_last {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {t} (hf : EqOn (f t) id band) :
    EqOn (splice f g t) (g t) band := by
  intro x hx
  simp [splice, hf hx]

theorem restrict_inv {a u f g} (p : VestPair a u f g)
    {t : 𝓡} {F G : AsymptoticVector3 → AsymptoticVector3}
    (hf : EqOn F (f t) band) (hg : EqOn G (g t) band) : InvOn G F band band :=
  ⟨((p.inverse t).1.congr_left (p.good.maps t) hg.symm).congr_right hf.symm,
    ((p.inverse t).2.congr_right (p.back.maps t) hf.symm).congr_left hg.symm⟩

theorem back_id {a u f g} (p : VestPair a u f g) {t : 𝓡}
    (h : EqOn (f t) id band) : EqOn (g t) id band := by
  intro x hx
  simpa [h hx] using (p.inverse t).1 hx

theorem Guarded.join [FarApart] [HarmCol] {a b c : 𝓡} {u v : Wave 2}
    (h : Guarded a b u) (k : Guarded b c v) : Guarded a c (u + v) := by
  refine ⟨h.order.trans k.order, h.active.join k.active h.order k.order, ?_⟩
  obtain ⟨f, g, p, stop⟩ := h.vest
  obtain ⟨i, j, q, finish⟩ := k.vest
  have ff {t} (ht : t ≤ b) : EqOn (splice f i t) (f t) band :=
    splice_first (q.before ht)
  have fi {t} (ht : b ≤ t) : EqOn (splice f i t) (i t) band :=
    splice_last (stop ht)
  have gg {t} (ht : t ≤ b) : EqOn (splice g j t) (g t) band :=
    splice_first (back_id q (q.before ht))
  have gj {t} (ht : b ≤ t) : EqOn (splice g j t) (j t) band :=
    splice_last (back_id p (stop ht))
  refine ⟨splice f i, splice g j, {
    good := splice_ok p.good q.good (fun t => (le_total t b).imp ff fi)
    back := splice_ok p.back q.back (fun t => (le_total t b).imp gg gj)
    inverse := ?_
    ode := ?_
    radial := ?_
    before := fun ht => (ff (ht.trans h.order)).trans (p.before ht)
  }, fun _ ht => (fi (k.order.trans ht)).trans (finish ht)⟩
  · intro t
    rcases le_total t b with ht | ht
    · exact restrict_inv p (ff ht) (gg ht)
    · exact restrict_inv q (fi ht) (gj ht)
  · intro t x hx
    have hd := ((p.ode t hx).add (q.ode t hx)).sub_const x
    rw [Pi.add_apply]
    rcases le_total t b with ht | ht
    · rw [ff ht hx, k.active.before ht, add_zero]
      rwa [k.active.before ht, VJet.ceval_zero, add_zero] at hd
    · rw [fi ht hx, h.active.after ht, zero_add]
      rwa [h.active.after ht, VJet.ceval_zero, zero_add] at hd
  · intro t x hx
    rcases le_total t b with ht | ht
    · rw [ff ht hx]; exact p.radial t hx
    · rw [fi ht hx]; exact q.radial t hx

/-! ## Exterior protection in a play -/

open VorticityPreparation.Asymptotic.Wind

variable [FarApart]

theorem band_large {x} (hx : x ∈ band) : 1 < ‖x‖ :=
  lt_of_lt_of_eq (show 1 < bandSize by tfast) (Eq.symm hx)

theorem as_band {T τ L : ℝ} {f}
    (g : Play.Controlled T τ L f)
    (ht : bandRate⁻¹ ≤ T) : BandMap f := by
  have maps t {x} (hx : x ∈ band) : ‖f t x‖ = bandSize := by
    refine Play.shell_eq ?_ (by tfast)
    rw [g.norm, max_eq_right (band_large hx).le]
    exact hx
  refine ⟨maps, g.reg.mono (subset_univ _), ?_⟩
  intro t x hx
  have j := (g.jet_out t (band_large hx)).add (JetBound.const (f t x))
  simp only [sub_add_cancel, maps t hx] at j
  refine (j.mono (by tfast)).mono_set ?_
  rw [show (0 : 𝓡 × AsymptoticVector3) = (0, 0) from rfl, ← closedBall_prod_same]
  exact prod_mono (closedBall_subset_closedBall ht)
    (closedBall_subset_closedBall ht)

def Still (p : Play) (t : 𝓡) : Prop := EqOn (p.f t) id band ∧ p.cmd t = 0

theorem still {p : Play} {t f} (h : p.Rest t f) (hf : ∀ x, 1 < ‖x‖ → f x = x) :
    Still p t :=
  ⟨by rw [h.f]; exact fun x hx => hf x (band_large hx), h.cmd⟩

theorem of_play {p : Play} {a b : 𝓡} {W ε T L : ℝ} (g : p.Good W ε T L univ)
    (hab : a ≤ b) (hw : bandSize ≤ W) (he : ε ≤ 1) (ht : (TwoRegionControl.e 212)⁻¹ ≤ T)
    (hs : ∀ t ≤ a, Still p t) (hf : ∀ t, b ≤ t → Still p t) :
    Guarded a b p.cmd := by
  have narrow : bandRate⁻¹ ≤ T := le_trans (by tfast) ht
  refine ⟨hab, ?_, p.f, p.b, {
    good := as_band g.control_f narrow
    back := as_band g.control_b narrow
    inverse := fun t => ⟨fun x _ => (g.atAll t).left x, fun x _ => (g.atAll t).right x⟩
    ode := fun t _ hx => (g.atAll t).ode ((le_of_eq hx).trans hw)
    radial := ?_
    before := fun h => (hs _ h).1
  }, fun _ h => (hf _ h).1⟩
  · have cost := inv_anti₀ (by tfast) ht
    rw [inv_inv] at cost
    exact ⟨g.regular_cmd,
      fun t => ((g.jet_cmd t).mono cost).mono_set (closedBall_subset_closedBall ht),
      fun h => ⟨lt_of_not_ge (fun le => h (hs _ le).2), lt_of_not_ge (fun le => h (hf _ le).2)⟩⟩
  · intro t x hx
    obtain ⟨k, -, twist⟩ := (g.atAll t).twist
    have radial := norm_mono (abs_nonneg _)
      (abs_clen_sub_clen_le (p.f t x) (AsymptoticSynthesis.twist k x))
    have eq : clen (AsymptoticSynthesis.twist k x) = clen x := by
      rw [Play.Conjugation.twist_proper, O2.clen_act]
    rw [norm_abs_eq_norm, norm_clen, eq] at radial
    exact radial.trans ((twist x (band_large hx) ((le_of_eq hx).trans hw)).trans he)

end Guard

/-! ## Winding and interlude -/

open Cadence BufferedCylinder

section Sharp

open WindingPlacement

wvariable FarApart

section
wvariable GridOK

theorem winding : Guarded t2.launch neck t2.whole.cmd := by
  have L := GridOK.timed₂.laws
  rw [← GridOK.finish₂]
  exact of_play L.whole (L.launch_lt le_rfl).le (by tfast) le_rfl
    (le_trans (by tfast) GridOK.timed₂.wide.le)
    (fun _ h => still (L.before (subset_thicken L.pause_pos h)) (fun _ => L.exterior 0))
    (fun _ h => still (L.after (subset_thicken L.pause_pos h)) (fun _ _ => rfl))

end

section
wvariable Recorded

theorem interlude_piece {i} (hi : i < reel.m) :
    Guarded (reel.cut i) (reel.cut (i + 1)) (reel.play i).cmd := by
  have pos : 0 < neckT := Real.exp_pos _
  exact of_play (Recorded.play hi) (Recorded.timing.cut_lt (Nat.lt_succ_self i) hi).le
    (by tfast) le_rfl (by tfast)
    (fun _ h => still (Recorded.before hi (subset_thicken pos h)) (fun _ _ => rfl))
    (fun _ h => still (Recorded.after hi (subset_thicken pos h)) (fun _ => Recorded.exterior hi))

theorem interlude [HarmCol] :
    Guarded neck Day.launch reel.cmd := by
  have combine (n) (hn : 0 < n) (le : n ≤ reel.m) :
      Guarded (reel.cut 0) (reel.cut n)
        (∑ i ∈ Finset.range n, (reel.play i).cmd) := by
    induction n with
    | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases n.eq_zero_or_pos with h | h
      · subst n
        simpa using interlude_piece (i := 0) le
      · exact (ih h (Nat.le_of_succ_le le)).join (interlude_piece le)
  have sum : reel.cmd = ∑ i ∈ Finset.range reel.m, (reel.play i).cmd := by
    funext
    rw [Reel.cmd, Finset.sum_apply]
  have end_eq : reel.cut reel.m = Day.launch := Recorded.timing.last
  rw [sum, ← end_eq, ← Recorded.timing.first]
  exact combine _ (lt_of_le_of_lt (Nat.zero_le _) Recorded.timing.exit_lt) le_rfl

end

section
wvariable AppointmentOK Dates

theorem signal : Guarded Day.launch tEnd Signal.total := by
  have h0 := Nat.zero_le Day.passes
  have le := ((Dates.launch_lt h0).trans_le (Dates.gate_le h0)).trans Dates.park_lt
  rw [AppointmentOK.cmd]
  exact of_play AppointmentOK.good le.le (by tfast) (by tfast) (by tfast)
    (fun _ ht => still (AppointmentOK.start (.inl ht)) (fun _ => AppointmentOK.outside h0))
    (fun _ ht => still (AppointmentOK.endPlay (.inl ht)) (fun _ _ => rfl))

end

/-! ## Collars at both ends of winding and interlude -/

open Metric

theorem silent {a b : 𝓡} {u : Wave 2} (h : TwoRegionControl.Active a b u (TwoRegionControl.e 212))
    {t} (ht : t ∈ thicken Cadence.collar (Ici b)) :
    u t = 0 := by
  by_contra ne
  obtain ⟨s, hs, ht⟩ := ht
  have hit : s ∈ ball t (TwoRegionControl.e 212)⁻¹ := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact ht.trans_le (by tfast)
  exact (h.supp_ball ne hit).2.not_ge hs

wvariable GridOK

/-- The neck collars are wider; check they still miss the launch. -/
theorem beyond {t : 𝓡} (ht : t ∈ thicken neckT (Ici neck)) : t2.launch < t := by
  rw [← GridOK.finish₂] at ht
  have L := GridOK.timed₂.laws
  refine (fringe_Ici ht).lower (L.launch_lt le_rfl) ?_
  rw [L.norm_launch le_rfl, GridOK.timed₂.speed]
  tfast

wvariable Recorded

theorem shape [NominalLaunch.Main] {u : Wave 2}
    (first : TwoRegionControl.Active TwoRegionControl.tTurn t2.launch u (TwoRegionControl.e 212))
    (full : TwoRegionControl.Active TwoRegionControl.tTurn Day.launch Main.pulse
      (TwoRegionControl.e 212))
    (eqn : Main.pulse = u + (t2.whole.cmd + reel.cmd)) :
    Phrasing ∧ EncorePart := by
  have L := GridOK.timed₂.laws
  have duet {t} (hl : t ∈ thicken Cadence.collar (Ici t2.launch))
      (hr : t ∈ thicken Cadence.collar (Iic neck)) :
      Main.pulse t = t2.whole.cmd t := by
    rw [eqn, Pi.add_apply, Pi.add_apply, silent first hl,
      Recorded.cmd_before (thicken_radius_mono (by tfast) hr), add_zero, zero_add]
  constructor
  · exact {
      duet := fun _ ht => duet (subset_thicken (Real.exp_pos _) ht.1)
        (subset_thicken (Real.exp_pos _) ht.2)
      duet_collars := fun _ ht =>
        duet (L.start_zero ▸ ht.1) (GridOK.finish₂ ▸ ht.2)
      finale := fun ht => silent full ⟨_, self_mem_Ici, ht⟩ }
  · have last : EqOn Main.pulse reel.cmd (thicken neckT (Icc neck Day.launch)) := by
      intro t ht
      have right := thicken_set_mono Icc_subset_Ici_self ht
      have late : t ∈ thicken t2.pause (Ici (t2.gate t2.m)) := by
        rw [GridOK.finish₂]
        exact thicken_radius_mono (le_trans (by tfast)
          (GridOK.timed₂.wide.le.trans L.width_le)) right
      rw [eqn, Pi.add_apply, Pi.add_apply, first.after (beyond right).le,
        (L.after late).cmd, zero_add, zero_add]
    exact ⟨last.mono (subset_thicken (Real.exp_pos _)), last⟩

end Sharp

/-! ## Sharp assembly

The early phrase doubles as a prefix of the concert. This also leaves
an *active* suffix, to be realized later.
-/

theorem remainder [Scale] {a b c : 𝓡} {u v : Wave 2} {R}
    (hu : TwoRegionControl.Active a c u R) (hv : TwoRegionControl.Active a b v R)
    (same : EqOn v u (Icc a b)) (order : b ≤ c) :
    TwoRegionControl.Active b c (u - v) R where
  reg := hu.reg.sub hv.reg
  jet t := ((hu.jet t).sub (hv.jet t)).mono (max_le le_rfl le_rfl)
  supp := by
    intro t ht
    rw [Pi.sub_apply, ne_eq, sub_eq_zero] at ht
    refine ⟨lt_of_not_ge (fun h => ht ?_), lt_of_not_ge (fun h => ht ?_)⟩
    · rcases le_total t a with le | le
      · rw [hu.before le, hv.before le]
      · exact (same ⟨le, h⟩).symm
    · rw [hu.after h, hv.after (order.trans h)]

section

open WindingPlacement

wvariable Downbeat Day Hall Encore Act

/-- A downbeat prepared by writing & intro (`u`) and replay (`v`). -/
structure Cut (u v : Wave 2) : Prop where
  whole : brief = u + v
  start : Guarded 0.130 t2.launch u
  replay : TwoRegionControl.Active t2.launch mark v (TwoRegionControl.e 212)
  sync : EqOn v t2.whole.cmd (Icc t2.launch mark)

wvariable FarApart GridOK Recorded AppointmentOK Dates Insignia.Ready Stamp

theorem assemble [HarmCol] {u v} (h : Cut u v) :
    ∃ _ : NominalLaunch.Main, MainReady ∧ Embossed ∧ MainVest ∧ Carries ∧ Phrasing ∧ EncorePart := by
  let program := u + (t2.whole.cmd + reel.cmd)
  let m : NominalLaunch.Main := ⟨Insignia.pulse + program⟩
  have eqn : Main.pulse = Insignia.pulse + program := rfl
  have bulk : Guarded 0.130 Day.launch program := h.start.join (winding.join interlude)
  have turn : TwoRegionControl.tTurn ≤ 0.130 := by norm_num [TwoRegionControl.tTurn]
  have flash : TwoRegionControl.Active TwoRegionControl.tTurn 0.130 Insignia.pulse
    (TwoRegionControl.e 212) :=
    Insignia.Ready.active.widen (by norm_num [TwoRegionControl.tTurn]) (by norm_num)
  have full := flash.join bulk.active turn bulk.order
  refine ⟨m, ⟨full.weaken (by tfast)⟩, ⟨?_⟩, ⟨?_⟩, ?_,
    shape (flash.join h.start.active turn h.start.order) full ((add_assoc ..).symm)⟩
  · rw [show (0.13 : 𝓡) = 0.130 by norm_num]
    intro t ht
    rw [eqn, Pi.add_apply, bulk.active.before ht.2, add_zero]
  · rw [ideal, eqn, add_assoc, add_sub_cancel_left, show (0.13 : 𝓡) = 0.130 by norm_num]
    exact (bulk.join signal).vest
  · have le : mark ≤ neck := by
      rw [Stamp.mark_eq, ← GridOK.finish₂]
      exact (GridOK.timed₂.laws.gate_lt GridOK.f.lt le_rfl).le
    have rem := (remainder winding.active h.replay h.sync le).join
      interlude.active le interlude.order
    have cat : EqOn Main.pulse
      (brief + ((t2.whole.cmd - v) + reel.cmd)) (Ici 0.130) := by
      intro t ht
      rw [eqn, Pi.add_apply, flash.after ht, zero_add, h.whole, add_assoc u,
        ← add_assoc v, add_sub_cancel]
    exact ⟨le.trans interlude.order, _, rem, cat⟩

end

/-! ## Real concatenation -/

section

def appendPulse (u v : SeedWave) : SeedWave := ⟨u.V + v.V, u.P + v.P⟩

variable {u v : SeedWave} {r R C a b c t : ℝ}

theorem early (h : v.Nice r R C b c) (ht : t ≤ b) :
    (appendPulse u v).V t = u.V t ∧ (appendPulse u v).P t = u.P t := by
  obtain ⟨h₁, h₂⟩ := h.quiet (fun hm => ht.not_gt hm.1)
  simp [appendPulse, h₁, h₂]

theorem late (h : u.Nice r R C a b) (ht : b ≤ t) :
    (appendPulse u v).V t = v.V t ∧ (appendPulse u v).P t = v.P t := by
  obtain ⟨h₁, h₂⟩ := h.quiet (fun hm => ht.not_gt hm.2)
  simp [appendPulse, h₁, h₂]

theorem append_nice {D E : ℝ}
    (h : u.Nice r R C a b) (k : v.Nice r R D b c)
    (hab : a ≤ b) (hbc : b ≤ c) (hC : 0 < C) (hD : 0 < D) (hE : C + D ≤ E) :
    (appendPulse u v).Nice r R E a c := by
  have rc := inv_anti₀ hC ((le_add_of_nonneg_right hD.le).trans hE)
  have rd := inv_anti₀ hD ((le_add_of_nonneg_left hC.le).trans hE)
  exact
    { jet := fun j z => (((h.jet j z).shrink rc).add ((k.jet j z).shrink rd)).weaken hE
      pjet := fun j t => (((h.pjet j t).shrink rc).add ((k.pjet j t).shrink rd)).weaken hE
      div := fun t => by
        rcases le_total t b with ht | ht
        · rw [(early (u := u) k ht).1, h.div]
        · rw [(late (v := v) h ht).1, k.div]
      core := by
        intro t x hx
        rcases le_total t b with ht | ht
        · rw [(early (u := u) k ht).1, (early (u := u) k ht).2, h.core _ hx]
        · rw [(late (v := v) h ht).1, (late (v := v) h ht).2, k.core _ hx]
      supp := by
        intro t x hx
        simp [appendPulse, h.supp t hx, k.supp t hx]
      quiet := by
        intro t ht
        obtain ⟨hv, hp⟩ := h.quiet (t := t) (fun g => ht (Ioo_subset_Ioo le_rfl hbc g))
        obtain ⟨kv, kp⟩ := k.quiet (t := t) (fun g => ht (Ioo_subset_Ioo hab le_rfl g))
        simp [appendPulse, hv, hp, kv, kp] }

theorem append_emits [Scale] {u v : RepresentativeSequence SeedWave} {m n : Wave 2}
    (hu : Emits u m) (hv : Emits v n) :
    Emits (fun i => appendPulse (u i) (v i)) (m + n) := by
  intro t s ht hs
  exact (hu ht hs).add (hv ht hs)

end

open LayerGeneration LaunchDepth

/-! ## The real deployment -/

abbrev handoff [LayerGeneration.Premiere] := fun i => (Premiere.program i).f

section

open Screening

abbrev introVel [LayerGeneration.Premiere] := fun i => (Premiere.intro i).velocity
abbrev replayVel [Screening] := fun i => (n i).M.velocity

variable [LayerGeneration.Premiere] [Screening] [LayerGeneration.Cache] [Venue]

structure Deployment (i : ℕ) : Prop where
  times : handoff i ∈ Icc 0.18 0.30
  length : (Premiere.program i).L = (Venue.pay i).L
  finish : handoff i = (n i).f
  order : 0.18 ≤ (n i).s
  order' : (n i).s ≤ handoff i
  introPaid : (Venue.pay i).Paid 0.18 (n i).s (introVel i)
  replayPaid : (Venue.pay i).Paid (n i).s (handoff i) (replayVel i)
  reference : (Premiere.program i).H =
    fun t => periodize (Venue.pay i).L ((introVel i + replayVel i) t)

theorem deployed [Premiere.OK] [Admitted] : Ev i, Deployment i := by
  filter_upwards [Premiere.OK.ready, Premiere.OK.relates, Admitted.ok] with i h r ok
  have eq : (n i).budget = Venue.pay i := by
    rw [Needle.budget, Admitted.p, Admitted.booth]; rfl
  have len : (n i).L = (Venue.pay i).L := by rw [← eq]; rfl
  have f : handoff i = (n i).f := r.f
  have before := ok.event.order.trans_eq f.symm
  exact
    { times := ⟨r.event.order.trans before, h.timeline.2.2.2⟩
      length := r.L.trans len
      finish := f
      order := r.event.order
      order' := before
      introPaid := eq ▸ r.event.paid
      replayPaid := by rw [f, ← eq]; exact ok.event.paid
      reference := by rw [← len, r.H, r.event.vel_add ok.event] }

end

/-! ## Recognizing replay -/

section

variable [Scale] [p : Params]
open Screening
wvariable LayerGeneration.Premiere Venue.Ap Dubbing

open scoped Topology

/-- Identify coefficients of replay by testing in the unit ball. -/
theorem sync [HarmCol] [HarmColRecovery] {w : RepresentativeSequence SeedWave} {v : Wave 2}
    (real : Ev i, Deployment i)
    (em : Emits w v)
    (replay : Ev i, (Venue.pay i).PaidBy (n i).s (handoff i) (replayVel i) (w i).V ∧
      (w i).Nice (scalePower (p.S 219.5) i) (scalePower (p.S 218.5) i) (scalePower (p.S 212) i)
        (n i).s (handoff i)) :
    EqOn v t2.whole.cmd (Icc t2.launch (t2.gate nodeF)) := by
  intro t ht
  obtain ⟨r, span, hr⟩ := Dubbing.s.hit_Icc Dubbing.f
    (real.mono fun _ h => h.order'.trans_eq h.finish) ht
  have hit : VJet.ceval (t2.whole.cmd t) =ᶠ[𝓝 0] VJet.ceval (v t) := by
    filter_upwards [Metric.ball_mem_nhds 0 zero_lt_one] with x hx
    -- Test at a sharp point x in the open unit ball, represented by y.
    rw [Metric.mem_ball, dist_zero_right] at hx
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    have here := hy.eventually_lt (hx.trans (Real.one_lt_exp_iff.mpr (p.S_pos 219.5)))
    have rep : VRep (fun i => ((w i).P (r i)).eval (y i)) (VJet.ceval (v t) x) :=
      VJet.represents_ceval (x' := y) (em trivial hr) hy
    -- The scheduled pulse is represented *there* by the replay velocity.
    -- The two representatives differ rapidly by payment.
    refine ((Dubbing.velocity span hr hy hx.le).eq_iff rep).mpr
      (Venue.Ap.rapid.mono ?_)
    filter_upwards [replay, here] with i h hlt
    rw [Pi.sub_apply, ← h.2.core _ hlt]
    exact (h.1.error.jet 0 (r i, y i)).norm_le.trans (le_abs_self _)
  -- Recover from germ. No complex Cauchy estimate is required here:
  -- this is a sharp-field uniqueness statement.
  exact VJet.ext_cds (fun vs _ => cds_congr_nhds hit.symm vs)

end

/-! ## Choose the downbeat and its sharp decomposition -/

section

open Screening

variable [Scale] [p : Params]

abbrev fee := scalePower (p.S 212)

wvariable FarApart Premiere.OK Venue.Ap Screening.Admitted Dubbing
wvariable MemoryGeometry.Rental.Shines Overture.Ready

theorem downbeat [HarmCol] [HarmColRecovery] :
    ∃ _ : Downbeat, Ready ∧ Writes ∧ Prepares ∧ Stamp ∧ ∃ u v, Cut u v := by
  have real := deployed
  have start : Represents (fun _ => 0.130) (0.130 : 𝓡) := Represents.ofScientific ..
  have mid : Represents (fun _ => 0.18) (0.18 : 𝓡) := Represents.ofScientific ..
  have stamp : Represents handoff (t2.gate nodeF) :=
    Dubbing.f.congr (real.mono fun _ h => h.finish.symm)
  -- writing
  have perf := Overture.Ready.pos
  rw [show (0.180 : ℝ) = 0.18 by norm_num] at perf
  obtain ⟨writer, pre, link, nice, emitP, actP, vestP⟩ :=
    Flare.extract MemoryGeometry.Rental.Shines.main start mid
      (holds_of_all fun _ => by norm_num) (holds_of_all fun _ => by norm_num) perf
  -- intro
  obtain ⟨wu, u, play, emitU, actU, vestU⟩ :=
    Venue.Ap.flare (u := introVel) mid Dubbing.s (real.mono fun _ h =>
      ⟨by norm_num, h.order'.trans (h.times.2.trans (by norm_num)), h.introPaid⟩)
  -- replay
  obtain ⟨wv, v, replay, emitV, actV, -⟩ :=
    Venue.Ap.flare (u := replayVel) Dubbing.s stamp (real.mono fun _ h =>
      ⟨le_trans (by norm_num) h.order, h.times.2.trans (by norm_num), h.replayPaid⟩)
  -- Set up the preparation and assemble.
  let prep i := appendPulse (wu i) (wv i)
  have prepNice : Ev i, (prep i).Nice (scalePower (p.S 219.5) i) (scalePower (p.S 218.5) i)
      (fee i + fee i) 0.18 (handoff i) := by
    filter_upwards [real, play, replay] with i h k l
    exact append_nice k.2 l.2 h.order h.order' (scalePower_pos ..) (scalePower_pos ..) le_rfl
  have guard : Guarded 0.130 t2.launch (pre + u) :=
    Guarded.join ⟨by norm_num, actP, vestP⟩
      ⟨mid.le Dubbing.s (real.mono fun _ => Deployment.order), actU, vestU⟩
  let d : Downbeat := ⟨fun i => appendPulse (writer i) (prep i),
    handoff, pre + (u + v), t2.gate nodeF⟩
  refine ⟨d, ?_, ⟨?_⟩, ⟨rfl, real.mono fun _ => Deployment.length, ?_⟩, ⟨rfl⟩, pre + u, v,
    (add_assoc ..).symm, guard, actV, sync real emitV replay⟩
  · have fee_bound : Ev i, fee i + (fee i + fee i) ≤ scalePower (p.S 211.6) i := by growth
    have joint := guard.active.join actV guard.order
      (Dubbing.s.le stamp (real.mono fun _ => Deployment.order'))
    rw [add_assoc] at joint
    refine ⟨real.mono fun _ => Deployment.times, stamp, ?_,
      append_emits emitP (append_emits emitU emitV), joint⟩
    filter_upwards [nice, prepNice, real, fee_bound] with i h k r g
    have pos : 0 < fee i := scalePower_pos ..
    exact append_nice h k (by norm_num) r.times.1 pos (add_pos pos pos) g
  · filter_upwards [link, prepNice] with i h k
    obtain ⟨_, _, paid, near, agree⟩ := h
    exact ⟨_, _, paid, fun _ ht => (early k ht.2).1.trans (near ht), agree⟩
  · -- Preparation. Here a payment for the entire interval follows
    -- by joining two sub-payments. Then use silence of writing.
    filter_upwards [nice, real, play, replay] with i h r k l
    exact ⟨_, _, Packet.payable_add k.1 l.1, fun _ ht => (late h ht.1).1,
      fun t _ => congrFun r.reference t⟩

end

public theorem earlyProgram [HarmCol] [HarmColRecovery] :
    WStep
      (FarApart GridOK MemoryGeometry.Rental.Shines Overture.Ready Venue.Ap Premiere.OK
        Screening.Admitted Screening.Dubbing WindingPlacement.Recorded Insignia.Ready
        AppointmentOK Dates)
      (Downbeat NominalLaunch.Main Ready Writes Prepares Stamp MainReady Embossed MainVest
        Carries Phrasing : EncorePart) := by
  filter_upwards
  intros
  obtain ⟨d, ready, write, prep, stamp, _, _, cut⟩ := downbeat
  obtain ⟨m, active, lamp, vest, carry, shape, last⟩ := assemble cut
  exact ⟨d, m, ready, write, prep, stamp, active, lamp, vest, carry, shape, last⟩

end StableCascade.Main

end

end OAI.MathematicalPhysics.NavierStokes
