module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WideDefinition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Fat.FatPrimitive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedMomentLocalization
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayBand
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover

/-!
# Closure of wave trains

Pass the compact symbol and fat atom calculus to the shared space.
The moment localization assertion is preserved on the nose thanks to
the isometry on macro packets.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

open Compact HarmonicTransfer.Frame

namespace Train

variable {w : Width} {f g : PhysQ}

private theorem closedOrd (w) : IsClosed {f | ordinary w f} :=
  deckQ.isClosed_image CompactSym.closed fun _ h => CompactSym.t h

private theorem addOrd (h : ordinary w f) (k : ordinary w g) : ordinary w (f + g) := by
  obtain ⟨p, h, rfl⟩ := h
  obtain ⟨q, k, rfl⟩ := k
  exact ⟨_, h.add k, map_add ..⟩

private theorem smulOrd (c : 𝓒) (h : ordinary w f) : ordinary w (c • f) := by
  obtain ⟨p, h, rfl⟩ := h
  exact ⟨_, h.smul c, map_smul ..⟩

theorem closed (w) : IsClosed {f | Train w f} := by
  cases w
  · exact closedOrd _
  · exact Submodule.isClosed_topologicalClosure _

theorem add (h : Train w f) (k : Train w g) : Train w (f + g) := by
  cases w
  · exact addOrd h k
  · exact space.add_mem h k

theorem smul (h : Train w f) (c : 𝓒) : Train w (c • f) := by
  cases w
  · exact smulOrd c h
  · exact space.smul_mem _ h

theorem wide (h : Train w f) : Train .wide f := by
  cases w
  · obtain ⟨p, h, rfl⟩ := h; exact h.wide.train
  · exact h

private theorem extend (P : PhysQ → Prop) (hf : Train w f)
    (hc : IsClosed {u | P u})
    (ha : ∀ {u v}, P u → P v → P (u + v))
    (hs : ∀ {u} (c : 𝓒), P u → P (c • u))
    (hp : ∀ {p}, CompactSym w p → P p.playQ)
    (hb : w = .wide → ∀ {u}, Fat u → P u) : P f := by
  cases w with
  | narrow => obtain ⟨p, h, rfl⟩ := hf; exact hp h
  | wide =>
    refine closure_minimal ?_ hc hf
    intro g hg
    change P g
    change g ∈ Submodule.span 𝓒 atoms at hg
    induction hg using Submodule.span_induction with
    | mem g h =>
      rcases h with ⟨_, h, rfl⟩ | h
      · exact hp h
      · exact hb rfl h
    | zero => simpa using hp CompactSym.zero
    | add _ _ _ _ ih₁ ih₂ => exact ha ih₁ ih₂
    | smul _ _ _ ih => exact hs _ ih

private theorem chord (P : PhysQ → Prop) (hc : IsClosed {u | P u})
    (ha : ∀ {u v}, P u → P v → P (u + v))
    (hz : P 0) {p : Qpkt}
    (hv : ∀ i, P (deckQ.voice i (p i))) : P p.playQ := by
  rw [← (deckQ.hasSum_play p).tsum_eq]
  exact tsum_induction hz (fun _ _ => ha) hc hv

theorem zero : Train w 0 := by simpa using (CompactSym.zero (w := w)).train

theorem cut (hf : Train w f) {m} (hm : CompactSym w m)
    (hs : w = .wide → ∀ x ∈ physQ.dom, ZRight ‖Bc‖ (z x) → m.playQ x = 0) :
    ordinary w (m.playQ * f) := by
  refine extend (fun g => ordinary w (m.playQ * g)) hf
    ((closedOrd w).preimage (continuous_const.mul continuous_id))
    (fun h k => by rw [mul_add]; exact addOrd h k)
    (fun c h => by rw [mul_smul_comm]; exact smulOrd c h)
    (fun h => ⟨_, hm.mul h, deckQ.play_mul ..⟩) ?_
  intro e u h
  have : m.playQ * u = 0 := by
    ext x hx
    rw [TrigonometricField.mul_apply, TrigonometricField.zero_apply, mul_eq_zero]
    exact or_iff_not_imp_right.mpr fun n => hs e x hx (h.support hx n).1
  rw [this]
  exact ⟨_, CompactSym.zero, map_zero _⟩

private theorem extend_mul (u : PhysQ) (hf : Train w f)
    (hp : ∀ {p}, CompactSym w p → Train w (u * p.playQ))
    (hb : w = .wide → ∀ {g}, Fat g → Train w (u * g)) :
    Train w (u * f) :=
  extend (fun g => Train w (u * g)) hf
    ((closed w).preimage (continuous_const.mul continuous_id))
    (fun h k => by rw [mul_add]; exact add h k)
    (fun c h => by rw [mul_smul_comm]; exact smul h c) hp hb

private theorem duo (hf : Fat f) {p} (hp : CompactSym .wide p) :
    Train .wide (f * p.playQ) :=
  chord (fun g => Train .wide (f * g))
    ((closed .wide).preimage (continuous_const.mul continuous_id))
    (fun h k => by rw [mul_add]; exact add h k)
    (by rw [mul_zero]; exact zero)
    (fun i => (hf.mul_voice (hp i)).train)

theorem mul (hf : Train w f) (hg : Train w g) : Train w (f * g) := by
  refine extend_mul _ hg ?_ ?_
  · intro p hp
    rw [mul_comm]
    refine extend_mul _ hf ?_ ?_
    · intro q hq
      exact deckQ.play_mul p q ▸ (hp.mul hq).train
    · rintro rfl u hu
      rw [mul_comm]
      exact duo hu hp
  · rintro rfl u hu
    rw [mul_comm]
    exact extend_mul _ hf (fun h => duo hu h) (fun _ _ h => (hu.mul h).train)

theorem star (hf : Train w f) : Train w (Star.star f) := by
  refine extend (fun g => Train w (Star.star g)) hf ((closed _).preimage continuous_star)
    (fun h k => by rw [star_add]; exact add h k) (fun c h => by rw [star_smul]; exact smul h _)
    ?_ ?_
  · intro p hp
    exact deckQ.play_star p ▸ hp.star.train
  · rintro rfl g hg
    exact hg.star.train

private theorem extend_map (L : PhysQ →L[𝓒] PhysQ) (hf : Train w f)
    (hp : ∀ {p}, CompactSym w p → Train w (L p.playQ))
    (hb : w = .wide → ∀ {u}, Fat u → Train w (L u)) :
    Train w (L f) :=
  extend (fun g => Train w (L g)) hf ((closed w).preimage L.continuous)
    (fun h k => by rw [map_add]; exact add h k)
    (fun c h => by rw [map_smul]; exact smul h c) hp hb

/-- Admits a macro representative. Used for moments. -/
abbrev Record (w : Width) (f : PhysY) : Prop :=
  ∃ g : Ypk, Packet.Macro w g ∧ g.playY = f

private theorem extract (L : PhysQ →L[𝓒] PhysY) (hf : Train w f)
    (hp : ∀ {p}, CompactSym w p → Record w (L p.playQ))
    (hb : w = .wide → ∀ {u}, Fat u → Record w (L u)) :
    Record w (L f) := by
  have hc : IsClosed {y | Record w y} :=
    deckY.isClosed_image Packet.isClosed_macro fun _ h => Packet.Macro.t h
  refine extend (fun g => Record w (L g)) hf (hc.preimage L.continuous) ?_ ?_ hp hb
  · rintro u v ⟨_, h, h'⟩ ⟨_, k, k'⟩
    exact ⟨_, h.add k, by rw [map_add, map_add, h', k']⟩
  · rintro u c ⟨_, h, h'⟩
    exact ⟨_, h.csmul c, by rw [map_smul, map_smul, h']⟩

private theorem voice {i x} (hx : Symbol w i x) : Train w (deckQ.voice i x) :=
  deckQ.play_single i x ▸ (CompactSym.single hx).train

theorem trace {q} (hq : q = qBand.lo ∨ q = qBand.hi) {p} (hp : CompactSym w p) :
    Packet.Macro w (dipQ q p) :=
  hq.elim (fun h => h ▸ hp.traceLow) (fun h => h ▸ hp.traceHigh)

theorem played_edge (q) (p : Qpkt) : (dipQ q p).playY = TrigonometricField.slice q p.playQ :=
  deckY.play_slice _ q p

/-! ## Extending linear operations -/

theorem pd (v) (hf : Train w f) : Train w (TrigonometricField.pd v f) := by
  refine extend_map _ hf ?_ ?_
  · intro p hp
    refine chord (fun u => Train w (TrigonometricField.pd v u))
      ((closed w).preimage (TrigonometricField.pd v).continuous)
      (fun h k => by rw [map_add]; exact add h k)
      (by rw [map_zero]; exact zero) ?_
    intro i
    rw [Deck.pd_voice]
    exact voice (((hp.pd _).add (hp.smul _)) i)
  · rintro rfl u h
    exact (h.pd v).train

theorem prim (hf : Train w f) : Train w (qBand.prim f) := by
  refine extend_map _ hf (fun hp => by rw [← Packet.playQ_loQ]; exact hp.loQ.train) ?_
  rintro rfl u h
  exact h.prim

theorem upper (hf : Train w f) : Train w (qBand.upper f) := by
  refine extend_map _ hf (fun hp => by rw [← Packet.playQ_hiQ]; exact hp.hiQ.train) ?_
  rintro rfl u h
  exact h.upper

theorem total (hf : Train w f) : Record w (qBand.total f) := by
  refine extract _ hf (fun hp => ⟨_, hp.intQ, Packet.playY_intQ _⟩) ?_
  rintro rfl u h
  exact h.total

theorem edge (hf : Train w f) {q} (hq : q = qBand.lo ∨ q = qBand.hi) :
    Record w (TrigonometricField.slice q f) := by
  refine extract _ hf (fun hp => ⟨_, trace hq hp, played_edge ..⟩) ?_
  rintro rfl u h
  rw [h.edge_zero hq]
  exact ⟨0, .zero, map_zero _⟩

/-! ## Periodicity -/

abbrev Place := ((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) × 𝓡

abbrev angle (d : 𝓡) : Place := ((((0, d), 0), 0), 0)

theorem repeatPlay (p : Qpkt) (x) (hx : x ∈ physQ.dom) (d) (hd : wave d = 1) :
    p.playQ (x + angle d) = p.playQ x := by
  have e : angle d = d • angle 1 := by simp [angle]
  rw [e]
  exact (deckQ.play_trig (v := angle 1) rfl rfl rfl p).periodic hx (by
    simpa [← e, angle, physQ, physY, physS] using hx) hd

theorem periodic (hf : Train w f) (x) (hx : x ∈ physQ.dom)
    (d) (hd : wave d = 1) : f (x + angle d) = f x :=
  extend (fun g => g (x + angle d) = g x) hf
    (isClosed_eq (TrigonometricField.continuous_apply _) (TrigonometricField.continuous_apply _))
    (fun h k => by simp [h, k]) (fun _ h => by simp [h])
    (fun _ => repeatPlay _ _ hx d hd)
    (fun _ _ h => h.periodic _ hx d hd)

/-! ## The crude speed rate -/

open TrigonometricField

theorem physOK : physQ.RateOK (0, 1) (fun _ => ‖physK‖) :=
  (Band.rateOK (b := qBand) (by change (1 : 𝓡) ≤ 4 - 1 / 2; norm_num)
    (show 1 ≤ ‖physK‖ by tfast)).right

variable {g : QFld}

private theorem crudeStep (h : Radial w g) : ‖TrigonometricField.pd eQ g‖ ≤ ‖g‖ * ‖physK‖ := by
  apply TrigonometricField.norm_le
  intro x hx
  have hr := (h.at_norm hx).pd.val
  have hz : ‖TrigonometricField.pd Frame.ez g x‖ ≤ ‖K‖ * ‖g‖ :=
    (norm_apply_le _ x).trans (TrigonometricField.dz_bound g)
  have ha : ‖arm x‖ ≤ ‖emissionTimescale‖ := by unfold arm; split; assumption; trop
  have hc : R w x ≤ ‖physK‖ := by unfold R radialRate; split <;> trop
  trop [hr, hz, ha, hc, speed_trade hx g, rad_pos w (z x)]

theorem crude (h : Radial w g) : Rate eQ (fun _ => ‖physK‖) g := by
  refine ⟨‖g‖, fun x _ n => ?_⟩
  induction n generalizing g with
  | zero => simpa using norm_apply_le g x
  | succ n ih =>
    rw [pdn_succ, pow_succ', ← mul_assoc]
    exact (ih (h.derivative _)).trans (mul_le_mul_of_nonneg_right (crudeStep h) (by positivity))

private theorem crudeVoice (i) (h : Radial w g) :
    Rate (0, 1) (fun _ => ‖physK‖) (deckQ.voice i g) := by
  apply (crude h).map_const
  intro x
  rw [Deck.pd_voice, Deck.phase_apply, show deckQ.θ (0, 1) = 0 from rfl,
    show deckQ.ψ (0, 1) = 0 from rfl, mul_zero, mul_zero, add_zero, map_zero,
    mul_zero, zero_smul, add_zero]
  rfl

theorem dqRate (hf : Train w f) :
    Rate (0, 1) (fun _ => ‖physK‖) f :=
  extend _ hf (isClosed_rate physOK) Rate.add (fun _ h => h.smul _)
    (fun hp => chord _ (isClosed_rate physOK) Rate.add .zero fun i => crudeVoice i (hp i).rad)
    (fun _ _ h => h.dqRate)

end Train
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
