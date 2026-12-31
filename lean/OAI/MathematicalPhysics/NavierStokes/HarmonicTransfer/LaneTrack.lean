module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Integral
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedOnly
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Symbol calculus across strips

Manipulate physical fields admissible on any one strip with a macro cost.
On compact strips the physical fields are not in general ordinary
packets (in the wide case) nor macro by the `q`-dependent resonance.
However, the endpoint values and complete moments *are* macro.
Other strips simply use macro packets with no special `q` requirement
(the `q`-cap is very loose compared with the rates needed on compact
strips).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Filter
open scoped FastPack

variable [Scale]
variable {w : Width} {t : Track} {f g : PhysQ} {k l : ℝ}

open Packet

namespace TrackFit

theorem compact :
    TrackFit w .compact f k ↔ star f = f ∧ TrainBound w f pWeight k :=
  ⟨fun h => ⟨h.real, h.compact_bound rfl⟩,
    fun h => TrackFit.mk h.1 (fun _ => h.2) (fun ht => (ht rfl).elim)⟩

theorem detuned (ht : t ≠ .compact) :
    TrackFit w t f k ↔ ∃ g : Qpkt, Pale w g k ∧ g.playQ = f := by
  refine ⟨fun h => h.pale ht, fun h => TrackFit.mk ?_ (fun e => (ht e).elim) (fun _ => h)⟩
  obtain ⟨_, hp, rfl⟩ := h
  rw [← Deck.play_star, hp.real]

theorem mono (h : TrackFit w t f k) (e : k ≤ l) : TrackFit w t f l := by
  refine TrackFit.mk h.real (fun ht => (h.compact_bound ht).mono e) fun ht => ?_
  obtain ⟨_, hp, rfl⟩ := h.pale ht
  exact ⟨_, hp.mono e, rfl⟩

theorem norm (h : TrackFit w t f k) : ‖f‖ ≤ k := by
  by_cases ht : t = .compact
  · exact (h.compact_bound ht).norm
  · obtain ⟨_, hp, rfl⟩ := h.pale ht
    exact (deckQ.norm_play_le _).trans hp.norm

theorem closed (w t k) : IsClosed {f | TrackFit w t f k} := by
  rcases eq_or_ne t Track.compact with rfl | ht
  · simp only [compact, Set.ofPred_and]
    exact (isClosed_eq continuous_star continuous_id).inter (TrainBound.closed ..)
  · simp only [detuned ht]
    exact deckQ.isClosed_image (isClosed_pale w k) fun _ h => (Pale.macro h).t

theorem periodic (h : TrackFit w t f k) (x) (hx : x ∈ physQ.dom) (d) (hd : wave d = 1) :
    f (x + ((((0, d), 0), 0), 0)) = f x := by
  by_cases ht : t = .compact
  · exact (h.compact_bound ht).train.periodic x hx d hd
  · obtain ⟨_, _, rfl⟩ := h.pale ht
    exact Train.repeatPlay _ x hx d hd

theorem wide (h : TrackFit w t f k) : TrackFit .wide t f k := by
  cases w with
  | wide => exact h
  | narrow =>
    refine TrackFit.mk h.real (fun ht => (h.compact_bound ht).wide) fun ht => ?_
    obtain ⟨_, hp, rfl⟩ := h.pale ht
    exact ⟨_, hp.widen, rfl⟩

theorem nonneg (hf : TrackFit w t f k) : 0 ≤ k := (norm_nonneg f).trans hf.norm

theorem widen (hf : TrackFit .narrow t f k) : TrackFit w t f k := by
  cases w
  · exact hf
  · exact hf.wide

theorem trainBound (hf : TrackFit w .compact f k) :
    TrainBound w f pWeight k :=
  hf.compact_bound rfl

end TrackFit

/-! ## Constructors -/

theorem TrainBound.fit (hf : TrainBound w f pWeight k)
    (hr : Star.star f = f) : TrackFit w .compact f k :=
  TrackFit.compact.mpr ⟨hr, hf⟩

theorem Packet.Pale.liftFit {a : Ypk} (ha : Pale w a k) :
    TrackFit w t (TrigonometricField.fst a.playY) k := by
  refine TrackFit.mk ?_ (fun _ => ha.macro.trainLift ha.bound)
    (fun _ => ⟨_, vert_liftQ.pale ha, Packet.playQ_liftQ a⟩)
  rw [← FVert.fst.star_eq, ← Deck.play_star, ha.real]

theorem Packet.BaseQ.fit {p : Qpkt} (hp : BaseQ p) : TrackFit w t p.playQ ‖p‖ := by
  have h : Pale w p ‖p‖ := hp.toBase.pale le_rfl
  exact TrackFit.mk (by rw [← Deck.play_star, h.real])
    (fun _ => (h.macro.compact hp.q).trainBound h.bound.toP)
    (fun _ => ⟨_, h, rfl⟩)

theorem Packet.BaseQ.fit_of_le {p : Qpkt} (hp : BaseQ p) (hk : ‖p‖ ≤ k) :
    TrackFit w t p.playQ k := TrackFit.mono hp.fit hk

theorem Packet.Pale.fit_detuned {p : Qpkt} (hp : Pale w p k) (ht : t ≠ .compact) :
    TrackFit w t p.playQ k := (TrackFit.detuned ht).mpr ⟨p, hp, rfl⟩

namespace TrackFit

theorem const (c : 𝓡) : TrackFit w t (algebraMap 𝓡 PhysQ c) ‖c‖ := by
  have h := BaseQ.fit (w := w) (t := t) (BaseQ.one.smul c)
  rw [norm_smul, norm_one, mul_one, ContinuousLinearMap.map_smul_of_tower, Deck.play_one,
    Algebra.smul_def, mul_one] at h
  exact h

theorem snd {g : TrigonometricField qBand.tile} (hr : star g = g)
    (hq : TrigonometricField.Rate 1 (fun _ => ‖B‖) g) :
    TrackFit w t (TrigonometricField.snd g) ‖g‖ := by
  have echo : playQ (Pack.single 0 (TrigonometricField.snd g)) = TrigonometricField.snd g := by
    ext x hx
    rw [playQ_single _ hx, TrigonometricField.snd_apply _
      (deckQ.dom hx), TrigonometricField.snd_apply _ hx]
    rfl
  rw [← echo]
  exact (ElasticDrive.Pad.Profile.of_snd hr hq).base.fit_of_le
    (by rw [Pack.norm_single, TrigonometricField.norm_snd])

/-! ## Algebra -/

theorem add (hf : TrackFit w t f k) (hg : TrackFit w t g l) :
    TrackFit w t (f + g) (max k l) := by
  refine TrackFit.mk (by rw [star_add, hf.real, hg.real])
    (fun ht => (hf.compact_bound ht).add (hg.compact_bound ht)) fun ht => ?_
  obtain ⟨_, hp, rfl⟩ := hf.pale ht
  obtain ⟨_, hq, rfl⟩ := hg.pale ht
  exact ⟨_, hp.add hq, map_add ..⟩

theorem mul (hf : TrackFit w t f k) (hg : TrackFit w t g l) :
    TrackFit w t (f * g) (k * l) := by
  refine TrackFit.mk (by rw [star_mul, hf.real, hg.real, mul_comm])
    (fun ht => (hf.compact_bound ht).mul (hg.compact_bound ht)) fun ht => ?_
  obtain ⟨_, hp, rfl⟩ := hf.pale ht
  obtain ⟨_, hq, rfl⟩ := hg.pale ht
  exact ⟨_, hp.mul hq, deckQ.play_mul ..⟩

theorem zero : TrackFit w t 0 0 := by simpa using const (w := w) (t := t) 0

theorem one : TrackFit w t 1 1 := by simpa using const (w := w) (t := t) 1

theorem add_same (hf : TrackFit w t f k) (hg : TrackFit w t g k) :
    TrackFit w t (f + g) k := by simpa using hf.add hg

theorem two : TrackFit w t 2 1 := one_add_one_eq_two (R := PhysQ) ▸ one.add_same one

theorem smul (hf : TrackFit w t f k) (a : 𝓡) : TrackFit w t (a • f) (‖a‖ * k) := by
  rw [Algebra.smul_def]
  exact (const a).mul hf

theorem neg (hf : TrackFit w t f k) : TrackFit w t (-f) k := by simpa using hf.smul (-1)

theorem sub (hf : TrackFit w t f k) (hg : TrackFit w t g l) :
    TrackFit w t (f - g) (max k l) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sub_same (hf : TrackFit w t f k) (hg : TrackFit w t g k) :
    TrackFit w t (f - g) k := by simpa using hf.sub hg

theorem pow (hf : TrackFit w t f k) (n : ℕ) : TrackFit w t (f ^ n) (k ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {p : ι → PhysQ} (hk : 0 ≤ k)
    (h : ∀ i ∈ s, TrackFit w t (p i) k) : TrackFit w t (∑ i ∈ s, p i) k :=
  Finset.sum_induction p (fun g => TrackFit w t g k) (fun _ _ => add_same) (zero.mono hk) h

theorem inverse (hf : TrackFit w t f 1) (h : ‖f - 1‖ < 1) :
    TrackFit w t (Ring.inverse f) 1 :=
  inverse_induction (P := fun g => TrackFit w t g 1) h hf (closed ..) one
    (fun _ _ => sub_same) (fun _ _ hf hg => by simpa using hf.mul hg)

theorem box (w t) (hk : 0 ≤ k) : IsBox {f | TrackFit w t f k} where
  zero := zero.mono hk
  add _ _ := add_same
  smul _ _ ha hf := (smul hf _).mono (mul_le_of_le_one_left hk ha)
  isClosed := closed ..
  isBounded := Metric.isBounded_closedBall.subset fun _ hf =>
    mem_closedBall_zero_iff.mpr (TrackFit.norm hf)

/-! ## Derivatives, primitives and macro readouts -/

private theorem map (hf : TrackFit w t f k) {L : PhysQ → PhysQ}
    (hs : L (star f) = star (L f))
    (hc : TrainBound w f pWeight k → TrainBound w (L f) pWeight l)
    {V : Qpkt → Qpkt} (he : ∀ p, (V p).playQ = L p.playQ)
    (hv : ∀ {p}, Pale w p k → Pale w (V p) l) :
    TrackFit w t (L f) l := by
  refine TrackFit.mk (by rw [← hs, hf.real]) (fun ht => hc (hf.compact_bound ht)) fun ht => ?_
  obtain ⟨p, hp, rfl⟩ := hf.pale ht
  exact ⟨_, hv hp, he p⟩

theorem prim (h : TrackFit w t f k) : TrackFit w t (qBand.prim f) k :=
  map h (qBand.prim_star _) TrainBound.prim Packet.playQ_loQ (fun hp => vert_loQ.pale hp)

theorem upper (h : TrackFit w t f k) : TrackFit w t (qBand.upper f) k :=
  map h (qBand.upper_star _) TrainBound.upper Packet.playQ_hiQ (fun hp => vert_hiQ.pale hp)

theorem dt (h : TrackFit w t f k) : TrackFit w t (TrigonometricField.dt f) (‖physK‖ * k) :=
  map h (TrigonometricField.pd_star ..) TrainBound.dt playQ_dt fun hp =>
    hp.dt.mono (mul_le_mul_of_nonneg_right (by tfast) hp.nonneg)

theorem dz (h : TrackFit w t f k) : TrackFit w t (TrigonometricField.dz f) (‖physK‖ * k) :=
  map h (TrigonometricField.pd_star ..) TrainBound.dz playQ_dz fun hp =>
    hp.dz.mono (mul_le_mul_of_nonneg_right (by tfast) hp.nonneg)

theorem da (h : TrackFit w t f k) : TrackFit w t (PhysQ.da f) (‖physK‖ * k) :=
  map h (TrigonometricField.pd_star ..) TrainBound.da playQ_da fun hp =>
    hp.da.mono (le_mul_of_one_le_left hp.nonneg (by tfast))

private theorem thin {p : Qpkt} (hp : Pale w p k) (y q : 𝓡) (hy : ‖y‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    Pale w (Packet.pd ((0, y), q) p) (yBand.radius⁻¹ * k) := by
  obtain ⟨a, ha, e, hv⟩ := Train.vertical_cap y q hy hq
  rw [e]
  apply hp.pd ha
  simpa only [map_smul] using! deckQ.cap hv

theorem dy (h : TrackFit w t f k) : TrackFit w t (PhysQ.dy f) (yBand.radius⁻¹ * k) :=
  map h (TrigonometricField.pd_star ..) TrainBound.dy (deckQ.play_pd (v := ((0, 1), 0)) rfl rfl rfl)
    (fun hp => thin hp 1 0 (by simp) (by simp))

theorem dq (h : TrackFit w t f k) : TrackFit w t (PhysQ.dq f) (yBand.radius⁻¹ * k) :=
  map h (TrigonometricField.pd_star ..)
    (fun hf => hf.dq.mono (mul_le_mul_of_nonneg_right (by tfast) hf.nonneg))
    (deckQ.play_pd (v := (0, 1)) rfl rfl rfl)
    (fun hp => thin hp 0 1 (by simp) (by simp))

private theorem readout (hf : TrackFit w t f k) {L : PhysQ → PhysY}
    (hs : L (star f) = star (L f))
    (hc : TrainBound w f pWeight k →
      ∃ a : Ypk, Macro w a ∧ a.playY = L f ∧ WOver a tWeight Set.univ (.const k))
    {V : Qpkt → Ypk} (hv : Vert V)
    (he : ∀ p, (V p).playY = L p.playQ) :
    ∃ a : Ypk, Pale w a k ∧ a.playY = L f := by
  by_cases ht : t = .compact
  · obtain ⟨_, ha, e, h⟩ := hc (hf.compact_bound ht)
    refine ⟨_, ⟨h, ha, (deckY.play_inj ha.star.t ha.t).mp ?_⟩, e⟩
    rw [Deck.play_star, e, ← hs, hf.real]
  · obtain ⟨p, hp, rfl⟩ := hf.pale ht
    exact ⟨_, hv.pale hp, he p⟩

theorem edge (h : TrackFit w t f k) {q} (hq : q = qBand.lo ∨ q = qBand.hi) :
    ∃ a : Ypk, Pale w a k ∧ a.playY = TrigonometricField.slice q f :=
  readout h ((FVert.slice _).star_eq _) (fun hf => hf.edge hq)
    (vert_dipQ q) (Train.played_edge q)

theorem total (h : TrackFit w t f k) :
    ∃ a : Ypk, Pale w a k ∧ a.playY = qBand.total f :=
  readout h (qBand.total_star _) TrainBound.total vert_intQ Packet.playY_intQ

end TrackFit
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
