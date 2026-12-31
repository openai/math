module

public import OAI.NumberTheory.Langlands.BlochKato.SR.MintRig
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI
import OAI.NumberTheory.Langlands.UltraRealization.RecoveryReplay
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.BlochKato.SR.Relay.RelayExchange
import OAI.NumberTheory.Langlands.BlochKato.SR.Illuminate
import OAI.NumberTheory.Langlands.BlochKato.SR.Layer.AllPane

/-!
# A rig can walk

The response recovered by HS replay is also recovered at moving
station points, by stability of the probe readout. This yields all
the fare expressions needed for tickets.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.MintRig
open Filter
open scoped Topology RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {A : MintRig R D}

structure Roll (A : MintRig R D) (w : D.X → R.M.Space) where
  ch : A.I → ℝ
  cv : A.I → ℝ
  recovers : A.path.RecoversPair D.d (fun i => (A.B i).d) ch cv
  P : HS.Replay A.U D.d (fun i => (A.B i).d)
  replay : A.path.IsReplay P ch cv
  playback : P.Playback w (fun i => (A.B i).w) 0
  o : D.X
  ho : o ∈ D.d.dom

lemma roll (A : MintRig R D) [HS.TraceAPI] : ∃ w, Nonempty (Roll A w) := by
  obtain ⟨ch,cv,h⟩ := A.grades
  obtain ⟨P,hp⟩ := h.exists_replay
  have ready : P.Ready (fun i => (A.B i).w) 0 := by
    intro c hc
    filter_upwards [A.intercept c hc] with i hi
    refine HS.TraceAPI.mono (A.law i).trace ?_
    simpa only [hp.r, A.units, inv_one, one_pow, one_mul]
  obtain ⟨w,hw⟩ := HS.TraceAPI.replay _ ready
  obtain ⟨o,ho⟩ := D.d.nonempty
  exact ⟨w, ⟨ch,cv,h,P,hp,hw,o,ho⟩⟩

namespace Roll

open Analysis.Langlands

variable {w : D.X → R.M.Space} (r : Roll A w)

abbrev point (x) (i) := r.P.play i x
abbrev path := A.path.LiftsPair D.d (fun i => (A.B i).d) r.ch r.cv

lemma point_path {x} (hx : x ∈ D.d.dom) : r.path (r.point x) x := by
  have h := r.replay.realizes x
  have e := r.P.mem hx
  refine ⟨⟨h, hx.1, e.mono fun i hi => hi.1, ?_⟩, ⟨h, hx.2, e.mono fun i hi => hi.2, ?_⟩⟩
  · simpa [UltraRealization.value, r.replay.horiz, r.replay.r, A.units] using r.P.h hx
  · simpa [UltraRealization.value, r.replay.vert, r.replay.r, A.units] using r.P.v hx

def offset i := (A.B i).w (r.point r.o i) - w r.o

lemma probe {x u} (h : r.path u x) (z : R.M.Space) :
    Tendsto (fun i => ⟪z, (A.B i).w (u i) - r.offset i⟫) A.U.f (𝓝 ⟪z, w x⟫) := by
  have hx : x ∈ D.d.dom := ⟨h.h.fin, h.v.fin⟩
  have n := r.playback.near hx (r.replay.imits h)
  simp only [r.replay.r, A.units, inv_one, one_pow, div_one] at n
  have n' : Tendsto (fun i => (A.B i).w (u i) - (A.B i).w (r.point x i)) A.U.f (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [dist_eq_norm] using n
  have d := r.playback.weak hx r.ho z
  simp only [r.replay.r, A.units, inv_one, one_pow, div_one] at d
  have j := ((n'.inner (tendsto_const_nhds (x:=z))).add d).add_const ⟪w r.o,z⟫
  simp only [← inner_add_left, zero_add, point, sub_add_sub_cancel, sub_add_cancel] at j
  rw [real_inner_comm]
  refine j.congr fun i => ?_
  rw [real_inner_comm]
  congr 1
  unfold offset point; abel

def shift : Age R.G →ₗ[ℝ] (A.I → ℝ) where
  toFun f i := Age.V f * r.ch i + Age.H f * r.cv i - ⟪R.M.vec f, r.offset i⟫
  map_add' := by intros; ext; simp [inner_add_left]; ring
  map_smul' := by intros; ext; simp [real_inner_smul_left]; ring

lemma fare {x u} (h : r.path u x) (f : Age R.G) :
    Tendsto (fun i => (A.B i).fare f (u i) - r.shift f i) A.U.f (𝓝 (R.fare w f x)) := by
  refine (((h.h.tendsto.const_mul _).add (h.v.tendsto.const_mul _)).sub
    (r.probe h (R.M.vec f))).congr fun i => ?_
  simp [UltraRealization.value, A.units, Mint.fare, inner_sub_right, shift]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma z (j : Station D) : r.path (fun i => (A.relay.up j i).z) j.z :=
  r.recovers.lifts_mix_prox j.ha j.hb (A.path.realizes_rep j.x) zero_lt_one

lemma mid (x y) : A.path.Realizes (fun i => interp (r.point x i) (r.point y i) (1/2))
    (interp x y (1/2)) :=
  (r.replay.realizes x).interp (r.replay.realizes y) (by norm_num) (by norm_num)

lemma gap {x y} (hx : x ∈ D.d.dom) (hy : y ∈ D.d.dom) :
    Lower A.U.f (fun i => ((A.B i).d.h (r.point x i) + (A.B i).d.h (r.point y i))/2 -
      (A.B i).d.h (interp (r.point x i) (r.point y i) (1/2)))
      ((D.d.h x + D.d.h y)/2 - D.d.h (interp x y (1/2))) := by
  have hx' := (r.point_path hx).h
  have hy' := (r.point_path hy).h
  have h : Lower A.U.f
      (fun i => -(A.path.value (fun i => (A.B i).d.h) r.ch i
        (interp (r.point x i) (r.point y i) (1/2))))
      (-D.d.h (interp x y (1/2))) := by
    intro a ha
    filter_upwards [r.recovers.h.eventually_lt (r.mid x y) (show D.d.h (interp x y (1/2)) < -a by linarith only [ha]),
      hx'.mem, hy'.mem] with i hi hi₁ hi₂
    have t := (hi ((A.B i).d.h.concave.1 hi₁ hi₂ (by norm_num) (by norm_num))).le
    simpa using neg_le_neg t
  refine ((Lower.of_tendsto ((hx'.tendsto.add hy'.tendsto).div_const 2)).add h).congr
    (.of_forall fun i => ?_)
  simp [UltraRealization.value, A.units]
  ring

lemma half {u x v y} (hx : A.path.Realizes u x) (hy : A.path.Realizes v y) :
    Tendsto (fun i => halfDist (u i) (v i)) A.U.f (𝓝 (halfDist x y)) :=
  ((A.relay.sep hx hy).pow 2).div_const 2

include r

lemma vgap (j : Station D) :
    Tendsto (fun i => (A.relay.up j i).vgap) A.U.f (𝓝 j.vgap) := by
  have hz := (r.z j).v
  have h := (r.recovers.v.M j.x j.hb).sub hz.tendsto
  simp only [UltraRealization.value, A.units, one_pow, one_mul, sub_sub_sub_cancel_right] at h
  exact ((h.const_mul j.b).add (half (A.path.realizes_rep j.x) hz.realizes)).sub
    (half (r.recovers.v.prox j.x j.hb) hz.realizes)

def walk : A.relay.Walk w where
  shift := r.shift
  intercept := A.intercept
  lift := r.point
  here := r.replay.realizes
  mem hx := r.P.mem hx
  fare f _ hx := r.fare (r.point_path hx) f
  mid := r.mid
  gap := r.gap
  p j := r.recovers.h.prox j.x j.ha
  q j := r.recovers.v.prox j.x j.hb
  z j := (r.z j).h.realizes
  S j := by
    have h := r.recovers.tendsto_surplus j.ha j.hb (A.path.realizes_rep j.x)
    simp only [A.units, one_pow, one_mul] at h
    exact h.div_const _
  vgap := r.vgap
  fare_z f j := r.fare (r.z j) f

end Roll

set_option backward.isDefEq.respectTransparency.types false in
/-- In the rig read spectral changes through all the HS probes.
Every station at once: inspect the deck and each mint at the respective
joint optimizers (mint uses station point lifted by the rig path). -/
@[expose] public def Reads (A : MintRig R D) (w : D.X → R.M.Space) : Prop :=
  ∀ (base j : Station D) (t : R.M.Space),
    Tendsto (fun i => ⟪t,
      (A.B i).w (A.relay.up j i).z - (A.B i).w (A.relay.up base i).z⟫)
      A.U.f (𝓝 ⟪t, w j.z - w base.z⟫)

public theorem watching [HS.TraceAPI] (A : MintRig R D) :
    ∃ w, A.Reads w ∧ HS.Trace D.d w 0 ∧ Nonempty (A.relay.Walk w) := by
  obtain ⟨w,⟨r⟩⟩ := A.roll
  refine ⟨w, fun base j t => ?_, r.playback.trace, ⟨r.walk⟩⟩
  simpa only [← inner_sub_right, sub_sub_sub_cancel_right] using
    (r.probe (r.z j) t).sub (r.probe (r.z base) t)

end OAI.NumberTheory.Langlands.BlochKato.SR.MintRig

namespace OAI.NumberTheory.Langlands.BlochKato.SR

/-- Also gives station readings all the way to the rig mints,
given *any* armada recovering the layer. -/
public theorem Armada.sighting [HS.TraceAPI]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : Spectrum ι} {D : Deck} {L : Layer R D}
    (A : Armada L) :
    ∃ w, L.Responds w ∧ A.rig.Reads w := by
  obtain ⟨w,h,tr,⟨W⟩⟩ := A.rig.watching
  exact ⟨w, ⟨tr, Relay.exchange W (A.light fun hf => ⟨L.allPane hf A.proj⟩)⟩, h⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
