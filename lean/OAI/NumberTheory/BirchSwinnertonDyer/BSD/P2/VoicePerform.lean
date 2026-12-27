module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Damp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Slots on packets

Use half-open stripes as well; muted agrees with that of a pulse.
At active width this is exactly the specialized packet kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2
open H SharedCat
variable {A : Arith}
open Film

variable {F : Level}

lemma Film.Stripe.pulse_ae (I : Stripe F) {a} (ha : 0 < a) :
    (I.box ha).pulse F I.g =ᵐ[volume] I.packet a :=
  ((I.box ha).pulse_ae_eq F I.g).trans (.of_forall (I.pole_inr a))

namespace Tape

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable (I : Stripe F) {a b : ℝ}

omit [H.Good A] in
lemma spoken_zero : T.Spoken 0 where
  nonneg := le_rfl
  rational w := by rw [T.kernel_zero]; exact rational_top _
  limit := ⟨0, by simp [deg_eq_zero]⟩
  small := ⟨0, by simp⟩

omit [H.Good A] in
lemma Spoken.congr {T : Tape A} [T.Good] {p q : Profile}
    (hp : T.Spoken p) (hq : 0 ≤ q) (eq : p =ᵐ[volume] q) : T.Spoken q where
  nonneg := hq
  rational w := (T.kernel_congr w hp.nonneg hq eq).symm ▸ hp.rational w
  limit := by
    have nu : p.nu = q.nu :=
      integral_congr_ae (by filter_upwards [eq] with z hz; rw [hz])
    simpa only [T.kernel_congr _ hp.nonneg hq eq, nu] using hp.limit
  small := by
    obtain ⟨x,h⟩ := hp.small
    refine ⟨x, ?_⟩
    filter_upwards [eq,h] with z hz hz'
    rwa [← hz]

lemma spoken_packet (ha : 0 ≤ a) : T.Spoken (I.packet a) := by
  rcases ha.eq_or_lt with ha|ha
  · simpa [← ha] using T.spoken_zero
  · exact (T.spoken_pulse ..).congr (I.packet_nonneg ha.le) (I.pulse_ae ha)

lemma degree_packet_le (ha : 0 ≤ a) (w) :
    deg (T.slot w (I.packet a)) ≤
      (I.packet a).nu * (w + T.rates (some F) * a * I.len⁻¹) := by
  have hp := T.spoken_packet I ha
  rw [hp.slot_degree, add_comm, ← le_sub_iff_add_le]
  apply le_of_tendsto hp.tendsto
  filter_upwards [eventually_ge_atTop (a*I.len)] with v hv
  rw [T.kernel_packet _ _ ha, I.nu_packet]
  exact (sub_le_sub_right (T.K_cost I ha hv) _).trans_eq (by ring)

variable {w : ℝ}

lemma muted_pulse (B : FreqBox) (g : F.G) (d w) :
    T.muted d w (B.pulse F g) = T.muted d w ((Stripe.ofBox B g).packet B.h) :=
  (T.spoken_pulse B F g).muted_congr
    (T.spoken_packet _ B.pos.le).toEcho ((Stripe.ofBox B g).pulse_ae B.pos)

lemma muted_packet (ha : 0 ≤ a) {r} (hw : a * logPeriod r ≤ w)
    {d : Depth A} {D} (hd : d ≤ A.shiftP r D) :
    T.muted d w (I.packet a) = d.spec (T.K w I a) := by
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha, I.packet_zero, T.K_zero, d.spec_top]
    exact top_unique (by simpa only [T.kernel_zero, d.spec_top] using T.spec_le_muted d w 0)
  · rw [show I = Stripe.ofBox (I.box ha) I.g from rfl]
    change T.muted _ _ ((Stripe.ofBox ..).packet (I.box ha).h) = _
    rw [← T.muted_pulse,
      muted_eq_spec (T.iso_red_toSlot_pulse (I.box ha) F I.g hw hd), T.kernel_pulse]
    rfl

lemma muted_cross {v : FPlace F} (hu : F.Unram v.p) (i : ℤ)
    (ha : 0 ≤ a) (hab : a ≤ b) {d : Depth A}
    (hd : d ≤ A.shiftAt F (.finite v)
      (min (Real.exp I.x) (Real.exp (I.shift (F.jump v i)).x) *
        logPeriod v.p * (b - a))) (w) :
    T.muted d w ((I.shift (F.jump v i)).packet b) ≤ T.muted d w (I.packet a) := by
  obtain ⟨r,h⟩ := exists_ne v.p
  have bp := hd.trans (A.shiftAt_le_shiftP ..)
  have off (D) := Depth.Coprm.of_le_left (A.shiftP_coprm h.symm _ D) bp
  let u := max w (max (a * logPeriod v.p) (b * logPeriod v.p))
  have hi : w ≤ u := le_max_left ..
  have hb := ha.trans hab
  rw [← (T.spoken_packet _ hb).pull_radix_muted r hi off,
      ← (T.spoken_packet I ha).pull_radix_muted r hi off]
  have ha' : a * logPeriod v.p ≤ u := le_max_of_le_right (le_max_left ..)
  have hb' : b * logPeriod v.p ≤ u := le_max_of_le_right (le_max_right ..)
  rw [T.muted_packet _ hb hb' bp, T.muted_packet I ha ha' bp]
  exact Subobject.pull_mono _ (T.K_cross I hu i ha hab hb' hd)

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
