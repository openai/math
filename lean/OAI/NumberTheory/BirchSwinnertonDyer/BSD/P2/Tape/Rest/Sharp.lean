module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Rest.Caps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.VoicePerform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H SharedCat Film

namespace Rest
open _root_.CategoryTheory CategoryTheory Real Set OrderDual

variable {A : Arith} {T : Tape A}
variable {σ : Shift A} {D w : ℝ} {p : Nat.Primes} {F : Level}
variable {I J : Stripe F} {H a b η l t : ℝ}

open MeasureTheory

variable [Shifts A] [P2.H.Good A] [T.Good]
variable {u s : ℝ}

/-- On a prime or one of its sectors. -/
def Sector (σ : Shift A) (p : Nat.Primes) : Prop :=
  σ = A.shiftP p ∨ ∃ (E : Level) (v : FPlace E), v.p = p ∧ σ = A.shiftAt E (.finite v)

omit [P2.H.Good A] in
lemma Sector.le (hp : Sector σ p) (D) : σ D ≤ A.shiftP p D := by
  rcases hp with rfl|⟨E,v,rfl,rfl⟩
  · exact le_rfl
  · exact A.shiftAt_le_shiftP E v D

private lemma transfer {R : Profile} (hr : T.Spoken R) (hle : σ D ≤ A.shiftP p D)
    (hw : w ≤ u) {v} (hv : w ≤ v) :
    (σ D).defect (T.slotRadix p w u R) =
      (σ D).defect (T.slotRadix p v (v + (u-w)) R) := by
  let z := v + (u-w)
  have hz : u ≤ z := by unfold z; linarith only [hv]
  obtain ⟨q,hq⟩ := exists_ne p
  have off (t) := Depth.Coprm.of_le_left (A.shiftP_coprm hq.symm D t) hle
  have j := congrArg (σ D).redMap (hr.slotRadix_comm p q hw hz
    (v' := v) (by dsimp [z]; ring))
  rw [Depth.redMap_comp,Depth.redMap_comp] at j
  have := hr.iso_red_slotRadix q hv off
  have := hr.iso_red_slotRadix q hz off
  have eq := congrArg (fun f => Limits.kernelSubobject f) j
  rw [Subobject.kernel_comp,Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr inferInstance,Subobject.pull_bot] at eq
  rw [Depth.defect, Depth.defect, eq, ← dist_bot_eq_size,
    ← dist_bot_eq_size (Limits.kernelSubobject _)]
  have hb : Subobject.pull ((σ D).redMap (T.slotRadix q w v R)) ⊥ = ⊥ := by
    rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff.mpr inferInstance]
  rw [← hb, (Torsion.isometry_pull _).dist_eq]

variable [ChainComplete A]

/-- Triangle kernel charged to slot loss. The argument can use the kernel
of evaluation, as comparison is exact on the depth here. -/
private lemma Active.charge (h : Active T σ D w p F H)
    (hw : w ≤ u) (ha : a ∈ Icc 0 H)
    {R : Profile} (hr : T.Spoken R) (hk : I.packet a =ᵐ[volume] R) :
    size (W T σ D u I l t a) - size (φ p w (W T σ D u I l t a)) ≤
      (σ D).defect (T.slotRadix p w u R) := by
  have mu {v} (j : Active T σ D v p F H) :
      X T σ D v I a = toDual (T.muted (σ D) v R) := by
    rw [← (T.spoken_packet I ha.1).muted_congr hr.toEcho hk,
      T.muted_packet _ ha.1 (j.fits ha.2) (j.at_p D)]
    rfl
  have xeq {v} (j : Active T σ D v p F H) :
      size (X T σ D v I a) = σ.weight * I.κ * a * D := by
    simpa only [P_full, inf_top_eq] using
      (j.grid I).rect ha (d := D) ⟨j.time,le_rfl⟩
  have g := h.larger hw
  apply (φ_loss_mono p w (g.W_le ha)).trans
  rw [xeq g, ← xeq h, ← dist_eq_size_sub (φ_packet hw ha.1), mu h, mu g]
  change dist (T.muted _ _ _) ((T.muted _ _ _).pull _) ≤ _
  rw [muted, muted, ← Subobject.pull_comp, ← Depth.redMap_comp,
    ← hr.eval_slotRadix p hw, Depth.redMap_comp, Subobject.pull_comp]
  apply (Torsion.dist_pull_le ..).trans
  rw [Subobject.pull_bot, dist_comm, dist_bot_eq_size]
  exact le_rfl

omit [P2.H.Good A] in
lemma Active.gap (h : Active T σ D w p F H) (e : Att p w u s)
    (ha : a ∈ Icc 0 H) (ht : a ≤ t-s)
    (hD : exp I.y * logPeriod p * t ≤ D) :
    size (W T σ D u I (logPeriod p) t a) -
      size (W T σ D w I (logPeriod p) (t-s) a) =
      σ.weight * I.ικ * logPeriod p * a * s := by
  have hp := logPeriod_pos p
  have hs := sub_le_self t e.nonneg
  rw [(h.larger e.le).area hp ha (ht.trans hs) hD, h.area hp ha ht
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hD)]
  ring

section
variable {R : Profile} (e : Att p w u s) (hu : F.Unram p) (ha : 0 ≤ a)
    (hr : T.Spoken R) (hk : I.packet a =ᵐ[volume] R)
include e hu ha hr hk

private lemma accounted (hp : Sector σ p)
    (hD : exp I.y * logPeriod p * (a+s) ≤ D) :
    σ.weight * I.ικ * logPeriod p * a * s ≤
      (σ D).defect (T.slotRadix p w u R) := by
  let v := max w ((a+s) * logPeriod p)
  rw [transfer hr (hp.le D) e.le (show w ≤ v from le_max_left ..)]
  have r : Att p v (v + (u-w)) s :=
    ⟨e.nonneg,by rw [add_sub_cancel_left, e.eq]⟩
  have hh := add_nonneg ha e.nonneg
  have h : Active T σ D v p F (a+s) :=
    ⟨le_trans (mul_nonneg (mul_nonneg (exp_pos _).le (logPeriod_pos _).le) hh) hD,
      hp.le,hu,hh,le_max_right ..⟩
  have hm : a ∈ Icc 0 (a+s) := ⟨ha,le_add_of_nonneg_right e.nonneg⟩
  rw [← h.gap r hm (by simp) hD]
  exact (sub_le_sub_left (size_mono (h.attenuate r le_rfl hm)) _).trans
    (h.charge r.le hm hr hk)

/-- Sharp finite upper depth on an unramified stripe (one color),
for every width of the slot and the full prime depth; defect is kernel
length. Applies also when formulated with the pulse rather than a
half-open packet. -/
lemma defect_prime (hD : exp I.y * logPeriod p * (a+s) ≤ D) :
    (A.shiftP p D).defect (T.slotRadix p w u R) =
      deg (T.slot u R) - deg (T.slot w R) ∧
    (A.shiftP p D).defect (T.slotRadix p w u R) =
      (A.shiftP p).weight * I.ικ * logPeriod p * a * s := by
  have lower := accounted e hu ha hr hk (Or.inl rfl) hD
  have hν : (I.packet a).nu = R.nu :=
    integral_congr_ae (by filter_upwards [hk] with z hz; rw [hz])
  have cost : deg (T.slot u R) - deg (T.slot w R) =
      (A.shiftP p).weight * I.ικ * logPeriod p * a * s := by
    rw [hr.slot_degree, hr.slot_degree, add_sub_add_right_eq_sub, ← sub_mul, e.eq,
      ← hν,I.nu_packet]
    simp [Arith.shiftP]
    ring
  have := hr.iso_generic_slotRadix p e.le
  have eq := le_antisymm (Depth.defect_le (A.shiftP p D) _) (cost.trans_le lower)
  exact ⟨eq,eq.trans cost⟩

open Filter in
lemma defect_sharp (hp : Sector σ p)
    (hD : exp I.y * logPeriod p * (a+s) ≤ D) :
    (σ D).defect (T.slotRadix p w u R) = σ.weight * I.ικ * logPeriod p * a * s := by
  have eq := (defect_prime e hu ha hr hk hD).2
  rcases hp with rfl|⟨E,v,hv,rfl⟩
  · exact eq
  -- Summing the sector inequalities gives equality, so each sector attains its bound.
  obtain ⟨S,hS⟩ : ∃ S : Finset (FPlace E), ∀ v, v ∈ S ↔ v.p = p := by
    have b : ∀ᶠ v : FPlace E in cofinite, v.p ≠ p :=
      FPlace.tendsto_p.eventually (show ∀ᶠ q in cofinite, q ≠ p by simp)
    have f : {v : FPlace E | ¬ v.p ≠ p}.Finite := b
    exact ⟨f.toFinset, by simp⟩
  have sm := A.sum_shiftAt_eq_shiftP E p S hS
  have mw : ∑ z ∈ S, (A.shiftAt E (.finite z)).weight = (A.shiftP p).weight := by
    simpa only [Depth.cost_sum, Shift.cost_apply _ zero_le_one, one_mul,mul_one]
      using congrArg Depth.cost (sm 1)
  refine ((Finset.sum_eq_sum_iff_of_le (fun z hz => accounted e hu ha hr hk
    (Or.inr ⟨E,z,(hS z).mp hz,rfl⟩) hD)).mp ?_ v ((hS v).mpr hv)).symm
  simp only [← Finset.sum_mul]
  rw [mw, ← Depth.defect_sum,sm,eq]
  · rw [hr.mass_slot,hr.mass_slot]
  · exact fun _ _ _ _ h => A.shiftAt_finite_coprm E h D D

end

namespace Active
variable (h : Active T σ D w p F H)
include h

private lemma full_aux (hp : Sector σ p)
    (e : Att p w u s) (ht : t ≤ H) (ha : a ∈ Icc 0 H) (hat : a ≤ t-s)
    (hD : exp I.y * logPeriod p * t ≤ D) :
    φ p w (W T σ D u I (logPeriod p) t a) =
      W T σ D w I (logPeriod p) (t-s) a := by
  apply eq_of_le_of_size_le (h.attenuate e ht ha)
  have hD' := (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hat)
    (mul_pos (exp_pos I.y) (logPeriod_pos p)).le).trans hD
  have sq := defect_sharp e h.unram ha.1 (T.spoken_packet I ha.1) (Filter.EventuallyEq.refl _ _)
    hp hD'
  rw [← h.gap e ha hat hD] at sq
  exact (sub_le_sub_iff_left _).mp
    ((h.charge e.le ha (T.spoken_packet I ha.1) (Filter.EventuallyEq.refl _ _)).trans_eq sq)

lemma full (hp : Sector σ p)
    (e : Att p w u s) (ht : t ≤ H) (ha : a ∈ Icc 0 H)
    (hD : exp I.y * logPeriod p * t ≤ D) :
    φ p w (W T σ D u I (logPeriod p) t a) =
      W T σ D w I (logPeriod p) (t-s) a := by
  rcases le_total a (t-s) with r|r
  · exact h.full_aux hp e ht ha r hD
  apply le_antisymm (h.attenuate e ht ha)
  rcases le_total (t-s) 0 with z|z
  · rw [h.vanish (logPeriod_pos p) ha z]
    exact bot_le
  have hb : t-s ∈ Icc 0 H := ⟨z,r.trans ha.2⟩
  refine (h.shrink (logPeriod_pos p) ha hb le_rfl).trans ?_
  rw [← h.full_aux hp e ht hb le_rfl hD]
  exact φ_mono ((h.larger e.le).age_mono (logPeriod_pos p) z r ha.2)

end Active
end Rest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
