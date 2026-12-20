module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Receiver

/-!
# Prefix kernel estimate

The approximation to W(s) is the prefix-supported part of the slot image
in tape width n*s. Bound rank and cost; bound the missed length of each gate
by cost plus generic image gap.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (D : Drum W)

/-- Tape image of slot subcut. -/
def traceSlot (V : Thread W) (B : Box) (w : ℝ) :=
  (D.ev B w).map (V B w)

/-- Reading prefix-supported part. -/
def parcel (w s : ℝ) (X : W.G.Back.Cut) :=
  D.tape.rev.last s w X

variable [W.Here] [BackAPI] {D} {B : Box} {w s : ℝ} {X : W.G.Back.Cut}
  {V : Thread W} {a : ℝ}

section
variable (v : D.Stitched V a) (h : D.Good)
include v h

lemma Stitched.reg_trace (B w) : W.Regular (D.T w) (D.traceSlot V B w) :=
  h.regular_map_ev ((v.stable B).regular w)

omit [BackAPI] in
lemma Stitched.len_trace (B w) : OAI.NumberTheory.HeckeWeil.AR.len (D.traceSlot V B w) ≤ D.ρ * B.mass * a := by
  rw [←h.rank_S B w, ←v.len B w]
  exact Arr.len_map_le ..

lemma Stitched.tree_trace (B) : D.tape.rev.Tree (D.traceSlot V B) := by
  refine Reel.tree_of (fun _ => (v.reg_trace h B _).le) ?_ ?_
  · intro u w hu l
    change (D.tape.suf w u).map _ = _
    rw [traceSlot, traceSlot, ←Arr.map_comp, h.suf_ev, Arr.map_comp,
      (v.stable B).p l]
  · intro u w hu l
    change (D.tape.pre w u).map _ ≤ _
    rw [traceSlot, traceSlot, ←Arr.map_comp, h.pre_ev, Arr.map_comp,
      (v.stable B).q l]

lemma Stitched.len_parcel (B : Box) (hs : 0 ≤ s) (n : ℕ) :
    n * OAI.NumberTheory.HeckeWeil.AR.len (D.parcel (n*s) s (D.traceSlot V B (n*s))) ≤ D.ρ * B.mass * a := by
  apply le_trans _ (v.len_trace h B (n*s))
  suffices ∀ k : ℕ, k*s ≤ n*s →
      k * OAI.NumberTheory.HeckeWeil.AR.len (D.parcel (n*s) s (D.traceSlot V B (n*s))) ≤ OAI.NumberTheory.HeckeWeil.AR.len (D.traceSlot V B (k*s))
    from this n le_rfl
  intro k hk
  induction k with
  | zero => simpa using (D.traceSlot V B 0).len_nonneg
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hk
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    have hs' : s ≤ k*s+s := le_add_of_nonneg_left (by positivity)
    have hle := len_mono ((v.tree_trace h B).last_anti h.tape.rev hs hs' hk)
    rw [(v.tree_trace h B).len_last h.tape.rev hs hs', add_sub_cancel_right] at hle
    exact add_le_of_le_sub_right (by
      apply (ih (by linarith)).trans
      exact le_sub_comm.mp hle)

end

section
variable (h : D.Good) (hs : 0 ≤ s) (hw : s ≤ w)
include h

private lemma Good.put_on (s w) :
    D.btape.rev.put s w :ₒ (D.T s).back ⟶ (D.T w).back := by wt

include hs hw

private lemma Good.parcel_eq (X) :
    (W.H (D.T s)).full ⊓ (W.Harr (D.btape.rev.put s w)).comap X =
      D.parcel w s X := by
  rw [inf_eq_right.mpr (by wt), h.Harr_rev_put hs hw]
  rfl

lemma Good.reg_parcel (x : W.Regular (D.T w) X) :
    W.Regular (D.T s) (D.parcel w s X) := by
  rw [parcel, Reel.last, ←h.Harr_rev_put hs hw]
  exact x.comap (h.bundle_T _) (h.put_on s w)

lemma Good.cost_parcel (x : W.Regular (D.T w) X) :
    W.cost (D.T s) (D.parcel w s X) ≤ W.cost (D.T w) X := by
  have z := (h.neutral s).free_full
  have c := z.map_submod x (h.put_on s w)
  rw [h.parcel_eq hs hw, z.cost, zero_add] at c
  exact le_trans (le_add_of_nonneg_right
    ((x.sup (z.map (h.neutral _) (h.put_on ..)).toRegular).cost_nonneg (h.neutral _))) c

lemma Good.miss_parcel [BackLocal] (x : W.Regular (D.T w) X)
    (v : D.Stitched V a) (B) {d} (hd : 0 ≤ d) :
    D.miss V s s B d (D.parcel w s X) ≤
      W.cost (D.T w) X + d * gap (D.traceSlot V B w) X := by
  have z := (h.neutral s).free_full
  have c := z.charge x (h.put_on s w) D.v hd
    (U := D.arrival d B (V B) s s) (by
      rw [D.v.bar_full hd (h.bundle_T _)]
      exact h.arrival_le ..)
  rw [h.parcel_eq hs hw, z.cost, (v.stable B).arrival_padding h hd hs le_rfl hw] at c
  have k := v.reg_trace h B w
  have l : D.arrival d B (V B) w s ≤ D.v.bar d (D.T w) (D.traceSlot V B w) :=
    (Arr.map_mono _ (D.gate_le_bar ..)).trans ((W.extended _).map_bar hd
      ((v.stable B).regular w).toBHost k.toBHost (h.bev_on ..) le_rfl)
  refine (sub_le_iff_le_add.mp c).trans (add_le_add ?_ ?_)
  · exact le_trans (sub_le_self _
      ((x.sup (z.map (h.neutral _) (h.put_on ..)).toRegular).cost_nonneg (h.neutral _)))
      (add_le_of_nonpos_left (sub_nonpos.mpr ((h.reg_parcel hs hw x).cost_nonneg (h.neutral _))))
  · exact ((D.v.strict_bred hd (D.T w)).gap_mono_left (by wt) l _).trans
      ((normal _).gap_bar_le hd k.toBHost x.toBHost)

end

open Filter Topology

variable [BackLocal] [DrumAPI]

def dent (D : Drum W) (B : Box) := B.highDepth D.p B.mass * (D.ρ * B.mass)

lemma Good.dent (h : D.Good) (hw : 0 ≤ w) (x : W.Regular (D.S B w) X) :
    -(D.dent B) ≤ W.cost (D.S B w) X := by
  apply le_trans _ (h.le_cost h.p_mem hw x)
  unfold Drum.dent
  rw [neg_le_neg_iff, ←h.rank_S B w, ←W.rk_H]
  exact mul_le_mul_of_nonneg_left (len_mono x.le) (B.highDepth_nonneg _ B.mass_nonneg)

lemma Coherent.trace_low (v : D.Coherent V a) (h : D.Good) (B : Box) (hw : 0 ≤ w) :
    Tendsto (fun t => W.cost (D.T w) (D.traceSlot V (B.translate t) w)) atBot (𝓝 0) := by
  have bound (A) : W.cost (D.T w) (D.traceSlot V A w) ≤ D.cost A (V A) w + D.dent A := by
    have z := (v.stable A).regular w
    have c := z.cost_map_le (h.bundle_T _) (h.bev_on A w)
    rw [←sub_le_iff_le_add, ←neg_add_eq_sub]
    exact (add_le_add
      (h.dent hw (z.inf ((h.bundle_S ..).regular_ker (h.src_bev A w)))) le_rfl).trans c
  have tiny : Tendsto (fun t => D.dent (B.translate t)) atBot (𝓝 0) := by
    simpa [dent, Box.highDepth, Box.band_translate, Band.nuHi_translate] using
      (((Real.tendsto_exp_atBot.const_mul B.nuHi).const_mul
        (B.mass + B.h * logPrime D.p)).mul_const (D.ρ * B.mass))
  exact squeeze_zero
    (fun _ => (v.reg_trace h ..).cost_nonneg (h.neutral _)) (fun _ => bound _)
    (by simpa using (v.calm.tendsto h B w).add tiny)

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
