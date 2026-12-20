module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.PrefixBound
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Invoice
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Window

/-!
# Charging the gap of tape traces

From high slot A crossing to low B, the evaluation on A modulo the
trace on B vanishes locally. The generic gap multiplied by all
crossing depths is thus paid by the change in cut cost plus the
cost of the trace on B. We also include compatibility with split.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} [W.Here] [BackAPI] [BackLocal] [DrumAPI]
  {D : Drum W} {A B : Box}
  {V : Thread W} {a w : ℝ}

section
variable (h : D.Good) (v : D.Stitched V a)
include h v

private lemma consume (A : Box) (hw : 0 ≤ w) (U) (l : U ≤ V A w)
    (u : W.Regular (D.S A w) U) :
    W.cost (D.S A w) (V A w) - W.cost (D.S A w) U ≤
      A.highDepth D.p w * (len (V A w) - len U) + (D.cost A (V A) 0 + D.dent A) := by
  have hd := h.drop_sub_le_high h.p_mem hw u ((v.stable A).regular w) l
  rw [drop, drop, (v.stable A).p hw, sub_zero] at hd
  unfold cost
  linarith only [hd, h.dent le_rfl (h.regular_map_del u D.p 0)]

/-- A crossing prime pays for all computations of tape trace modulo low trace. -/
def PaidTrace (D : Drum W) (V : Thread W) (p : Nat.Primes) : Prop :=
  ∀ ⦃A B : Box⦄, A.h ≤ B.h → p ∈ B.window A → ∀ w,
    ((W.place p).bredArr (B.windowDepth A p) (D.bev A w)).map
      (D.bar p (B.windowDepth A p) A w (V A w)) ≤
      (W.place p).bar (B.windowDepth A p) (D.T w) (D.traceSlot V B w)

lemma trace_charge (hw : 0 ≤ w) (hab : A.h ≤ B.h)
    (paid : ∀ p ∈ B.window A, D.PaidTrace V p) :
    ((∑ p ∈ B.window A, B.windowDepth A p) - A.highDepth D.p w) *
      gap (D.traceSlot V A w) (D.traceSlot V B w) ≤
    D.cost A (V A) 0 + D.dent A + W.cost (D.T w) (D.traceSlot V B w) := by
  let Y := D.traceSlot V B w
  let U := V A w ⊓ (D.ev A w).comap Y
  have x := (v.stable A).regular w
  have y := v.reg_trace h B w
  have u : W.Regular (D.S A w) U :=
    x.inf (h.regular_comap_ev y A)
  have e : gap (D.traceSlot V A w) Y = len (V A w) - len U :=
    Arr.gap_map _ ((h.src_ev ..).symm ▸ x.le) _
  rw [e, sub_mul, Finset.sum_mul, sub_le_iff_le_add]
  apply le_trans (Invoice.pay (h.bev_on A w) x y (h.neutral _) (U := U) rfl (fun p hp =>
    Invoice.full x u (Box.windowDepth_nonneg hab p) (paid p hp hab hp w)))
  linarith only [consume h v A hw U inf_le_left u]

end

omit [BackLocal] in
lemma Coherent.paidTrace (v : D.Coherent V a) (h : D.Good) :
    ∀ᶠ p in cofinite, D.PaidTrace V p := by
  have e : ∀ᶠ p in cofinite, p ∈ D.primes := D.primes.cofinite
  filter_upwards [e,v.crossing] with p hp hc
  intro A B hab hw w
  let C := B.withBand (A.band.translate (-logPrime p))
  have hcb : C ≤ B := ⟨(Box.mem_window ..).mp hw, le_rfl⟩
  have hd := Box.windowDepth_nonneg hab p
  have hi : D.Down p (B.windowDepth A p) A C := by
    refine ⟨hp, hd, ⟨⟨-1, by simp; rfl⟩, hab, ?_⟩, rfl⟩
    have hlo : C.nuLo ≤ A.nuLo :=
      Real.exp_le_exp.mpr (by simp [C, (logPrime_pos p).le])
    rw [min_eq_right hlo, Box.windowDepth_eq]
    exact le_rfl
  rwₒ [←h.ev_cross hp hd hi.align.cross, ←h.bev_bup hcb, Place.bredArr_comp,
    Arr.map_comp, Arr.map_comp]
  exact (Arr.map_mono _ ((Arr.map_mono _ (hc hi w)).trans
      ((W.extended _).map_bar hd ((v.stable C).regular w).toBHost
        ((v.stable B).regular w).toBHost (h.bup_on ..) (v.up hcb w)))).trans
    ((W.extended _).map_bar hd ((v.stable B).regular w).toBHost
      (v.reg_trace h B w).toBHost (h.bev_on ..) le_rfl)

omit [BackAPI] [BackLocal] [DrumAPI] in
private lemma gap_join {C : Sheet} [C.Length] {ι : Type}
    (S : Finset ι) (X : ι → C.Cut) (Y) :
    gap (S.sup X) Y ≤ ∑ i ∈ S, gap (X i) Y := by
  induction S using Finset.cons_induction with
  | empty => simp [gap]
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sum_cons]
    exact le_trans (by simpa using gap_sup_le (X i) (s.sup X) Y Y)
      (add_le_add le_rfl ih)

omit [BackLocal] in
lemma Stitched.trace_split (v : D.Stitched V a) (h : D.Good)
    {ι : Type} [Fintype ι] {C : ι → Box} (hs : A.Split C) (w) (Y) :
    gap (D.traceSlot V A w) Y ≤ ∑ i, gap (D.traceSlot V (C i) w) Y := by
  rw [traceSlot, ←(v.splits h A).split hs, Arr.map_finset_sup]
  exact (gap_join ..).trans (Finset.sum_le_sum fun i _ => by
    rw [traceSlot, ←Arr.map_comp, h.ev_up (hs.le i)])

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
