module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Desc

/-!
# Nearby endpoints and lanes

A lane induces an arrow asymptotically an isomorphism. Not assuming
the host has bounded rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {s t u v : ∀ i, (C i).Slice}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

/-- Tending to zero distance. -/
abbrev Close (U : Ultrafilter ι) (A B : ∀ i, (C i).Cut) : Prop :=
  Tendsto (fun i => dist (A i) (B i)) U (𝓝 0)

namespace Close
variable {A' B' : ∀ i, (C i).Cut}

theorem refl (U : Ultrafilter ι) (A : ∀ i, (C i).Cut) : Close U A A := by
  simpa only [Close, dist_self] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (U : Filter ι)))

theorem tendsto (h : Close U A B) : Tendsto (fun i => dist (A i) (B i)) U (𝓝 0) := h

theorem symm (h : Close U A B) : Close U B A :=
  h.tendsto.congr' (.of_forall fun _ => dist_comm ..)

theorem of_dist_le {r : ι → ℝ} (h : Tendsto r U (𝓝 0))
    (e : ∀ᶠ i in (U : Filter ι), dist (A i) (B i) ≤ r i) : Close U A B :=
  squeeze_zero' (.of_forall fun _ => dist_nonneg) e h

theorem of_eq (e : ∀ᶠ i in (U : Filter ι), A i = B i) : Close U A B :=
  tendsto_const_nhds.congr' (by
    filter_upwards [e] with i ei
    rw [ei, dist_self])

theorem tendsto_add (h : Close U A B) (k : Close U A' B') :
    Tendsto (fun i => dist (A i) (B i) + dist (A' i) (B' i)) U (𝓝 0) := by
  simpa only [add_zero] using h.tendsto.add k.tendsto

theorem trans (h : Close U A B) (k : Close U B A') : Close U A A' :=
  of_dist_le (h.tendsto_add k) (.of_forall fun _ => dist_triangle ..)

theorem cong (h : Close U A B)
    (e : ∀ᶠ i in (U : Filter ι), A i = A' i) (d : ∀ᶠ i in (U : Filter ι), B i = B' i) :
    Close U A' B' :=
  (of_eq e).symm.trans (h.trans (of_eq d))

theorem inf (h : Close U A A') (k : Close U B B') :
    Close U (fun i => A i ⊓ B i) (fun i => A' i ⊓ B' i) :=
  of_dist_le (h.tendsto_add k) (.of_forall fun _ => d1_inf_le ..)

theorem sup (h : Close U A A') (k : Close U B B') :
    Close U (fun i => A i ⊔ B i) (fun i => A' i ⊔ B' i) :=
  of_dist_le (h.tendsto_add k) (.of_forall fun _ => d1_sup_le ..)

theorem map (h : Close U A B) (f : ∀ i, (C i).Arr) :
    Close U (fun i => (f i).map (A i)) (fun i => (f i).map (B i)) :=
  of_dist_le h.tendsto (.of_forall fun _ => Arr.dist_map_le ..)

theorem comap (h : Close U A B) (f : ∀ i, (C i).Arr) :
    Close U (fun i => (f i).comap (A i)) (fun i => (f i).comap (B i)) :=
  of_dist_le h.tendsto (.of_forall fun _ => Arr.dist_comap_le ..)

theorem pull (h : Close U A B) (s : ∀ i, (C i).Slice) :
    Close U (fun i => (s i).pull (A i)) (fun i => (s i).pull (B i)) :=
  of_dist_le h.tendsto (.of_forall fun _ => Slice.dist_pull_le ..)

theorem push (h : Close U A B) (s : ∀ i, (C i).Slice) :
    Close U (fun i => (s i).push (A i)) (fun i => (s i).push (B i)) :=
  of_dist_le h.tendsto (.of_forall fun _ => Slice.dist_push_le ..)

theorem tendsto_sub_len (h : Close U A A') :
    Tendsto (fun i => len (A i) - len (A' i)) U (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  rw [Real.dist_eq, sub_zero]
  exact abs_sub_le_d1 ..

theorem tendsto_gap (h : Close U A A') (k : Close U B B')
    {r : ℝ} (t : Tendsto (fun i => gap (A i) (B i)) U (𝓝 r)) :
    Tendsto (fun i => gap (A' i) (B' i)) U (𝓝 r) := by
  have g := t.sub (h.tendsto_sub_len.sub (h.inf k).tendsto_sub_len)
  rw [sub_zero, sub_zero] at g
  refine g.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [gap_eq, gap_eq, sub_sub_sub_comm (len (A i)) (len (A' i)), sub_sub_cancel]

end Close

namespace Near

theorem lo_close (h : Near U s t) : Close U (fun i => (s i).lo) (fun i => (t i).lo) := h.lo
theorem hi_close (h : Near U s t) : Close U (fun i => (s i).hi) (fun i => (t i).hi) := h.hi

theorem refl (vs : ∀ᶠ i in (U : Filter ι), (s i).Valid) : Near U s s :=
  ⟨vs, vs, .of_forall fun _ => rfl, Close.refl .., Close.refl ..⟩

theorem symm (h : Near U s t) : Near U t s :=
  ⟨h.tgt, h.src, h.host.mono fun _ e => e.symm, h.lo_close.symm, h.hi_close.symm⟩

theorem trans (h : Near U s t) (k : Near U t u) : Near U s u :=
  ⟨h.src, k.tgt, (h.host.and k.host).mono fun _ e => e.1.trans e.2,
    h.lo_close.trans k.lo_close, h.hi_close.trans k.hi_close⟩

theorem same (e : ∀ᶠ i in (U : Filter ι), (s i).Same (t i)) : Near U s t :=
  ⟨e.mono fun _ h => h.src, e.mono fun _ h => h.tgt, e.mono fun _ h => h.host,
    Close.of_eq (e.mono fun _ h => h.lo), Close.of_eq (e.mono fun _ h => h.hi)⟩

theorem dist_rk (h : Near U s t) :
    Tendsto (fun i => dist (s i).obj.rk (t i).obj.rk) U (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((h.src.and h.tgt).mono fun _ e => e.1.dist_rk e.2) (h.hi_close.tendsto_add h.lo_close)

theorem fits [Small.{1} ι] [UPTheory] (h : Near U s t)
    (hs : UP.Fits U (fun i => (s i).obj)) : UP.Fits U (fun i => (t i).obj) :=
  .of_tendsto ((UP.ob_rk hs).congr_dist h.dist_rk)

/-- Clamp an upper-host cut between endpoints. Nearness of endpoints
carries over to corresponding clamps. -/
theorem clamp (h : Near U s t) (q : Close U A B) :
    Close U (fun i => (s i).pull ((s i).push (A i)))
      (fun i => (t i).pull ((t i).push (B i))) :=
  ((q.inf h.hi_close).sup h.lo_close).cong
    (h.src.mono fun _ v => (v.pull_push' _).symm) (h.tgt.mono fun _ v => (v.pull_push' _).symm)

theorem move (h : Near U s t) (A : ∀ i, (C i).Cut) :
    Close U (fun i => (s i).pull (A i))
      (fun i => (t i).pull ((t i).push ((s i).pull (A i)))) :=
  Close.trans (Close.of_eq (h.src.mono fun _ v =>
    (v.pull_push (Slice.lo_le_pull ..) (Slice.pull_le_hi ..)).symm))
    (h.clamp (Close.refl U (fun i => (s i).pull (A i))))

end Near

namespace Lane

theorem refl (vs : ∀ᶠ i in (U : Filter ι), (s i).Valid) : Lane U s s :=
  ⟨.refl vs, .of_forall fun _ => le_rfl, .of_forall fun _ => le_rfl⟩

theorem trans (h : Lane U s t) (k : Lane U t u) : Lane U s u :=
  ⟨h.near.trans k.near, (h.lo.and k.lo).mono fun _ e => e.1.trans e.2,
    (h.hi.and k.hi).mono fun _ e => e.1.trans e.2⟩

theorem same (e : ∀ᶠ i in (U : Filter ι), (s i).Same (t i)) : Lane U s t :=
  ⟨.same e, e.mono fun _ h => h.lo.le, e.mono fun _ h => h.hi.le⟩

theorem over (h : Lane U s t) :
    ∀ᶠ i in (U : Filter ι), (s i).Over (t i) (s i).host.id (via s t i) := by
  filter_upwards [h.near.src, h.near.tgt, h.near.host, h.lo, h.hi] with i vs vt e a b
  exact (vs.span_id vt e a b).over

theorem on (h : Lane U s t) :
    ∀ᶠ i in (U : Filter ι), via s t i :ₒ (s i).obj ⟶ (t i).obj :=
  h.over.mono fun _ o => o.obj

theorem via_comp (h : Lane U s t) (k : Lane U t u) :
    ∀ᶠ i in (U : Filter ι), via t u i ⊚ via s t i = via s u i := by
  filter_upwards [h.over, k.over] with i a b
  exact (b.id_comp a).act.symm

theorem ker (h : Lane U s t) :
    Tendsto (fun i => len (via s t i).ker) U (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => Cut.len_nonneg _) ?_ h.near.symm.lo
  filter_upwards [h.over] with i hi
  have a := hi.src_sub_len
  rw [← hi.obj.src, ← Arr.len_add_ker, add_sub_cancel_left] at a
  exact a.trans (gap_le_d1 ..)

theorem coker (h : Lane U s t) :
    Tendsto (fun i => (via s t i).tgt.rk - len (via s t i)) U (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => sub_nonneg.mpr (Arr.len_le_tgt _)) ?_
    h.near.symm.hi
  filter_upwards [h.over] with i hi
  rw [hi.obj.tgt]
  exact hi.tgt_sub_len.trans (gap_le_d1 ..)

theorem iso [Small.{1} ι] [UPTheory] (h : Lane U s t)
    (hs : UP.Fits U (fun i => (s i).obj)) : (UP.arr U (via s t)).Iso :=
  UP.Denom.iso ⟨.of_on hs (h.near.fits hs) h.on, h.ker, h.coker⟩

end Lane

variable [∀ i, (C i).Ab]

/-- Interval whose endpoints are the meets of the respective endpoints. -/
def meet (s t : ∀ i, (C i).Slice) (i : ι) : (C i).Slice :=
  (s i).host.slice ((s i).lo ⊓ (t i).lo) ((s i).hi ⊓ (t i).hi)

namespace Near
variable (h : Near U s t)
include h

theorem meet_lo : ∀ᶠ i in (U : Filter ι), (meet s t i).lo = (s i).lo ⊓ (t i).lo :=
  h.src.mono fun _ vs =>
    Ob.lo_slice (inf_le_inf (Slice.lo_le_hi _) (Slice.lo_le_hi _))
      (inf_le_left.trans vs.hi_le)

theorem meet_hi : ∀ᶠ i in (U : Filter ι), (meet s t i).hi = (s i).hi ⊓ (t i).hi :=
  h.src.mono fun _ vs => Ob.hi_slice (inf_le_left.trans vs.hi_le)

theorem meet_left : Lane U (meet s t) s where
  near := {
    src := .of_forall fun _ => Ob.valid_slice ..
    tgt := h.src
    host := .of_forall fun _ => rfl
    lo := ((Close.refl U (fun i => (s i).lo)).inf h.symm.lo_close).cong
      (h.meet_lo.mono fun _ e => e.symm) (.of_forall fun _ => inf_idem _)
    hi := ((Close.refl U (fun i => (s i).hi)).inf h.symm.hi_close).cong
      (h.meet_hi.mono fun _ e => e.symm) (.of_forall fun _ => inf_idem _)
  }
  lo := h.meet_lo.mono fun _ e => e.le.trans inf_le_left
  hi := h.meet_hi.mono fun _ e => e.le.trans inf_le_left

theorem meet_right : Lane U (meet s t) t where
  near := h.meet_left.near.trans h
  lo := h.meet_lo.mono fun _ e => e.le.trans inf_le_right
  hi := h.meet_hi.mono fun _ e => e.le.trans inf_le_right

theorem meet_span (k : Near U u v)
    (a : ∀ᶠ i in (U : Filter ι), (s i).Span (u i) (f i))
    (b : ∀ᶠ i in (U : Filter ι), (t i).Span (v i) (f i)) :
    ∀ᶠ i in (U : Filter ι), (meet s t i).Span (meet u v i) (f i) := by
  filter_upwards [a,b,h.meet_lo,h.meet_hi,k.meet_lo,k.meet_hi] with i ai bi c d e g
  refine ⟨Ob.valid_slice .., Ob.valid_slice .., ai.arr, ?_, ?_⟩
  · rw [c, e]
    exact le_inf (((f i).map_mono inf_le_left).trans ai.lo)
      (((f i).map_mono inf_le_right).trans bi.lo)
  · rw [d, g]
    exact le_inf (((f i).map_mono inf_le_left).trans ai.hi)
      (((f i).map_mono inf_le_right).trans bi.hi)

end Near
end OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
