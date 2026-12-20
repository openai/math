module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Tensor of aligned intervals

Provided upper endpoints stay close. In particular one may tensor with
any fixed bounded factor.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {s t u v : ∀ i, (C i).Slice}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
variable {D : Sheet} {F : (UP U C).Map D}
variable {l m n p : F.UPLink}

theorem Compat.whole (l : F.UPLink) : Compat l (fun i => (l.src i).whole) :=
  ⟨.of_forall fun _ => Ob.valid_whole _, .of_forall fun _ => rfl⟩

theorem Under.of_over_hi [F.PP] [D.Length] [F.LengthPreserving]
    (q : ∀ᶠ i in (U : Filter ι), (s i).Over (t i) (s i).host.id (f i))
    (hi : Close U (fun i => (s i).hi) (fun i => (t i).hi))
    (a : l.Arr m f l.tgt.id) :
    Under l s m t := by
  have h : Compat l s :=
    ⟨q.mono fun _ o => o.src, (a.host.and q).mono fun _ g => g.1.src.symm.trans g.2.obj.src⟩
  have k : Compat m t :=
    ⟨q.mono fun _ o => o.tgt, (a.host.and q).mono fun _ g => g.1.tgt.symm.trans g.2.obj.tgt⟩
  refine .of_over h k ⟨h.valid, k.valid, q.mono (fun _ o => o.host_tgt), ?_, hi⟩ q a
  have eq : l.tgt = m.tgt := a.tgt
  have d := hi.symm.tendsto_sub_len.sub (k.rk.sub h.rk)
  rw [eq, sub_self, sub_zero] at d
  refine d.congr' ?_
  filter_upwards [q] with i o
  rw [o.src.rk_obj, o.tgt.rk_obj, sub_sub_sub_comm (len (t i).hi) (len (t i).lo), sub_sub_cancel, Cut.dist_eq, d1_of_le o.lo]

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable {X Y : ∀ i, (C i).Ob} {W : ∀ i, (C i).Cut}

theorem Close.mul_right (h : Close U A B)
    (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full)
    (hb : ∀ᶠ i in (U : Filter ι), B i ≤ (X i).full)
    (hw : ∀ᶠ i in (U : Filter ι), W i ≤ (Y i).full) (hy : UP.Fits U Y) :
    Close U (fun i => A i * W i) (fun i => B i * W i) := by
  have g := h.tendsto.mul (UP.cut_len (hy.cut hw))
  rw [zero_mul] at g
  apply g.congr'
  filter_upwards [ha,hb,hw] with i a b w
  exact (Cut.dist_mul_right a b w).symm

theorem Close.mul_left (h : Close U A B)
    (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full)
    (hb : ∀ᶠ i in (U : Filter ι), B i ≤ (X i).full)
    (hw : ∀ᶠ i in (U : Filter ι), W i ≤ (Y i).full) (hy : UP.Fits U Y) :
    Close U (fun i => W i * A i) (fun i => W i * B i) := by
  have g := (UP.cut_len (hy.cut hw)).mul h.tendsto
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards [ha,hb,hw] with i a b w
  exact (Cut.dist_mul_left w a b).symm

variable [∀ i, (C i).Ab] [∀ i, (C i).Biexact] [D.Tensor] [F.Sym]

theorem Compat.mul (h : Compat l s) (k : Compat m t) :
    Compat (l*m) (fun i => s i * t i) :=
  ⟨(h.valid.and k.valid).mono fun _ e => e.1.mul e.2,
    (h.eq.and k.eq).mono fun _ e => congrArg₂ _ e.1 e.2⟩

variable [F.PP] [D.Length] [F.LengthPreserving]

theorem Under.mul_of_hi (h : Under l s m t) (k : Under n u p v)
    (hi : Close U (fun i => (s i).hi * (u i).hi) (fun i => (t i).hi * (v i).hi)) :
    Under (l*n) (fun i => s i * u i) (m*p) (fun i => t i * v i) := by
  have arr := h.arr.mul k.arr
  rw [← Ob.id_mul] at arr
  refine .of_over_hi ?_ ?_ arr
  · filter_upwards [h.lane.over,k.lane.over] with i a b
    simpa only [← Ob.id_mul, Slice.host_mul] using a.mul b
  · simpa only [Slice.hi_mul] using hi

namespace Align

theorem mul_of_hi (h : Align l s m t) (k : Align n u p v)
    (hi : Close U (fun i => (s i).hi * (u i).hi) (fun i => (t i).hi * (v i).hi)) :
    Align (l*n) (fun i => s i * u i) (m*p) (fun i => t i * v i) := by
  obtain ⟨q, _, a, b⟩ := h.lower h.near.meet_left h.near.meet_right
  obtain ⟨r, _, c, d⟩ := k.lower k.near.meet_left k.near.meet_right
  have hi' : Close U (fun i => (meet s t i).hi * (meet u v i).hi)
      (fun i => (s i).hi * (u i).hi) := by
    refine ((Close.refl U (fun i => (s i).hi * (u i).hi)).inf hi.symm).cong ?_
      (.of_forall fun _ => inf_idem _)
    filter_upwards [h.near.meet_hi, k.near.meet_hi, h.near.src, h.near.tgt, h.near.host,
        k.near.src, k.near.tgt, k.near.host] with i x y vs vt e vu vv e'
    rw [x, y]
    exact Cut.mul_inf_mul_cut vs.hi_le (e.symm ▸ vt.hi_le) vu.hi_le (e'.symm ▸ vv.hi_le)
  exact ⟨q*r, _, a.mul_of_hi c hi', b.mul_of_hi d (hi'.trans hi)⟩

theorem mul_right (h : Align l s m t) (k : Compat n u)
    (hu : UP.Fits U (fun i => (u i).host)) :
    Align (l * n) (fun i => s i * u i)
      (m * n) (fun i => t i * u i) := by
  refine mul_of_hi h (refl k) (h.near.hi_close.mul_right
    (h.near.src.mono fun _ vi => vi.hi_le) ?_ (k.valid.mono fun _ vi => vi.hi_le) hu)
  filter_upwards [h.near.host, h.near.tgt] with i e vi
  exact e.symm ▸ vi.hi_le

theorem mul_whole (h : Align l s m t) (n : F.UPLink) :
    Align (l * n) (fun i => s i * (n.src i).whole)
      (m * n) (fun i => t i * (n.src i).whole) :=
  h.mul_right (.whole n) n.fits

theorem mul_left (h : Align l s m t) (k : Compat n u)
    (hu : UP.Fits U (fun i => (u i).host)) :
    Align (n * l) (fun i => u i * s i)
      (n * m) (fun i => u i * t i) := by
  refine mul_of_hi (refl k) h (h.near.hi_close.mul_left
    (h.near.src.mono fun _ vi => vi.hi_le) ?_ (k.valid.mono fun _ vi => vi.hi_le) hu)
  filter_upwards [h.near.host, h.near.tgt] with i e vi
  exact e.symm ▸ vi.hi_le

theorem whole_mul (h : Align l s m t) (n : F.UPLink) :
    Align (n * l) (fun i => (n.src i).whole * s i)
      (n * m) (fun i => (n.src i).whole * t i) :=
  h.mul_left (.whole n) n.fits

theorem mul (h : Align l s m t) (k : Align n u p v)
    (hs : UP.Fits U (fun i => (s i).host))
    (hu : UP.Fits U (fun i => (u i).host)) :
    Align (l*n) (fun i => s i * u i) (m*p) (fun i => t i * v i) :=
  (h.mul_right k.src hu).trans (k.mul_left h.tgt (hs.congr h.near.host))

end Align
end OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
