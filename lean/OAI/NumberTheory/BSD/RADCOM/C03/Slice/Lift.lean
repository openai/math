module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Lift prescribed generic slices

`exists_sliceLift`: any valid generic slice with regular endpoints lifts
(literal equality) on specified host. `Sat.ext`: unique saturated lift.

Also: change objects in a saturated slice; reflecting nested slicing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Slice
variable {W : Coh} {s t u : W.C.Slice} {f : W.C.Arr}

namespace Sat
variable (h : W.Sat s)
include h

theorem postHost (a : f.src = s.host) (m : f.Mono) (b : W.Bundle f.tgt)
    (c : W.Saturated f.tgt f.im) : W.Sat (s.postHost f) := by
  refine ⟨h.valid.postHost a m,b,h.obj,?_⟩
  rw [host_postHost,hi_postHost]
  exact h.hi.map_of_mono ⟨a,rfl⟩ m c

theorem postHost_iso (a : f.src = s.host) (i : f.Iso) : W.Sat (s.postHost f) := by
  refine h.postHost a i.mono ?_ ?_
  · exact h.host.of_iso ⟨a,rfl⟩ i
  · rw [i.epi.im]; wt

theorem postObj (a : f.src = s.obj) (e : f.Epi) (b : W.Bundle f.tgt) :
    W.Sat (s.postObj f) :=
  ⟨h.valid.postObj a e,h.host,b,h.hi⟩

theorem postObj_iso (a : f.src = s.obj) (i : f.Iso) : W.Sat (s.postObj f) :=
  h.postObj a i.epi (h.obj.of_iso ⟨a,rfl⟩ i)

@[wt] theorem preMid (a : f.tgt = s.mid) (i : f.Iso) : W.Sat (s.preMid f) :=
  h.same (h.valid.same_preMid a i).symm

theorem eta_postHost (a : f.src = s.host) :
    W.η.slice (s.postHost f) = (W.η.slice s).postHost (W.η.arr f) :=
  W.η.slice_postHost h.valid (by wt) a (by wt)

theorem eta_postObj (a : f.src = s.obj) :
    W.η.slice (s.postObj f) = (W.η.slice s).postObj (W.η.arr f) :=
  W.η.slice_postObj h.valid (by wt) a (by wt)

theorem eta_preMid (a : f.tgt = s.mid) :
    W.η.slice (s.preMid f) = (W.η.slice s).preMid (W.η.arr f) :=
  W.η.slice_preMid h.valid (by wt) a (by wt)

theorem of_flatten (k : W.Sat u) (e : s.Flatten t u) : W.Sat t := by
  refine ⟨e.snd, e.mid ▸ h.obj, e.obj ▸ k.obj, ?_⟩
  rw [← e.mid, ← h.pull_iff, ← e.hi, ← e.host]
  · exact k.hi
  · rw [e.mid]; exact e.snd.hi_le

theorem exists_flatten (k : W.Sat u) (e : u.host = s.host)
    (lo : (W.η.slice s).lo ≤ (W.η.slice u).lo)
    (hi : (W.η.slice u).hi ≤ (W.η.slice s).hi) :
    ∃ t, W.Sat t ∧ s.Flatten t u := by
  obtain ⟨t,f⟩ := h.valid.exists_flatten k.valid e (h.lo_le k e.symm lo) (k.hi_le h e hi)
  exact ⟨t,h.of_flatten k f,f⟩

variable [W.Strict]

theorem flatten_of_eta (k : W.Sat t) (l : W.Sat u)
    (a : u.host = s.host) (b : s.obj = t.host)
    (e : (W.η.slice s).Flatten (W.η.slice t) (W.η.slice u)) :
    s.Flatten t u := by
  have p := h.valid.flatten k.valid b
  have q := (h.thenDo k b).same_of_eta l a.symm ((p.map W.η).same e)
  exact p.replace h.valid.same k.valid.same q

/-- The saturated slice is determined by the host bundle and generic slice. -/
theorem ext (k : W.Sat t) (a : s.host = t.host) (e : W.η.slice s = W.η.slice t) :
    s = t := by
  obtain ⟨f,b,i,p⟩ := (h.same_of_eta k a (by rw [e]; exact k.eta.same)).exists_preMid
  have m : W.η.arr f = (W.η.ob t.mid).id := by
    have q := congrArg Slice.mid e
    rw [Map.mid_slice,Map.mid_slice] at q
    rw [p,k.eta_preMid b.tgt] at e
    apply k.eta.mono.cancel (by wt) (by wt)
    rwₒ [Arr.comp_id]
    exact congrArg Slice.i e
  have n : f = t.mid.id := by
    have q := congrArg Slice.mid e
    rw [Map.mid_slice,Map.mid_slice] at q
    have r : f = f.src.id :=
      Strict.compare i (by rw [m,b.src,q])
        (by rw [b.src]; exact fun z => (z h.mid).elim)
    have t := congrArg Arr.tgt r
    rw [b.tgt,Ob.tgt_id] at t
    rw [t]; exact r
  rw [p,n,k.valid.preMid_id]

variable {z : W.G.Slice}

theorem retarget_same (e : z.Same (W.η.slice s)) :
    ∃ t, W.Sat t ∧ t.Same s ∧ W.η.slice t = z := by
  obtain ⟨f,b,i,p⟩ := e.exists_preMid
  have a : f.inv.src = W.η.ob s.mid := by wt
  have n := (W.transport_isom h.mid a i.inv).inv
  rw [i.inv_inv] at n
  have q := h.valid.same_preMid (W.lift_on ..).tgt n.iso_lift
  refine ⟨_,h.same q.symm,q,?_⟩
  rw [h.eta_preMid (W.lift_on ..).tgt,n.eta_lift]
  exact p.symm

theorem retarget (v : z.Valid) (a : W.η.ob s.host = z.host)
    (l : (W.η.slice s).lo = z.lo) (u : (W.η.slice s).hi = z.hi) :
    ∃ t, W.Sat t ∧ t.host = s.host ∧ W.η.slice t = z := by
  obtain ⟨g,o,i⟩ := h.eta.exists_over_iso v a l u
  have n := W.transport_isom h.obj o.obj.src i
  have p := h.postObj_iso (W.lift_on ..).src n.iso_lift
  have r := (h.eta.over_postObj o.obj.src i.epi).id_comp (o.inv_id i u)
  rw [i.comp_inv] at r
  have e := r.same (by rw [hi_postObj, u])
  rw [← n.eta_lift, ← h.eta_postObj (W.lift_on ..).src] at e
  obtain ⟨t,h₁,h₂,h₃⟩ := p.retarget_same e
  exact ⟨t,h₁,h₂.host,h₃⟩

end Sat

variable {z : W.G.Slice} {A : W.C.Ob} [W.Strict]

theorem exists_sliceLift
    (v : z.Valid) (a : z.host = W.η.ob A)
    (l : W.Reg A z.lo) (u : W.Reg A z.hi) :
    ∃ s, W.Sat s ∧ s.host = A ∧ W.η.slice s = z :=
  (l.slice u z.lo_le_hi).retarget v a.symm
    (l.eta_lo_slice u z.lo_le_hi) (l.eta_hi_slice u z.lo_le_hi)

/-- Lift a generic slice (with regular endpoints) over the specified bundle. -/
def sliceLift (W : Coh) (A : W.C.Ob) (z : W.G.Slice) : W.C.Slice :=
  { (have : Nonempty W.C.Slice := ⟨A.whole⟩
     Classical.epsilon fun s => W.Sat s ∧ s.host = A ∧ W.η.slice s = z)
    with host := A }

omit [W.Strict] in
@[simp] theorem host_sliceLift : (W.sliceLift A z).host = A := rfl

theorem sliceLift_spec (v : z.Valid) (a : z.host = W.η.ob A)
    (l : W.Reg A z.lo) (u : W.Reg A z.hi) :
    W.Sat (W.sliceLift A z) ∧ W.η.slice (W.sliceLift A z) = z := by
  have : Nonempty W.C.Slice := ⟨A.whole⟩
  obtain ⟨p,q,e⟩ := Classical.epsilon_spec (exists_sliceLift v a l u)
  unfold sliceLift
  generalize (Classical.epsilon _ : W.C.Slice) = s at *
  rw [← q]; exact ⟨p,e⟩

theorem Sat.sliceLift (h : W.Sat s) :
    W.sliceLift s.host (W.η.slice s) = s := by
  have e := sliceLift_spec h.eta rfl h.reg_lo h.reg_hi
  exact e.1.ext h rfl e.2

end OAI.NumberTheory.BSD.RADCOM.Coh
