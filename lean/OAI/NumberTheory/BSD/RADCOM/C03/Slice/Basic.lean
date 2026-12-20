module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Saturated slices

Regular cuts in the interval and their degrees; saturation of embeddings;
comparison and canonical slices.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Slice OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} {s t u : W.C.Slice} {A : W.C.Ob}
  {U : W.C.Cut} {X Y : W.G.Cut}

attribute [wt] Sat.valid Sat.host Sat.obj Sat.hi

namespace Sat
variable (h : W.Sat s)
include h

@[wt] theorem mid : W.Bundle s.mid := h.host.of_mono h.valid.i h.valid.mono

@[wt] theorem im_i : W.Saturated s.host s.i.im := h.hi

@[wt] theorem ker_p : W.Saturated s.mid s.p.ker :=
  h.obj.saturated_ker h.valid.p

@[wt] theorem lo : W.Saturated s.host s.lo := by
  rw [lo_eq]
  exact h.ker_p.map_of_mono h.valid.i h.valid.mono h.im_i

theorem pull (hu : W.Saturated s.obj U) : W.Saturated s.host (s.pull U) :=
  (hu.comap h.valid.p).map_of_mono h.valid.i h.valid.mono h.im_i

theorem push (hu : W.Saturated s.host U) (hl : s.lo ≤ U) :
    W.Saturated s.obj (s.push U) :=
  (hu.comap h.valid.i).map_of_epi h.valid.p h.valid.epi
    (by rw [← h.valid.comap_lo]; exact s.i.comap_mono hl)

theorem pull_iff (hle : U ≤ s.obj.full) :
    W.Saturated s.host (s.pull U) ↔ W.Saturated s.obj U :=
  ⟨fun hu => h.valid.push_pull hle ▸ h.push hu (s.lo_le_pull U), h.pull⟩

omit h in
theorem of_endpoints (v : s.Valid) (a : W.Bundle s.host)
    (l : W.Saturated s.host s.lo) (u : W.Saturated s.host s.hi) : W.Sat s :=
  ⟨v, a, (W.saturated_ker v.p v.epi).mp
    (by rw [← v.comap_lo]; exact l.comap v.i), u⟩

theorem eta : (W.η.slice s).Valid := h.valid.map W.η

theorem eta_lo : W.η.cut s.lo = (W.η.slice s).lo := (h.valid.lo_map W.η).symm

theorem eta_hi : W.η.cut s.hi = (W.η.slice s).hi := (h.valid.hi_map W.η).symm

@[wt] theorem reg_lo : W.Reg s.host (W.η.slice s).lo :=
  h.host.reg_of_eq h.lo.le h.eta_lo

@[wt] theorem reg_hi : W.Reg s.host (W.η.slice s).hi :=
  h.host.reg_of_eq h.hi.le h.eta_hi

theorem sat_lo : W.sat s.host (W.η.slice s).lo = s.lo := h.lo.sat_eq h.eta_lo

theorem sat_hi : W.sat s.host (W.η.slice s).hi = s.hi := h.hi.sat_eq h.eta_hi

theorem deg_lo : W.deg s.host (W.η.slice s).lo = W.charge s.lo := h.lo.deg_eq h.eta_lo

theorem deg_hi : W.deg s.host (W.η.slice s).hi = W.charge s.hi := h.hi.deg_eq h.eta_hi

theorem eta_pull_sat (x : W.Reg s.obj X) :
    W.η.cut (s.pull (W.sat s.obj X)) = (W.η.slice s).pull X := by
  rw [← h.valid.pull_map W.η x.sat_le, x.eta_sat]

theorem eta_push_sat (x : W.Reg s.host X) :
    W.η.cut (s.push (W.sat s.host X)) = (W.η.slice s).push X := by
  rw [← h.valid.push_map W.η x.sat_le, x.eta_sat]

@[wt] theorem reg_pull (x : W.Reg s.obj X) : W.Reg s.host ((W.η.slice s).pull X) :=
  h.host.reg_of_eq (h.valid.pull_le _) (h.eta_pull_sat x)

@[wt] theorem reg_push (x : W.Reg s.host X) : W.Reg s.obj ((W.η.slice s).push X) :=
  h.obj.reg_of_eq (h.valid.push_le _) (h.eta_push_sat x)

theorem reg_pull_iff (x : X ≤ (W.η.ob s.obj).full) :
    W.Reg s.host ((W.η.slice s).pull X) ↔ W.Reg s.obj X :=
  ⟨fun hr => h.eta.push_pull x ▸ h.reg_push hr, h.reg_pull⟩

theorem reg_push_iff (l : (W.η.slice s).lo ≤ X) (u : X ≤ (W.η.slice s).hi) :
    W.Reg s.obj ((W.η.slice s).push X) ↔ W.Reg s.host X :=
  ⟨fun hr => h.eta.pull_push l u ▸ h.reg_pull hr, h.reg_push⟩

theorem sat_pull (x : W.Reg s.obj X) :
    W.sat s.host ((W.η.slice s).pull X) = s.pull (W.sat s.obj X) :=
  (h.pull x.saturated).sat_eq (h.eta_pull_sat x)

theorem sat_push (x : W.Reg s.host X) (l : (W.η.slice s).lo ≤ X) :
    W.sat s.obj ((W.η.slice s).push X) = s.push (W.sat s.host X) :=
  (h.push x.saturated (by rw [← h.sat_lo]; exact h.reg_lo.sat_mono x l)).sat_eq
    (h.eta_push_sat x)

theorem deg_pull (x : W.Reg s.obj X) :
    W.deg s.host ((W.η.slice s).pull X) =
      W.deg s.obj X + W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_lo, deg, h.sat_pull x]
  exact h.valid.charge_pull W.charge x.sat_le

theorem deg_push' (x : W.Reg s.host X) :
    W.deg s.obj ((W.η.slice s).push X) =
      W.deg s.host (X ⊓ (W.η.slice s).hi ⊔ (W.η.slice s).lo) -
        W.deg s.host (W.η.slice s).lo := by
  rw [← h.eta.pull_push', h.deg_pull (h.reg_push x), add_sub_cancel_right]

theorem deg_push (x : W.Reg s.host X) (l : (W.η.slice s).lo ≤ X)
    (u : X ≤ (W.η.slice s).hi) :
    W.deg s.obj ((W.η.slice s).push X) =
      W.deg s.host X - W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_push' x, inf_eq_left.mpr u, sup_eq_left.mpr l]

theorem d_obj : W.d s.obj =
    W.deg s.host (W.η.slice s).hi - W.deg s.host (W.η.slice s).lo := by
  rw [h.deg_hi, h.deg_lo]
  exact h.valid.charge_obj W.charge

theorem d_mid : W.d s.mid = W.deg s.host (W.η.slice s).hi := by
  rw [h.deg_hi]
  exact h.valid.charge_mid W.charge

theorem r_obj : W.r s.obj = len (W.η.slice s).hi - len (W.η.slice s).lo :=
  h.eta.rk_obj

theorem r_mid : W.r s.mid = len (W.η.slice s).hi := h.eta.rk_mid

theorem r_obj_le : W.r s.obj ≤ W.r s.host := h.eta.rk_obj_le

theorem same (e : s.Same t) : W.Sat t := by
  refine ⟨e.tgt, e.host ▸ h.host, e.obj ▸ h.obj, ?_⟩
  rw [← e.host, ← e.hi]
  exact h.hi

theorem flatten (k : W.Sat t) (e : s.Flatten t u) : W.Sat u := by
  refine ⟨e.tot, e.host.symm ▸ h.host, e.obj.symm ▸ k.obj, ?_⟩
  rw [e.host, e.hi]
  apply h.pull
  rw [e.mid]
  exact k.hi

@[wt] theorem thenDo (k : W.Sat t) (e : s.obj = t.host) : W.Sat (s.thenDo t) :=
  h.flatten k (h.valid.flatten k.valid e)

variable (k : W.Sat t)
include k

theorem lo_eq (e : s.host = t.host)
    (g : (W.η.slice s).lo = (W.η.slice t).lo) : s.lo = t.lo := by
  rw [← h.sat_lo, ← k.sat_lo, e, g]

theorem hi_eq (e : s.host = t.host)
    (g : (W.η.slice s).hi = (W.η.slice t).hi) : s.hi = t.hi := by
  rw [← h.sat_hi, ← k.sat_hi, e, g]

theorem lo_le (e : s.host = t.host)
    (g : (W.η.slice s).lo ≤ (W.η.slice t).lo) : s.lo ≤ t.lo := by
  rw [k.lo.le_iff (by rw [← e]; exact h.lo.le), h.eta_lo, k.eta_lo]
  exact g
theorem hi_le (e : s.host = t.host)
    (g : (W.η.slice s).hi ≤ (W.η.slice t).hi) : s.hi ≤ t.hi := by
  rw [k.hi.le_iff (by rw [← e]; exact h.hi.le), h.eta_hi, k.eta_hi]
  exact g

theorem span_id (e : s.host = t.host)
    (l : (W.η.slice s).lo ≤ (W.η.slice t).lo)
    (u : (W.η.slice s).hi ≤ (W.η.slice t).hi) : s.Span t s.host.id :=
  h.valid.span_id k.valid e (h.lo_le k e l) (h.hi_le k e u)

theorem exists_over_iso (e : s.host = t.host)
    (l : (W.η.slice s).lo = (W.η.slice t).lo)
    (u : (W.η.slice s).hi = (W.η.slice t).hi) :
    ∃ g, s.Over t s.host.id g ∧ g.Iso :=
  h.valid.exists_over_iso k.valid e (h.lo_eq k e l) (h.hi_eq k e u)

variable {f g : W.C.Arr}

theorem span (a : f :ₒ s.host ⟶ t.host)
    (l : (W.η.arr f).map (W.η.slice s).lo ≤ (W.η.slice t).lo)
    (u : (W.η.arr f).map (W.η.slice s).hi ≤ (W.η.slice t).hi) :
    s.Span t f := by
  refine ⟨h.valid, k.valid, a, ?_, ?_⟩
  · rwa [k.lo.map_le_iff a h.lo.le, h.eta_lo, k.eta_lo]
  · rwa [k.hi.map_le_iff a h.hi.le, h.eta_hi, k.eta_hi]

theorem span_of_eta (a : f :ₒ s.host ⟶ t.host)
    (e : (W.η.slice s).Span (W.η.slice t) (W.η.arr f)) : s.Span t f :=
  h.span k a e.lo e.hi

theorem over_of_eta (a : f :ₒ s.host ⟶ t.host) (b : g :ₒ s.obj ⟶ t.obj)
    (e : (W.η.slice s).Over (W.η.slice t) (W.η.arr f) (W.η.arr g)) :
    s.Over t f g := by
  have p := (h.span_of_eta k a e.span).over
  rw [k.obj.ext b p.obj (e.unique (p.map W.η))]
  exact p

/-- Generic action on endpoints carries integrality of the host arrow
to integrality on the slice. -/
theorem integral {f g : W.G.Arr} (a : W.Integral s.host t.host f)
    (e : (W.η.slice s).Over (W.η.slice t) f g) :
    W.Integral s.obj t.obj g := by
  obtain ⟨r,b,rfl⟩ := a.lift
  have p := (h.span_of_eta k b e.span).over
  exact ⟨h.obj,k.obj,e.obj,_,p.obj,(p.map W.η).unique e⟩

theorem same_of_eta [W.Strict] (a : s.host = t.host)
    (e : (W.η.slice s).Same (W.η.slice t)) : s.Same t := by
  obtain ⟨g,p,i⟩ := h.exists_over_iso k a e.lo e.hi
  have m := p.map W.η
  rwₒ [Map.arr_id] at m
  have z : g = s.obj.id := by
    rw [← p.obj.1]
    refine Strict.compare i ?_ ?_
    · rw [p.obj.1]
      exact m.unique e.over
    · rw [p.obj.1]
      simp [h.obj]
  rw [z] at p
  exact p.same (h.hi_eq k a e.hi)

end Sat

@[wt] theorem Bundle.whole (h : W.Bundle A) : W.Sat A.whole :=
  ⟨A.valid_whole,h,h,by simpa using W.saturated_full A⟩

theorem eta_whole (W : Coh) (A : W.C.Ob) : W.η.slice A.whole = (W.η.ob A).whole :=
  W.η.slice_whole (by wt)

variable (x : W.Reg A X)

@[simp] theorem preSlice_valid : (W.preSlice A X).Valid := A.valid_subSlice _
@[simp] theorem postSlice_valid : (W.postSlice A X).Valid := A.valid_quotSlice _
@[simp] theorem slice_valid : (W.slice A X Y).Valid := A.valid_slice _ _

@[simp] theorem lo_preSlice : (W.preSlice A X).lo = ⊥ := A.lo_subSlice _
@[simp] theorem hi_postSlice : (W.postSlice A X).hi = A.full := A.hi_quotSlice _

namespace Reg
include x

theorem hi_preSlice : (W.preSlice A X).hi = W.sat A X := Ob.hi_subSlice x.sat_le
theorem lo_postSlice : (W.postSlice A X).lo = W.sat A X := Ob.lo_quotSlice x.sat_le

@[wt] theorem preSlice : W.Sat (W.preSlice A X) :=
  Sat.of_endpoints preSlice_valid x.bundle
    (by rw [lo_preSlice]; exact x.bundle.saturated_bot)
    (by rw [x.hi_preSlice]; exact x.saturated)

@[wt] theorem postSlice : W.Sat (W.postSlice A X) :=
  Sat.of_endpoints postSlice_valid x.bundle
    (by rw [x.lo_postSlice]; exact x.saturated)
    (by rw [hi_postSlice]; exact W.saturated_full A)

theorem eta_preSlice [W.Strict] :
    W.η.slice (W.preSlice A X) = (W.η.ob A).subSlice X := by
  rw [Coh.preSlice, W.η.slice_subSlice x.sat_le, x.eta_sat]
theorem eta_postSlice [W.Strict] :
    W.η.slice (W.postSlice A X) = (W.η.ob A).quotSlice X := by
  rw [Coh.postSlice, W.η.slice_quotSlice x.sat_le, x.eta_sat]

theorem hi_slice : (W.slice A Y X).hi = W.sat A X := Ob.hi_slice x.sat_le

variable (y : W.Reg A Y)
include y

theorem eta_slice [W.Strict] :
    W.η.slice (W.slice A X Y) = (W.η.ob A).slice X Y := by
  rw [Coh.slice, W.η.slice_slice x.sat_le y.sat_le, x.eta_sat, y.eta_sat]

theorem eta_cell [W.Strict] :
    W.η.ob (W.cell A X Y) = (W.η.ob A).cell X Y :=
  congrArg Slice.obj (x.eta_slice y)

variable (l : X ≤ Y)
include l

theorem lo_slice : (W.slice A X Y).lo = W.sat A X := Ob.lo_slice (x.sat_mono y l) y.sat_le

@[wt] theorem slice : W.Sat (W.slice A X Y) :=
  Sat.of_endpoints slice_valid x.bundle
    (by rw [x.lo_slice y l]; exact x.saturated)
    (by rw [y.hi_slice]; exact y.saturated)

theorem eta_lo_slice : (W.η.slice (W.slice A X Y)).lo = X := by
  rw [← (x.slice y l).eta_lo, x.lo_slice y l, x.eta_sat]

theorem eta_hi_slice : (W.η.slice (W.slice A X Y)).hi = Y := by
  rw [← (x.slice y l).eta_hi, y.hi_slice, y.eta_sat]

@[wt] theorem cell : W.Bundle (W.cell A X Y) := (x.slice y l).obj

theorem r_cell : W.r (W.cell A X Y) = len Y - len X := by
  rw [← obj_slice, (x.slice y l).r_obj, x.eta_hi_slice y l, x.eta_lo_slice y l]

theorem d_cell : W.d (W.cell A X Y) = W.deg A Y - W.deg A X := by
  rw [← obj_slice, (x.slice y l).d_obj, x.eta_hi_slice y l, x.eta_lo_slice y l, host_slice]

end Reg

theorem Sat.over_slice (h : W.Sat s) :
    ∃ g, s.Over (W.slice s.host (W.η.slice s).lo (W.η.slice s).hi) s.host.id g ∧ g.Iso := by
  let l := (W.η.slice s).lo_le_hi
  exact h.exists_over_iso (h.reg_lo.slice h.reg_hi l) rfl
    (h.reg_lo.eta_lo_slice h.reg_hi l).symm (h.reg_lo.eta_hi_slice h.reg_hi l).symm

end OAI.NumberTheory.BSD.RADCOM.Coh
