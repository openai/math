module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EpiKernel

/-! Products of slices. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable [C.Tensor] {s' t' u' : C.Slice} {f' g' : C.Arr}

@[simp] theorem host_mul (s t : C.Slice) :
    (s * t).host = s.host * t.host := rfl

@[simp] theorem mid_mul (s t : C.Slice) :
    (s * t).mid = s.mid * t.mid := rfl

@[simp] theorem obj_mul (s t : C.Slice) :
    (s * t).obj = s.obj * t.obj := rfl

@[simp] theorem i_mul (s t : C.Slice) :
    (s * t).i = s.i * t.i := rfl

@[simp] theorem p_mul (s t : C.Slice) :
    (s * t).p = s.p * t.p := rfl


@[simp] theorem host_one :
    (1 : C.Slice).host = 1 := rfl

@[simp] theorem mid_one :
    (1 : C.Slice).mid = 1 := rfl

@[simp] theorem obj_one :
    (1 : C.Slice).obj = 1 := rfl

@[simp] theorem i_one :
    (1 : C.Slice).i = 1 := rfl

@[simp] theorem p_one :
    (1 : C.Slice).p = 1 := rfl


attribute [wt] host_mul mid_mul obj_mul host_one mid_one obj_one

theorem whole_mul (X Y : C.Ob) : (X*Y).whole = X.whole*Y.whole :=
  Slice.ext rfl rfl rfl (Ob.id_mul X Y) (Ob.id_mul X Y)

theorem whole_one : (1 : C.Ob).whole = 1 :=
  Slice.ext rfl rfl rfl Ob.id_one Ob.id_one

@[simp, wt] theorem valid_one : (1 : C.Slice).Valid := by rw [← whole_one]; wt

theorem Valid.mul_flat [C.RightExact] (hs : s.Valid) (ht : t.Valid)
    (x : s.host.Flat) (y : t.mid.Flat) : (s*t).Valid := by
  refine ⟨hs.i.mul ht.i, hs.p.mul ht.p, ?_, hs.epi.mul ht.epi⟩
  rw [i_mul, Arr.mul_eq_comp', hs.i.tgt, ht.i.src]
  exact (x.mono_id_mul ht.mono).comp (y.mono_mul_id hs.mono) (by wt)

theorem Valid.mul_whole (h : s.Valid) (x : X.Flat) : (s*X.whole).Valid :=
  ⟨h.i.mul X.valid_whole.i, h.p.mul X.valid_whole.p,
    x.mono_mul_id h.mono, x.epi_mul_id h.epi⟩

theorem Valid.whole_mul (h : s.Valid) (x : X.Flat) : (X.whole*s).Valid :=
  ⟨X.valid_whole.i.mul h.i, X.valid_whole.p.mul h.p,
    x.mono_id_mul h.mono, x.epi_id_mul h.epi⟩

theorem Over.mul_of_valid (l : Over s t f g) (r : Over s' t' f' g')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Over (s*s') (t*t') (f*f') (g*g') := by
  obtain ⟨a,ha,ia,pa⟩ := l.sq
  obtain ⟨b,hb,ib,pb⟩ := r.sq
  have := l.arr; have := r.arr; have := l.obj; have := r.obj
  refine ⟨vs,vt,l.arr.mul r.arr,l.obj.mul r.obj,a*b,ha.mul hb,?_,?_⟩
  · rwₒ [i_mul,i_mul,← Arr.comp_mul_comp,ia,ib,Arr.comp_mul_comp]
  · rwₒ [p_mul,p_mul,← Arr.comp_mul_comp,pa,pb,Arr.comp_mul_comp]

theorem Valid.over_swap_of_valid (hs : s.Valid) (ht : t.Valid)
    (v : (s*t).Valid) (w : (t*s).Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  ⟨v,w, by wt, by wt, s.mid.swap t.mid, by wt, Ob.swap_nat_on hs.i ht.i,
    Ob.swap_nat_on hs.p ht.p⟩

theorem SubFlat.mul_of_valid (l : SubFlat s t u) (r : SubFlat s' t' u')
    (vs : (s*s').Valid) (vt : (t*t').Valid) (vu : (u*u').Valid) :
    SubFlat (s*s') (t*t') (u*u') := by
  obtain ⟨g, lg, rg⟩ := l.witness
  obtain ⟨k, lk, rk⟩ := r.witness
  have valid : (u.mid.whole*u'.mid.whole).Valid := by rw [← whole_mul]; wt
  apply SubFlat.of_witness (g := g*k) vu <;> rw [mid_mul,whole_mul]
  · exact lg.mul_of_valid lk valid vs
  · exact rg.mul_of_valid rk valid vt

theorem Same.mul_of_valid (l : Same s t) (r : Same s' t')
    (vs : (s*s').Valid) (vt : (t*t').Valid) : Same (s*s') (t*t') := by
  have h := l.over.mul_of_valid r.over vs vt
  have k := l.symm.over.mul_of_valid r.symm.over vt vs
  rw [← Ob.id_mul,← Ob.id_mul] at h k
  exact h.same (le_antisymm h.hi k.hi)

section
variable [C.Biexact]

@[wt] theorem Valid.mul (hs : s.Valid) (ht : t.Valid) : (s*t).Valid :=
  hs.mul_flat ht (by wt) (by wt)

theorem Over.mul (l : Over s t f g) (r : Over s' t' f' g') :
    Over (s*s') (t*t') (f*f') (g*g') :=
  l.mul_of_valid r (by wt) (by wt)

theorem Span.mul (l : Span s t f) (r : Span s' t' f') : Span (s*s') (t*t') (f*f') :=
  (l.over.mul r.over).span

theorem Valid.over_swap (hs : s.Valid) (ht : t.Valid) :
    Over (s*t) (t*s) (s.host.swap t.host) (s.obj.swap t.obj) :=
  hs.over_swap_of_valid ht (by wt) (by wt)

theorem SubFlat.mul (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat (s*s') (t*t') (u*u') :=
  l.mul_of_valid r (l.fst.mul r.fst) (l.snd.mul r.snd) (l.tot.mul r.tot)

theorem Same.mul (l : Same s t) (r : Same s' t') : Same (s*s') (t*t') :=
  l.mul_of_valid r (l.src.mul r.src) (l.tgt.mul r.tgt)

theorem Flatten.over_mul (l : Flatten s t u) (r : Flatten s' t' u') {v : C.Slice}
    (vflat : Flatten (s*s') (t*t') v) :
    Over (u*u') v (u*u').host.id (u*u').obj.id :=
  (l.sub.mul r.sub).over_id vflat
end

section
variable [C.Rectangle]

theorem hi_mul (s t : C.Slice) : (s*t).hi = s.hi*t.hi := Arr.im_mul _ _

namespace Valid
variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem push_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V := by
  rwₒ [push,push,push,p_mul,← Arr.map_mul_cut]
  congr 1
  apply (v.mono.map_inj (by wt) (by rw [v.i.src]; wt)).mp
  have h : U*V ≤ (s*t).hi := by rw [hi_mul]; exact mul_le_mul' hu hv
  rwₒ [Arr.map_comap_of_le h, i_mul, Arr.map_mul_cut,
    Arr.map_comap_of_le hu, Arr.map_comap_of_le hv]

theorem pull_mul_of_valid (v : (s*t).Valid) (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo := by
  have e := hs.push_mul_of_valid ht v (s.pull_le_hi U) (t.pull_le_hi V)
  rw [hs.push_pull hu, ht.push_pull hv] at e
  have h : s.pull U * t.pull V ≤ (s*t).hi := by
    rw [hi_mul]
    exact mul_le_mul' (s.pull_le_hi _) (t.pull_le_hi _)
  rw [← e,v.pull_push',inf_eq_left.mpr h]

theorem lo_mul [C.Reg] [C.RightExact] :
    (s*t).lo = s.lo * t.hi ⊔ s.hi * t.lo := by
  rwₒ [lo_eq,i_mul,p_mul,hs.epi.ker_mul_rect ht.epi,Arr.map_sup,hs.p_src,ht.p_src,
    Arr.map_mul_cut,Arr.map_mul_cut]
  rfl

variable [C.Biexact]

theorem push_mul (hu : U ≤ s.hi) (hv : V ≤ t.hi) :
    (s*t).push (U*V) = s.push U * t.push V :=
  hs.push_mul_of_valid ht (hs.mul ht) hu hv

theorem pull_mul (hu : U ≤ s.obj.full) (hv : V ≤ t.obj.full) :
    (s*t).pull (U*V) = s.pull U * t.pull V ⊔ (s*t).lo :=
  hs.pull_mul_of_valid ht (hs.mul ht) hu hv

theorem push_mul_any [C.PureRects] (hu : U ≤ s.host.full) (hv : V ≤ t.host.full) :
    (s*t).push (U*V) = s.push U * t.push V := by
  rwₒ [← (hs.mul ht).push_inf_hi,hi_mul,
    Cut.mul_inf_mul_cut hu hs.hi_le hv ht.hi_le,
    hs.push_mul ht inf_le_right inf_le_right, hs.push_inf_hi, ht.push_inf_hi]

end Valid

section
variable [C.Reg] [C.RightExact]

theorem Valid.lo_mul_whole (hs : s.Valid) (X : C.Ob) :
    (s*X.whole).lo = s.lo * X.full := by
  simp [hs.lo_mul X.valid_whole]

theorem Valid.lo_whole_mul (hs : s.Valid) (X : C.Ob) :
    (X.whole*s).lo = X.full * s.lo := by
  simp [X.valid_whole.lo_mul hs]

theorem Valid.pull_mul_whole (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (s*X.whole).pull (U*X.full) = s.pull U * X.full := by
  rw [hs.pull_mul_of_valid (V := X.full) X.valid_whole (hs.mul_whole x) hu le_rfl, Ob.pull_whole,
      inf_idem,hs.lo_mul_whole,sup_eq_left.mpr (mul_le_mul' (s.lo_le_pull _) le_rfl)]

theorem Valid.pull_whole_mul (hs : s.Valid) (x : X.Flat) (hu : U ≤ s.obj.full) :
    (X.whole*s).pull (X.full*U) = X.full * s.pull U := by
  rw [X.valid_whole.pull_mul_of_valid (U := X.full) hs (hs.whole_mul x) le_rfl hu, Ob.pull_whole,
      inf_idem,hs.lo_whole_mul,sup_eq_left.mpr (mul_le_mul' le_rfl (s.lo_le_pull _))]

theorem Flatten.mul_whole (h : Flatten s t u) (x : X.Flat) :
    Flatten (s*X.whole) (t*X.whole) (u*X.whole) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (h.sub.mul_of_valid w.sub (h.fst.mul_whole x) (h.snd.mul_whole x)
    (h.tot.mul_whole x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_mul_whole x,h.hi]
  rw [h.mid]; exact h.snd.hi_le

theorem Flatten.whole_mul (h : Flatten s t u) (x : X.Flat) :
    Flatten (X.whole*s) (X.whole*t) (X.whole*u) := by
  have w : Flatten X.whole X.whole X.whole := X.valid_whole.flatten_whole
  apply (w.sub.mul_of_valid h.sub (h.fst.whole_mul x) (h.snd.whole_mul x)
    (h.tot.whole_mul x)).flat
  rw [hi_mul,hi_mul,Ob.hi_whole,h.fst.pull_whole_mul x,h.hi]
  rw [h.mid]; exact h.snd.hi_le
end

end


theorem Valid.over_plusMul_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : ((s ⊞ t)*u).Valid) (b : (s*u ⊞ t*u).Valid) :
    Over ((s ⊞ t)*u) (s*u ⊞ t*u)
      (Ob.plusMul s.host t.host u.host) (Ob.plusMul s.obj t.obj u.obj) ∧
    (Ob.plusMul s.host t.host u.host).map ((s ⊞ t)*u).hi = (s*u ⊞ t*u).hi := by
  have e : Ob.plusMul s.host t.host u.host ⊚ ((s ⊞ t)*u).i =
      (s*u ⊞ t*u).i ⊚ Ob.plusMul s.mid t.mid u.mid :=
    Ob.plusMul_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by wt,by wt,_,by wt,e,Ob.plusMul_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by wt) (by wt)]
    rfl

theorem Valid.over_mulPlus_of_valid (hs : s.Valid) (ht : t.Valid) (hu : u.Valid)
    (a : (u*(s ⊞ t)).Valid) (b : (u*s ⊞ u*t).Valid) :
    Over (u*(s ⊞ t)) (u*s ⊞ u*t)
      (Ob.mulPlus u.host s.host t.host) (Ob.mulPlus u.obj s.obj t.obj) ∧
    (Ob.mulPlus u.host s.host t.host).map (u*(s ⊞ t)).hi = (u*s ⊞ u*t).hi := by
  have e : Ob.mulPlus u.host s.host t.host ⊚ (u*(s ⊞ t)).i =
      (u*s ⊞ u*t).i ⊚ Ob.mulPlus u.mid s.mid t.mid :=
    Ob.mulPlus_nat_on hs.i ht.i hu.i
  constructor
  · exact ⟨a,b,by wt,by wt,_,by wt,e,Ob.mulPlus_nat_on hs.p ht.p hu.p⟩
  · rw [hi,← Arr.im_comp,e,Arr.Epi.im_comp (by wt) (by wt)]
    rfl


end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
