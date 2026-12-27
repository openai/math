module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-! Implementation of core laws: order quotient, defects, tensors and shifts. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]


variable {p p' : e.Flock X} {q : e.Flock Y}

namespace Flock
open World

noncomputable section
@[expose] def ten (p : e.Flock X) (q : e.Flock Y) : e.Flock (Pair X Y) :=
  fun i => (p i).ten (q i)

@[expose] def shift (p : e.Flock X) (t : ℝ) : e.Flock X :=
  fun i => (p i).shift t
end

lemma gap_shift (p p' : e.Flock X) (t : ℝ) :
    (p.shift t).gap (p'.shift t) = p.gap p' :=
  e.scale_congr (Eventually.of_forall fun _ => Sky.gap_shift ..)

lemma gap_ten (p p' : e.Flock X) (q q' : e.Flock Y) :
    (p.ten q).gap (p'.ten q') = p.gap p' + q.gap q' := by
  simp only [gap_scale, ← scale_add]
  exact e.scale_congr (Eventually.of_forall fun _ => Sky.gap_ten ..)

lemma Bounded.ten (hp : p.Bounded) (hq : q.Bounded) : (p.ten q).Bounded := by
  obtain ⟨a,b,h⟩ := hp
  obtain ⟨c,d,k⟩ := hq
  exact ⟨min a c,max b d,(h.and k).mono fun _ hi =>
    (hi.1.weaken (min_le_left ..) (le_max_left ..)).ten
      (hi.2.weaken (min_le_right ..) (le_max_right ..))⟩

lemma Bounded.shift (hp : p.Bounded) (t : ℝ) : (p.shift t).Bounded := by
  obtain ⟨a,b,h⟩ := hp
  exact ⟨_,_,h.mono fun _ hi => hi.shift t⟩

lemma Near.ten {q' : e.Flock Y} (hp : p.Near p') (hq : q.Near q') :
    (p.ten q).Near (p'.ten q') :=
  ⟨by rw [gap_ten,hp.fwd,hq.fwd,add_zero], by rw [gap_ten,hp.bwd,hq.bwd,add_zero]⟩

lemma Near.shift (hp : p.Near p') (t : ℝ) :
    (p.shift t).Near (p'.shift t) :=
  ⟨by rw [gap_shift,hp.fwd], by rw [gap_shift,hp.bwd]⟩

lemma represent (hb : p.Bounded) (hb' : p'.Bounded) (h : p.Near p') :
    p.obj.Rep p' :=
  transfer (h.valid hb).rep hb' h

lemma valid_beacon (t : ℝ) : Valid (fun i => (e.s i).beacon (X i) t) := by
  apply valid_of_gap ⟨_,_,Eventually.of_forall fun _ => Sky.caps_beacon le_rfl le_rfl⟩
  rw [gap_scale]
  dscale
  exact Eventually.of_forall fun i =>
    (Sky.lower_iff_push.mp (Sky.lower_beacon le_rfl)).defect

lemma rep_reset (p : e.Flock X) : p.obj.Rep p.reset := by
  have h : p.reset.Valid := by
    rw [reset]
    split
    · assumption
    · exact valid_beacon _
  exact ⟨h, kernel.mpr (fun r _ => by rw [h.reset])⟩

end Flock

namespace Obj.Internal

variable (x x' : e.Obj X) (y : e.Obj Y) (z : e.Obj Z)
open World

lemma rep_anchor (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (t : ℝ) : (e.anchor X t).Rep (fun i => (e.s i).beacon (X i) t) := by
  rw [anchor_obj]
  exact (Flock.valid_beacon t).rep

lemma rep_flock : x.Rep x.flock := by
  obtain ⟨r,rfl⟩ := Flock.obj_surj x
  exact Classical.epsilon_spec (p := r.obj.Rep) ⟨_,r.rep_reset⟩

section
variable {x x' y}

lemma Rep.near (h : x.Rep p) : x.flock.Near p :=
  Flock.near_of_rep (rep_flock x) h

lemma Rep.congr (h : x.Rep p) (hh : ∀ᶠ i in e.filter, p i = p' i) : x.Rep p' := by
  obtain ⟨a,b,hb⟩ := h.valid.bounded
  obtain ⟨_,hU,u⟩ := Flock.neighborhoods (p' := p')
    ⟨a,b,(hb.and hh).mono fun i hi => hi.2 ▸ hi.1⟩
  exact u (hh.mono fun i hi => hi.symm ▸ mem_of_mem_nhds (hU i)) h

lemma Rep.len (h : x.Rep p) : x.len = e.scale (fun i => (p i).len) :=
  (len_flock x).trans (Rep.near h).len

lemma Rep.defect (h : x.Rep p) (k : y.Rep q) (f : Wire X Y) :
    x.defect f y = e.scale (fun i => (p i).defect (f i) (q i)) :=
  (defect_flock ..).trans ((Rep.near h).defect (Rep.near k) f)

lemma Rep.D (h : x.Rep p) (k : x'.Rep p') :
    x.D x' = e.scale (fun i => (p i).gap (p' i)) :=
  Rep.defect k h _

lemma Rep.caps (h : x.Rep p) {a b : ℝ} (hc : ∀ᶠ i in e.filter, (p i).Caps a b) :
    x.Caps a b := by
  obtain ⟨_,hi⟩ := hc.exists
  refine ⟨hi.le, ?_, ?_⟩
  · change (e.anchor X a).D x = 0
    rw [Rep.D (rep_anchor ..) h]
    dscale
    exact hc.mono fun _ hj => (Sky.lower_iff_push.mp hj.lower).defect
  · change x.D (e.anchor X b) = 0
    rw [Rep.D h (rep_anchor ..)]
    dscale
    exact hc.mono fun _ hj => (Sky.upper_iff_push.mp hj.upper).defect

lemma Rep.tensor (h : x.Rep p) (k : y.Rep q) :
    (x.tensor y).Rep (fun i => (p i).ten (q i)) := by
  rw [tensor_obj]
  exact Flock.represent ((rep_flock x).valid.bounded.ten (rep_flock y).valid.bounded)
    (h.valid.bounded.ten k.valid.bounded) ((Rep.near h).ten (Rep.near k))

lemma Rep.shift (h : x.Rep p) (t : ℝ) :
    (x.shift t).Rep (fun i => (p i).shift t) := by
  rw [shift_obj]
  exact Flock.represent ((rep_flock x).valid.bounded.shift t)
    (h.valid.bounded.shift t) ((Rep.near h).shift t)

end

lemma exists_caps : ∃ a b, x.Caps a b := by
  obtain ⟨_,_,h⟩ := (rep_flock x).valid.bounded
  exact ⟨_,_,Rep.caps (rep_flock x) h⟩

lemma defect_nonneg (f : Wire X Y) : 0 ≤ x.defect f y := by
  rw [defect_flock]
  exact Flock.defect_nonneg ..

lemma defect_congr {f g : Wire X Y} (h : e.Same f g) :
    x.defect f y = x.defect g y := by
  rw [defect_flock,defect_flock]
  exact e.scale_congr (h.mono fun _ hi => by rw [hi])

lemma defect_comp (f : Wire X Y) (g : Wire Y Z) :
    x.defect (g.comp f) z ≤ x.defect f y + y.defect g z := by
  rw [defect_flock,defect_flock,defect_flock]
  exact Flock.defect_comp ..

lemma defect_zero : x.defect 0 y = 0 := by
  rw [Rep.defect (rep_flock _) (rep_flock _)]
  dscale
  exact Eventually.of_forall fun _ => Sky.defect_const ..

lemma id_arrow : x.Arrow (Wire.id X) x :=
  (defect_flock ..).trans (rep_flock x).valid.same

lemma neg_arrow : x.Arrow (-Wire.id X) x :=
  (defect_flock ..).trans (rep_flock x).valid.neg

lemma antisymm {x x' : e.Obj X} : x ≤ x' → x' ≤ x → x = x' := by
  intro h k
  exact (Flock.transfer (rep_flock x) (rep_flock x').valid.bounded
    ⟨(defect_flock ..).symm.trans h, (defect_flock ..).symm.trans k⟩).unique (rep_flock x')

lemma D_sub : x.D x' - x'.D x = x.len - x'.len := by
  rw [D,D,defect_flock,defect_flock,len_flock,len_flock]
  exact Flock.gap_sub ..

lemma defect_pair (f : Wire X Y) (g : Wire X Z) :
    x.defect (f.pair g) (y.tensor z) ≤ x.defect f y + x.defect g z := by
  rw [Rep.defect (rep_flock x) (Rep.tensor (rep_flock y) (rep_flock z))]
  simp only [defect_flock,Flock.defect]
  dscale
  exact Eventually.of_forall fun _ => Sky.defect_column ..

lemma len_tensor : (x.tensor y).len = x.len + y.len := by
  rw [Rep.len (Rep.tensor (rep_flock x) (rep_flock y)), len_flock,len_flock]
  dscale
  exact Eventually.of_forall fun _ => Sky.len_ten ..

lemma defect_shift (f : Wire X Y) (t : ℝ) :
    (x.shift t).defect f (y.shift t) = x.defect f y := by
  rw [Rep.defect (Rep.shift (rep_flock x) _) (Rep.shift (rep_flock y) _),defect_flock]
  exact e.scale_congr (Eventually.of_forall fun _ => Sky.defect_shift ..)

lemma shift_zero : x.shift 0 = x :=
  (Rep.congr (Rep.shift (rep_flock x) _) (Eventually.of_forall fun _ => Sky.shift_zero _)).unique
    (rep_flock x)

lemma shift_shift (s t : ℝ) : (x.shift s).shift t = x.shift (s+t) := by
  rw [add_comm]
  exact (Rep.congr (Rep.shift (Rep.shift (rep_flock x) _) _)
    (Eventually.of_forall fun _ => (Sky.shift_add ..).symm)).unique (Rep.shift (rep_flock x) _)

lemma len_shift (t : ℝ) : (x.shift t).len = x.len + t • e.span X := by
  rw [Rep.len (Rep.shift (rep_flock _) _),len_flock,span]
  dscale
  exact Eventually.of_forall fun _ => Sky.len_shift ..

lemma defect_tensor (f : Wire (Pair X Y) Z) :
    (x.tensor y).defect f z ≤ x.defect (f.comp Wire.inl) z + y.defect (f.comp Wire.inr) z := by
  rw [Rep.defect (Rep.tensor (rep_flock x) (rep_flock y)) (rep_flock z)]
  simp only [defect_flock,Flock.defect]
  dscale
  refine Eventually.of_forall fun i => ?_
  have h := (x.flock i).defect_row ((f.comp Wire.inl) i) (z.flock i) (y.flock i)
    ((f.comp Wire.inr) i)
  simp only [Wire.comp_apply, ← map_add, Wire.inl_apply, Wire.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add,Prod.mk.eta] at h
  exact h

lemma anchor_arrow (e : Macro I) (f : Wire X Y) {a b : ℝ} (h : b ≤ a) :
    (e.anchor X a).Arrow f (e.anchor Y b) := by
  rw [Arrow,Rep.defect (rep_anchor ..) (rep_anchor ..)]
  dscale
  exact Eventually.of_forall fun _ =>
    ((Sky.lower_beacon h).push (Sky.upper_beacon le_rfl) _).defect

lemma anchor_shift (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (a t : ℝ) : (e.anchor X a).shift t = e.anchor X (a+t) := by
  rw [add_comm]
  exact (Rep.congr (Rep.shift (rep_anchor ..) _) (Eventually.of_forall fun _ => shift_beacon ..)).unique
    (rep_anchor ..)

lemma len_anchor (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (a : ℝ) : (e.anchor X a).len = a • e.span X := by
  rw [Rep.len (rep_anchor ..), span]
  dscale
  exact Eventually.of_forall fun _ => len_beacon ..

lemma D_convex (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    x.D (x'.shift ((1-t)*a + t*b)) ≤ (1-t) • x.D (x'.shift a) + t • x.D (x'.shift b) := by
  rw [Rep.D (rep_flock x) (Rep.shift (rep_flock x') _),
    Rep.D (rep_flock x) (Rep.shift (rep_flock x') _),
    Rep.D (rep_flock x) (Rep.shift (rep_flock x') _)]
  dscale
  refine Eventually.of_forall fun i => ?_
  let p := x'.flock i
  let q := x.flock i
  have h := (p.shift a).defect_mix id q (p.shift b) q ht
  rw [CAT.mix_self, Sky.shift, Sky.shift, CAT.Splitter.mix_shift _ ht, CAT.mix_self] at h
  exact h

end Obj.Internal
end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
