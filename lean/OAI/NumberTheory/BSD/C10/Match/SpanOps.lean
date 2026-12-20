module
public import OAI.NumberTheory.BSD.C10.Match.Interval
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Operations on spans

Cylinders commute with clipping and boxing. Binary box of independent
cylinders from tensor factors is tensor product on both numerators and
intervals (for the latter identity, in volume).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.Span
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} {X Y Z : C.Obj} {ι κ : Type*}

theorem vol (s : Span X) :
    s.obj.vol = len s.hi - len s.lo := by
  rw [obj, Cut.vol_interval, gap_of_ge s.le]

/-- Clip the proposed lower endpoint to the upper. -/
@[simps]
def clip (k t : X.Cut) : Span X where
  lo := t ⊓ k
  hi := t
  le := inf_le_left

theorem vol_clip (k t : X.Cut) :
    (clip k t).obj.vol = gap t k := by
  rw [vol, clip_lo, clip_hi]
  rfl

theorem clip_self (s : Span X) : clip s.lo s.hi = s :=
  Span.ext (inf_eq_right.mpr s.le) rfl

theorem map_id (s : Span X) : s.map X.id = s :=
  Span.ext (Hom.id_map _) (Hom.id_map _)

theorem map_comp (s : Span X) (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    s.map (g ∘ₒ f) = (s.map f).map g :=
  Span.ext (Hom.comp_map ..) (Hom.comp_map ..)

theorem vol_map (s : Span X) (e : X ≅ₒ Y) :
    (s.map e.hom).obj.vol = s.obj.vol := by
  simp only [vol, map_lo, map_hi, Hom.len_map_of_injective e.injective]

theorem pair_comm (s t : Span X) : s.pair t = t.pair s := by
  apply Span.ext <;> simp only [pair_lo, pair_hi, inf_comm, sup_comm]

theorem pair_all (s : Span X) : s.pair (all X) = s := by
  apply Span.ext <;> simp [inf_eq_right.mpr s.le]

theorem all_pair (s : Span X) : (all X).pair s = s := by
  rw [pair_comm, pair_all]

section
variable [C.Full]

theorem box_clip (s : ι → Span X) :
    box s = clip (⨆ i, (s i).lo) (⨅ i, (s i).hi) := rfl

theorem box_reindex (e : κ ≃ ι) (s : ι → Span X) :
    box (fun k => s (e k)) = box s := by
  rw [box_clip, box_clip, e.iSup_comp (g := fun i => (s i).lo), e.iInf_comp (g := fun i => (s i).hi)]

theorem box_congr (e : ι ≃ κ) {s : ι → Span X} {t : κ → Span X}
    (h : ∀ i, s i = t (e i)) :
    box s = box t := by
  rw [funext h]
  exact box_reindex ..

theorem box_empty [IsEmpty ι] (s : ι → Span X) : box s = all X := by
  apply Span.ext <;> simp

theorem box_one [Unique ι] (s : ι → Span X) : box s = s default := by
  rw [box_clip]
  simpa using (clip_self (s default))

end

section
variable {R : Type} {A : R → C.Obj}

theorem vol_direct [Fintype R] (w : Direct X A) (s : ∀ r, Span (A r)) :
    (direct w s).obj.vol = ∑ r, (s r).obj.vol := by
  simp_rw [vol, direct_lo, direct_hi, Direct.len_cut, Finset.sum_sub_distrib]

theorem direct_eq_sum [Finite R] [C.Full]
    (w : Direct X A) (s : ∀ r, Span (A r)) :
    direct w s = sum (fun r => (s r).map (w.inj r)) := by
  apply Span.ext
  · exact eq_of_forall_ge_iff fun _ => w.cut_le.trans iSup_le_iff.symm
  · exact eq_of_forall_ge_iff fun _ => w.cut_le.trans iSup_le_iff.symm

end

variable [C.Tensor]

theorem cyl_all (p : Slot X Y) :
    (all X).cyl p = all Y :=
  Span.ext p.cut_bot p.cut_top

section
variable [C.TensorFlat]

theorem cyl_clip (k t : X.Cut) (p : Slot X Y) :
    (clip k t).cyl p = clip (p.cut k) (p.cut t) :=
  Span.ext (p.cut_inf ..) rfl

theorem cyl_pair (s t : Span X) (p : Slot X Y) :
    (s.pair t).cyl p = (s.cyl p).pair (t.cyl p) := by
  apply Span.ext <;> simp

variable [C.TensorVol] [C.Full]

theorem cyl_box (s : ι → Span X) (p : Slot X Y) :
    (box s).cyl p = box (fun i => (s i).cyl p) := by
  apply Span.ext <;> simp

theorem cyl_sum (s : ι → Span X) (p : Slot X Y) :
    (sum s).cyl p = sum (fun i => (s i).cyl p) := by
  apply Span.ext <;> simp

end

variable [C.TensorVol] [C.Strict]

theorem cyl_id (s : Span X) :
    s.cyl (Slot.id X) = s :=
  Span.ext (Slot.id_cut _) (Slot.id_cut _)

theorem cyl_comp (s : Span X) (q : Slot Y Z) (p : Slot X Y) :
    s.cyl (q.comp p) = (s.cyl p).cyl q :=
  Span.ext (Slot.comp_cut ..) (Slot.comp_cut ..)

theorem cyl_iso (s : Span X) (e : X ≅ₒ Y) :
    s.cyl (Slot.iso e) = s.map e.hom :=
  Span.ext (Slot.iso_cut ..) (Slot.iso_cut ..)

theorem vol_cyl (s : Span X) (p : Slot X Y) :
    (s.cyl p).obj.vol = s.obj.vol * p.aux.vol := by
  rw [vol, vol, cyl_lo, cyl_hi, Slot.len_cut, Slot.len_cut, sub_mul]

theorem vol_cyl_of_one (s : Span X) (p : Slot X Y) (h : X.vol = 1) :
    (s.cyl p).obj.vol = s.obj.vol * Y.vol := by
  rw [vol_cyl, p.vol, h, one_mul]

variable [C.TensorFlat]

theorem tens_eq_clip (s : Span X) (t : Span Y) :
    s.tens t = clip (s.lo.cross t.lo) (s.hi ⊗ₛ t.hi) := by
  apply Span.ext
  · simp only [tens, pair_lo, cyl_hi, cyl_lo, Slot.left_cut, Slot.right_cut, clip_lo,
      Cut.cross, ← Cut.tens_inf_inf, inf_top_eq, top_inf_eq]
  · simp only [tens, pair_hi, cyl_hi, Slot.left_cut, Slot.right_cut, clip_hi,
      ← Cut.tens_inf_inf, inf_top_eq, top_inf_eq]

theorem tens_hi (s : Span X) (t : Span Y) :
    (s.tens t).hi = s.hi ⊗ₛ t.hi := by
  rw [tens_eq_clip, clip_hi]

theorem tens_lo (s : Span X) (t : Span Y) :
    (s.tens t).lo = s.lo ⊗ₛ t.hi ⊔ s.hi ⊗ₛ t.lo := by
  rw [tens_eq_clip, clip_lo, Cut.tens_inf_cross,
    inf_eq_right.mpr s.le, inf_eq_right.mpr t.le]

theorem vol_tens (s : Span X) (t : Span Y) :
    (s.tens t).obj.vol = s.obj.vol * t.obj.vol := by
  rw [tens_eq_clip, vol_clip, Cut.gap_tens_cross]
  simp only [obj, Cut.vol_interval]

theorem map_tens {W : C.Obj} (s : Span X) (t : Span Y) (f : X ⟶ₒ Z) (g : Y ⟶ₒ W) :
    (s.tens t).map (f ⊗ₕ g) = (s.map f).tens (t.map g) := by
  apply Span.ext
  · simp only [map_lo, tens_lo, Hom.map_sup, Hom.map_tens, map_hi]
  · simp only [map_hi, tens_hi, Hom.map_tens]

theorem cyl_tens {W : C.Obj} (s : Span X) (t : Span Y) (p : Slot X Z) (q : Slot Y W) :
    (s.tens t).cyl (p.tens q) = (s.cyl p).tens (t.cyl q) := by
  apply Span.ext
  · simp only [cyl_lo, tens_lo, Slot.cut_sup, Slot.tens_cut, cyl_hi]
  · simp only [cyl_hi, tens_hi, Slot.tens_cut]

omit [C.TensorFlat]
omit [C.TensorVol] [C.Strict] in
theorem tens_all (s : Span X) (Y : C.Obj) :
    s.tens (all Y) = s.cyl (Slot.left X Y) := by rw [tens, cyl_all, pair_all]

omit [C.TensorVol] [C.Strict] in
theorem all_tens (X : C.Obj) (t : Span Y) :
    (all X).tens t = t.cyl (Slot.right X Y) := by rw [tens, cyl_all, all_pair]

theorem cyl_of (s : Span X) (e : X ⊗ₒ Y ≅ₒ Z) :
    s.cyl (Slot.of e) = (s.tens (all Y)).map e.hom := by
  rw [tens_all]
  apply Span.ext
  · simp only [map_lo, cyl_lo, Slot.of_cut, Slot.left_cut]
  · simp only [map_hi, cyl_hi, Slot.of_cut, Slot.left_cut]

end OAI.NumberTheory.BSD.C10.Span
