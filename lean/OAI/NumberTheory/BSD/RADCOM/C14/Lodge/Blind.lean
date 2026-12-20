module
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic

/-!
# Blind cuts in a horizontal register

Given any base bundle, extend it by the horizontal register (packet,
separator, sectors). We consider cuts that come from just the base
and packet, and are invariant by all moves. The mask, made in
each sector by moving the separator cut, is independent from the
whole lattice of such "blind" cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Lodge
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

variable {W : Coh} {R : Type*}
variable (L : Lodge W R)

/-- Integral move. -/
def move (A : W.C.Ob) (r : R) : W.C.Back.Arr :=
  A.back.id * L.g r

def pad (X : W.G.Back.Cut) : W.G.Back.Cut :=
  X * (W.H L.sep).full * (W.H L.Z.E).full

/-- Invariant packet cut (over a base). -/
structure Fixed (A : W.C.Ob) (X : W.G.Back.Cut) : Prop where
  le : X ≤ (W.H (A * L.pkt)).full
  stable (s) : (L.atShift A s).map (X * (W.H L.sep).full) ≤ X * (W.H L.sep).full

def Blind (A : W.C.Ob) (N : W.G.Back.Cut) : Prop :=
  ∃ X, L.Fixed A X ∧ N = L.pad X

variable [Fintype R] [AddCommGroup R]

def mask (A : W.C.Ob) (r : R) : W.G.Back.Cut :=
  (W.H A).full * L.I r

/-- Twist a cut (over packet and separator) by sectorwise moves. -/
def twine (A : W.C.Ob) (r : R) (X : W.G.Back.Cut) :=
  L.Z.sum fun s => (L.atShift A (s-r)).map X

variable [BackAPI] [W.Strict] [W.Metric] [W.TensorCompat]

lemma pad_mono : Monotone L.pad := by
  intro X Y h
  exact mul_le_mul' (mul_le_mul' h le_rfl) le_rfl

lemma pad_full (A) : L.pad (W.H (A * L.pkt)).full = (W.H (A * L.U)).full := by
  simp only [pad,U,H_mul,Ob.full_mul,mul_assoc]

lemma Harr_move (A r) : W.Harr (L.move A r) = L.atShift A r := by
  rw [move,Harr_mul,Harr_id]; rfl

lemma atShift_one (r) : L.atShift 1 r = L.shift r := by
  rw [atShift,H_one,Ob.id_one,one_mul]

lemma twine_sup (A r X Y) : L.twine A r (X ⊔ Y) = L.twine A r X ⊔ L.twine A r Y := by
  simp only [twine, Arr.map_sup, Sector.sum_sup]

variable {L} {v : W.Place} (l : L.Good v)
variable {A : W.C.Ob} {X Y : W.G.Back.Cut}

lemma Fixed.blind (x : L.Fixed A X) : L.Blind A (L.pad X) := ⟨_,x,rfl⟩

lemma Blind.le (x : L.Blind A X) : X ≤ (W.H (A * L.U)).full := by
  obtain ⟨_,x,rfl⟩ := x
  rw [← pad_full]
  exact L.pad_mono x.le

include l
namespace Good

lemma move_on (A r) :
    L.move A r :ₒ (A * L.pkt * L.sep).back ⟶ (A * L.pkt * L.sep).back := by
  have := l.on r
  unfold move
  wt

lemma move_iso (A r) : (L.move A r).Iso :=
  (Ob.iso_id _).mul (l.iso r)

-- Combined form; cf. `at_on` and `at_iso` (Shelf).
lemma atShift_props (A r) :
    (L.atShift A r :ₒ W.H (A * L.pkt * L.sep) ⟶ W.H (A * L.pkt * L.sep)) ∧
      (L.atShift A r).Iso := by
  rw [← Harr_move]
  exact ⟨W.Harr_on (l.move_on ..), W.iso_Harr (l.move_iso ..)⟩

lemma regular_mask (a : W.Bundle A) (r) :
    W.Regular (A * L.U) (L.mask A r) :=
  a.regular_full.mul (l.regular_I r)

lemma mask_twined (A r) :
    L.mask A r = L.twine A r ((W.H (A * L.pkt)).full * L.X) := by
  rw [mask, I, Sector.mul_sum, twine, H_mul, Ob.full_mul, mul_assoc]
  congr 1
  funext s
  have h := l.shift_on (s-r)
  have x := l.regular.le
  rwₒ [atShift, Arr.map_mul_cut, Ob.map_id, inf_idem]
  rfl

private lemma moved (A r X) :
    (L.atShift A r).map X ≤ (W.H (A * L.pkt * L.sep)).full := by
  have := (l.atShift_props A r).1
  wt

lemma len_twine (r) (x : X ≤ (W.H (A * L.pkt * L.sep)).full) :
    len (L.twine A r X) = len X * W.r L.Z.E := by
  have e (s) : len ((L.atShift A s).map X) = len X := by
    obtain ⟨o,i⟩ := l.atShift_props A s
    exact i.mono.len_map (by wt)
  rw [twine,l.even.len_sum_avg (fun _ => l.moved ..)]
  simp [e]

lemma twine_inf (A r X Y) :
    L.twine A r (X ⊓ Y) = L.twine A r X ⊓ L.twine A r Y := by
  unfold twine
  rw [← l.even.sum_inf (fun _ => l.moved ..) (fun _ => l.moved ..)]
  congr 1
  funext s
  exact (l.atShift_props A (s-r)).2.mono.map_inf X Y

lemma blind_cyl (x : X ≤ (W.H A).full) :
    L.Blind A (X * (W.H L.U).full) := by
  refine ⟨X * (W.H L.pkt).full, ⟨by wt, fun s => ?_⟩, ?_⟩
  · have := l.shift_on s
    rwₒ [mul_assoc, atShift, Arr.map_mul_cut, Ob.map_id, ← Ob.full_mul]
    exact mul_le_mul' inf_le_left (by wt)
  · simp only [U,H_mul,Ob.full_mul,pad,mul_assoc]

end Good

omit l in
lemma Blind.sup (x : L.Blind A X) (y : L.Blind A Y) :
    L.Blind A (X ⊔ Y) := by
  obtain ⟨_,x,rfl⟩ := x
  obtain ⟨_,y,rfl⟩ := y
  refine ⟨_,⟨sup_le x.le y.le, fun s => ?_⟩, ?_⟩
  · rw [Cut.sup_mul_cut, Arr.map_sup]
    exact sup_le_sup (x.stable _) (y.stable _)
  · simp only [pad,Cut.sup_mul_cut]

omit l in
lemma Blind.inf (x : L.Blind A X) (y : L.Blind A Y) :
    L.Blind A (X ⊓ Y) := by
  obtain ⟨X,x,rfl⟩ := x
  obtain ⟨Y,y,rfl⟩ := y
  have hx := x.le
  have hy := y.le
  refine ⟨X ⊓ Y,⟨inf_le_left.trans hx, fun s => ?_⟩, ?_⟩
  · rw [Cut.inf_mul_cut hx hy le_rfl]
    exact le_inf ((Arr.map_mono _ inf_le_left).trans (x.stable _))
      ((Arr.map_mono _ inf_le_right).trans (y.stable _))
  · unfold pad
    rw [Cut.inf_mul_cut hx hy le_rfl,
      Cut.inf_mul_cut (Cut.mul_le_full hx le_rfl) (Cut.mul_le_full hy le_rfl) le_rfl]

lemma Fixed.map (x : L.Fixed A X) (r) :
    (L.atShift A r).map (X * (W.H L.sep).full) = X * (W.H L.sep).full := by
  obtain ⟨o,i⟩ := l.atShift_props A r
  have := x.le
  exact eq_of_len_eq (x.stable r) (i.mono.len_map (by wt))

lemma Fixed.twined (x : L.Fixed A X) (r) :
    L.pad X = L.twine A r (X * (W.H L.sep).full) := by
  simp only [twine,x.map l,l.even.sum_const,pad]

lemma Fixed.inf_mask (x : L.Fixed A X) (r) :
    L.pad X ⊓ L.mask A r = L.twine A r (X * L.X) := by
  rw [l.mask_twined,x.twined l r,← l.twine_inf,Cut.exchange x.le l.regular.le]

lemma Blind.independent (x : L.Blind A X) (r) :
    len (X ⊓ L.mask A r) = len X * L.theta := by
  obtain ⟨_,x,rfl⟩ := x
  have := x.le
  have := l.regular.le
  rwₒ [x.inf_mask l,x.twined l r,l.len_twine,l.len_twine,Cut.len_mul x.le l.regular.le,
    Cut.len_mul x.le le_rfl,l.len_X,Ob.len_full,rk_H]
  ring

end OAI.NumberTheory.BSD.RADCOM.C14.Lodge
