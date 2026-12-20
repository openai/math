module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ray
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# One-ray proof: Koszul diagrams
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep.OneRay
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {ℓ : C.LocLen} {v : QRow ℕ}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} {x y : T.A}
  {a c t : ℝ}

/-- Two commuting homogeneous operators. -/
structure Pencil (W : WallRep C J) (D : WallDom) (G H : HMat ℕ) where
  x : HMat ℕ → C.Arr
  y : HMat ℕ → C.Arr
  left {A : HMat ℕ} : D.Valid A → D.Valid (A + G)
  right {A : HMat ℕ} : D.Valid A → D.Valid (A + H)
  xon {A : HMat ℕ} : D.Valid A → x A :ₒ W.X A ⟶ W.X (A + G)
  yon {A : HMat ℕ} : D.Valid A → y A :ₒ W.X A ⟶ W.X (A + H)
  comm {A : HMat ℕ} : D.Valid A → y (A + G) ⊚ x A = x (A + H) ⊚ y A
  xwall {A : HMat ℕ} {p : Wall J} : D.Valid A → D.Step p →
    x (A + p.wt) ⊚ W.d p A = W.d p (A + G) ⊚ x A
  ywall {A : HMat ℕ} {p : Wall J} : D.Valid A → D.Step p →
    y (A + p.wt) ⊚ W.d p A = W.d p (A + H) ⊚ y A

namespace Pencil

variable (K : Pencil W D G H)

def col (K : Pencil W D G H) (A : HMat ℕ) : C.Arr :=
  (K.x A).pair (K.y A)

def row (K : Pencil W D G H) (A : HMat ℕ) : C.Arr :=
  (-(K.y (A + G))).copair (K.x (A + H))

def Covers (A : HMat ℕ) : Prop :=
  (K.y (A + G)).im ⊔ (K.x (A + H)).im = (W.X (A + G + H)).full

def Cover : Prop :=
  ∀ ⦃A⦄, D.Valid A → (W.X A).full ≠ ⊥ → K.Covers A

def PB (A : HMat ℕ) : Prop :=
  IsPullback (K.x A) (K.y A) (K.y (A + G)) (K.x (A + H))

def Sized (ℓ : C.LocLen) (A : HMat ℕ) : Prop :=
  ℓ (K.row A).ker = ℓ.obj (W.X A)

def wall (dc : D.Closed) (l : W.Laws D) (hp : D.Step p) (hq : D.Step q) :
    Pencil W D p.wt q.wt where
  x := W.d p
  y := W.d q
  left h := dc.step h hp
  right h := dc.step h hq
  xon h := l.on h hp
  yon h := l.on h hq
  comm h := l.comm h hp hq
  xwall h hr := l.comm h hr hp
  ywall h hr := l.comm h hr hq

def mark (pc : D.MarkClosed P) (ml : W.MarkLaws D P m)
    (hH : P H) (pen : T.Pencil H x y) :
    Pencil W D H H where
  x A := m H A x
  y A := m H A y
  left h := pc.valid h hH
  right h := pc.valid h hH
  xon h := ml.on h hH pen.left
  yon h := ml.on h hH pen.right
  comm h := ml.swap h hH hH pen.left pen.right
  xwall h hr := ml.comm h hH pen.left hr
  ywall h hr := ml.comm h hH pen.right hr

theorem wall_cover (cv : W.Cover D) (ha : p.Alt q)
    {dc : D.Closed} {l : W.Laws D} {hp : D.Step p} {hq : D.Step q} :
    (wall dc l hp hq).Cover :=
  fun _ h => cv h hp hq ha

theorem mark_cover (mc : W.MarkCover D P m) (hS : H.Step)
    {pc : D.MarkClosed P} {ml : W.MarkLaws D P m}
    {hH : P H} {pen : T.Pencil H x y} :
    (mark pc ml hH pen).Cover :=
  fun _ h => mc h hH hS pen

theorem top (hA : D.Valid A) :
    K.y (A + G) :ₒ W.X (A + G) ⟶ W.X (A + G + H) :=
  K.yon (K.left hA)

theorem bot (hA : D.Valid A) :
    K.x (A + H) :ₒ W.X (A + H) ⟶ W.X (A + G + H) := by
  rw [add_right_comm A G]; exact K.xon (K.right hA)

theorem col_on (hA : D.Valid A) :
    K.col A :ₒ W.X A ⟶ W.X (A + G) ⊞ W.X (A + H) :=
  (K.xon hA).pair (K.yon hA)

theorem row_on (hA : D.Valid A) :
    K.row A :ₒ W.X (A + G) ⊞ W.X (A + H) ⟶ W.X (A + G + H) :=
  (K.top hA).neg.copair (K.bot hA)

theorem covers_iff (hA : D.Valid A) : K.Covers A ↔ (K.row A).Epi := by
  have := K.top hA
  have := K.bot hA
  rwₒ [Epi, (K.row_on hA).2, row, im_copair, im_neg, Covers]

theorem row_loc (loc : W.IsLocal D ℓ) (hA : D.Valid A) :
    ℓ.Local (K.row A).src.full := by
  rw [(K.row_on hA).1]
  exact (loc (K.left hA)).plus (loc (K.right hA))

theorem pb_iff [ℓ.Strict] (loc : W.IsLocal D ℓ) (hA : D.Valid A) :
    K.PB A ↔ (K.col A).Mono ∧ K.Sized ℓ A := by
  have := K.xon hA
  have := K.yon hA
  have := K.top hA
  have := K.bot hA
  unfold Sized
  rw [← (K.col_on hA).1]
  have l : ℓ.Local (K.col A).src.full := by rw [(K.col_on hA).1]; exact loc hA
  constructor
  · intro (pb : IsPullback ..)
    have e : (K.col A).im = (K.row A).ker := pb.exact.eq
    exact ⟨pb.mono, by rw [← e]; exact ℓ.arr_of_mono pb.mono l⟩
  · rintro ⟨m,s⟩
    refine ⟨by wt, by wt, by wt, by wt, m, by wt, ?_⟩
    change (K.col A).im = (K.row A).ker
    refine ℓ.eq_of_le (K.row_loc loc hA).ker ?_ ?_
    · exact IsPullback.im_pair_le (by wt) (by wt) (K.comm hA)
    · rw [s, ← ℓ.arr_of_mono m l]; exact le_rfl

end Pencil

def Euler (W : WallRep C J) (ℓ : C.LocLen) (A G H : HMat ℕ) : Prop :=
  ℓ.obj (W.X A) + ℓ.obj (W.X (A+G+H)) =
    ℓ.obj (W.X (A+G)) + ℓ.obj (W.X (A+H))

theorem Pencil.sized_iff [ℓ.Strict] (K : Pencil W D G H)
    (loc : W.IsLocal D ℓ) (hA : D.Valid A) (e : Euler W ℓ A G H) :
    K.Sized ℓ A ↔ K.Covers A := by
  have h : ℓ.Local (K.row A).tgt.full := by
    rw [(K.row_on hA).2]; exact loc (K.right (K.left hA))
  have eq := ℓ.arr_add_ker _ (K.row_loc loc hA)
  rw [(K.row_on hA).1, ℓ.obj_plus (loc (K.left hA)) (loc (K.right hA)), ← e] at eq
  rw [K.covers_iff hA, ℓ.epi_iff_arr h, (K.row_on hA).2, Sized]
  constructor <;> intro h' <;> linarith only [h', eq]

/-- A nonnegative step along a ray. -/
def Along (D : WallDom) (v : QRow ℕ) (G : HMat ℕ) : Prop :=
  ∃ t, D.Scalar t ∧ 0 ≤ t ∧ G = t • v.sq

theorem along (hp : D.Step p) : Along D p.v p.wt :=
  ⟨_, hp.scalar, hp.nonneg, rfl⟩

theorem along_alt (hq : D.Step q) (ha : p.Alt q) : Along D p.v q.wt := ha.1.symm ▸ along hq

theorem Along.add (hg : Along D v G) (hh : Along D v H) (dc : D.Closed) :
    Along D v (G + H) := by
  obtain ⟨t,ht,nt,rfl⟩ := hg
  obtain ⟨s,hs,ns,rfl⟩ := hh
  exact ⟨_, dc.add ht hs, add_nonneg nt ns, (add_smul ..).symm⟩

theorem Along.grows (hg : Along D v G) (dc : D.Closed) (g : W.GrowsAt D ℓ A v) :
    W.GrowsAt D ℓ (A+G) v := by
  obtain ⟨t,ht,-,rfl⟩ := hg
  exact g.add dc ht

theorem Along.len (hg : Along D v G) (g : W.ConstantAt D ℓ A v) :
    ℓ.obj (W.X (A+G)) = ℓ.obj (W.X A) := by
  obtain ⟨t,ht,-,rfl⟩ := hg
  exact g _ ht

theorem constant_euler (dc : D.Closed) (hg : Along D v G) (hh : Along D v H)
    (g : W.ConstantAt D ℓ A v) : Euler W ℓ A G H := by
  rw [Euler, add_assoc, (hg.add hh dc).len g, hg.len g, hh.len g]

theorem profile_euler (dc : D.Closed) (hg : Along D v G) (hh : Along D v H)
    (g : W.Profile D ℓ A v a c) (ha : 0 ≤ a) : Euler W ℓ A G H := by
  obtain ⟨t,ht,nt,rfl⟩ := hg
  obtain ⟨s,hs,ns,rfl⟩ := hh
  rw [Euler, add_assoc, ← add_smul, g.len dc, g _ ht, g _ hs, g _ (dc.add ht hs)]
  repeat rw [max_eq_left (by positivity)]
  ring

theorem profile_pos [ℓ.Strict] (g : W.Profile D ℓ A v a c)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (hA : D.Valid A) :
    (W.X A).full ≠ ⊥ ↔ 0 < a ∧ 0 < c := by
  have e : (W.X A).full ≠ ⊥ ↔ 0 < ℓ.obj (W.X A) := by
    rw [lt_iff_le_and_ne, and_iff_right (ℓ.obj_nonneg (loc hA)), Ne, LocLen.obj,
      ← ℓ.eq_zero_iff (loc hA), ne_comm]
  simp [e, g.len dc, mul_pos_iff, and_comm]

theorem euler [ℓ.Strict] (dc : D.Closed) (r : W.Regular D ℓ)
    (hv : D.Ray v) (hg : Along D v G) (hh : Along D v H)
    (hA : D.Valid A) (nz : (W.X A).full ≠ ⊥) :
    Euler W ℓ A G H := by
  rcases r.shape hA hv with g | g
  · obtain ⟨a,c,-,g⟩ := g.profile
    exact profile_euler dc hg hh g ((profile_pos g dc r.isLocal hA).mp nz).1.le
  · exact constant_euler dc hg hh g

/-! ### Covers from PB -/

theorem wallCover [ℓ.Strict] (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) (lx : W.Lex D) : W.Cover D := by
  intro A p q hA hp hq ha nz
  let K := Pencil.wall dc l hp hq
  have e := euler dc r hp.ray (along hp) (along_alt hq ha) hA nz
  exact (K.sized_iff r.isLocal hA e).mp <|
    ((K.pb_iff r.isLocal hA).mp (lx hA hp hq ha)).2

theorem markCover [ℓ.Strict] (r : W.Regular D ℓ) (dc : D.Closed)
    (pc : D.MarkClosed P) (ps : D.MarkSteps P)
    (ml : W.MarkLaws D P m) (lx : m.Lex D P) : W.MarkCover D P m := by
  intro A H x y hA hH hS pen nz
  have e : Euler W ℓ A H H := by
    by_cases h : H = 0
    · simp [Euler, h]
    · obtain ⟨v,t,hv,ht,pos,he⟩ := ps hH hS h
      have d : Along D v H := ⟨_, ht, pos.le, he⟩
      exact euler dc r hv d d hA nz
  let K := Pencil.mark pc ml hH pen
  exact (K.sized_iff r.isLocal hA e).mp <|
    ((K.pb_iff r.isLocal hA).mp (lx hA hH hS pen)).2

end OAI.NumberTheory.BSD.RADCOM.WallRep.OneRay
