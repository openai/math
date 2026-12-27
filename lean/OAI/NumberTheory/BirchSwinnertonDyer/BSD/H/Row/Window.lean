module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory

/-!
# The thermal window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat hiding pull pull_one
open Flat Band
open scoped Classical

section
variable {J K α : Type} [Field K] {m : Hub J K} {e : Axis} {g : Lot J}
    {A B : Shape J} {x : Band m A}

theorem Ready.small (hx : Ready e g x) {c} (h : m.Small c) :
    push (c • 1) x ≤ x := by
  obtain ⟨D,p,_,rfl⟩ := hx.out
  rw [push_le,pull_pull,mm_smul,mm_one,← one_mm (inl A D K),← smul_mm,← pull_pull]
  rw [pull_one, ← pull_pull]
  apply pull_mono
  rw [Plane.le_pull _ _ ((m.ok_one _).smul h).limited]
  exact p.scale_small h

theorem push_sum {f : α → Mat B A K} {y : Band m B}
    (h : ∀ i, push (f i) x ≤ y) (s : Finset α) :
    push (∑ i ∈ s, f i) x ≤ y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact (push_add _ _ _).trans (sup_le (h i) ih)

theorem Ready.base_unit (hx : Ready e g x) :
    bind x (blank m 1) = pull ((Reindex.unitR A).mat K) x := by
  obtain ⟨D,p,_,rfl⟩ := hx.out
  rw [blank,← pull_one (Plane.sheet (Plane.base _ 1)),
    bind_presentation (m.split_left ..) (m.frame_one _).splitIncl,pull_pull]
  conv_rhs =>
    rw [← Reindex.unitR_nat,← pull_pull]

  congr 1
  conv_rhs =>
    rw [← Plane.ten_unitR p, (m.frame_mat _).basis.sheet_pull]
  simp

variable [Fintype α]

theorem Ready.slot_le (hx : Ready e g x) (i : α) :
    push (slot A i) x ≤ Row.batch x α := by
  rw [slot_eq, ← push_push, Reindex.tr_mat,
    ← (m.frame_mat _).pull_eq, ← hx.base_unit]
  exact (bind_push_R (m.ok_stem i).limited _ _).trans (bind_mono le_rfl (m.ok_stem i).blank_le)

theorem Ready.tr_slot_le (hx : Ready e g x) (i : α) :
    push (slot A i).tr (Row.batch x α) ≤ x := by
  rw [slot_eq,tr_mm,tr_tr,tr_kron,tr_one,← push_push,push_le,← hx.base_unit]
  exact (bind_push_R (m.ok_stem i).tr.limited _ _).trans (bind_mono le_rfl (m.ok_stem i).tr.blank_le)

end

namespace Venue

open H2 CategoryTheory

variable {I J K R : Type} [Nonempty I] [Field K] {G : Menu I} [CommRing R] [CharZero R]
  {X A B C : G.rig R}

variable {v : Venue J K G R} {a b : ℕ}

theorem Holds.rep (p : Copies X a A) {x : v.raw.pt X} {w} (h : Holds x w) :
    ∃ y, Holds (p.rep x) y ∧
      ∀ i, push (v.mat (p.ι i)) w ≤ y ∧ push (v.mat (p.π i)) y ≤ w := by
  induction p with
  | one =>
    rw [Copies.rep]
    exact ⟨_,h,by simp⟩
  | more p s ih =>
    obtain ⟨y,k,f⟩ := ih
    rw [Copies.rep]
    refine ⟨_,h.blk s k, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simp [pair,← mat_comp]
    | succ j =>
      constructor
      · rw [Copies.ι_succ,mat_comp,← push_push]
        exact le_sup_of_le_right (push_mono _ (f j).1)
      · simpa [pair,← mat_comp] using (f j).2

variable (v) (p : Copies X a A) (q : Copies X b B) (s : SumFrame A B C)

def pen (M : Matrix (Fin b) (Fin a) ℤ) := v.mat (p.mat q M)

theorem limited_pen (M) : v.hub.Limited (v.pen p q M) := (v.ok _).limited

variable {v}

theorem Holds.img {x : v.raw.pt X} {w} {z : v.raw.pt A} {u}
    (h : Holds (q.rep x) w) (k : Holds z u) (M) :
    Holds (Law.img p q s x z M) (push (v.pen p q M) u ⊔ w) := by
  have t := ((k.blk s h).act (s.shearIso (p.mat q M))).proj s.swap
  simpa [pair,pen,← mat_comp,show s.swap.fst = s.snd from rfl] using! t

theorem Holds.stack {x : v.raw.pt X} {w} (h : Holds x w)
    {f : Fin a → v.raw.pt X} {g} (k : ∀ i, Holds (f i) (g i)) :
    Holds (Law.stack x f) (Law.stack w g) := by
  induction a with
  | zero => rw [Law.stack,Law.stack]; exact h
  | succ _ ih =>
    rw [Law.stack,Law.stack]
    exact (k 0).sup (ih (fun i => k i.succ))

/-- Data sufficient for a window test, abstracting from points. -/
structure Test (v : Venue J K G R) (L : Law) (h : ℝ)
    (p : Copies X L.a A) (q : Copies X L.b B)
    (x : v.Bands X) (u : v.Bands A) (y : v.Bands B) : Prop where
  pos : 0 < h
  hx : Ready v.axis (v.lot B) x
  hu : Ready v.axis (v.lot B) u
  hy : v.Valid B y
  input i : push (v.mat (p.π i)) u ≤ raise h x
  output i : push (v.mat (q.ι i)) x ≤ y
  sub i : push (v.pen p q (L.M i)) u ≤ y

theorem obeys_test (L : Law) (hk : 0 ≤ L.k)
    (bound : ∀ {h X A B} {p : Copies X L.a A} {q : Copies X L.b B}
      {x u y}, v.Test L h p q x u y →
        curve v.axis (v.lot B) u (v.pen p q L.W) y (-L.k * h) ≤ L.c * h * wt X) :
    v.raw.Obeys L := by
  intro X A B C p q s x z h hp _ hz
  have xx := Seat.holds (v:=v) x
  have zz := Seat.holds (v:=v) z
  obtain ⟨d,hd,kd⟩ := xx.rep p
  obtain ⟨w,hw,kw⟩ := xx.rep q
  let u := Seat.rep z ⊓ raise h d
  have hu : Holds z u := by
    simpa only [inf_eq_left.mpr hz] using zz.inf (hd.shift h)

  let f i := push (v.pen p q (L.M i)) u ⊔ w
  let y := Law.stack w f
  have hy : Holds (L.den p q s x z) y :=
    hw.stack (fun i => hw.img p q s hu (L.M i))
  obtain ⟨wy,fy⟩ := (Law.stack_le w f y).mp le_rfl
  have t : v.Test L h p q (Seat.rep x) u y := by
    refine ⟨hp,?_,?_,hy.ok,fun i => ?_,fun i => (kw i).1.trans wy,
      fun i => le_sup_left.trans (fy i)⟩
    · rw [← v.lot_eq q.gd]; exact xx.ok
    · rw [← v.lot_eq q.gd, v.lot_eq p.gd]; exact hu.ok
    · refine (push_mono _ (show u ≤ raise h d from inf_le_right)).trans ?_
      rw [push_raise]; exact raise_mono _ (kd i).2
  have hn : Holds (L.num p q s x z h)
      (y ⊔ push (v.pen p q L.W) (raise (-L.k*h) u)) := by
    have m := hy.sup ((hw.img p q s hu L.W).shift (-L.k*h))
    have g : raise (-L.k*h) w ≤ y :=
      ((hw.ok.raise_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hp.le)).trans_eq
        hw.ok.raise_zero).trans wy
    rw [raise_sup,← push_raise,← sup_assoc,sup_eq_left.mpr (le_sup_of_le_left g)] at m
    exact m

  rw [hn.vol,hy.vol,← sub_div]
  apply le_of_mul_le_mul_right _ (wt_pos X)
  rw [mul_assoc,← q.wt_eq,div_mul_cancel₀ _ (wt_pos B).ne']
  exact bound t

section

variable (v)

theorem pen_eq (M) :
    v.pen p q M =
      ∑ k, ∑ j, (↑(M k j) : J → K) • (v.mat (q.ι k) ◆ v.mat (p.π j)) := by
  rw [pen,Copies.mat,Finset.sum_comm]
  simp [mat_comp]
  simp_rw [← Int.cast_smul_eq_zsmul (R:= J → K), smul_mm]

theorem pen_ratio (M D W) (t : ℤ)
    (e : ∀ k j, M k j = D k j + t * W k j) :
    v.pen p q M = v.pen p q D + (t : J → K) • v.pen p q W := by
  simp only [pen_eq,e,Int.cast_add, Int.cast_mul, add_smul, mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem pen_multiple (M W) (n : ℕ)
    (e : ∀ k j, M k j = (n : ℤ) * W k j) :
    v.pen p q M = (n : J → K) • v.pen p q W := by
  simp only [pen_eq,e,Int.cast_mul, Int.cast_natCast,mul_smul,Finset.smul_sum]

def readMap := ∑ j, v.mat (p.π j) ◆ (slot (v.shape A) j).tr

def writeMap := ∑ k, slot (v.shape B) k ◆ v.mat (q.ι k)

def relay := v.writeMap q ◆ v.readMap p

theorem limited_read : v.hub.Limited (v.readMap p) :=
  (Hub.OK.sum (fun j => (v.ok _).mm (v.hub.ok_slot j).tr) _).limited

theorem limited_write : v.hub.Limited (v.writeMap q) :=
  (Hub.OK.sum (fun k => (v.hub.ok_slot k).mm (v.ok _)) _).limited

theorem limited_relay : v.hub.Limited (v.relay p q) :=
  (v.limited_write q).mm (v.limited_read p)

theorem read_slot (i) : v.readMap p ◆ slot (v.shape A) i = v.mat (p.π i) := by
  simp [readMap,apply_ite (mm _)]

theorem slot_write (i) : (slot (v.shape B) i).tr ◆ v.writeMap q = v.mat (q.ι i) := by
  rw [writeMap,mm_sum]
  simp_rw [← mm_assoc,tr_slot]
  rw [Finset.sum_eq_single i]
  · simp
  · intro _ _ h; simp [Ne.symm h]
  · simp

end

end Venue

section
variable {J K α β : Type} [Field K] [Fintype α] [Fintype β]

def cloth (M : Matrix α β ℤ) : Mat (gray α : Shape J) (gray β) K :=
  fun _ => Matrix.of fun i j => ↑(M i j)

theorem ink_cloth (M : Matrix α β ℤ) (i j) :
    (ink (cloth M) i j : J → K) = ↑(M i j) := by funext; simp [ink,cloth]

theorem ok_cloth (m : Hub J K) (M : Matrix α β ℤ) :
    m.OK (cloth M) := Hub.ok_of_ev (.of_forall (fun _ _ _ => logVal_int ..))

end

namespace Venue

open H2 CategoryTheory

variable {I J K R : Type} [Nonempty I] [Field K] {G : Menu I} [CommRing R] [CharZero R]
  {X A B C : G.rig R}

variable {v : Venue J K G R} {a b : ℕ}

theorem relay_pen (v : Venue J K G R) (p : Copies X a A) (q : Copies X b B) (M) :
    Pulse.catchMat (slot _) (slot _) (v.relay p q) (cloth M) = v.pen p q M := by
  rw [Pulse.catchMat,relay,pen_eq]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ink_cloth,mm_assoc,read_slot,← mm_assoc,slot_write]

namespace Test

variable {L : Law} {h : ℝ} {p : Copies X L.a A} {q : Copies X L.b B}
  {x u y} (t : v.Test L h p q x u y)
include t

theorem relay {d} (hd : 0 < d) :
    earnings v.axis (v.lot B) d (batch u (Fin L.a)) (v.relay p q)
      (batch (raise h y) (Fin L.b)) ≤ wt X := by
  have hy := t.hy.raise h
  refine le_trans (earnings.via (t.hu.batch _) (t.hx.raise h) (hy.batch _)
    (v.limited_read _) (v.limited_write _) ?_ (r:=0) ?_ hd) ?_
  · apply push_sum (f:=fun j => _)
    intro j; rw [← push_push]
    exact (push_mono _ (t.hu.tr_slot_le j)).trans (t.input j)
  · rw [(t.hx.raise h).raise_zero]
    apply push_sum
    intro k; rw [← push_push,push_raise]
    exact (push_mono _ (raise_mono _ (t.output k))).trans (hy.slot_le k)
  · rw [← v.lot_eq q.gd,v.size_wt]; simp

theorem cheap (i) {d} (hd : 0 < d) :
    earnings v.axis (v.lot B) d u (v.pen p q (L.M i)) (raise h y) ≤
      wt X * (Real.exp (-h/d) * L.b) := by
  rw [← one_mm (v.pen p q (L.M i))]
  apply (earnings.via t.hu t.hy (t.hy.raise h) (v.limited_pen ..)
    (v.hub.limited_one _) (t.sub i) (r:=h) (by simp) hd).trans
  rw [v.size_wt,q.wt_eq]; exact le_of_eq (by ring)

end Test
end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
