module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Price

/-!
# Modular trading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

variable {x y x' y' : Band m A} {z w : Band m B}
variable {p q : Plane m A} {u : Plane m B}

/-- Shear comparison allows non-surjective matrices. -/
theorem shear_grade (hx : Ready e g x) (hz : Ready e g z)
    {a : Mat B A K} (ha : m.Limited a) :
    Ready e g (x ⊓ pull a z) ∧ Ready e g (z ⊔ push a x) ∧
      bill e g (x ⊓ pull a z) + bill e g (z ⊔ push a x) = bill e g x + bill e g z := by
  let T := block (1 : Mat B B K) a 0 (-1 : Mat A A K)
  let y := push T (blockSum z x)
  have hp : push (fst B A K) y = z ⊔ push a x := by simp [y,T]
  have hr : pull (inr B A K) y = x ⊓ pull a z := by
    unfold y T
    rw [← ha.shear.pull_eq]
    simp [inf_comm]
  rw [← hp,← hr]
  have hy : Ready e g y := (hz.blocks hx).basis ha.shear
  refine ⟨hy.restrict (m.split_right ..),hy.proj (m.split_right ..),?_⟩
  rw [hy.grade (m.split_right ..)]
  exact ((hz.blocks hx).value_invol ha.shear).trans ((hz.value_blocks hx).trans (add_comm ..))


namespace Ready

theorem sup_push (hz : Ready e g z) (hx : Ready e g x)
    {a : Mat B A K} (ha : m.Limited a) :
    Ready e g (z ⊔ push a x) := (shear_grade hx hz ha).2.1

theorem inf_pull (hx : Ready e g x) (hz : Ready e g z)
    {a : Mat B A K} (ha : m.Limited a) :
    Ready e g (x ⊓ pull a z) := (shear_grade hx hz ha).1

theorem sup (hx : Ready e g x) (hy : Ready e g y) : Ready e g (x ⊔ y) := by
  simpa using hx.sup_push hy (m.limited_one A)

theorem inf (hx : Ready e g x) (hy : Ready e g y) : Ready e g (x ⊓ y) := by
  simpa using hx.inf_pull hy (m.limited_one A)

theorem modular (hx : Ready e g x) (hy : Ready e g y) :
    bill e g (x ⊔ y) + bill e g (x ⊓ y) = bill e g x + bill e g y := by
  rw [add_comm,sup_comm]
  simpa using (shear_grade hx hy (m.limited_one A)).2.2

end Ready

theorem Hub.split_add (m : Hub J K) (A : Shape J) :
    m.Split (rows (1 : Mat A A K) (-1 : Mat A A K)) (cols (1 : Mat A A K) 1) := by
  refine ⟨fst A A K,inr A A K,(m.ok_one A).rows (m.ok_one A).neg,
    (m.ok_one A).cols (m.ok_one A),m.ok_fst ..,m.ok_inr .., ?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · apply ext_rows <;> apply ext_cols <;> simp


namespace Frayed
theorem sup_push (hu : Frayed e g u) (hp : Frayed e g p)
    {a : Mat B A K} (ha : m.Limited a) :
    Frayed e g (u ⊔ act a p) := by
  have h := ((hu.sum hp).basis ha.shear).proj (m.split_right B A)
  simpa [Plane.sum] using h

theorem sup (hp : Frayed e g p) (hq : Frayed e g q) : Frayed e g (p ⊔ q) := by
  simpa using hp.sup_push hq (m.limited_one A)

end Frayed

/-- Push on top of a sheet, so any missing noise is supplied. -/

theorem sheet_sup_act (u : Plane m B) (p : Plane m A) {a : Mat B A K} (ha : m.Limited a) :
    sheet (u ⊔ act a p) = sheet u ⊔ push a (sheet p) := by
  have h := push_sheet (u.sum p) ((m.limited_one B).cols ha) (m.limited_inl B A) (cols_inl ..)
  rw [sheet_sum,push_cols,push_one] at h
  simpa [Plane.sum] using h.symm


/-- Price shift of bands. -/
def raise (v : ℝ) (x : Band m A) : Band m A := push (m.cash v • 1) x

theorem Hub.cash_basis (m : Hub J K) (A : Shape J) (v) :
    m.Basis (m.cash v • (1 : Mat A A K)) ((m.cash v)⁻¹ • 1) :=
  basis_scalar A (m.pays_cash v)

variable (v w' : ℝ)

theorem raise_mono : Monotone (raise v : Band m A → _) := push_mono _

@[simp] theorem raise_sheet (p : Plane m A) :
    raise v (sheet p) = sheet (shift v p) :=
  ((m.cash_basis A v).sheet_push p).symm

@[simp] theorem push_raise (x : Band m A) (a : Mat B A K) :
    push a (raise v x) = raise v (push a x) := by simp [raise]

@[simp] theorem pull_raise (z : Band m B) (a : Mat B A K) :
    pull a (raise v z) = raise v (pull a z) := by
  rw [raise,← (m.cash_basis B v).symm.pull_eq,raise,← (m.cash_basis A v).symm.pull_eq]
  simp

theorem push_cash (x : Band m A) (a : Mat B A K) :
    push (m.cash v • a) x = raise v (push a x) := by simp [raise]

@[simp] theorem raise_sup (x y : Band m A) :
    raise v (x ⊔ y) = raise v x ⊔ raise v y := push_sup ..

@[simp] theorem raise_inf (x y : Band m A) :
    raise v (x ⊓ y) = raise v x ⊓ raise v y := by
  unfold raise
  simp only [← (m.cash_basis A v).symm.pull_eq,pull_inf]


@[simp] theorem raise_blockSum (x : Band m A) (z : Band m B) :
    raise v (blockSum x z) = blockSum (raise v x) (raise v z) := by
  simp [blockSum, push_raise]

namespace Ready

theorem raise_zero (hx : Ready e g x) : raise 0 x = x := by
  obtain ⟨_,_,_,rfl⟩ := hx.out
  rw [← pull_raise,raise_sheet,shift_zero]

theorem raise_raise (hx : Ready e g x) :
    raise v (raise w' x) = raise (v+w') x := by
  obtain ⟨_,_,_,rfl⟩ := hx.out
  simp only [← pull_raise,raise_sheet,shift_shift]

variable {v w'} in
theorem raise_le (hx : Ready e g x) (h : v ≤ w') :
    raise v x ≤ raise w' x := by
  obtain ⟨_,_,_,rfl⟩ := hx.out
  simp only [← pull_raise,raise_sheet]
  exact pull_mono _ (sheet_mono (shift_le _ h))

theorem raise_le_iff (hx : Ready e g x) (hy : Ready e g y) :
    raise v x ≤ y ↔ x ≤ raise (-v) y :=
  ⟨fun h => by simpa [hx.raise_raise,hx.raise_zero] using raise_mono (-v) h,
   fun h => by simpa [hy.raise_raise,hy.raise_zero] using raise_mono v h⟩

theorem smul (hx : Ready e g x) {s} (h : m.Pays s (fun _ => v)) :
    push (s • (1 : Mat A A K)) x = raise v x := by
  obtain ⟨C,p,_,rfl⟩ := hx.out
  rw [← pull_raise,raise_sheet,← scale_eq_shift _ h,scale,
    (Hub.basis_scalar _ h).sheet_pull,← (Hub.basis_scalar A h).symm.pull_eq]
  simp


theorem value_raise (hx : Ready e g x) :
    bill e g (raise v x) = bill e g x + v * g.size m A := by
  rw [raise,(hx.bid_push (m.cash_basis A v)).value,act_cash,act_one,
    (Full.origin hx.fits).V_shift,V_base hx.fits,zero_add]

theorem raise (hx : Ready e g x) : Ready e g (raise v x) :=
  hx.basis (m.cash_basis A v)

end Ready

/-- Gain on adjoining the image of x to z. -/
def gain (e : Axis) (g : Lot J) (x : Band m A) (a : Mat B A K) (z : Band m B) : ℝ :=
  bill e g (z ⊔ push a x) - bill e g z

namespace gain

variable {a : Mat B A K}

theorem nonneg (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) :
    0 ≤ gain e g x a z :=
  sub_nonneg.mpr (hz.mono (hz.sup_push hx ha) le_sup_left)

theorem vanishes (h : push a x ≤ z) : gain e g x a z = 0 := by
  rw [gain,sup_eq_left.mpr h,sub_self]

theorem loss (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) :
    gain e g x a z = bill e g x - bill e g (x ⊓ pull a z) := by
  unfold gain; linarith [(shear_grade hx hz ha).2.2]

section

variable (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e g z) (ha : m.Limited a)
include hx hy hz ha

theorem mono (h : x ≤ y) : gain e g x a z ≤ gain e g y a z :=
  sub_le_sub ((hz.sup_push hx ha).mono (hz.sup_push hy ha)
    (sup_le_sup le_rfl (push_mono _ h))) le_rfl

theorem diff (h : x ≤ y) :
    gain e g y a z - gain e g x a z ≤ bill e g y - bill e g x := by
  rw [loss hy hz ha,loss hx hz ha]
  linarith [(hx.inf_pull hz ha).mono (hy.inf_pull hz ha) (inf_le_inf h le_rfl)]

end


section

variable (hx : Ready e g x) (hz : Ready e g z) (hw : Ready e g w) (ha : m.Limited a)
include hx hz hw ha

theorem anti (h : z ≤ w) : gain e g x a w ≤ gain e g x a z := by
  rw [loss hx hw ha,loss hx hz ha]
  exact sub_le_sub le_rfl ((hx.inf_pull hz ha).mono (hx.inf_pull hw ha)
    (inf_le_inf le_rfl (pull_mono _ h)))

theorem diff' (h : z ≤ w) :
    gain e g x a z - gain e g x a w ≤ bill e g w - bill e g z := by
  unfold gain
  linarith [(hz.sup_push hx ha).mono (hw.sup_push hx ha) (sup_le_sup h le_rfl)]

end

theorem mm (hx : Ready e g x) (hz : Ready e g z) {w : Band m C}
    (hw : Ready e g w) (ha : m.Limited a) {b : Mat C B K} (hb : m.Limited b) :
    gain e g x (b ◆ a) w ≤ gain e g x a z + gain e g z b w := by
  have k := hz.sup_push hx ha
  calc
    _ ≤ gain e g (z ⊔ push a x) b w := by
      exact sub_le_sub ((hw.sup_push hx (hb.mm ha)).mono (hw.sup_push k hb)
        (sup_le_sup le_rfl (by rw [← push_push]; exact push_mono _ le_sup_right))) le_rfl
    _ ≤ _ := (sub_le_iff_le_add.mp (diff hz k hw hb le_sup_left))

theorem raised (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) :
    gain e g (raise v x) a (raise v z) = gain e g x a z := by
  rw [gain,push_raise,← raise_sup,(hz.sup_push hx ha).value_raise,hz.value_raise,
    add_sub_add_right_eq_sub,gain]


theorem shifted_mm (hx : Ready e g x) (hz : Ready e g z) {w : Band m C}
    (hw : Ready e g w) (ha : m.Limited a) {b : Mat C B K} (hb : m.Limited b) (t) :
    gain e g (raise t (raise v x)) (b ◆ a) w ≤
      gain e g (raise v x) a z + gain e g (raise t z) b w := by
  rw [← raised t (hx.raise v) hz ha]
  exact mm ((hx.raise v).raise t) (hz.raise t) hw ha hb

theorem blocks (hx : Ready e g x) (hz : Ready e g z)
    {y : Band m C} {w : Band m D} (hy : Ready e g y) (hw : Ready e g w)
    (ha : m.Limited a) {b : Mat D C K} (hb : m.Limited b) :
    gain e g (blockSum x y) (bidi a b) (blockSum z w) =
      gain e g x a z + gain e g y b w := by
  unfold gain
  rw [push_bidi, ← blockSum_sup,(hz.sup_push hx ha).value_blocks (hw.sup_push hy hb),
    hz.value_blocks hw]
  ring

theorem add (hx : Ready e g x) (hz : Ready e g z)
    (ha : m.Limited a) {b : Mat B A K} (hb : m.Limited b) :
    gain e g x (a+b) z ≤ gain e g x a z + gain e g x b z := by
  have k := hz.sup_push hx ha
  have h := anti hx hz k hb le_sup_left
  have t := (hz.sup_push hx (ha.add hb)).mono (k.sup_push hx hb) (by
    rw [sup_assoc]; exact sup_le_sup le_rfl (push_add x a b))
  unfold gain at h ⊢; linarith


theorem one :
    gain e g x 1 y = bill e g (y ⊔ x) - bill e g y := by rw [gain,push_one]

theorem cash :
    gain e g x (m.cash v • a) z = gain e g (raise v x) a z := by
  rw [gain,gain,push_cash,push_raise]

theorem sheets (hp : Frayed e g p) (hu : Frayed e g u) (ha : m.Limited a) :
    gain e g (sheet p) a (sheet u) =
      V e g (u ⊔ act a p) - V e g u := by
  rw [gain,← sheet_sup_act _ _ ha,(hu.sup_push hp ha).value,hu.value]

end gain

/-- Reference origin. -/
def blank (m : Hub J K) (A : Shape J) := sheet (base m A)

@[simp] theorem blockSum_blank :
    blockSum (blank m A) (blank m B) = blank m (A+B) := by
  unfold blank; rw [← sheet_sum,sum_base]

theorem Hub.OK.blank_le {a : Mat B A K} (ha : m.OK a) :
    push a (blank m A) ≤ blank m B := by
  rw [push_le,blank,blank,le_pull _ _ ha.limited,act_base_le]; exact ha

theorem Hub.Frame.blank_eq {a : Mat B A K} {b} (ha : m.Frame a b) :
    push a (blank m A) = blank m B := by
  unfold blank; rw [← ha.basis.sheet_push,ha.act_base]

theorem Ready.origin (h : g.Fits A) : Ready e g (blank m A) :=
  (Aligned.origin h).frayed.ready

theorem bill_blank (h : g.Fits A) :
    bill e g (blank m A) = 0 := (Aligned.origin h).frayed.value.trans (V_base h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
