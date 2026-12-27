module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Probe

/-!
# Shelf of finite probe weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open Plane

variable {e : Axis} {d : ℝ} {r : Probe m e d A} {s : Probe m e d B}

/-- Planes of finite probe weight. -/
@[ext]
structure Item (r : Probe m e d A) where
  val : Plane m A
  fin : r.eval val ≠ ∞

namespace Item

instance : PartialOrder (Item r) := PartialOrder.lift val (fun _ _ => Item.ext)

theorem le {p q : Item r} : p ≤ q ↔ p.val ≤ q.val := Iff.rfl

instance : OrderBot (Item r) where
  bot := ⟨⊥,by simp⟩
  bot_le _ := le.mpr bot_le

instance : SemilatticeSup (Item r) where
  sup p q := ⟨p.val ⊔ q.val,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨p.fin,q.fin⟩) (r.sup ..)⟩
  le_sup_left _ _ := le.mpr le_sup_left
  le_sup_right _ _ := le.mpr le_sup_right
  sup_le _ _ _ h k := le.mpr (sup_le (le.mp h) (le.mp k))

def ten (p : Item r) (q : Item s) : Item (r.ten s) :=
  ⟨p.val.ten q.val, by rw [r.eval_ten _ p.fin q.fin]; exact ENNReal.mul_ne_top p.fin q.fin⟩

def worth (p : Item r) := (r.eval p.val).toReal

@[simp] theorem bot : (⊥ : Item r).val = ⊥ := rfl
@[simp] theorem sup (p q : Item r) : (p ⊔ q).val = p.val ⊔ q.val := rfl

variable (p p' : Item r) (q q' : Item s)

@[simp] theorem val_ten : (p.ten q).val = p.val.ten q.val := rfl

theorem nonneg : 0 ≤ p.worth := ENNReal.toReal_nonneg

@[simp] theorem worth_bot : (⊥ : Item r).worth = 0 := by simp [worth]

theorem worth_ten : (p.ten q).worth = p.worth * q.worth := by
  rw [worth,val_ten,r.eval_ten _ p.fin q.fin,ENNReal.toReal_mul]; rfl

theorem mono : Monotone (worth (r:=r)) :=
  fun _ y h => ENNReal.toReal_mono y.fin (r.mono (le.mp h))

theorem submod {z} (h : z ≤ p) (k : z ≤ p') :
    (p ⊔ p').worth + z.worth ≤ p.worth + p'.worth := by
  rw [worth,worth,worth,worth, ← ENNReal.toReal_add (p ⊔ p').fin z.fin,
      ← ENNReal.toReal_add p.fin p'.fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨p.fin,p'.fin⟩)
    (r.submod (le.mp h) (le.mp k))

theorem via {f} (h : r.toTester.EqualVia s.toTester f) (e : act f p.val = q.val) :
    p.worth = q.worth := by rw [worth,worth,← e,Probe.via h]

@[simp] theorem bot_ten : (⊥ : Item r).ten q = ⊥ := by
  apply Item.ext
  simp only [val_ten, bot]
  simpa using (kron_ten (⊥ : Plane m A) q.val (0 : Mat A A K) (1 : Mat B B K)).symm

@[simp] theorem ten_bot : p.ten (⊥ : Item s) = ⊥ := by
  apply Item.ext
  simp only [val_ten, bot]
  simpa using (kron_ten p.val (⊥ : Plane m B) (1 : Mat A A K) (0 : Mat B B K)).symm

@[simp] theorem sup_ten : (p ⊔ p').ten q = p.ten q ⊔ p'.ten q :=
  Item.ext (Plane.sup_ten ..)
@[simp] theorem ten_sup : p.ten (q ⊔ q') = p.ten q ⊔ p.ten q' :=
  Item.ext (Plane.ten_sup ..)

theorem ten_le {p p' : Item r} {q q' : Item s} (h : p ≤ p') (k : q ≤ q') :
    p.ten q ≤ p'.ten q' :=
  le.mpr (Plane.ten_le (le.mp h) (le.mp k))

/-- Scaling, with nonpositive scale clipped. -/
def resize (c : ℝ) (p : Item r) : Item r :=
  if 0 < c then
    ⟨shift (d * log c) p.val,by rw [r.eval_shift]; exact ENNReal.mul_ne_top (fire_ne_top _ _) p.fin⟩
  else ⊥

variable {c a : ℝ}

theorem resize_pos (hc : 0 < c) : (resize c p).val = shift (d * log c) p.val := by
  rw [resize,_root_.ite_eq_left hc]

theorem resize_nonpos (hc : c ≤ 0) : resize c p = ⊥ := _root_.ite_eq_right hc.not_gt

@[simp] theorem resize_zero : resize 0 p = ⊥ := resize_nonpos p le_rfl

@[simp] theorem resize_one : resize 1 p = p := Item.ext (by simp [resize_pos])

@[simp] theorem resize_bot (c : ℝ) : resize c (⊥ : Item r) = ⊥ := by
  rcases lt_or_ge 0 c with h|h
  · exact Item.ext (by simp [resize_pos _ h,shift,scale])
  · exact resize_nonpos _ h

theorem worth_resize (hc : 0 ≤ c) : (resize c p).worth = c * p.worth := by
  rcases hc.eq_or_lt with rfl|hc
  · simp
  rw [worth,resize_pos _ hc,r.eval_shift,fire_coe,mul_div_cancel_left₀ _ r.hd.ne',
    exp_log hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
  rfl

theorem resize_mul (hc : 0 ≤ c) (a : ℝ) : resize c (resize a p) = resize (c*a) p := by
  rcases lt_or_ge 0 a with ha|ha
  · rcases hc.eq_or_lt with rfl|hc
    · simp
    · exact Item.ext (by rw [resize_pos _ hc, resize_pos _ ha, resize_pos _ (mul_pos hc ha),
        shift_shift,log_mul hc.ne' ha.ne', mul_add])
  · rw [resize_nonpos _ ha,resize_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hc ha), resize_bot]

theorem resize_mul' (ha : 0 ≤ a) (c : ℝ) : resize c (resize a p) = resize (c*a) p := by
  rcases lt_or_ge 0 c with hc|hc
  · exact resize_mul _ hc.le _
  · rw [resize_nonpos _ hc,resize_nonpos _ (mul_nonpos_of_nonpos_of_nonneg hc ha)]

theorem resize_mono : Monotone (fun c => resize c p) := by
  intro a c h
  rcases lt_or_ge 0 a with ha|ha
  · apply le.mpr
    rw [resize_pos _ ha, resize_pos _ (ha.trans_le h)]
    exact shift_le _ (mul_le_mul_of_nonneg_left (log_le_log ha h) r.hd.le)
  · dsimp; rw [resize_nonpos _ ha]; exact bot_le


@[simp] theorem resize_sup (c : ℝ) : resize c (p ⊔ p') = resize c p ⊔ resize c p' := by
  rcases lt_or_ge 0 c with hc|hc
  · exact Item.ext (by simp [resize_pos _ hc])
  · simp [resize_nonpos _ hc]

@[simp] theorem resize_ten (c : ℝ) : (resize c p).ten q = resize c (p.ten q) := by
  rcases lt_or_ge 0 c with hc|hc
  · exact Item.ext (by simp [resize_pos _ hc])
  · simp [resize_nonpos _ hc]

@[simp] theorem ten_resize (c : ℝ) : p.ten (resize c q) = resize c (p.ten q) := by
  rcases lt_or_ge 0 c with hc|hc
  · exact Item.ext (by simp [resize_pos _ hc])
  · simp [resize_nonpos _ hc]

theorem scale_product (hc : 0 ≤ c) (a : ℝ) :
    (resize a p).ten (resize c q) = resize (a*c) (p.ten q) := by
  rw [resize_ten,ten_resize,resize_mul' _ hc]

theorem act_resize {f : Mat B A K} (h : act f p.val = q.val) (c) :
    act f (resize c p).val = (resize c q).val := by
  rcases lt_or_ge 0 c with hc|hc
  · rw [resize_pos _ hc,resize_pos _ hc,act_shift,h]
  · simp [resize_nonpos _ hc]

def diag : Item r.double :=
  ⟨p.val.sum p'.val, by
    have h := ENNReal.add_ne_top.mpr ⟨p.fin,p'.fin⟩
    rw [← r.double_sum] at h
    intro k
    exact h (by rw [k]; simp)⟩

@[simp] theorem val_diag : (p.diag p').val = p.val.sum p'.val := rfl

theorem worth_diag : 2 * (p.diag p').worth = p.worth + p'.worth := by
  unfold worth
  rw [← ENNReal.toReal_add p.fin p'.fin, ← r.double_sum,ENNReal.toReal_mul]
  norm_num

theorem resize_diag (c : ℝ) :
    resize c (p.diag p') = (resize c p).diag (resize c p') := by
  apply Item.ext
  rcases lt_or_ge 0 c with h|h
  · simp [resize_pos _ h]
  · simp [resize_nonpos _ h,Plane.sum]

theorem diag_sup (v w : Item r) :
    p.diag v ⊔ p'.diag w = (p ⊔ p').diag (v ⊔ w) := by
  apply Item.ext
  simp [Plane.sum,sup_sup_sup_comm]

structure Tri (x : Item r.double) (p q : Item r) : Prop where
  fst_eq : act (fst A A K) x.val = p.val
  rhs : act (inr A A K) q.val ≤ x.val

theorem diag_tri : Tri (p.diag p') p p' := ⟨by simp, le_sup_right⟩

def distribute (x : Item (r.double.ten s)) : Item (r.ten s).double :=
  ⟨act ((Reindex.distrib A A B).mat K) x.val, by
    rw [Probe.via (r:=(r.double.ten s)) (s:=(r.ten s).double)
      (Tester.distrib r.toTester s.toTester _)]
    exact x.fin⟩

theorem worth_distribute (x : Item (r.double.ten s)) : x.worth = x.distribute.worth :=
  x.via _ (Tester.distrib r.toTester s.toTester _) rfl

theorem distribute_sup (x y : Item (r.double.ten s)) :
    (x ⊔ y).distribute = x.distribute ⊔ y.distribute :=
  Item.ext (act_sup ..)

theorem distribute_resize (x : Item (r.double.ten s)) (c) :
    (resize c x).distribute = resize c x.distribute :=
  Item.ext (x.act_resize x.distribute rfl c)

variable {x y : Item r.double} {p p'}

theorem Tri.worth (h : Tri x p p') :
    p.worth + p'.worth ≤ 2 * x.worth := by
  have k := r.triangle h.rhs
  rw [h.fst_eq] at k
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) x.fin) k
  simpa [Item.worth,ENNReal.toReal_add p.fin p'.fin] using k

theorem Tri.sup {v w} (h : Tri x p p') (k : Tri y v w) :
    Tri (x ⊔ y) (p ⊔ v) (p' ⊔ w) :=
  ⟨by simp [h.fst_eq,k.fst_eq],by simpa using sup_le_sup h.rhs k.rhs⟩

theorem Tri.resize (h : Tri x p p') (c) :
    Tri (resize c x) (resize c p) (resize c p') := by
  refine ⟨x.act_resize p h.fst_eq _, ?_⟩
  rcases lt_or_ge 0 c with k|k
  · rw [resize_pos _ k,resize_pos _ k,act_shift]; exact shift_mono _ h.rhs
  · simp [resize_nonpos _ k]

theorem Tri.ten (h : Tri x p p') (q : Item s) :
    Tri (x.ten q).distribute (p.ten q) (p'.ten q) := by
  let f := (Reindex.distrib A A B).mat K
  have e : fst _ _ _ ◆ f = (fst A A K) ⍟ (1 : Mat B B K) := by
    ext j i k
    rw [mm_apply,Reindex.mm_mat_apply,kron_apply]
    rcases i with ⟨a,b⟩
    rcases k with ⟨c|c,d⟩ <;> simp [Reindex.distrib,Equiv.sumProdDistrib,Matrix.one_apply]
    · change fst (A * B) (A * B) K j (a, b) (Sum.inl (c, d)) = _
      rw [fst_inl_apply]
      have pair : (a,b) = (c,d) ↔ a = c ∧ b = d := Prod.mk.injEq .. |>.to_iff
      split_ifs <;> tauto
    · exact fst_inr_apply ..
  have e' : inr _ _ _ = f ◆ inr A A K ⍟ (1 : Mat B B K) := by
    ext j i k
    rw [mm_apply,Reindex.mat_mm_apply,kron_apply]
    rcases k with ⟨c,d⟩
    rcases i with ⟨a,b⟩|⟨a,b⟩ <;> simp [Reindex.distrib,Equiv.sumProdDistrib,inr_inr_apply,Matrix.one_apply]
    have pair : (c,d) = (a,b) ↔ c = a ∧ d = b := Prod.mk.injEq .. |>.to_iff
    split_ifs <;> tauto
  constructor
  · change act _ (act f (x.val.ten q.val)) = _
    rw [act_act,e,kron_ten,h.fst_eq,act_one]; rfl
  · rw [e',val_ten, ← act_act,kron_ten,act_one]
    exact act_mono _ (Plane.ten_le h.rhs le_rfl)

end Item
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
