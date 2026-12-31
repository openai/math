module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment

/-!
# Segment tensor products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Segment

open RankIcc Set

variable {H : ℝ} {L R S : Segment H}

/-- Tensor product operation, without yet requiring displacement convolution. -/
structure Sewn (L R S : Segment H) where
  mul : L.X → R.X → S.X
  e : mul L.o R.o = S.o
  add_left x x' y : mul (x ⊔ x') y = mul x y ⊔ mul x' y
  add_right x y y' : mul x (y ⊔ y') = mul x y ⊔ mul x y'
  inf_left x x' y : mul (x ⊓ x') y = mul x y ⊓ mul x' y
  inf_right x y y' : mul x (y ⊓ y') = mul x y ⊓ mul x y'
  shift_left x y a : mul (shift x a) y = shift (mul x y) a
  shift_right x y a : mul x (shift y a) = shift (mul x y) a
  gaps_left x x' y : gap (mul x y) (mul x' y) = gap x x'
  gaps_right x y y' : gap (mul x y) (mul x y') = gap y y'

namespace Sewn

variable (T : Sewn L R S)

def swap : Sewn R L S where
  mul y x := T.mul x y
  e := T.e
  add_left _ _ _ := T.add_right ..
  add_right _ _ _ := T.add_left ..
  inf_left _ _ _ := T.inf_right ..
  inf_right _ _ _ := T.inf_left ..
  shift_left _ _ _ := T.shift_right ..
  shift_right _ _ _ := T.shift_left ..
  gaps_left _ _ _ := T.gaps_right ..
  gaps_right _ _ _ := T.gaps_left ..

@[simp] lemma swap_mul (x y) : T.swap.mul y x = T.mul x y := rfl
@[simp] lemma swap_swap : T.swap.swap = T := rfl

lemma mono_left {x x'} (h : x ≤ x') (y) : T.mul x y ≤ T.mul x' y := by
  rw [← gap_eq_zero, T.gaps_left,gap_eq_zero]; exact h
lemma mono_right (x) {y y'} (h : y ≤ y') : T.mul x y ≤ T.mul x y' := T.swap.mono_left h x
lemma mono {x x' y y'} (h : x ≤ x') (k : y ≤ y') : T.mul x y ≤ T.mul x' y' :=
  (T.mono_left h _).trans (T.mono_right _ k)

lemma line_mul (a b) : T.mul (L.line a) (R.line b) = S.line (a+b) := by
  rw [line,line,T.shift_right,T.shift_left,T.e,shift_shift,line]

def left : BoundedLatticeHom L.W S.W where
  toFun x := ⟨T.mul x R.o, T.e.ge.trans (T.mono_left x.lower _),
    (T.mono_left x.upper _).trans (by rw [line,T.shift_left,T.e]; exact le_rfl)⟩
  map_sup' _ _ := RankIcc.ext (T.add_left ..)
  map_inf' _ _ := RankIcc.ext (T.inf_left ..)
  map_bot' := RankIcc.ext T.e
  map_top' := RankIcc.ext ((T.shift_left ..).trans (congrArg (shift · H) T.e))

@[simp] lemma left_val (x) : (T.left x).val = T.mul x R.o := rfl

lemma left_bar (t) : T.left (L.bar t) = S.bar t := by
  ext
  rw [left_val,bar,bar,val_cut,val_cut,T.add_left,T.inf_left,T.e]
  simp only [line,T.shift_left,T.e]

lemma left_gap (x x') : gap (T.left x) (T.left x') = gap x x' := by
  rw [← S.gap_val,left_val,left_val,T.gaps_left,L.gap_val]

lemma left_rank (x) : rk (T.left x) = rk x := by
  simpa only [map_bot,gap,inf_bot_eq,L.rk_zero,S.rk_zero,sub_zero] using T.left_gap x ⊥

lemma left_pure {x} (h : L.Pure x) : S.Pure (T.left x) := by
  intro a ha
  rw [← T.left_bar,T.left_gap,h a ha,density,density,T.left_rank]

abbrev right := T.swap.left

/-- Tensor clipped at the root. -/
def zip (x : L.W) (y : R.W) : S.W where
  val := shift (T.mul x y) (-H) ⊔ S.o
  lower := le_sup_right
  upper := sup_le ((shift_mono_left _ (T.mono x.upper y.upper)).trans (by
    rw [T.line_mul]; simp [line])) S.span

@[simp] lemma swap_zip (x y) : T.swap.zip y x = T.zip x y := rfl

lemma zip_val (x y) : (T.zip x y).val = shift (T.mul x y) (-H) ⊔ S.o := rfl

lemma zip_mono {x x' y y'} (h : x ≤ x') (k : y ≤ y') : T.zip x y ≤ T.zip x' y' :=
  (le_def ..).mpr (sup_le_sup (shift_mono_left _ (T.mono h k)) le_rfl)

@[simp] lemma zip_sup_left (x x' y) : T.zip (x ⊔ x') y = T.zip x y ⊔ T.zip x' y := by
  ext
  rw [zip_val,val_sup,T.add_left,shift_sup,val_sup,zip_val,zip_val,
    sup_sup_sup_comm _ S.o _ S.o,sup_idem]

@[simp] lemma zip_sup_right (x y y') : T.zip x (y ⊔ y') = T.zip x y ⊔ T.zip x y' :=
  T.swap.zip_sup_left ..

@[simp] lemma zip_left (x) : T.zip x ⊤ = T.left x := by
  ext
  have h : T.mul x (R.line H) = shift (T.left x).val H := T.shift_right _ _ _
  rw [zip_val,val_top,h,shift_shift,add_neg_cancel,shift_zero,
    sup_eq_left.mpr (T.left x).lower]

@[simp] lemma zip_right (y) : T.zip ⊤ y = T.right y := T.swap.zip_left _

lemma le_left (x y) : T.zip x y ≤ T.left x := (T.zip_mono le_rfl le_top).trans (T.zip_left _).le
lemma le_right (x y) : T.zip x y ≤ T.right y := T.swap.le_left ..

@[simp] lemma zip_bot_left (y) : T.zip ⊥ y = ⊥ :=
  le_bot_iff.mp ((T.le_left ..).trans (map_bot _).le)
@[simp] lemma zip_bot_right (x) : T.zip x ⊥ = ⊥ := T.swap.zip_bot_left _

lemma crop_val {a} (ha : 0 ≤ a) (x y) :
    (S.crop a (T.zip x y)).val = shift (T.mul x y) (-H - a) ⊔ S.o := by
  rw [S.crop_val ha, zip_val, shift_sup, shift_shift,sup_assoc,
    sup_eq_right.mpr (shift_le _ (neg_nonpos.mpr ha))]; rfl

lemma crop_left {a} (ha : 0 ≤ a) (x y) :
    T.zip (L.crop a x) y = S.crop a (T.zip x y) := by
  have le : shift (T.mul L.o y.val) (-H) ≤ S.o :=
    (shift_mono_left _ (T.mono_right _ y.upper)).trans (by simp [line,T.shift_right,T.e])
  ext
  rw [T.crop_val ha, zip_val,L.crop_val ha,T.add_left,T.shift_left,shift_sup,
    sup_assoc,sup_eq_right.mpr le, shift_shift, add_comm (-a)]; rfl

lemma crop_right {a} (ha : 0 ≤ a) (x y) :
    T.zip x (R.crop a y) = S.crop a (T.zip x y) := T.swap.crop_left ha ..

lemma zip_proj (P : Proj L.W) (Q : Proj S.W)
    (ha : T.left P.A = Q.A) (hk : T.left P.K = Q.K) (x y) :
    Q.op.img (T.zip x y) = T.zip (P.op.img x) y :=
  P.natural Q (T.zip · y) (fun _ _ => T.zip_sup_left ..)
    ((T.le_left ..).trans ha.le) ((T.le_left ..).trans hk.le) _

/-- Zipping with a pure cut is a rectangular intersection. -/
structure SharpOne : Prop where
  rect x y : R.Pure y → T.zip x y = T.left x ⊓ T.right y
  rank x y : R.Pure y → rk (T.zip x y) = rk x * R.density y

def Sharp : Prop := T.SharpOne ∧ T.swap.SharpOne

variable {T}

lemma Sharp.swap (h : T.Sharp) : T.swap.Sharp := ⟨h.2,h.1⟩

namespace SharpOne

variable (h : T.SharpOne)
include h

lemma gaps (x x' y) (hy : R.Pure y) :
    gap (T.zip x y) (T.zip x' y) = gap x x' * R.density y := by
  rw [gap_eq,gap_eq, ← T.zip_sup_left,h.rank _ _ hy,h.rank _ _ hy,sub_mul]

lemma density (x y) (hy : R.Pure y) :
    S.density (T.zip x y) = L.density x * R.density y := by
  rw [Segment.density,h.rank _ _ hy, ← div_mul_eq_mul_div]; rfl

lemma pure {x y} (hx : L.Pure x) (hy : R.Pure y) :
    S.Pure (T.zip x y) := by
  intro a ha
  rw [← S.rk_crop ha.1, ← T.crop_left ha.1,h.rank _ _ hy,h.density _ _ hy,
    L.rk_crop ha.1,hx a ha,mul_right_comm]

end SharpOne
end Sewn
end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
