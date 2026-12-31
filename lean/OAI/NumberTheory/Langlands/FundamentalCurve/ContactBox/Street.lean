module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Brick
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.End
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RMap

/-!
# Coherent operators across widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open LocalLaw

def endOf {L : Type*} [Lattice L] [Ranked L] (T : RMap L) : End L :=
  ⟨T.img, T.pre, T.gap_img⟩

/-- A street of bricks: varying widths of fixed axes, eroding any axis. -/
structure Street (I : Type) [Fintype I] where
  b : ∀ w : Shape I, Brick w
  lift : ∀ {u w : Shape I}, u.Slice w → LatticeHom (b u).L (b w).L
  fits {u w : Shape I} (S : u.Slice w) : (b w).Fits (b u).toFrame S (lift S)

namespace Street

variable {I : Type} [Fintype I] (B : Street I) {u w : Shape I}

lemma lift_le_iff (S : u.Slice w) (x y) : B.lift S x ≤ B.lift S y ↔ x ≤ y := by
  rw [← gap_eq_zero, (B.fits S).gap_lift, gap_eq_zero]

lemma rk_lift (S : u.Slice w) (hz : S.a = 0) (x) : rk (B.lift S x) = rk x := by
  simpa [gap,(B.fits S).bot,hz] using (B.fits S).gap_lift x ⊥

/-- Compatible operator on a street. -/
@[ext] structure Action where
  act : ∀ w, RMap (B.b w).L
  lifts {u w : Shape I} (S : u.Slice w) : End.Lifts (B.lift S) (endOf (act u)) (endOf (act w))

namespace Action

variable {B} (T U : B.Action)

instance : Monoid B.Action where
  one := ⟨fun _ => 1, fun _ => End.Lifts.one _⟩
  mul T U := ⟨fun w => T.act w * U.act w, fun S => (T.lifts S).mul (U.lifts S)⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

/-- Evaluate at one shape. -/
def ev (w) : B.Action →* RMap (B.b w).L :=
  ⟨⟨fun T => T.act w, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma one_act (w) : (1 : B.Action).act w = 1 := rfl
@[simp] lemma mul_act (w) : (T * U).act w = T.act w * U.act w := rfl
@[simp] lemma pow_act (w) (n : ℕ) : (T^n).act w = T.act w ^ n := map_pow (ev w) T n
@[simp] lemma prod_act (w) (l : List B.Action) : l.prod.act w = (l.map fun t => t.act w).prod :=
  map_list_prod (ev w) l

def ker (w) := (T.act w).pre ⊥

@[simp] lemma one_ker (w) : (1 : B.Action).ker w = ⊥ := rfl

lemma img (S : u.Slice w) (x) :
    B.lift S ((T.act u).img x) = B.lift S ⊥ ⊔ (T.act w).img (B.lift S x) :=
  T.lifts S x

lemma pre (S : u.Slice w) (x) :
    B.lift S ((T.act u).pre x) = B.lift S ⊤ ⊓ (T.act w).pre (B.lift S x) :=
  (T.lifts S).pre 1 (fun x y => by rw [one_mul,(B.fits S).gap_lift]) _

lemma lift_ker (S : u.Slice w) (hz : S.a = 0) :
    B.lift S (T.ker u) = (B.b w).axis S.i S.b ⊓ T.ker w := by
  rw [ker,ker,T.pre,(B.fits S).top,(B.fits S).bot,hz,Frame.axis_zero]

lemma rk_inf_ker (S : u.Slice w) (hz : S.a = 0) :
    rk ((B.b w).axis S.i S.b ⊓ T.ker w) = rk (T.ker u) := by
  rw [← T.lift_ker S hz,B.rk_lift S hz]

lemma rk_mul_ker_le (w) :
    rk ((T * U).ker w) ≤ rk (T.ker w) + rk (U.ker w) := by
  have h := (U.act w).gap_pre_le (T.ker w) ⊥
  rw [gap, inf_eq_right.mpr ((U.act w).pre_mono bot_le), gap,inf_bot_eq,rk_bot,sub_zero] at h
  exact sub_le_iff_le_add.mp h

end Action

/-- Natural family at prefixes, e.g. an auxiliary packet. -/
@[ext] structure Mark where
  val : ∀ w, (B.b w).L
  lift {u w : Shape I} (S : u.Slice w) : S.a = 0 →
    B.lift S (val u) = B.lift S ⊤ ⊓ val w

namespace Mark

instance : LE B.Mark := ⟨fun x y => ∀ w, x.val w ≤ y.val w⟩

instance : PartialOrder B.Mark where
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k w := (h w).trans (k w)
  le_antisymm _ _ h k := Mark.ext (funext fun w => le_antisymm (h w) (k w))

instance : SemilatticeInf B.Mark where
  inf x y := ⟨fun w => x.val w ⊓ y.val w, fun S hz => by
    rw [map_inf, x.lift _ hz, y.lift _ hz, inf_inf_inf_comm, inf_idem]⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k w := le_inf (h w) (k w)

instance : BoundedOrder B.Mark where
  bot := ⟨fun _ => ⊥, fun S hz => by rw [(B.fits S).bot, hz, Frame.axis_zero, inf_bot_eq]⟩
  top := ⟨fun _ => ⊤, fun _ _ => (inf_top_eq _).symm⟩
  bot_le _ _ := bot_le
  le_top _ _ := le_top

variable {B} (x y : B.Mark)

@[simp] lemma inf_val (w) : (x ⊓ y).val w = x.val w ⊓ y.val w := rfl
@[simp] lemma bot_val (w) : (⊥ : B.Mark).val w = ⊥ := rfl
@[simp] lemma top_val (w) : (⊤ : B.Mark).val w = ⊤ := rfl

lemma le_restrict (S : u.Slice w) (hz : S.a = 0) (h : x.val w ≤ y.val w) : x.val u ≤ y.val u := by
  rw [← B.lift_le_iff S, x.lift _ hz, y.lift _ hz]; exact inf_le_inf_left _ h

lemma le_widen (i : I) (t : ℝ) (ht : u i ≤ t)
    (h : x.val (u.set i t ((u.pos _).trans_le ht)) ≤ y.val (u.set i t ((u.pos _).trans_le ht))) :
    x.val u ≤ y.val u :=
  x.le_restrict y ⟨i,0,u i, le_rfl, by simpa, sub_zero _, fun _ hh => (u.set_other _ _ hh).symm⟩ rfl h

@[simp] lemma finset_inf_val {J : Type*} (s : Finset J) (f : J → B.Mark) (w) :
    (s.inf f).val w = s.inf fun j => (f j).val w := by
  classical
  induction s using Finset.induction_on <;> simp_all

end Mark

/-- Axis marker. -/
def axis (i : I) (t : ℝ) : B.Mark where
  val w := (B.b w).axis i t
  lift S hz := by simp [(B.fits S).axis,(B.fits S).bot,hz,Shape.Slice.shift,inf_comm]

@[simp] lemma axis_val (i) (t) (w) : (B.axis i t).val w = (B.b w).axis i t := rfl

namespace Action
variable {B} (T U : B.Action)

def kerMark : B.Mark :=
  ⟨T.ker, fun S hz => by rw [T.lift_ker S hz, (B.fits S).top]⟩

@[simp] lemma kerMark_val (w) : T.kerMark.val w = T.ker w := rfl

end Action
end Street
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
