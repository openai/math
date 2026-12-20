module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Power
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.PrintDeck
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting.Print

open OAI.NumberTheory.HeckeWeil AR G Sheet

variable {U : Studio} {P : Carpet U} {We : Type} {ν : We → ℝ}
variable {D : Drawing P ν} {W : Coh} (p : Print D W)
variable {S : Stage ν} {Z : S.F}

/-! ## Power links -/

structure Bead where
  A : U.Obj
  l : p.R.Link A

namespace Bead
variable {p}

lemma mk_eq {A B : U.Obj} (l : p.R.Link A) (m : p.R.Link B) (e : A = B) :
    mk A l = mk B m ↔ p.R.castLink l e = m := by
  subst B
  simp [Carpet.Render.castLink]

instance : Monoid (Bead p) where
  one := ⟨_, p.R.one⟩
  mul x y := ⟨_, p.R.mul x.l y.l⟩
  one_mul x := (mk_eq ..).mpr (p.R.cast_one_mul x.l)
  mul_one x := (mk_eq ..).mpr (p.R.cast_mul_one x.l)
  mul_assoc x y z := (mk_eq ..).mpr (p.R.cast_mul_assoc x.l y.l z.l)

variable (p)

def bun : Bead p →* W.C.Ob where
  toFun x := p.R.bun x.l
  map_one' := p.R.bun_one
  map_mul' x y := p.R.bun_mul x.l y.l

end Bead

/-- Series of panels with links coordinated on powers. -/
structure Film (s : Series S D Z) where
  X : W.C.Ob
  rank : W.r X = 1
  L (n) : p.Layout (s.panel n) (X ^ n)
  bead_mul (n m k) : n + m = k →
    Bead.mk _ (L n).l * Bead.mk _ (L m).l = Bead.mk _ (L k).l

lemma filmExists [W.Strict] (s : Series S D Z) : Nonempty (Film p s) := by
  let b : Bead p := ⟨_, p.R.pick (s.B 1)⟩
  have pow (n : ℕ) : (b ^ n).A = s.B n := by
    induction n with
    | zero => rw [pow_zero, s.one]; rfl
    | succ n ih =>
      rw [pow_succ]
      exact (congrArg (· * b.A) ih).trans (s.mul _ _ _ rfl)
  let link (n : ℕ) : p.R.Link (s.B n) := p.R.castLink (b ^ n).l (pow n)
  have eq (n) : b ^ n = Bead.mk _ (link n) := (Bead.mk_eq _ _ (pow n)).mpr rfl
  let X := Bead.bun p b
  have aligned (n : ℕ) : p.R.bun (link n) = X ^ n := by
    change Bead.bun p (Bead.mk _ (link n)) = _
    rw [← eq, map_pow]
  choose L h using fun n => p.layout_exists (s.panel n) (link n) (aligned n)
  refine ⟨X, (p.r b.l).trans s.rk, L, fun n m k e => ?_⟩
  rw [h, h, h, ← eq, ← eq, ← eq, ← pow_add, e]

namespace Film
variable {p} {s : Series S D Z} (f : Film p s)

lemma glue_arr (n m k) (e : n + m = k) :
    p.R.arr (p.R.mul (f.L n).l (f.L m).l) (f.L k).l (U.transport (s.mul n m k e)) =
      (W.η.ob (f.X ^ k)).id := by
  have h : p.R.castLink (p.R.mul (f.L n).l (f.L m).l) (s.mul n m k e) = (f.L k).l :=
    (Bead.mk_eq ..).mp (f.bead_mul n m k e)
  rw [← (f.L k).ob, ← h, p.R.arr_castLink, p.R.ob_castLink]

lemma glue_eq (n m k) (e : n + m = k) :
    p.R.ob (p.R.mul (f.L n).l (f.L m).l) = W.η.ob (f.X ^ k) :=
  (p.R.src ..).symm.trans (congrArg Arr.src (f.glue_arr n m k e))

lemma intertwine (n m k n' m') (e : n + m = k) (e' : n' + m' = k)
    (a : U.Hom (s.B k) (s.B k)) (b : U.Hom (s.B n * s.B m) (s.B n' * s.B m'))
    (h : U.comp a (U.transport (s.mul _ _ _ e)) = U.comp (U.transport (s.mul _ _ _ e')) b) :
    p.R.arr (f.L k).l (f.L k).l a =
      p.R.arr (p.R.mul (f.L n).l (f.L m).l) (p.R.mul (f.L n').l (f.L m').l) b := by
  have q := congrArg (p.R.arr (p.R.mul (f.L n).l (f.L m).l) (f.L k).l) h
  rw [p.R.arr_comp (f.L k).l, p.R.arr_comp (p.R.mul (f.L n').l (f.L m').l),
    f.glue_arr _ _ _ e, f.glue_arr _ _ _ e',
    Arr.comp_id ((p.R.src ..).trans (f.L k).ob),
    Arr.id_comp ((p.R.tgt ..).trans (f.glue_eq n' m' k e'))] at q
  exact q

variable [W.Strict]

lemma mul_pow (n m k : ℕ) (e : n + m = k) : f.X ^ n * f.X ^ m = f.X ^ k := by
  rw [← pow_add, e]

lemma eta_mul (n m k : ℕ) (e : n + m = k) :
    W.η.ob (f.X ^ n) * W.η.ob (f.X ^ m) = W.η.ob (f.X ^ k) := by
  rw [← W.η.ob_mulT, f.mul_pow _ _ _ e]

lemma join_arr (I : Slots) (n m k) (e : n + m = k) (w)
    (h : ∀ i, U.comp (((s.panel k).col I).pr i) w =
      U.comp (U.transport (s.mul n m k e))
        (U.tensor (((s.panel n).col I).pr i) (U.id (s.B m)))) :
    p.R.arr (p.R.mul ((f.L n).m I) (f.L m).l) ((f.L k).m I) w =
      (W.η.ob (f.X ^ n)).tensorJoinRight (W.η.ob (f.X ^ m)) I := by
  have on := p.R.arr_on (p.R.mul ((f.L n).m I) (f.L m).l) ((f.L k).m I) w
  rw [p.R.ob_mul, Layout.ob_cols, Layout.ob, Layout.ob_cols] at on
  rw [Ob.tensorJoinRight, f.eta_mul _ _ _ e]
  apply ((W.η.ob (f.X ^ k)).colsStack I).pr_ext on (Stack.lift_on ..)
  intro i
  rw [Stack.pr_lift, ← (f.L k).pr, ← p.R.arr_comp, h,
    p.R.arr_comp (p.R.mul (f.L n).l (f.L m).l), f.glue_arr _ _ _ e,
    Arr.id_comp ((p.R.tgt ..).trans (f.glue_eq n m k e)), p.R.arr_tensor,
    p.R.arr_id, Layout.pr, Layout.ob]
  intro j
  constructor
  · simp
  · simp [f.eta_mul n m k e]

variable [W.G.Linear ℚ]

omit [W.Strict] in
lemma eta_act (n : ℕ) (g) :
    W.η.arr ((f.L n).deck.act g) =
      p.R.arr (f.L n).l (f.L n).l ((s.panel n).act g) :=
  (f.L n).eta_act g

omit [W.Strict] in
lemma raw_cut (n : ℕ) (x) :
    (f.L n).deck.raw.cut x = p.showCut (f.L n).l ((s.panel n).raw.cut x) := rfl

omit [W.Strict] in
lemma slot_cut (n : ℕ) (I) (x) :
    ((f.L n).deck.slots I).cut x = p.showCut ((f.L n).m I) (((s.panel n).slots I).cut x) := rfl

/-- Transfer the power laws. -/
def power : Power S p.shift Z f.X where
  rank := f.rank
  pow n := (f.L n).deck
  act_par n m k e g h := by
    refine ((f.L k).deck.raw.bundle).ext ((f.L k).deck.act_on _) ?_ ?_
    · rw [← f.mul_pow n m k e]
      exact ((f.L n).deck.act_on g).mul ((f.L m).deck.act_on h)
    · rw [W.η.arr_mulT, eta_act, eta_act, eta_act, ← p.R.arr_tensor]
      exact f.intertwine _ _ _ _ _ e e _ _ (s.act_par n m k e g h)
  act_swap n m k e := by
    let e' := (Nat.add_comm m n).trans e
    refine ((f.L k).deck.raw.bundle).ext ((f.L k).deck.act_on _) ?_ ?_
    · constructor <;> simp [f.mul_pow _ _ _ e, f.mul_pow _ _ _ e']
    · rw [eta_act, W.η.arr_swapT, ← (f.L n).ob, ← (f.L m).ob, ← p.R.arr_braid]
      exact f.intertwine _ _ _ _ _ e e' _ _ (s.act_swap n m k e)
  raw_right n m k e _ hx := by
    rw [raw_cut, raw_cut, s.raw_right n m k e hx,
      p.showCut_map (p.R.mul (f.L n).l (f.L m).l), f.glue_arr n m k e, Ob.map_id,
      ← f.glue_eq n m k e, inf_eq_left.mpr ?_,
      p.showCut_right, Layout.ob]
    exact p.R.cut_le ..
  cut_right I n m k e _ hx := by
    obtain ⟨w, hw, cmp⟩ := s.cut_right I n m k e
    rw [slot_cut, slot_cut, cmp _ hx, p.showCut_map (p.R.mul ((f.L n).m I) (f.L m).l),
      f.join_arr I n m k e w hw, p.showCut_right, Layout.ob]

end Film

/-- Supply after extension and realization. -/
public theorem supply [W.Strict] [W.G.Linear ℚ] (h : Pattern S D) :
    Supply S p.shift where
  deck := p.deck_exists h
  power Z := by
    obtain ⟨s⟩ := h.series Z
    obtain ⟨f⟩ := p.filmExists s
    exact ⟨_, ⟨f.power⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting.Print
