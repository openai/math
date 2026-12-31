module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.End
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RMap

/-!
# The stable lattice of a test system

Keeps the original ranks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

structure System (L : Type*) [Lattice L] [Ranked L] (I : Type*) where
  op : I → End L
  commute : ∀ i j, Commute (op i) (op j)
  dom : L
  fix_dom : ∀ i, (op i).Fix dom

namespace System

open LocalLaw

variable {L : Type*} [Lattice L] [Ranked L] {I : Type*} (S : System L I)

def Fixed (x : L) := ∀ i, (S.op i).Fix x

@[simp] lemma fixed_dom : S.Fixed S.dom := S.fix_dom
@[simp] lemma fixed_bot [OrderBot L] : S.Fixed ⊥ := fun _ => End.fix_bot _
@[simp] lemma fixed_top [OrderTop L] : S.Fixed ⊤ := fun _ => End.fix_top _
protected lemma Fixed.inf {S : System L I} {x y} (h : S.Fixed x) (k : S.Fixed y) :
    S.Fixed (x ⊓ y) := fun i => (h i).inf (k i)
protected lemma Fixed.sup {S : System L I} {x y} (h : S.Fixed x) (k : S.Fixed y) :
    S.Fixed (x ⊔ y) := fun i => (h i).sup (k i)

@[ext] structure Stable where
  val : L
  le_dom : val ≤ S.dom
  fixed : S.Fixed val

instance : Lattice S.Stable :=
  letI : Max S.Stable := ⟨fun x y => ⟨_, sup_le x.le_dom y.le_dom, x.fixed.sup y.fixed⟩⟩
  letI : Min S.Stable := ⟨fun x y => ⟨_, inf_le_of_left_le x.le_dom, x.fixed.inf y.fixed⟩⟩
  letI : LE S.Stable := ⟨fun x y => x.val ≤ y.val⟩
  letI : LT S.Stable := ⟨fun x y => x.val < y.val⟩
  Function.Injective.lattice Stable.val (fun _ _ => Stable.ext) Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

instance [OrderBot L] : BoundedOrder S.Stable where
  bot := ⟨_, bot_le, S.fixed_bot⟩
  top := ⟨_, le_rfl, S.fixed_dom⟩
  bot_le _ := bot_le (α := L)
  le_top x := x.le_dom

instance : Ranked S.Stable where
  rk x := rk x.val
  rk_strictMono _ _ h := rk_strictMono h
  rk_sup_add_rk_inf _ _ := rk_sup_add_rk_inf ..

/-- From an invariant cut in L. -/
def atCut (x : L) (h : S.Fixed x) : S.Stable :=
  ⟨S.dom ⊓ x, inf_le_left, S.fixed_dom.inf h⟩

def incl : LatticeHom S.Stable L where
  toFun := Stable.val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

def test (i : I) : RMap S.Stable where
  img x := ⟨(S.op i).img x.val, (x.fixed i).trans x.le_dom, fun j =>
    (x.fixed j).img (S.commute j i)⟩
  pre x := S.atCut ((S.op i).pre x.val) (fun j => (x.fixed j).pre (S.commute j i))
  img_le x := x.fixed i
  gap_img x y := by
    change gap ((S.op i).img x.val) y.val = gap x.val (S.dom ⊓ _)
    rw [End.gap_img, gap, gap, ← inf_assoc, inf_eq_left.mpr x.le_dom]

lemma test_commute (i j : I) : Commute (S.test i) (S.test j) :=
  RMap.ext _ _ (fun x => Stable.ext (congrArg (·.img x.val) (S.commute i j).eq))

variable {S}
@[simp] lemma val_sup (x y : S.Stable) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf (x y : S.Stable) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_bot [OrderBot L] : (⊥ : S.Stable).val = ⊥ := rfl
@[simp] lemma val_top [OrderBot L] : (⊤ : S.Stable).val = S.dom := rfl
theorem val_le {x y : S.Stable} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl
theorem rk_val (x : S.Stable) : rk x.val = rk x := rfl
theorem gap_val (x y : S.Stable) : gap x.val y.val = gap x y := rfl
@[simp] lemma val_atCut (x : L) (h) : (S.atCut x h).val = S.dom ⊓ x := rfl
@[simp] lemma val_img (i : I) (x : S.Stable) : ((S.test i).img x).val = (S.op i).img x.val := rfl
@[simp] lemma val_pre (i : I) (x : S.Stable) :
    ((S.test i).pre x).val = S.dom ⊓ (S.op i).pre x.val := rfl

variable {M : Type*} [Lattice M] [Ranked M] {J : Type*}
  [BoundedOrder L]

structure From (S : System L I) (T : System M J) (f : LatticeHom L M) : Prop where
  fix : ∀ {x}, S.Fixed x → T.Fixed (f x)
  dom : f S.dom = f ⊥ ⊔ (T.dom ⊓ f ⊤)

namespace From

variable {T : System M J} {f : LatticeHom L M}
  (h : S.From T f)
include h

lemma restore (x : S.Stable) : f ⊥ ⊔ (T.dom ⊓ f x.val) = f x.val := by
  rw [← sup_inf_assoc_of_le _ (OrderHomClass.monotone f bot_le)]
  exact inf_eq_right.mpr <| (OrderHomClass.monotone f x.le_dom).trans
    (h.dom.le.trans <| sup_le_sup le_rfl inf_le_left)

omit [Ranked L] h in
lemma restore_le {z : M} (hz : z ≤ T.dom) (h₁ : T.dom ⊓ f ⊥ ≤ z) :
    T.dom ⊓ (f ⊥ ⊔ z) = z := by
  rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ hz, inf_comm, sup_eq_left.mpr h₁]

def lift : LatticeHom S.Stable T.Stable where
  toFun x := T.atCut _ (h.fix x.fixed)
  map_inf' x y := Stable.ext (by simp only [val_atCut, val_inf, map_inf]; rw [inf_inf_inf_comm T.dom _ T.dom, inf_idem])
  map_sup' x y := Stable.ext (by
    simp only [val_atCut, val_sup, map_sup]
    conv_lhs =>
      rw [← h.restore x, ← h.restore y, sup_sup_sup_comm, sup_idem]
    exact restore_le (sup_le inf_le_left inf_le_left)
      ((inf_le_inf_left _ (OrderHomClass.monotone f bot_le)).trans le_sup_left))

lemma lift_val (x) : (h.lift x).val = T.dom ⊓ f x.val := rfl

lemma lift_atCut (x : L) (hx : S.Fixed x) :
    h.lift (S.atCut x hx) = T.atCut (f x) (h.fix hx) := by
  refine Stable.ext ?_
  rw [lift_val, val_atCut, val_atCut, map_inf, h.dom, ← inf_assoc, restore_le inf_le_left
    (inf_le_inf_left _ (OrderHomClass.monotone f bot_le)), inf_assoc,
    inf_eq_right.mpr (OrderHomClass.monotone f le_top)]

lemma lift_top : h.lift ⊤ = T.atCut (f ⊤) (h.fix S.fixed_top) := by
  rw [← h.lift_atCut ⊤ S.fixed_top, show (S.atCut ⊤ S.fixed_top) = ⊤ by ext; simp]

lemma lift_gap (x y) : gap (h.lift x) (h.lift y) = gap (f x.val) (f y.val) := by
  have e (x) : rk (f x.val) = rk (h.lift x) + (rk (f ⊥) - rk (T.dom ⊓ f ⊥)) := by
    rw [← rk_val (h.lift x), lift_val]
    have h₁ := rk_sup_add_rk_inf (f ⊥) (T.dom ⊓ f x.val)
    rw [h.restore x, inf_left_comm, inf_eq_left.mpr (OrderHomClass.monotone f bot_le)] at h₁
    exact (eq_sub_of_add_eq h₁).trans (by rw [add_comm (rk (f ⊥)), add_sub_assoc])
  rw [gap, ← map_inf, gap, ← map_inf, ← val_inf, e, e, add_sub_add_right_eq_sub]

lemma lift_img {i j} (e : End.Lifts f (S.op i) (T.op j)) (x) :
    h.lift ((S.test i).img x) = h.lift ⊥ ⊔ (T.test j).img (h.lift x) := by
  ext
  simp only [lift_val, val_img, val_sup, val_bot]
  rw [e]
  conv_lhs =>
    rw [← h.restore x, End.img_sup, ← sup_assoc, sup_eq_left.mpr (h.fix S.fixed_bot j)]
  have le : (T.op j).img (T.dom ⊓ f x.val) ≤ T.dom :=
    ((T.op j).img_mono inf_le_left).trans (T.fix_dom j)
  rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ le, inf_comm (f ⊥), sup_comm]

end From
end System
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
