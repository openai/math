module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Dispatch

/-!
# Widths for an insertion

Two edges. The first edge's compact pad has residual tolerance
on the second edge's scale.

*unit* budget `δ` chosen a little larger than carrier price `e`.
*Schedule:* return by `δ+δ` using a y-marker `bell δ X` of duration
`δ+δ+X`. At the residual height on z we need it preserving `X`.
At the final height `w+δ` on y no preservation necessary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 Log SharedCat Plus Net
variable {α I : Type} {u v : α → ℝ} {E F : Edge u}
    {e : Ctrl u ℝ} {δ X : Span u}

abbrev bell (δ X : Span u) := δ+δ+X

structure Cycle (v : α → ℝ) (E : Edge u) (e : Ctrl u ℝ) (δ X : Span u) : Prop where
  small : Small v δ.val
  short : Small v X.val
  nonneg : 0 ≤ e
  near : E.Near (X.val+δ.val+1)
  gap : e + E.ε + E.ε + E.ε + E.ε + E.ε ≤ δ.val

namespace Edge

abbrev mist (F : Edge u) := F.ε * F.w

lemma mist_le (F : Edge u) : F.mist ≤ F.ε :=
  (mul_le_mul_of_nonneg_left
    (show F.w ≤ 1 from F.w_small.trans fun i => (F.ε_small i).trans (by norm_num)) F.ε_nonneg).trans
      (mul_one F.ε).le


namespace Pad

variable {a} (Z : E.Pad a)

def washout := -(E.s+Z.z)

def noon (δ X : Span u) : Ctrl u ℝ :=
  X.val + δ.val + E.w + mass (rev Z.washout)

def rem (x : I) (U : Tw u I) (δ X : Span u) :=
  hang U (X.val + δ.val + E.w) + Twist.pair (old x) new Z.washout

lemma left_low : -(E.ε+E.ε) ≤ mass Z.washout := by
  unfold washout
  simpa using neg_le_neg (add_le_add (E.left_le.trans E.w_small) Z.left)

lemma right_low : -(E.ε+E.ε) ≤ mass (rev Z.washout) := by
  unfold washout
  simpa using neg_le_neg (add_le_add (E.right_le.trans E.w_small) Z.right)

lemma right_hi : mass (rev Z.washout) ≤ 0 := by
  unfold washout
  rw [map_neg,map_neg]
  exact neg_nonpos.mpr (map_nonneg _ (rev_nonneg.mpr (add_nonneg E.nonneg Z.nonneg)))

lemma sub_rem (x : I) (U : Tw u I) (δ X : Span u) :
    Z.rem x U δ X - (archMark (old x) X).val =
      Z.rem x (U - (archMark x X).val) δ X := by
  rw [rem,rem,hang.sub_old,val_archMark,val_archMark,extend_heft]
  abel

lemma formula (x : I) (U : Tw u I) (δ X : Span u) :
    Z.rem x U δ X =
      hang U (E.w - δ.val) - ((ends x).pad Z).val +
        (archMark new (bell δ X)).val - ((ends x).cut E).val := by
  simp [rem,washout,hang,Ends.pad, Ends.cut,Ends.seam,bell]
  abel


end Pad
end Edge

namespace Cycle

variable (c : Cycle v E e δ X)
include c

lemma bell_small : Small v (bell δ X).val :=
  (c.small.add c.small).add c.short

lemma signs (i) :
    0 ≤ e i ∧ 0 ≤ E.ε i ∧ 0 ≤ E.w i ∧ 0 ≤ X.val i :=
  ⟨c.nonneg i, E.ε_nonneg i, E.w_nonneg i,X.2 i⟩

lemma shadows (i) :
    e i + E.ε i ≤ δ.val i ∧ E.ε i ≤ δ.val i := by
  have h := c.gap i
  simp at h
  constructor <;> linarith [c.signs i]

lemma guides :
    Guides E.s X.val (bell δ X).val := by
  apply ((c.near.mono _).guides X.2).mono
  · rw [bell]
    rw [add_comm]
    exact add_le_add (le_trans (fun i => (c.shadows i).2)
      (le_add_of_nonneg_right δ.2)) le_rfl
  · exact (le_add_of_nonneg_right δ.2).trans (le_add_of_nonneg_right zero_le_one)

/-- Bounds needed for the unary certificate. -/
def Time (X : Span u) (e : Ctrl u ℝ) (L : Span u) (z : Ctrl u ℝ) :=
  X.val + e ≤ z ∧ z+e ≤ L.val

lemma evening :
    Time 0 e (bell δ X) (E.w + δ.val) := by
  constructor <;> intro i <;> simp [bell]
  · linarith [c.shadows i, c.signs i]
  · linarith [c.shadows i,E.w_small i,c.signs i]


variable (Z : E.Pad F.mist)

lemma afternoon (i) :
    X.val i + e i + 3*E.ε i ≤ Z.noon δ X i := by
  have h := Z.right_low i
  have g := c.gap i
  simp [Edge.Pad.noon] at *
  linarith [c.signs i]

lemma noon :
    Time X e (bell δ X) (Z.noon δ X) := by
  constructor <;> intro i
  · simp
    linarith [c.afternoon Z i,c.signs i]
  · have h : mass (rev Z.washout) i ≤ 0 := Z.right_hi i
    simp [bell,Edge.Pad.noon] at *
    linarith [c.shadows i,E.w_small i]

lemma day : Z.noon δ X ≤ (bell δ X).val :=
  (le_add_of_nonneg_right c.nonneg).trans (c.noon Z).2

lemma noon_small : Small v (Z.noon δ X) :=
  c.bell_small.le ((add_nonneg X.2 c.nonneg).trans (c.noon Z).1) (c.day Z)

variable (fe : F.ε ≤ E.ε)
include fe

lemma delay : e + 3*F.ε ≤ Z.noon δ X := by
  intro i
  simp [ofNat_apply]
  linarith [c.afternoon Z i,c.signs i,fe i]

lemma overlap : F.w ≤ Z.noon δ X := by
  intro i
  exact (F.w_small i).trans ((fe i).trans (by linarith [c.afternoon Z i,c.signs i]))

lemma load :
    F.mist ≤ δ.val + mass Z.washout := by
  intro i
  have k := F.mist_le i
  have h := Z.left_low i
  have g := c.gap i
  simp at *
  linarith [fe i,c.signs i]


end Cycle

variable [Fintype I]

/-- Active width budget (slack δ at x). -/
structure Dawn (v : α → ℝ) (x : I) (D : Tw u I) (m : Profile u I) (δ : Span u) : Prop where
  air : Air v D (extra m x δ.val)

variable {x : I} {D : Tw u I} {m : Profile u I} (c : Cycle v E e δ X)

include c

omit [Fintype I] in
lemma Cycle.gate (d : Dawn v x D m δ) : Gate v E x D (extra m x e) := by
  have h : extra m x e x + E.ε + E.ε ≤ extra m x δ.val x := by
    intro i
    have h := c.gap i
    simp at h ⊢
    linarith [c.signs i]
  refine ⟨⟨_,d.air,fun j => ?_,h⟩⟩
  by_cases hj : j = x
  · subst j
    exact le_trans (le_add_of_nonneg_right E.ε_nonneg)
      ((le_add_of_nonneg_right E.ε_nonneg).trans h)
  · simp [hj]

lemma Cycle.transit (d : Dawn v x D m δ)
    (Z : E.Pad F.mist) (fe : F.ε ≤ E.ε) :
    Transit v F (Z.rem x D δ X) m e (Z.noon δ X) := by
  refine Transit.residual x d.air
    ((c.short.add c.small).add (E.w_mild _)) rfl (c.delay Z fe)
    ((Z.residual_ticket (F.fee_mild _)).neg) le_rfl ?_ (fun j hj => by simp [hj])
  rw [extra_here,le_sub_iff_add_le,add_comm δ.val (m x),add_assoc]
  exact add_le_add le_rfl (c.load Z fe)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
