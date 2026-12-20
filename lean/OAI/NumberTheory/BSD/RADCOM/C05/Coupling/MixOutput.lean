module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.MixLaws
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Tri
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-! Combining two kinds: covers, agreement, triangles. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open C05 Sheet

/-- Triangle transfers on agreement just on rational data. -/
theorem TensorWalls.Agree.triangle {C : Sheet} {Y Z : TensorWalls C} {pool : Set ℕ}
    (g : Y.Agree pool WallDom.rat Z) (t : Z.Triangle pool) :
    Y.Triangle pool := by
  intro i j
  refine Tri.build fun e he ↦ ?_
  have w := g.wall (s:=e.z) (fun i ↦ he i)
  unfold Tri.Holds
  have dc := WallDom.rat_closed e.z
  rw [w.im dc e.valid e.step_p, w.im dc e.valid e.step_q, w.im dc e.valid e.step_r]
  exact e.holds (t (he _ e.left) (he _ e.right) e.ne)

theorem C05.Half.image_other
    {C : Sheet} [C.Tensor] [C.Length] {k pool c} (F : Half C k pool c)
    {s : Finset ℕ} {p : Wall ℤ} (hp : (D k s).Step p) (ne : c ≠ k.rayKind p.v) (A) :
    (F.d s p A).im = (F.X s (A+p.wt)).full := by
  rw [F.id_d ne, Ob.im_id]
  unfold Half.X; rw [F.neg hp ne]

namespace C05.Mix
open Half

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
  {k : Kinds} {pool : Set ℕ} (M : Mix T C k pool)
  {s t u : Finset ℕ} {A B H : HMat ℕ} {p q : Wall ℤ} {x y : T.A}


theorem cover [C.Rectangle] (hs : ↑s ⊆ pool) : (M.W.wall s).Cover (D k s) := by
  intro A p q a hp hq alt ne
  dsimp only [W, X, d] at ne ⊢
  rw [Arr.im_mul, Arr.im_mul, Ob.full_mul]
  cases e : k.rayKind p.v
  · have l := M.L.cover_active hs a hp hq alt
      (fun h ↦ ne (Ob.full_mul_of_bot_left h _)) e.symm
    rw [M.R.image_other hp (by simp [e]), M.R.image_other hq (by simp [← alt.1, e]),
      add_right_comm A q.wt p.wt, ← Cut.sup_mul_cut, l]
  · have r := M.R.cover_active hs a hp hq alt
      (fun h ↦ ne (Ob.full_mul_of_bot_right _ h)) e.symm
    rw [M.L.image_other hp (by simp [e]), M.L.image_other hq (by simp [← alt.1, e]),
      add_right_comm A q.wt p.wt, ← Cut.mul_sup_cut, r]

theorem markCover [C.Rectangle] (hs : ↑s ⊆ pool) :
    (M.W.wall s).MarkCover (D k s) (k.Allows s) (M.mark s) := by
  intro A H x y a h st p ne
  dsimp only [W, X, mark] at ne ⊢
  rw [Arr.im_mul, Arr.im_mul, Ob.im_id, ← Cut.mul_sup_cut,
    M.m_cover hs a h st p (fun g ↦ ne (Ob.full_mul_of_bot_right _ g)),
    Ob.full_mul, M.XL h, M.XL h, M.XL h]
  rfl


theorem two [C.Rectangle] [C.ProductLength] [C.Compatible KB] :
    M.W.IsTwo k pool false where
  coherent := M.coherent
  action := M.action
  compat := M.compat
  laws hs := M.laws hs
  markLaws hs := M.markLaws hs
  linear hs := M.linear hs
  cover hs := M.cover hs
  markCover hs := M.markCover hs
  rk {s A} hs a := by
    have al := M.L.valid a
    have ar := M.R.valid a
    have l := (M.L.old hs).rk al
    have r := (M.R.old hs).rk ar
    have add : M.L.pr A + M.R.pr A = A := a.width.add_onSet_bool
    have un : M.L.pt s ∪ M.R.pt s = s := k.part_union_part s
    have dj : Disjoint (M.L.pt s) (M.R.pt s) := k.disjoint_part (by decide) s s
    dsimp only [TensorWalls.X, W, X, Half.X]
    rw [Ob.rk_mul, l, r, one_mul, one_mul, ← al.on.detP_restr_add_union ar.on dj, add, un]

private theorem mono {c} (hs : ↑s ⊆ side k c pool) : k.Mono c s :=
  fun _ hi ↦ (hs hi).2



theorem agree_false : M.W.toTensorWalls.Agree (side k false pool) WallDom.rat M.L.Y where
  wall hs := by
    constructor
    · intro A a
      dsimp only [W, X]
      rw [M.R.X_other (by decide) (mono hs) a, mul_one]
      exact M.L.X_self (mono hs) a
    · intro A p a hp
      dsimp only [W, d]
      rw [M.R.d_other (by decide) (mono hs) a hp, mul_one]
      exact M.L.d_self (mono hs) a hp
  mul hs ht st a b := by
    dsimp only [W, mul]
    have h := M.L.on_mul (fun _ hi ↦ (hs hi).1) (fun _ hi ↦ (ht hi).1) st
      ((mono hs).valid a) ((mono ht).valid b)
    rw [M.R.mul_other (by decide) (mono hs) (mono ht) a b,
      M.R.X_other (by decide) (mono hs) a, M.R.X_other (by decide) (mono ht) b,
      mul_one, Ob.interchange_one_left, mul_one, Arr.comp_id h.src]
    exact M.L.mul_self (mono hs) (mono ht) a b

theorem agree_true : M.W.toTensorWalls.Agree (side k true pool) WallDom.rat M.R.Y where
  wall hs := by
    constructor
    · intro A a
      dsimp only [W, X]
      rw [M.L.X_other (by decide) (mono hs) a, one_mul]
      exact M.R.X_self (mono hs) a
    · intro A p a hp
      dsimp only [W, d]
      rw [M.L.d_other (by decide) (mono hs) a hp, one_mul]
      exact M.R.d_self (mono hs) a hp
  mul hs ht st a b := by
    dsimp only [W, mul]
    have h := M.R.on_mul (fun _ hi ↦ (hs hi).1) (fun _ hi ↦ (ht hi).1) st
      ((mono hs).valid a) ((mono ht).valid b)
    rw [M.L.mul_other (by decide) (mono hs) (mono ht) a b,
      M.L.X_other (by decide) (mono hs) a, M.L.X_other (by decide) (mono ht) b,
      one_mul, Ob.interchange_one_right, one_mul, Arr.comp_id h.src]
    exact M.R.mul_self (mono hs) (mono ht) a b


theorem triangles (l : M.L.Y.Triangle (side k false pool))
    (r : M.R.Y.Triangle (side k true pool)) :
    TensorTriangles M.W.toTensorWalls k pool := by
  rintro (_|_)
  · exact M.agree_false.triangle l
  · exact M.agree_true.triangle r

end C05.Mix
end OAI.NumberTheory.BSD.RADCOM
