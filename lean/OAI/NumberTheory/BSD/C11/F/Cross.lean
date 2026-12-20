module

public import OAI.NumberTheory.BSD.C11.F.Line
public import OAI.NumberTheory.BSD.C11.F.Frame2
public import OAI.NumberTheory.BSD.AG.Rel.Bilinear
import OAI.NumberTheory.BSD.AG.End.TurnLine

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11
open AG AuxGeom
open scoped Quaternion AuxFast

variable {ι : Type}

/-- The Picard class of the doubled word's line. -/
def Double.pic [Fintype ι] : Double ι →+ Pic (pow ι).sp :=
  Pic.cl.comp line

namespace Frame2
variable (f : Frame2) (x y : ι → ZI)

/-- Basic letter with the two channels along the two columns of the frame. -/
def pair : Double (ι × Fin 2) :=
  .of (colZI f.a x + colZI f.b y)

/-- The cross term of a basic letter. -/
def cross : Double (ι × Fin 2) :=
  f.pair x y - f.pure (.of x) (.of y)

lemma pair_plus :
    f.pair x y = f.cross x y + f.pure (.of x) (.of y) := by
  rw [cross, sub_add_cancel]

lemma pair_zero :
    f.pair x 0 = Double.col f.a (.of x) := by
  have : colZI f.b (0 : ι → ZI) = 0 := by funext p; simp [colZI]
  rw [pair, this, add_zero, Double.col_of]

lemma pair_swap : f.swap.pair x y = f.pair y x := by
  rw [pair, pair, add_comm]
  rfl

lemma zero_pair : f.pair 0 y = Double.col f.b (.of y) := by
  rw [← pair_swap, pair_zero]
  rfl

lemma cross_pair :
    f.cross x y = f.pair x y - (f.pair x 0 + f.pair 0 y) := by
  rw [pair_zero, zero_pair]
  rfl

lemma cross_swap : f.swap.cross x y = f.cross y x := by
  rw [cross, pair_swap, pure_swap, cross]

lemma pair_along (u : ι × Fin 2 → ZI) :
    f.pair (alongZI f.i u) (alongZI f.j u) = .of u := by
  rw [pair, col_span]

lemma mixed_pair (z : ι → ℍ) (k : Fin 2 → ℤ) :
    Score.mixed z (fun i => (k i : ℝ)) (f.pair x y) =
      Score.test z (.of ((f.a ⬝ᵥ k) • x + (f.b ⬝ᵥ k) • y)) := by
  have ha (u v : ι × Fin 2 → ZI) : alongZI k (u + v) = alongZI k u + alongZI k v := by
    funext i
    simp [alongZI, smul_add, Finset.sum_add_distrib]
  rw [pair, Score.mixed_of, alongR_coe, ha, alongZI_colZI, alongZI_colZI, Score.test_of]

lemma mixed_pair_x (z : ι → ℍ) :
    Score.mixed z f.x (f.pair x y) = Score.test z (.of x) := by
  unfold Frame2.x
  rw [mixed_pair, ai, bi, one_smul, zero_smul, add_zero]

lemma mixed_pair_y (z : ι → ℍ) :
    Score.mixed z f.y (f.pair x y) = Score.test z (.of y) := by
  rw [← pair_swap, ← x_swap, mixed_pair_x]

lemma mixed_cross_x (z : ι → ℍ) :
    Score.mixed z f.x (f.cross x y) = 0 := by
  rw [cross, map_sub, mixed_pair_x, mixed_pure, sub_self]

lemma mixed_cross_y (z : ι → ℍ) :
    Score.mixed z f.y (f.cross x y) = 0 := by
  rw [← cross_swap, ← x_swap, mixed_cross_x]

lemma pure_add (U V U' V' : Double ι) :
    f.pure (U + U') (V + V') = f.pure U V + f.pure U' V' := by
  simp only [pure, map_add]
  exact add_add_add_comm ..

lemma pure_zsmul (n : ℤ) (U V : Double ι) :
    f.pure (n • U) (n • V) = n • f.pure U V := by
  simp only [pure, map_zsmul, smul_add]

lemma pure_neg (U V : Double ι) :
    f.pure (-U) (-V) = -f.pure U V := by simp only [pure, map_neg, neg_add]

variable [Fintype ι]

lemma pic_cross :
    (f.cross x y).pic =
      2 • Pic.cl (P (Map.rowZI (colZI f.a x)) (Map.rowZI (colZI f.b y))) := by
  rw [Double.pic, AddMonoidHom.comp_apply, cross, pair, pure, Double.col_of, Double.col_of,
    map_sub, map_add, Double.line_of, Double.line_of, Double.line_of, map_add, P]
  simp only [map_sub, map_add, map_nsmul, smul_sub]
  rw [sub_sub]

section Cube
variable [Curve.CubeAPI]

lemma pic_cross_add_right (y' : ι → ZI) :
    (f.cross x (y+y')).pic = (f.cross x y).pic + (f.cross x y').pic := by
  have hc : colZI f.b (y+y') = colZI f.b y + colZI f.b y' := by
    funext p; simp [colZI, smul_add]
  rw [pic_cross, hc, map_add, cl_P_add_right, smul_add, pic_cross, pic_cross]

lemma pic_cross_add_left (x' : ι → ZI) :
    (f.cross (x+x') y).pic = (f.cross x y).pic + (f.cross x' y).pic := by
  simp only [← f.cross_swap]
  exact pic_cross_add_right ..

def picCross : (ι → ZI) →+ (ι → ZI) →+ Pic (pow (ι × Fin 2)).sp :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (f.cross x y).pic)
    (fun _ _ => pic_cross_add_right ..))
    fun _ _ => AddMonoidHom.ext fun _ => pic_cross_add_left ..

lemma picCross_apply : f.picCross x y = (f.cross x y).pic := rfl

end Cube

section Turn
variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.TurnAPI]

lemma pic_pair_rot :
    (f.pair (ZI.I • x) (ZI.I • y)).pic = (f.pair x y).pic := by
  have hc (a : Fin 2 → ℤ) (u : ι → ZI) :
      colZI a (ZI.I • u) = ZI.I • colZI a u := by
    funext p; exact smul_comm (a p.2) ZI.I (u p.1)
  rw [pair, pair, hc, hc, ← smul_add]
  simp only [Double.pic, AddMonoidHom.comp_apply, Double.line_of, map_nsmul, Map.rowZI_I]
  congr 1
  exact Pic.cl_eq.mpr ⟨(Curve.exists_rot_iso (Map.rt_sq _) _).choose⟩

lemma pic_cross_rot :
    (f.cross (ZI.I • x) (ZI.I • y)).pic = (f.cross x y).pic := by
  rw [cross_pair, cross_pair, map_sub, map_add, map_sub, map_add, pic_pair_rot]
  rw [← f.pic_pair_rot x 0, ← f.pic_pair_rot 0 y, smul_zero]

end Turn
end Frame2

namespace Double
variable [Fintype ι] [Curve.CubeAPI]

/--
Pure-column majorants for any mixed word at a uniform error.

Given a frame `f`, for a letter with channel `(a,b)` write it as
`f.pair x y`, so `x = (f.i 0)•a + (f.i 1)•b`. Thus in Pic its cross
term is a sum of two, corresponding to pairs
`(a,(f.i 0)•y)`, `(b,(f.i 1)•y)`. Cancel both by adding letters,
leaving a pure majorant with extra score cost for `a,b`.

Here `Pos` may be any additive closure in Pic, in substance.
The scale allows negative words too.
-/
theorem majorize
    (Pos : Double (ι × Fin 2) → Prop)
    (h_zero : Pos 0)
    (h_of : ∀ u, Pos (.of u))
    (h_add : ∀ L K, Pos L → Pos K → Pos (L + K))
    (h_pic : ∀ L K : Double (ι × Fin 2), L.pic = K.pic → Pos L → Pos K)
    (L : Double (ι × Fin 2)) :
    ∃ K : Double ι, ∀ (f : Frame2) (n : ℤ), ∃ U V : Double ι,
      Pos (f.pure U V - n • L) ∧
      ∀ z, Score.test z U = n • Score.mixed z f.x L + Score.test z K := by
  induction L using FreeAbelianGroup.induction_on with
  | zero =>
      refine ⟨0, fun f n => ⟨0, 0, ?_, fun _ => by simp⟩⟩
      simpa [Frame2.pure] using h_zero
  | neg u ih =>
      obtain ⟨K, h⟩ := ih
      refine ⟨K, fun f n => ?_⟩
      simpa only [map_neg, smul_neg, neg_smul] using h f (-n)
  | add L L' ih jh =>
      obtain ⟨K, h⟩ := ih
      obtain ⟨K', h'⟩ := jh
      refine ⟨K + K', fun f n => ?_⟩
      obtain ⟨U, V, hP, hs⟩ := h f n
      obtain ⟨U', V', hP', hs'⟩ := h' f n
      refine ⟨U + U', V + V', ?_, fun z => ?_⟩
      · rw [Frame2.pure_add, smul_add, add_sub_add_comm]
        exact h_add _ _ hP hP'
      · rw [map_add, hs, hs', map_add, map_add, smul_add, add_add_add_comm]
  | of u =>
      let a := fun r => u (r,0)
      let b := fun r => u (r,1)
      refine ⟨.of a + .of b, fun f n => ?_⟩
      let p := f.i 0
      let q := f.i 1
      let x := alongZI f.i u
      let y := alongZI f.j u
      have hx : x = p • a + q • b := by funext r; exact Fin.sum_univ_two _
      rw [← f.pair_along u]
      let v := -(n • (p • y))
      let w := -(n • (q • y))
      refine ⟨n • .of x + (.of a + .of b), n • .of y + (.of v + .of w), ?_, ?_⟩
      · refine h_pic (f.pair a v + f.pair b w) _ ?_ (h_add _ _ (h_of _) (h_of _))
        have e : pic (f.cross a v) + pic (f.cross b w) = -(n • pic (f.cross x y)) := by
          simp only [← Frame2.picCross_apply, v, w, hx, map_neg, map_zsmul, map_add,
            AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_add, neg_add]
        rw [Frame2.pure_add, Frame2.pure_add, Frame2.pure_zsmul,
          f.pair_plus x y, smul_add, add_comm (n • f.cross x y), add_sub_add_left_eq_sub,
          f.pair_plus a v, f.pair_plus b w, add_add_add_comm, map_add,
          map_add pic (f.cross a v), e, map_sub, map_zsmul]
        exact neg_add_eq_sub ..
      · intro z
        rw [Frame2.mixed_pair_x, map_add, map_zsmul]

end Double
end OAI.NumberTheory.BSD.C11
