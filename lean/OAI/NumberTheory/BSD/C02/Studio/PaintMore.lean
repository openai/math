module

public import OAI.NumberTheory.BSD.C02.Studio.Paint
public import OAI.NumberTheory.BSD.C02.Studio.PanelMore

/-!
# More consequences of the initial valuation laws

"Good" is closed under all split-epi projections. We realize them
using stabilization and a pair of shears. The increment under row
changes behaves like a log-determinant; in particular it vanishes on
shears (because the inverse is conjugate).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K : Type} [Field K] {a : Atmos I K}
variable {Z : Type} {cat : Catalog Z}
variable {R S : Rack cat} {A B C D : Row I}
variable {P : Panel a cat}

namespace Change

/-- Extending a split surjection to a change of basis on stabilized rows. -/
def complete (m : Mat a A B) (n : Mat a B A) : Change a (A+B) (A+B) :=
  (lower (-n)).trans (shear m)

theorem fst_mul_complete (m : Mat a A B) (n : Mat a B A) (h : m*n=1) :
    Mat.fst a A B * (complete m n).hom = Mat.copair 0 m := by
  rw [complete, trans_hom, ← Mat.mul_assoc, shear_hom, Mat.fst_mul_pair, lower_hom, Mat.copair_mul_pair]
  apply Mat.copair_ext <;> simp [Mat.add_mul, Mat.mul_assoc, h]

private def sign : Change a (A+B) (A+B) :=
  (refl a A).sum ⟨-1, -1, by simp, by simp⟩

private theorem sign_hom :
    (sign : Change a (A+B) (A+B)).hom = Mat.block 1 (-1) := rfl

private theorem sign_shear (m : Mat a A B) :
    sign.trans (shear m) = (shear m).symm.trans sign := by
  apply Change.ext
  rw [trans_hom, trans_hom, sign_hom, shear_hom, symm_hom, shear_inv]
  rw [Mat.block_mul_pair, Mat.pair_mul, Mat.copair_mul_block, Mat.snd_mul_block]
  simp

private theorem sign_lower (m : Mat a B A) :
    sign.trans (lower m) = (lower m).symm.trans sign := by
  apply Change.ext
  rw [trans_hom, trans_hom, sign_hom, lower_hom, symm_hom, lower_inv]
  rw [Mat.block_mul_pair, Mat.pair_mul, Mat.fst_mul_block, Mat.copair_mul_block,
    Mat.mul_copair _ (-m)]
  simp

end Change

theorem Panel.post_fst_complete (P : Panel a cat)
    (m : Mat a A B) (n : Mat a B A) (h : m*n=1)
    (x : P.T R A) (y : P.T R B) :
    P.post (Mat.fst a A B) (P.act (Change.complete m n) (P.sum x y)) = P.post m y := by
  rw [Panel.act, ← Panel.post_mul, Change.fst_mul_complete m n h, Panel.post_copair_sum, Panel.post_zero,
    bot_sup_eq]

namespace Paint

def delta (N : Paint P) (R : Rack cat) (g : Change a A B) :=
  N.v (P.act g (P.o R A))

variable [CharZero K] [a.Air] (N : Paint P) [N.Valid]

theorem gen_o (R A) : N.Gen (P.o R A) := Valid.stbGen.o _ _
theorem gen_act (g : Change a A B) {x : P.T R A} : N.Gen x → N.Gen (P.act g x) :=
  Valid.stbGen.act _
theorem gen_via (r : Rack.Iso R S) {x : P.T R A} : N.Gen x → N.Gen (P.via r x) :=
  Valid.stbGen.via _
theorem gen_ten {x : P.T R A} {y : P.T S B} : N.Gen x → N.Gen y → N.Gen (P.ten x y) :=
  Valid.stbGen.ten
theorem gen_sum (h : Row.Match a.U A B) {x : P.T R A} {y : P.T R B} :
    N.Gen x → N.Gen y → N.Gen (P.sum x y) := Valid.stbGen.sum h
theorem gen_shift {x : P.T R A} (hx : N.Gen x) (s : ℝ) : N.Gen (P.shift x s) :=
  N.gen_act _ hx
theorem gen_perm (e : Row.Iso A B) {x : P.T R A} (hx : N.Gen x) : N.Gen (P.post (.perm a e) x) :=
  N.gen_act (.perm a e) hx

theorem good_o (R A) : N.Good (P.o R A) := Valid.stbGood.o _ _
theorem good_act (g : Change a A B) {x : P.T R A} : N.Good x → N.Good (P.act g x) :=
  Valid.stbGood.act _
theorem good_via (r : Rack.Iso R S) {x : P.T R A} : N.Good x → N.Good (P.via r x) :=
  Valid.stbGood.via _
theorem good_ten {x : P.T R A} {y : P.T S B} : N.Good x → N.Good y → N.Good (P.ten x y) :=
  Valid.stbGood.ten
theorem good_sum (h : Row.Match a.U A B) {x : P.T R A} {y : P.T R B} :
    N.Good x → N.Good y → N.Good (P.sum x y) := Valid.stbGood.sum h
theorem good_shift {x : P.T R A} (hx : N.Good x) (s : ℝ) : N.Good (P.shift x s) :=
  N.good_act _ hx
theorem good_perm (e : Row.Iso A B) {x : P.T R A} (hx : N.Good x) : N.Good (P.post (.perm a e) x) :=
  N.good_act (.perm a e) hx

open MeasureTheory

theorem good_of_gen {x : P.T R A} : N.Gen x → N.Good x :=
  Valid.good_of_gen

theorem good_fst (m : Row.Match a.U A B) {x : P.T R (A+B)} (h : N.Good x) :
    N.Good (P.post (Mat.fst a A B) x) :=
  Valid.good_fst m h

theorem tail {x y : P.T R A} (hx : N.Gen x) (hy : N.Gen y) :
    IntegrableOn (fun t : ℝ => N.v (x ⊔ P.shift y (-t)) - N.v x) (Set.Ioi 0) :=
  Valid.tail hx hy

@[simp] theorem v_o (R A) : N.v (P.o R A) = 0 :=
  Valid.v_o _ _

theorem v_mono {x y : P.T R A} (hx : N.Good x) (hy : N.Good y) :
    x ≤ y → N.v x ≤ N.v y :=
  Valid.v_mono hx hy

theorem v_shift {x : P.T R A} (hx : N.Good x) (s : ℝ) :
    N.v (P.shift x s) = N.v x + s :=
  Valid.v_shift hx s

theorem v_act (g : Change a A B) {x : P.T R A} (hx : N.Good x) :
    N.v (P.act g x) = N.v x + N.v (P.act g (P.o R A)) :=
  Valid.v_act g hx

theorem v_via (r : Rack.Iso R S) {x : P.T R A} (hx : N.Good x) :
    N.v (P.via r x) = N.v x :=
  Valid.v_via r hx

theorem v_ten {x : P.T R A} {y : P.T S B} (hx : N.Good x) (hy : N.Good y) :
    N.v (P.ten x y) = N.v x + N.v y :=
  Valid.v_ten hx hy

theorem v_sum (m : Row.Match a.U A B)
      {x : P.T R A} {y : P.T R B} (hx : N.Good x) (hy : N.Good y) :
    Row.wt a.U (A+B) * N.v (P.sum x y) = Row.wt a.U A * N.v x + Row.wt a.U B * N.v y :=
  Valid.v_sum m hx hy

theorem face (m : Row.Match a.U A B)
      {x : P.T R A} {z : P.T R (A+B)} (hx : N.Good x) (hz : N.Good z)
      (h : P.post (Mat.inl a A B) x ≤ z) :
    Row.wt a.U A * N.v x + Row.wt a.U B * N.v (P.post (Mat.snd a A B) z)
      ≤ Row.wt a.U (A+B) * N.v z :=
  Valid.face m hx hz h

/-! ## Closure under split epis -/

theorem good_post (h : Row.Match a.U A B) (m : Mat a A B) (n : Mat a B A) (mn : m*n=1)
    {x : P.T R B} (hx : N.Good x) :
    N.Good (P.post m x) := by
  rw [← P.post_fst_complete m n mn (P.o R A)]
  exact N.good_fst h (N.good_act _ (N.good_sum h (N.good_o ..) hx))

theorem good_snd (h : Row.Match a.U A B) {x : P.T R (A+B)} (hx : N.Good x) :
    N.Good (P.post (Mat.snd a A B) x) :=
  N.good_post h.right _ _ Mat.snd_mul_inr hx

theorem good_post_sup (ha : Row.Match a.U A C) (hb : Row.Match a.U B C)
    (m : Mat a C A) (n : Mat a C B) (s : Mat a (A+B) C) (hs : m.copair n * s = 1)
    {x : P.T R A} {y : P.T R B} (hx : N.Good x) (hy : N.Good y) :
    N.Good (P.post m x ⊔ P.post n y) := by
  rw [← Panel.post_copair_sum]
  exact N.good_post (ha.add hb).symm _ s hs (N.good_sum (ha.trans hb.symm) hx hy)

theorem good_join_post (h : Row.Match a.U A B) (m : Mat a A B)
    {x : P.T R A} {y : P.T R B} (hx : N.Good x) (hy : N.Good y) :
    N.Good (x ⊔ P.post m y) := by
  rw [← P.post_one x]
  exact N.good_post_sup (.refl _) h.symm _ _ _ (Mat.copair_mul_inl ..) hx hy

theorem good_sup {x y : P.T R A} (hx : N.Good x) (hy : N.Good y) : N.Good (x ⊔ y) := by
  rw [← P.post_one y]
  exact N.good_join_post (.refl _) _ hx hy

/-! ## Value shifts under changes -/

theorem v_act_delta (g : Change a A B) {x : P.T R A} (hx : N.Good x) :
    N.v (P.act g x) = N.v x + N.delta R g := N.v_act g hx

theorem delta_integral (R) {g : Change a A B} (hg : g.Integral) :
    N.delta R g = 0 := by rw [delta, P.act_o R hg, v_o]

theorem v_act_integral {g : Change a A B} (hg : g.Integral)
    {x : P.T R A} (hx : N.Good x) :
    N.v (P.act g x) = N.v x := by rw [N.v_act_delta g hx, N.delta_integral R hg, add_zero]

theorem v_perm (e : Row.Iso A B) {x : P.T R A} (hx : N.Good x) :
    N.v (P.post (.perm a e) x) = N.v x := N.v_act_integral (Change.integral_perm e) hx

@[simp] theorem delta_refl (R) : N.delta R (.refl a A) = 0 := N.delta_integral R Change.integral_refl
@[simp] theorem delta_perm (R) (e : Row.Iso A B) : N.delta R (.perm a e) = 0 :=
  N.delta_integral R (Change.integral_perm e)

@[simp] theorem delta_token (R) (s : ℝ) : N.delta R (.token a A s) = s := by
  rw [delta, P.act_token, N.v_shift (N.good_o ..), v_o, zero_add]

theorem delta_trans (R) (g : Change a A B) (h : Change a B C) :
    N.delta R (g.trans h) = N.delta R g + N.delta R h := by
  rw [delta, Panel.act_trans]
  exact N.v_act_delta _ (N.good_act _ (N.good_o ..))

@[simp] theorem delta_symm (R) (g : Change a A B) :
    N.delta R g.symm = -N.delta R g := by
  rw [eq_neg_iff_add_eq_zero, ← delta_trans, Change.symm_trans, delta_refl]

theorem delta_conj (R) (g : Change a A A) (h : Change a B B)
    (k : Change a A B) (e : k.trans h = g.trans k) :
    N.delta R g = N.delta R h := by
  have := congrArg (N.delta R) e
  rw [delta_trans, delta_trans, add_comm] at this
  exact add_right_cancel this.symm

@[simp] theorem delta_shear (R) (m : Mat a A B) : N.delta R (.shear m) = 0 := by
  have := N.delta_conj R _ _ _ (Change.sign_shear m)
  rw [delta_symm] at this; linarith

@[simp] theorem delta_lower (R) (m : Mat a B A) : N.delta R (.lower m) = 0 := by
  have := N.delta_conj R _ _ _ (Change.sign_lower m)
  rw [delta_symm] at this; linarith

theorem v_shear (m : Mat a A B) {x : P.T R (A+B)} (hx : N.Good x) :
    N.v (P.act (.shear m) x) = N.v x := by rw [N.v_act_delta _ hx, delta_shear, add_zero]

theorem v_lower (m : Mat a B A) {x : P.T R (A+B)} (hx : N.Good x) :
    N.v (P.act (.lower m) x) = N.v x := by rw [N.v_act_delta _ hx, delta_lower, add_zero]

theorem delta_sum (R) (h : Row.Match a.U A B) (f : Change a A C) (g : Change a B D) :
    Row.wt a.U (A+B) * N.delta R (f.sum g) =
      Row.wt a.U A * N.delta R f + Row.wt a.U B * N.delta R g := by
  rw [delta, ← Panel.sum_o, Panel.act_sum, (f.sum g).wt_eq, f.wt_eq, g.wt_eq]
  exact N.v_sum (f.matches.symm.trans (h.trans g.matches))
    (N.good_act f (N.good_o ..)) (N.good_act g (N.good_o ..))

theorem delta_prod (R S) (f : Change a A C) (g : Change a B D) :
    N.delta (R*S) (f.prod g) = N.delta R f + N.delta S g := by
  rw [delta, ← Panel.ten_o, Panel.act_prod_ten]
  exact N.v_ten (N.good_act f (N.good_o ..)) (N.good_act g (N.good_o ..))

theorem delta_via (r : Rack.Iso R S) (g : Change a A B) :
    N.delta S g = N.delta R g := by
  have := N.v_via r (N.good_act g (N.good_o R _))
  rw [Panel.via_act, Panel.via_o] at this
  exact this

theorem delta_eq (R S) (g : Change a A B) : N.delta R g = N.delta S g := by
  have := N.delta_via (.swap S R) (g.prod (.refl a 1))
  simpa [delta_prod] using this

end Paint
end OAI.NumberTheory.BSD.C02
