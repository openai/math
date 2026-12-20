module
public import OAI.NumberTheory.BSD.C02.Guard.Due
import OAI.NumberTheory.BSD.C02.Studio.PanelMore
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.HeckeWeil.AR.Escape

namespace OAI.NumberTheory.BSD.C02

noncomputable section

variable {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} {r : Rack D} {E O : Row I}

variable {A V Y Z : Row I} {s r' : Rack D}

/-! ## Right-associated private actions -/

public abbrev Row.privateAct (A : Row I) (p : Row.Iso (Y*Z) (Y*Z)) :
    Row.Iso (A*Y*Z) (A*Y*Z) :=
  (Row.prodAssoc A Y Z).trans (((Row.Iso.refl A).prod p).trans (Row.prodAssoc A Y Z).symm)

public theorem Row.privateAct_trans (A : Row I) (p q : Row.Iso (Y*Z) (Y*Z)) :
    (Row.privateAct A p).trans (Row.privateAct A q) = Row.privateAct A (p.trans q) := by
  funext i; exact Equiv.ext fun _ => rfl

public theorem Row.privateAct_prod (A : Row I) (p : Row.Iso Y Y) :
    Row.privateAct A (p.prod (.refl Z)) =
      ((Row.Iso.refl A).prod p).prod (.refl Z) := by
  funext i; exact Equiv.ext fun _ => rfl

namespace Panel
variable (R)

@[expose] public def mulProbe (x : R.T r (E+V*A)) (y : R.T s Y) :
    R.T (r*s) (E*Y+V*(A*Y)) :=
  R.rebin (Paint.spectIso E V A Y) (R.ten x y)

private theorem rebin_via (e : Row.Iso Y Z) (i : Rack.Iso s r') (x : R.T s Y) :
    R.via i (R.rebin e x) = R.rebin e (R.via i x) :=
  R.via_post ..

private theorem rebin_injective (e : Row.Iso Y Z) :
    Function.Injective (R.rebin (r := s) e) :=
  R.act_injective (Change.perm a e)

private theorem rebin_ten (e : Row.Iso Y A) (f : Row.Iso Z V)
    (y : R.T s Y) (z : R.T r' Z) :
    R.rebin (e.prod f) (R.ten y z) = R.ten (R.rebin e y) (R.rebin f z) := by
  rw [rebin, Mat.perm_prod, R.post_kron_ten]

-- Cancel the association of the extra layout as well as that of rows.
private theorem assoc_fix
    (x : R.T r A) (y : R.T s Y) (z : R.T r' Z) (p : Row.Iso (Y*Z) (Y*Z))
    (hp : R.rebin p (R.ten y z) = R.ten y z) :
    R.rebin (Row.privateAct A p) (R.ten (R.ten x y) z) = R.ten (R.ten x y) z := by
  apply R.via_injective (.assoc r s r')
  rw [R.rebin_via]
  apply R.rebin_injective (Row.prodAssoc A Y Z)
  have sq : (Row.privateAct A p).trans (Row.prodAssoc A Y Z) =
      (Row.prodAssoc A Y Z).trans ((Row.Iso.refl A).prod p) := by
    funext i; exact Equiv.ext fun _ => rfl
  rw [R.rebin_twice, sq, ← R.rebin_twice]
  have ha : R.rebin (Row.prodAssoc A Y Z)
      (R.via (.assoc r s r') (R.ten (R.ten x y) z)) =
        R.ten x (R.ten y z) := R.ten_assoc ..
  rw [ha, R.rebin_ten, hp, R.rebin_refl]

private theorem widen_probe_fixed
    (x : R.T r (E+V*A)) (y : R.T s Y) (z : R.T r' Z)
    (p : Row.Iso (Y*Z) (Y*Z)) (hp : R.rebin p (R.ten y z) = R.ten y z) :
    R.rebin ((Row.privateAct E p).sum (Row.privateAct V (Row.privateAct A p)))
      (R.widen (R.mulProbe x y) z) = R.widen (R.mulProbe x y) z := by
  let e := ((Paint.spectIso E V A Y).prod (.refl Z)).trans
    (Row.sumProd (E*Y) (V*(A*Y)) Z)
  have : R.widen (R.mulProbe x y) z = R.rebin e (R.ten (R.ten x y) z) := by
    rw [widen, mulProbe]
    unfold e
    rw [← R.rebin_twice _ (Row.sumProd _ _ _), R.rebin_ten, R.rebin_refl]
  have sq : e.trans ((Row.privateAct E p).sum (Row.privateAct V (Row.privateAct A p))) =
      (Row.privateAct (E+V*A) p).trans e := by
    funext i
    apply Equiv.ext
    rintro ⟨⟨_|_, _⟩,_⟩ <;> rfl
  rw [this, R.rebin_twice, sq, ← R.rebin_twice, R.assoc_fix x y z p hp]

end Panel

variable [CharZero K] [a.Air]

namespace Bilateral

variable (B : Bilateral L R)

/-- The finite-separation analogue of the action call (which is lim j * dial). -/
@[expose] public def dial (j : ℝ) (x : R.T r (E+O)) (g : Row.Iso O O) (t : ℝ) : ℝ :=
  B.due j x (R.rebin ((Row.Iso.refl E).sum g) (R.shift x (-t))) / Row.wt a.U O

omit [CharZero K] [a.Air] in
private theorem rebin_trans_sum (e f : Row.Iso E E) (g h : Row.Iso O O)
    (x : R.T r (E+O)) :
    R.rebin (f.sum h) (R.rebin (e.sum g) x) =
      R.rebin ((e.trans f).sum (g.trans h)) x :=
  R.rebin_twice_eq _ _ _ _ (by rintro i (_|_) <;> rfl)

private theorem rebin_shift (e : Row.Iso Y Z) (x : R.T s Y) (t : ℝ) :
    R.rebin e (R.shift x t) = R.shift (R.rebin e x) t :=
  R.post_shift ..

private theorem overlap_shift (x y : R.T r (E+O)) (t : ℝ) :
    R.overlap (R.shift x t) (R.shift y t) = R.shift (R.overlap x y) t := by
  simp only [Panel.overlap, R.post_shift, R.shift_sup]

private theorem equation_shift (x : R.T r (E+O)) (t : ℝ) :
    R.equation (R.shift x t) = R.shift (R.equation x) t :=
  R.post_shift ..

private theorem widen_shift (x : R.T r (E+O)) (z : R.T r' Z) (t : ℝ) :
    R.widen (R.shift x t) z = R.shift (R.widen x z) t := by
  simp only [Panel.widen, R.ten_shift_left, rebin_shift]

variable [B.Sound] [api : PairAPI] {j : ℝ}
include api

private theorem due_shift (hj : 0 < j) (x y : R.T r (E+O)) (t : ℝ) :
    B.due j (R.shift x t) (R.shift y t) = Real.exp (t/j) * B.due j x y := by
  simp only [due, overlap_shift, equation_shift, B.effects.cost_shift hj,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring

private theorem dial_eq (hj : 0 < j) (x : R.T r (E+O))
    (e : Row.Iso E E) (g : Row.Iso O O) (t : ℝ) :
    B.dial j x g t =
      B.due j x (R.rebin (e.sum g) (R.shift x (-t))) / Row.wt a.U O := by
  rw [dial, ← B.due_rebin hj (.refl E) e (.refl O) x]
  rw [R.rebin_twice_eq _ _ (e.sum g) _ (by rintro i (_|_) <;> rfl)]
  have : (Row.Iso.refl E).sum (.refl O) = .refl (E+O) := by
    funext i; apply Equiv.ext; rintro (_|_) <;> rfl
  rw [this, R.rebin_refl]

public theorem dial_private (hj : 0 < j) (x : R.T r (E+O))
    (e : Row.Iso E E) (p : Row.Iso O O) (fix : R.rebin (e.sum p) x = x)
    (g : Row.Iso O O) (t : ℝ) :
    B.dial j x (p.trans g) t = B.dial j x g t ∧
      B.dial j x (g.trans p) t = B.dial j x g t := by
  constructor
  · rw [B.dial_eq hj x (e.trans (.refl E)), ← rebin_trans_sum,
      rebin_shift (e.sum p), fix]
    rfl
  · rw [B.dial_eq hj x ((Row.Iso.refl E).trans e), ← rebin_trans_sum]
    conv => rhs; rw [dial, ← B.due_rebin hj e e p, fix]

public theorem dial_widen (hj : 0 < j) (x : R.T r (E+O))
    {z : R.T r' Z} (hz : B.Q j (L.o 1 Z) z = 1)
    (g : Row.Iso O O) (t : ℝ) :
    B.dial j (R.widen x z) (g.prod (.refl Z)) t = B.dial j x g t := by
  rw [B.dial_eq hj (R.widen x z) ((Row.Iso.refl E).prod (.refl Z)),
    ← widen_shift, ← R.widen_rebin, B.due_widen hj _ _ hz, Row.wt_mul,
    mul_div_mul_right _ _ (Row.wt_ne a.U Z)]
  rfl

public theorem dial_triangle (hj : 0 < j) (m : Row.Match a.U E O)
    {x : R.T r (E+O)} (hx : B.cost j x ≠ ⊤)
    (g h : Row.Iso O O) (t u : ℝ) (hu : 0 ≤ u) :
    B.dial j x (g.trans h) (t+u) ≤ B.dial j x g t + B.dial j x h u := by
  let step (f : Row.Iso O O) (s : ℝ) (y : R.T r (E+O)) :=
    R.rebin ((Row.Iso.refl E).sum f) (R.shift y (-s))
  have pre (f : Row.Iso O O) (s : ℝ) : B.cost j (step f s x) ≠ ⊤ := by
    unfold step
    rw [B.cost_rebin hj, B.effects.cost_shift hj]
    exact ENNReal.mul_ne_top hx ENNReal.ofReal_ne_top
  have comp : step (g.trans h) (t+u) x = step h u (step g t x) := by
    unfold step
    rw [← rebin_shift, R.shift_shift, neg_add, rebin_trans_sum]
    rfl
  rw [dial, dial, dial, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Row.wt_pos ..).le
  rw [add_comm (B.due _ _ _)]
  refine (B.due_triangle hj m hx (pre h u) (pre (g.trans h) (t+u))).trans (add_le_add le_rfl ?_)
  rw [comp]
  dsimp only [step]
  rw [B.due_rebin hj, B.due_shift hj]
  exact mul_le_of_le_one_left (B.due_nonneg hj m hx (pre g t))
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hj.le))

end Bilateral

namespace Bilateral

/-- Control certificate with arbitrary normalized auxiliary tensors.
`q` ranges over subadditive potentials invariant under private actions.
In use, g is a shear and h is another controlled gate. -/
@[expose] public def Coupon (B : Bilateral L R) (y : R.T s Y)
    (g h : Row.Iso (A*Y) (A*Y)) : Prop :=
  ∀ j : ℝ, 0 < j →
  ∃ (Z : Row I) (z : R.T 1 Z), B.Q j (L.o 1 Z) z = 1 ∧
    ∀ q : Row.Iso (A*Y*Z) (A*Y*Z) → ℝ → ℝ,
      (∀ (v w : Row.Iso (A*Y*Z) (A*Y*Z)) (t u : ℝ), 0 ≤ u → q (v.trans w) (t+u) ≤ q v t + q w u) →
      (∀ p : Row.Iso (Y*Z) (Y*Z), R.rebin p (R.ten y z) = R.ten y z →
        ∀ v t, q ((Row.privateAct A p).trans v) t = q v t ∧
          q (v.trans (Row.privateAct A p)) t = q v t) →
      ∀ t : ℝ, 0 ≤ t →
        q (h.prod (.refl Z)) (4*t) ≤
          2 * q (g.prod (.refl Z)) t + 2 * q (g.symm.prod (.refl Z)) t

variable {B : Bilateral L R} [B.Sound] [api : PairAPI]
include api

public theorem Coupon.dial {g h : Row.Iso (A*Y) (A*Y)} {y : R.T s Y}
    (c : B.Coupon y g h) (j : ℝ) (hj : 0 < j) (x : R.T r (E+V*A))
    (m : Row.Match a.U (E*Y) (V*(A*Y)))
    (hx : B.cost j (R.mulProbe x y) ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t) :
    B.dial j (R.mulProbe x y) (.prod (.refl V) h) (4*t) ≤
      2 * B.dial j (R.mulProbe x y) (.prod (.refl V) g) t +
      2 * B.dial j (R.mulProbe x y) (.prod (.refl V) g.symm) t := by
  obtain ⟨Z, z, hz, c⟩ := c j hj
  let X := R.widen (R.mulProbe x y) z
  have hX : B.cost j X ≠ ⊤ := by
    unfold X
    rw [B.cost_widen hj _ hz]
    exact ENNReal.mul_ne_top hx ENNReal.ofReal_ne_top
  let q (v : Row.Iso (A*Y*Z) (A*Y*Z)) := B.dial j X (Row.privateAct V v)
  have cancel (v : Row.Iso (A*Y) (A*Y)) (u : ℝ) :
      q (v.prod (.refl Z)) u = B.dial j (R.mulProbe x y) (.prod (.refl V) v) u := by
    unfold q X
    rw [Row.privateAct_prod, B.dial_widen hj _ hz]
  rw [← cancel, ← cancel, ← cancel]
  refine c q ?_ ?_ t ht
  · intro v w t u hu
    unfold q
    rw [← Row.privateAct_trans]
    exact B.dial_triangle hj (m.mul_right Z) hX _ _ t u hu
  · intro p hp v t
    unfold q
    rw [← Row.privateAct_trans, ← Row.privateAct_trans (p := v)]
    exact B.dial_private hj X (Row.privateAct E p) _ (R.widen_probe_fixed x y z p hp) _ t

/-! ## Limit to action calls -/

open Filter Topology

variable (join_good : ∀ {r : Rack D} {E O : Row I}, Row.Match a.U E O →
  ∀ {x y : R.T r (E+O)}, B.paint.Good x → B.paint.Good y → B.paint.Good (R.overlap x y))
include join_good

public theorem dial_slope {x : R.T r (E+O)} (m : Row.Match a.U E O)
    (hx : B.paint.Good x) (g : Row.Iso O O) (t : ℝ) :
    Tendsto (fun j => j * B.dial j x g t) atTop
      (𝓝 (B.paint.actionCall₀ x (.perm a g) t)) := by
  let e := (Row.Iso.refl E).sum g
  let y := R.rebin e (R.shift x (-t))
  have hy : B.paint.Good y :=
    B.effects.valid.stbGood.act (.perm a e)
      (B.effects.valid.stbGood.act (.token a _ (-t)) hx)
  have hz := join_good m hx hy
  have he := B.effects.valid.good_fst m hy
  have ea : B.paint.actionCall₀ x (.perm a g) t =
      (B.paint.total (R.overlap x y) - B.paint.total x -
        B.paint.total (R.equation y)) / Row.wt a.U O := by
    have eqn : R.equation y = R.equation (R.shift x (-t)) := by
      unfold y e
      rw [R.equation_rebin, R.rebin_refl]
    rw [eqn]
    unfold y e Paint.actionCall₀
    rw [← Change.perm_refl (a := a) (A := E), ← Change.perm_sum]
    rfl
  rw [ea]
  refine ((((B.effects.cost_limit hz).sub (B.effects.cost_limit hx)).sub
    (B.effects.cost_limit he)).div_const (Row.wt a.U O)).congr ?_
  intro j
  change (_ - j * ((B.cost j (R.equation y)).toReal - _)) / _ =
    j * (B.due j x y / _)
  unfold due
  rw [(m.add m).wt_add, (Row.Match.refl (U := a.U) E).wt_add, m.wt_add]
  ring

public theorem Coupon.call_le
    {W : WOps a D} [WCore W] (F : B.paint.Recovery W)
    {g h : Row.Iso (A*Y) (A*Y)} {y : R.T s Y} (c : B.Coupon y g h)
    (hy : B.paint.Gen y) (x : W r A) (t : ℝ) (ht : 0 ≤ t) :
    let z := W.ten x (F.rep y)
    HeckeWeil.AR.call z (W.perm h z) (4*t) ≤
      2 * HeckeWeil.AR.call z (W.perm g z) t + 2 * HeckeWeil.AR.call z (W.perm g.symm z) t := by
  let e (p : Row.Iso (A*Y) (A*Y)) (u : ℝ) : B.paint.Probe A :=
    ⟨s, Y, y, hy, .perm a p, u⟩
  have closed : IsClosed {f : B.paint.Probe A → ℝ |
      f (e h (4*t)) ≤ 2 * f (e g t) + 2 * f (e g.symm t)} :=
    isClosed_le (continuous_apply _) (by fun_prop)
  refine closure_minimal ?_ closed (F.approx x)
  rintro _ ⟨r₀,E,V,x₀,m,hx,rfl⟩
  have m' : Row.Match a.U (E*Y) (V*(A*Y)) :=
    (m.mul_right Y).trans (Row.prodAssoc V A Y).matches
  have hg : B.paint.Good (R.mulProbe x₀ y) :=
    B.effects.valid.stbGood.act (.perm a (Paint.spectIso E V A Y))
      (B.effects.valid.stbGood.ten hx (B.effects.valid.good_of_gen hy))
  have slope (p : Row.Iso (A*Y) (A*Y)) (u : ℝ) :
      Tendsto (fun j => j * B.dial j (R.mulProbe x₀ y) (.prod (.refl V) p) u)
        atTop (𝓝 (B.paint.profile₀ x₀ (e p u))) := by
    have lim := dial_slope join_good m' hg (.prod (.refl V) p) u
    rw [Change.perm_prod, Change.perm_refl] at lim
    exact lim
  refine le_of_tendsto_of_tendsto
    (slope h (4*t)) (((slope g t).const_mul 2).add ((slope g.symm t).const_mul 2)) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  refine (mul_le_mul_of_nonneg_left
    (c.dial j hj x₀ m' (B.effects.cost_ne_top hj hg) t ht) hj.le).trans (le_of_eq ?_)
  ring

end Bilateral

/-! ## Metric and spectator cancellation -/

public abbrev Row.sendL (Z : Row I) (p : Row.Iso (A*Y) (A*Y)) :
    Row.Iso (A*(Y*Z)) (A*(Y*Z)) :=
  (Row.prodAssoc A Y Z).symm.trans
    ((p.prod (.refl Z)).trans (Row.prodAssoc A Y Z))

public abbrev Row.sendR (Y : Row I) (p : Row.Iso (A*Z) (A*Z)) :
    Row.Iso (A*(Y*Z)) (A*(Y*Z)) :=
  let s := (Row.Iso.refl A).prod (Row.prodComm Y Z)
  s.trans ((Row.sendL Y p).trans s.symm)

namespace WOps

variable (W : WOps a D) [WCore W]

@[expose] public def hop (p : Row.Iso A A) (x : W r A) : ℝ :=
  dist x (W.perm p x)

private theorem perm_iso (p : Row.Iso A Y) (x y : W r A) :
    dist (W.perm p x) (W.perm p y) = dist x y :=
  WCore.dist_act ..

public theorem hop_congr (e : Row.Iso A Y) (p : Row.Iso A A) (q : Row.Iso Y Y)
    (comm : ∀ i j, e i (p i j) = q i (e i j)) (x : W r A) :
    W.hop q (W.perm e x) = W.hop p x := by
  have : p.trans e = e.trans q := funext fun i => Equiv.ext (comm i)
  rw [hop, ← W.perm_trans, ← this, W.perm_trans, W.perm_iso]
  rfl

public theorem hop_via (e : Rack.Iso r s) (p : Row.Iso A A) (x : W r A) :
    W.hop p (W.via e x) = W.hop p x := by
  rw [hop, ← W.via_perm, WCore.dist_via]
  rfl

public theorem hop_sendL (x : W r A) (y : W s Y) (z : W r' Z)
    (p : Row.Iso (A*Y) (A*Y)) :
    W.hop (Row.sendL Z p) (W.ten x (W.ten y z)) = W.hop p (W.ten x y) := by
  rw [← WAlgebra.ten_assoc, W.hop_via,
    W.hop_congr (Row.prodAssoc A Y Z) (p.prod (.refl Z)) (Row.sendL Z p) (fun _ _ => rfl),
    hop, ← W.ten_perm_fst, WCore.dist_ten_right]
  rfl

public theorem hop_sendR (x : W r A) (y : W s Y) (z : W r' Z)
    (p : Row.Iso (A*Z) (A*Z)) :
    W.hop (Row.sendR Y p) (W.ten x (W.ten y z)) = W.hop p (W.ten x z) := by
  rw [← WCore.swap_ten z y, swap, W.ten_via_snd, W.ten_perm_snd,
    W.hop_via, W.hop_congr ((Row.Iso.refl A).prod (Row.prodComm Z Y))
    (Row.sendL Y p) (Row.sendR Y p) (fun _ _ => rfl), W.hop_sendL]

open HeckeWeil.AR

private theorem perm_call (p : Row.Iso A Y) (x y : W r A) (t : ℝ) :
    call (W.perm p x) (W.perm p y) t = call x y t := by
  rw [call, gap, ← W.perm_shift, ← W.perm_inf, perm, WCore.len_act,
    WCore.len_act _ (y ⊓ shift x t), add_sub_add_right_eq_sub]
  rfl

private theorem call_inv (p : Row.Iso A A) (x : W r A) (t : ℝ) :
    call x (W.perm p.symm x) t = call (W.perm p x) x t := by
  rw [← W.perm_call p, W.perm_symm]

end WOps

open HeckeWeil.AR MeasureTheory Set

private theorem dist_call_mono {X : Type 1} [BT X] (x y z : X)
    (h : ∀ t : ℝ, 0 ≤ t →
      call x z (4*t) + call z x (4*t) ≤ 4 * (call x y t + call y x t)) :
    dist x z ≤ 4 * dist x y := by
  let f (w : X) (t : ℝ) := call x w t + call w x t
  have eqn (w : X) : 2 * (∫ t in Ioi 0, f w t) = dist x w ^ 2 :=
    (area_exact_iff (bt_tight x)).mpr (bt_tight w)
  have i (w : X) : IntegrableOn (f w) (Ioi 0) :=
    (integrableCall ..).add (integrableCall ..)
  have h4 : (0:ℝ) < 4 := by norm_num
  have I : (∫ t in Ioi 0, f z (4*t)) ≤ ∫ t in Ioi 0, 4 * f y t := by
    apply setIntegral_mono_on _ ((i y).const_mul _) measurableSet_Ioi
    · exact fun t ht => h t (le_of_lt ht)
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ h4, mul_zero]
    exact i z
  rw [integral_comp_mul_left_Ioi _ _ h4, mul_zero, smul_eq_mul, integral_const_mul] at I
  apply le_of_sq_le_sq _ (mul_nonneg h4.le dist_nonneg)
  rw [mul_pow, ← eqn, ← eqn]
  linarith only [I]

namespace Bilateral

variable {B : Bilateral L R} [B.Sound] [api : PairAPI] {W : WOps a D} [WCore W]
include api

variable (join_good : ∀ {r : Rack D} {E O : Row I}, Row.Match a.U E O →
  ∀ {x y : R.T r (E+O)}, B.paint.Good x → B.paint.Good y → B.paint.Good (R.overlap x y))
include join_good

public theorem Coupon.hop_le (F : B.paint.Recovery W)
    {g h : Row.Iso (A*Y) (A*Y)} {y : R.T s Y}
    (c : B.Coupon y g h) (ci : B.Coupon y g h.symm) (hy : B.paint.Gen y) (x : W r A) :
    W.hop h (W.ten x (F.rep y)) ≤ 4 * W.hop g (W.ten x (F.rep y)) := by
  apply dist_call_mono
  intro t ht
  have b := c.call_le join_good F hy x t ht
  have bi := ci.call_le join_good F hy x t ht
  dsimp only at b bi
  rw [W.call_inv] at b
  rw [W.call_inv, W.call_inv] at bi
  linarith only [b, bi]

/-- Two generator targets with a common-word certificate. -/
public theorem control_hop (F : B.paint.Recovery W)
    {y : R.T s Y} {z : R.T r' Z}
    (hy : B.paint.Gen y) (hz : B.paint.Gen z)
    (g : Row.Iso (A*Y) (A*Y)) (h : Row.Iso (A*Z) (A*Z))
    (c : B.Coupon (R.ten y z) (Row.sendL Z g) (Row.sendR Y h))
    (ci : B.Coupon (R.ten y z) (Row.sendL Z g) (Row.sendR Y h.symm))
    (x : W r A) :
    W.hop h (W.ten x (F.rep z)) ≤ 4 * W.hop g (W.ten x (F.rep y)) := by
  have : (Row.sendR Y h).symm = Row.sendR Y h.symm := by
    funext i; exact Equiv.ext fun _ => rfl
  rw [← this] at ci
  have H := c.hop_le join_good F ci (B.effects.valid.stbGen.ten hy hz) x
  rw [F.rep_ten hy hz, W.hop_sendR, W.hop_sendL] at H
  exact H

end Bilateral
end
end OAI.NumberTheory.BSD.C02
