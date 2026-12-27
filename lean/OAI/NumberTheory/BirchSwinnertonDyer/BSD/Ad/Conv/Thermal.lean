module
public import OAI.NumberTheory.BirchSwinnertonDyer.ABasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Switch

/-!
# Binary score ignition for finite thermal prices

Apply the dyadic lemma to a tensor pair with bounded local scores.
Folding averages scores across two copies within each member.
For the joint folding bound we use a 2×2 swap and the quasiconvex
midpoint property of prices under local log-scaling; the latter too
follows from tensor powers and a two-way split.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
open H Flat Set
open scoped Classical

variable {E : Type} [PseudoMetricSpace E] {l : ℝ}

def scale (l t : ℝ) : ℂ := Real.exp (t/l)

private lemma norm_scale (t) : ‖scale l t‖ = Real.exp (t/l) :=
  (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.exp_pos _).le)

private lemma scale_add (s t) : scale l (s+t) = scale l s * scale l t := by
  simp [scale, add_div, Real.exp_add]

/-- Score action on a tensor. -/
def hot (l : ℝ) (x : Ten E ℂ) (a : x.I → ℝ) :=
  x.toBox.tensor (fun i => scale l (a i) * x.val i)

def gain (P : Price E l) (x : Ten E ℂ) (a : x.I → ℝ) :=
  P.real (hot l x a) - P.real x

variable (P : Price E l) {p : E} {x y : Ten E ℂ}

omit [PseudoMetricSpace E] in
private lemma nz (hx : x.NZ) (a) : (hot l x a).NZ := by
  obtain ⟨i, hi⟩ := (x.nz_iff).mp hx
  refine (Ten.nz_iff _).mpr ⟨i, mul_ne_zero ?_ hi⟩
  simp [scale]

private lemma gain_zero (x : Ten E ℂ) : gain P x (fun _ => 0) = 0 := by
  have : hot l x (fun _ => 0) = x := by
    change _ = x.toBox.tensor x.val
    unfold hot
    congr 1
    funext i
    simp [scale]
  rw [gain, this, sub_self]

private lemma gain_add (hx : x.NZ) (a : x.I → ℝ) (r : ℝ) :
    gain P x (fun i => a i + r) = gain P x a + r := by
  have step : P.real (hot l x (fun i => a i + r)) = r + P.real (hot l x a) := by
    rw [← WithBot.coe_inj, WithBot.coe_add, P.coe_real (nz hx _), P.coe_real (nz hx _)]
    have e : hot l x (fun i => a i + r) = scale l r • hot l x a := by
      change _ = x.toBox.tensor (fun i => scale l r * (scale l (a i) * x.val i))
      unfold hot
      congr 1
      funext i
      rw [scale_add]
      ring
    rw [e, P.apply_smul]
    rw [norm_scale, fee_exp, mul_div_cancel₀ _ P.pos.ne']
  rw [gain, gain, step]
  ring

private lemma gain_mul (hx : x.NZ) (hy : y.NZ) (a : x.I → ℝ) (b : y.I → ℝ) :
    gain P (x*y) (fun i => a i.1 + b i.2) = gain P x a + gain P y b := by
  have e : hot l (x*y) (fun i => a i.1 + b i.2) = hot l x a * hot l y b := by
    unfold hot
    change _ = (x*y).toBox.tensor (fun i =>
      (scale l (a i.1) * x.val i.1) * (scale l (b i.2) * y.val i.2))
    congr 1
    funext i
    rw [scale_add, Ten.mul_val]
    ring
  unfold gain
  rw [e, P.real_mul (nz hx _) (nz hy _), P.real_mul hx hy]
  ring

private lemma local_action {b : Box E} (u : b.I → ℂ) {c : b.I → ℂ}
    (hc : b.fmt.Local p c) (h : ∀ i, ‖c i‖ ≤ 1) :
    P (b.tensor (fun i => c i * u i)) ≤ P (b.tensor u) := by
  let k : Ker b b ℂ :=
    ⟨fun i j => c i * (Ker.id b ℂ).val i j,
      (hc.sep.comp Prod.fst Format.morph_fst).mul (Ker.id b ℂ).sep⟩
  have m : k.matrix = Matrix.diagonal c := by
    ext i j
    change c j * (Ker.id b ℂ).matrix i j = _
    simp [Matrix.one_apply, Matrix.diagonal_apply]
    split <;> simp_all
  let := Fintype.ofFinite b.I
  have : (fun i => c i * u i) = k.act u := by
    rw [← k.mulVec_matrix, m]
    funext i
    rw [Matrix.mulVec_diagonal]
  rw [this]
  exact P.act_le _ (by rwa [m, Matrix.opNorm_diagonal_le _ zero_le_one]) _

private lemma mono (hx : x.NZ) {a b : x.I → ℝ} (ha : x.fmt.Local p a)
    (hb : x.fmt.Local p b) (h : ∀ i, a i ≤ b i) :
    gain P x a ≤ gain P x b := by
  unfold gain
  refine sub_le_sub ?_ le_rfl
  rw [← WithBot.coe_le_coe, P.coe_real (nz hx _), P.coe_real (nz hx _)]
  have e : hot l x a = x.toBox.tensor
      (fun i => scale l (a i-b i) * (scale l (b i) * x.val i)) := by
    unfold hot
    congr 1; funext i
    rw [← mul_assoc, ← scale_add, sub_add_cancel]
  rw [e]
  refine local_action P (p := p) _ ?_ fun i => ?_
  · intro i j hij
    simp only [ha hij, hb hij]
  · rw [norm_scale, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i)) P.pos.le

private def Soft (P : Price E l) (p : E) (s : Finset E) (C : ℝ) :=
  ∀ (x : Ten E ℂ), x.NZ → x.On s →
    ∀ (a b d : x.I → ℝ), x.fmt.Local p a → x.fmt.Local p b → x.fmt.Local p d →
      (∀ i, d i ≤ max (a i) (b i)) →
      gain P x d ≤ max (gain P x a) (gain P x b) + C

private lemma soft (p : E) (s : Finset E) : ∃ C, 0 < C ∧ Soft P p s C := by
  obtain ⟨C, h⟩ := P.add_bound s
  refine ⟨max C 1, by positivity, fun x hx hs a b d ha hb hd hm => ?_⟩
  let e i := max (a i) (b i)
  have he : x.fmt.Local p e := fun _ _ hij => congrArg₂ _ (ha hij) (hb hij)
  refine (mono P hx hd he hm).trans ?_
  unfold gain
  rw [max_sub_sub_right, sub_add_eq_add_sub, sub_le_sub_iff_right,
    ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_max,
    P.coe_real (nz hx _), P.coe_real (nz hx _), P.coe_real (nz hx _)]
  let u i := (if b i ≤ a i then 1 else 0) * (hot l x a).val i
  let v i := (if b i ≤ a i then 0 else 1) * (hot l x b).val i
  have ee : hot l x e = x.toBox.tensor (u+v) := by
    change _ = x.toBox.tensor (fun i =>
      (if b i ≤ a i then 1 else 0)*(scale l (a i) * x.val i) +
      (if b i ≤ a i then 0 else 1)*(scale l (b i) * x.val i))
    unfold hot e
    congr 1; funext i
    rcases le_or_gt (b i) (a i) with g|g
    · simp [g]
    · simp [g.le, g.not_ge]
  rw [ee]
  refine (h _ hs u v).trans (add_le_add (max_le_max ?_ ?_)
    (WithBot.coe_le_coe.mpr (le_max_left ..)))
  · refine local_action P (p:=p) (hot l x a).val ?_ ?_
    · intro i j hij
      simp only [ha hij, hb hij]
    · intro i; split <;> simp
  · refine local_action P (p:=p) (hot l x b).val ?_ ?_
    · intro i j hij
      simp only [ha hij, hb hij]
    · intro i; split <;> simp

variable {s : Finset E}

private lemma middle (hx : x.NZ) (hs : x.On s)
    (a b d : x.I → ℝ) (ha : x.fmt.Local p a)
    (hb : x.fmt.Local p b) (hd : x.fmt.Local p d)
    (h : ∀ i, 2*d i ≤ a i+b i) :
    gain P x d ≤ max (gain P x a) (gain P x b) := by
  obtain ⟨C, _, hc⟩ := soft P p s
  suffices aux : ∀ n : ℕ, gain P x d - max (gain P x a) (gain P x b) ≤
      (1/2)^n*C by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).mul_const C
    simpa using ge_of_tendsto' lim aux
  intro n
  induction n generalizing x with
  | zero =>
    have k := hc x hx hs a b d ha hb hd (fun i => by grind)
    simpa [sub_le_iff_le_add', add_comm] using k
  | succ n ih =>
    have loc (f : x.I → ℝ) (hf : x.fmt.Local p f) :
        (x*x).fmt.Local p (fun i => f i.1 + f i.2) :=
      fun _ _ g => congrArg₂ _ (hf g.1) (hf g.2)
    have k := ih (hx.mul hx) (hs.prod hs) _ _ _ (loc a ha) (loc b hb) (loc d hd)
      (fun i => by linarith only [h i.1, h i.2])
    rw [gain_mul P hx hx, gain_mul P hx hx, gain_mul P hx hx] at k
    rw [pow_succ]
    grind

private lemma via_iso {x y : Ten E ℂ} (e : Ten.Iso x y)
    (a : x.I → ℝ) (b : y.I → ℝ) (h : ∀ i, b (e i) = a i) :
    gain P x a = gain P y b := by
  have e' : hot l x a |>.Iso (hot l y b) :=
    ⟨e.toIso, fun i => congrArg₂ (·*·) (congrArg (scale l) (h i)) (e.val_eq i)⟩
  unfold gain
  rw [P.real_iso e', P.real_iso e]

private def exchange (x y : Ten E ℂ) :
    Ten.Iso ((x*x)*(y*y)) ((x*y)*(x*y)) where
  toFun i := ((i.1.1, i.2.1), (i.1.2, i.2.2))
  invFun i := ((i.1.1, i.2.1), (i.1.2, i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  agrees_iff := and_and_and_comm
  val_eq _ := mul_mul_mul_comm ..

structure Branch (p : E) (s : Finset E) where
  t : Ten E ℂ
  bit : t.I → ℝ
  loc : t.fmt.Local p bit
  unit : ∀ i, bit i ∈ Icc 0 1
  nz : t.NZ
  on_s : t.On s

namespace Branch

variable (X Y : Branch p s)

private def alone (u : ℝ) := gain P X.t (fun i => u * X.bit i)

private def pair (u : ℝ) :=
  gain P (X.t * Y.t) (fun i => u * (X.bit i.1 * Y.bit i.2))

private def fold : Branch p s where
  t := X.t*X.t
  bit i := (X.bit i.1 + X.bit i.2)/2
  loc := fun _ _ h => by simp only [X.loc h.1, X.loc h.2]
  unit i := by
    constructor
    · linarith only [(X.unit i.1).1, (X.unit i.2).1]
    · linarith only [(X.unit i.1).2, (X.unit i.2).2]
  nz := X.nz.mul X.nz
  on_s := X.on_s.prod X.on_s

private lemma alone_fold (u : ℝ) :
    X.fold.alone P (2*u) = 2 * X.alone P u := by
  unfold alone
  rw [two_mul (gain ..), ← gain_mul P X.nz X.nz]
  change gain P (X.t * X.t) (fun i => 2*u*((X.bit i.1+X.bit i.2)/2)) = _
  congr 1
  funext; ring

private lemma alone_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ X.alone P u := by
  rw [← gain_zero P X.t]
  exact mono P X.nz (p := p) (fun _ _ _ => rfl)
    (fun _ _ h => congrArg _ (X.loc h))
    (fun i => mul_nonneg hu.le (X.unit i).1)

private lemma pair_fold (u : ℝ) :
    X.fold.pair P Y.fold (2*u) ≤ 2 * X.pair P Y u := by
  let a (i : ((X.t*X.t)*(Y.t*Y.t)).I) :=
    u*(X.bit i.1.1 * Y.bit i.2.1) + u*(X.bit i.1.2 * Y.bit i.2.2)
  let b (i : ((X.t*X.t)*(Y.t*Y.t)).I) := a (i.1, i.2.swap)
  have ha : gain P ((X.t*X.t)*(Y.t*Y.t)) a = 2 * X.pair P Y u := by
    unfold pair
    rw [two_mul, ← gain_mul P (X.nz.mul Y.nz) (X.nz.mul Y.nz)]
    exact via_iso P (exchange X.t Y.t) _ _ fun _ => rfl
  have hb : gain P ((X.t*X.t)*(Y.t*Y.t)) b = 2 * X.pair P Y u :=
    (via_iso P ((Ten.Iso.refl _).mul (.mulComm Y.t Y.t)) b a (fun _ => rfl)).trans ha
  change gain P ((X.t*X.t)*(Y.t*Y.t)) (fun i => 2*u*
    (((X.bit i.1.1+X.bit i.1.2)/2) * ((Y.bit i.2.1+Y.bit i.2.2)/2))) ≤ _
  refine le_trans (middle P (p:=p) ((X.nz.mul X.nz).mul (Y.nz.mul Y.nz))
    ((X.on_s.prod X.on_s).prod (Y.on_s.prod Y.on_s)) a b _ ?_ ?_ ?_ ?_)
    (max_le ha.le hb.le)
  · intro _ _ h; simp only [a, X.loc h.1.1, X.loc h.1.2, Y.loc h.2.1, Y.loc h.2.2]
  · intro _ _ h
    simp only [b, a, Prod.fst_swap, Prod.snd_swap,
      X.loc h.1.1, X.loc h.1.2, Y.loc h.2.1, Y.loc h.2.2]
  · intro _ _ h
    simp only [X.loc h.1.1, X.loc h.1.2, Y.loc h.2.1, Y.loc h.2.2]
  · intro i
    simp only [a, b, Prod.fst_swap, Prod.snd_swap]
    exact le_of_eq (by ring)

private lemma gain_const (hx : x.NZ) (r : ℝ) : gain P x (fun _ => r) = r := by
  simpa [gain_zero] using gain_add P hx (fun _ => 0) r

private lemma coarse {C : ℝ} (hc : Soft P p s C) (hC : 0 < C)
    (δ t a b : ℝ) (hd : 0 < δ) (ht : 0 < t)
    (ha : δ*a + 2*C < X.alone P δ)
    (hb : δ*b + 2*C < Y.alone P δ) :
    t*(a⁺*b⁺) ≤ X.pair P Y t + 2*δ + 2*C := by
  let z := X.t*Y.t
  have hz : z.NZ := X.nz.mul Y.nz
  have hs : z.On s := X.on_s.prod Y.on_s
  let u (i : z.I) := δ*a+δ*Y.bit i.2
  let v (i : z.I) := δ*X.bit i.1+δ*b
  let w (i : z.I) := t*(X.bit i.1*Y.bit i.2) + (2*δ-t*(a⁺*b⁺))
  let d (i : z.I) := δ*X.bit i.1+δ*Y.bit i.2
  have lu : z.fmt.Local p u := fun _ _ h => by simp only [u, Y.loc h.2]
  have lv : z.fmt.Local p v := fun _ _ h => by simp only [v, X.loc h.1]
  have lm : z.fmt.Local p (fun i => max (u i) (v i)) :=
    fun _ _ h => congrArg₂ _ (lu h) (lv h)
  have lw : z.fmt.Local p w := fun _ _ h => by simp only [w, X.loc h.1, Y.loc h.2]
  have ld : z.fmt.Local p d := fun _ _ h => by simp only [d, X.loc h.1, Y.loc h.2]
  have split (i : z.I) : d i ≤ max (max (u i) (v i)) (w i) := by
    rcases le_total (X.bit i.1) a with h|h
    · exact le_max_of_le_left (le_max_of_le_left (add_le_add
        (mul_le_mul_of_nonneg_left h hd.le) le_rfl))
    rcases le_total (Y.bit i.2) b with g|g
    · exact le_max_of_le_left (le_max_of_le_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left g hd.le)))
    apply le_max_of_le_right
    have k : a⁺*b⁺ ≤ X.bit i.1*Y.bit i.2 :=
      mul_le_mul (max_le h (X.unit _).1) (max_le g (Y.unit _).1)
        (posPart_nonneg _) (X.unit _).1
    dsimp [d, w]
    linarith only [mul_le_mul_of_nonneg_left (X.unit i.1).2 hd.le,
      mul_le_mul_of_nonneg_left (Y.unit i.2).2 hd.le, mul_le_mul_of_nonneg_left k ht.le]
  have ed : gain P z d = X.alone P δ + Y.alone P δ :=
    gain_mul P X.nz Y.nz (fun i => δ*X.bit i) (fun j => δ*Y.bit j)
  have eu : gain P z u = δ*a + Y.alone P δ := by
    unfold z u alone
    rw [gain_mul P X.nz Y.nz (fun _ => δ*a) (fun j => δ*Y.bit j), gain_const P X.nz]
  have ev : gain P z v = X.alone P δ + δ*b := by
    unfold z v alone
    rw [gain_mul P X.nz Y.nz (fun i => δ*X.bit i) (fun _ => δ*b), gain_const P Y.nz]
  have ew : gain P z w = X.pair P Y t + (2*δ-t*(a⁺*b⁺)) :=
    gain_add P hz (fun i => t*(X.bit i.1*Y.bit i.2)) _
  have j := hc z hz hs _ _ _ lm lw ld split
  rw [ed, ew] at j
  have k := hc z hz hs _ _ _ lu lv lm (fun _ => le_rfl)
  rw [eu, ev] at k
  rw [← sub_le_iff_le_add, le_max_iff] at j k
  rcases j with j|j
  · rcases k with k|k
    · linarith only [ha, j, k]
    · linarith only [hb, j, k]
  linarith only [j, X.alone_nonneg P hd, Y.alone_nonneg P hd, hC]

private lemma hot_ignites : Ignition 2 (X.alone P) (Y.alone P) (X.pair P Y) := by
  obtain ⟨C, hC, hc⟩ := soft P p s
  exact ignition_of_dyadic (S := Branch p s × Branch p s)
    (F := fun z => z.1.alone P) (G := fun z => z.2.alone P)
    (H := fun z => z.1.pair P z.2)
    (fun z => ⟨(z.1.fold, z.2.fold), fun t =>
      ⟨z.1.alone_fold P t, z.2.alone_fold P t, z.1.pair_fold P z.2 t⟩⟩)
    (fun z _ h => ⟨z.1.alone_nonneg P h, z.2.alone_nonneg P h⟩)
    (2*C) (by positivity) (fun z => z.1.coarse P z.2 hc hC) (X, Y)

end Branch

lemma thermal (hx : x.NZ) (hy : y.NZ) (a : x.I → ℝ) (b : y.I → ℝ)
    (ha : x.fmt.Local p a) (hb : y.fmt.Local p b)
    (ua : ∀ i, a i ∈ Icc 0 1) (ub : ∀ i, b i ∈ Icc 0 1) :
    Ignition 2
      (fun t => gain P x (fun i => t*a i))
      (fun t => gain P y (fun i => t*b i))
      (fun t => gain P (x*y) (fun i => t*(a i.1*b i.2))) :=
  Branch.hot_ignites P (p:=p) (s:=x.support ∪ y.support)
    ⟨x, a, ha, ua, hx, x.on_support.mono Finset.subset_union_left⟩
    ⟨y, b, hb, ub, hy, y.on_support.mono Finset.subset_union_right⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
