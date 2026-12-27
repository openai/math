module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Forecast

/-!
# Prefix estimate by doubling

We interpolate on [d,2d), then [2d,4d), etc., with just
one scratch pole (of size 3d for the first step). Here
`doubling` records an abstract sufficient condition on
sections at the measured sizes. Size also counts total
height of other poles: stop when d dominates that.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Atlantic

open Depth Depth.RCat Filter Topology
open Wide Laurent

variable {V : Type} {o : V} {h : V → ℝ}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {P : Pack C} [T.Packs P]
variable {A B : Atlantic o h T P} {a b : Pole V} {R : C}

namespace Rule
open RankCat G
variable (r : Rule A B) (p : V) (y : ℤ)

/-- Prefix rank of the rule on a section object. -/
def blur (ha : A.wide.High a) :=
  Point.rate y (localAt p (r.put ha))

/-- Interpolate [k,l) having enlarged away poles a→b. The
interpolant uses only a; what remains may use b. -/
private lemma advance (ab : a ≤ b) {k l : ℝ} (e : k ≤ l)
    (ha : A.wide.High (anchor a p l))
    (hb : A.wide.High (anchor b p k))
    (x : R ⟶ A.wide.E (anchor b p k)) :
    Point.rate y (localAt p (pre x (r.put hb))) ≤
      min (rk (x ≫ A.wide.read p l hb (anchor.depth ..).le))
        (r.blur p y (ha.mono (anchor.anti e))) +
      r.blur p y (ha.mono (anchor.mono ab le_rfl)) := by
  have h₁ := ha.mono (anchor.anti e)
  have h₂ := ha.mono (anchor.mono ab le_rfl)
  let s := A.frame.lift ha (anchor.bump a p e)
    (anchor.depth a p k) (anchor.depth a p l).le
  let u := (x ≫ A.wide.read p l hb (anchor.depth ..).le) ≫ s.section_
  let z := u ≫ A.wide.inc h₁ (anchor.mono ab le_rfl)
  obtain ⟨v, hv⟩ := (A.wide.anchor_ses e h₂).kernel (x-z) (by
    rw [Preadditive.sub_comp, sub_eq_zero]
    unfold z u
    rw [Category.assoc, A.wide.inc_read, Category.assoc _ s.section_, s.id,Category.comp_id])
  conv_lhs =>
    rw [eq_add_of_sub_eq' hv.symm]
  unfold z
  rw [pre_add, map_add, pre_inc,pre_inc,localAt_pre,localAt_pre]
  refine (Point.rate_add ..).trans (add_le_add
    (le_min ?_ (Point.rate_pre ..)) (Point.rate_pre ..))
  exact (Point.rate_le ..).trans ((Point.total_pre_rk ..).trans (rk_comp_le_left ..))

/-- Consecutive ranks. -/
private lemma step (ab : a ≤ b) {k l : ℝ} (e : k ≤ l)
    (ha : A.wide.High (anchor a p l))
    (hb : A.wide.High (anchor b p k)) :
    r.blur p y hb ≤ r.blur p y (ha.mono (anchor.anti e)) +
      r.blur p y (ha.mono (anchor.mono ab le_rfl)) := by
  have h := r.advance p y ab e ha hb (𝟙 _)
  rw [pre_id] at h
  exact h.trans (add_le_add (min_le_right ..) le_rfl)

/-- First interpolation. -/
private lemma prefix_step {l : ℤ}
    (ha : A.wide.High a) (x : R ⟶ A.wide.E a)
    (ab : a ≤ b) (hb : A.wide.High (anchor b p l)) :
    Point.rate y (localAt p (pre x (r.put ha))) ≤
      Point.rate l (localAt p (plant A ha x)) + r.blur p y hb := by
  let k : ℤ := min l ⌊-a p⌋
  have e : (k : ℝ) ≤ l := Int.cast_le.mpr (min_le_left ..)
  have ak : a ≤ anchor b p k := anchor.le ab (Int.le_floor.mp (min_le_right ..))
  have h := r.advance p y le_rfl e hb (ha.mono ak) (x ≫ A.wide.inc ha ak)
  rw [pre_inc, ← A.rate_plant, plant_inc] at h
  exact h.trans (add_le_add (min_le_left ..) le_rfl)

variable (q : V)

omit [RankCat C] [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] [T.Packs P] in
lemma wide_triple (ne : p ≠ q) {d : ℝ} (hd : A.wide.ceil ≤ d) :
    A.wide.High (anchor (Finsupp.single q (3*d)) p (2*d)) := by
  unfold Data.High anchor
  rw [deg_update, deg_single, Finsupp.single_eq_of_ne ne]
  linarith

/-- Prefix estimate from control on pieces at the current scale. -/
lemma doubling (ne : p ≠ q) {D : ℤ} (pos : (1:ℝ) ≤ D)
    (ceil : A.wide.ceil ≤ D) {E : ℝ}
    (piece : ∀ (k : ℕ) (z : Pole V), height h z ≤ 2^k * D →
      ∀ ha : A.wide.High (anchor (Finsupp.single q (3 * (2^k * (D:ℝ))) + z) p (2^k * D)),
        r.blur p y ha ≤ Real.exp (E - (k+1))) (ha : A.wide.High a)
    (x : R ⟶ A.wide.E a) :
    Point.rate y (localAt p (pre x (r.put ha))) ≤
      Point.rate D (localAt p (plant A ha x)) + Real.exp E := by
  let z := a ⊔ 0
  let d (k : ℕ) := (2:ℝ)^k * D
  let s k := Finsupp.single q (3 * d k)
  obtain ⟨n,hz⟩ := pow_unbounded_of_one_lt (height h z) (by norm_num : (1:ℝ) < 2)
  let b := s n + z
  have dd : Monotone d := fun k l h => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) (by linarith)
  have dz : d 0 = D := by simp [d]
  have big k := dz.ge.trans (dd (Nat.zero_le k))
  have nn k : 0 ≤ d k := by linarith [big k]
  have sb k (e : k ≤ n) : s k ≤ b :=
    le_trans (Finsupp.single_le_single.mpr
      (mul_le_mul_of_nonneg_left (dd e) (by norm_num)))
      (le_add_of_nonneg_right (show 0 ≤ z from le_sup_right))
  have tower k : A.wide.High (anchor (s k) p (d (k+1))) := by
    rw [show d (k+1) = 2*d k by simp [d,pow_succ']; ring]
    exact wide_triple p q ne (ceil.trans (big k))
  have high k : A.wide.High (anchor (s k) p (d k)) :=
    (tower k).mono (anchor.anti (dd (Nat.le_succ k)))
  have recurs (k) (e : k ≤ n) (hb : A.wide.High (anchor b p (d k))) :
      r.blur p y hb ≤ Real.exp (E - k) := by
    induction e using Nat.decreasingInduction with
    | self =>
      exact (piece n z (hz.le.trans (le_mul_of_one_le_right (by positivity) pos)) hb).trans
        (Real.exp_le_exp.mpr (by linarith))
    | of_succ k kn ih =>
      refine (r.step p y (sb k kn.le) (dd (Nat.le_succ k)) (tower k) hb).trans ?_
      have wk := piece k 0 (by rw [height_zero]; exact nn k)
      rw [add_zero] at wk
      refine (add_le_add (wk (high k)) (ih _)).trans ?_
      rw [Nat.cast_succ,sub_add_eq_sub_sub, ← mul_two, Real.exp_sub]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _))
  have ab : a ≤ b := le_trans (show a ≤ z from le_sup_left)
    (le_add_of_nonneg_left (Finsupp.single_nonneg.mpr
      (mul_nonneg (by norm_num) (nn n))))
  have hb : A.wide.High (anchor b p D) := by
    rw [← dz]
    exact (high 0).mono (anchor.mono (sb 0 (Nat.zero_le n)) le_rfl)
  refine (r.prefix_step p y ha x ab hb).trans (add_le_add le_rfl ?_)
  have h := recurs 0 (Nat.zero_le _)
  rw [dz,Nat.cast_zero,sub_zero] at h
  exact h hb

end Rule
end BSD.P4.Atlantic

namespace BSD.P4.Ribbon.Speed

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth RCat Atlantic G Rays Log Filter Topology

variable {C : Context} {I : Type} {u v m : I → ℝ} {X : I → Ribbon}
  {hx : Speed C u v X} {c : ℝ} {F : hx.Rules}
  {p : I → Place ℚ} {y : I → ℤ} {N : I → ℕ}

lemma scratch (u : I → ℝ) (p : I → Place ℚ) :
    ∃ q : I → Place ℚ, Moderate u (fun i => (q i).sizeR) ∧ ∀ i, p i ≠ q i := by
  classical
  obtain ⟨s,t,n⟩ := exists_pair_ne (Place ℚ)
  refine ⟨fun i => if p i = s then t else s,
    ((Moderate.const u t.sizeR).ite (fun i => p i = s)
      (Moderate.const u s.sizeR)).congr (fun i => by dsimp only; split <;> rfl),
    fun i => ?_⟩
  dsimp only
  split
  · exact ‹p i = s› ▸ n
  · assumption

namespace Forecast

private lemma blur (h : hx.Forecast m c F) (mm : Moderate u m)
    (mn : Moderate u (fun i => N i))
    {a : I → Pole (Place ℚ)} (ma : SmallPole Place.sizeR u a)
    (ha : hx.High a)
    (gap : ∀ i, y i + (|m i| + rate (v i) c * (1 + |(N i : ℝ)|)) ≤ -(a i (p i))) :
    Relief u (fun i => N i) (fun i => (F i).blur (p i) (y i) (ha i)) := by
  obtain ⟨H,d⟩ := h.exact_fee mm mn ma ha
  refine d.error.of_le fun i => ?_
  unfold Rule.blur
  rw [dist_comm,dist_eq_norm_sub,← total_localAt (p i),map_sub]
  have b := (hx.valid i).atl.zero_plant (p i) (d.high i) (m:=y i) ?_ (H i)
  · refine le_trans ?_ (Point.rate_le _ (y i))
    rw [← add_zero (Point.rate _ (_ - _)), ← b]
    refine le_trans ?_ (Point.rate_add ..)
    rw [sub_add_cancel]
  · rw [Finsupp.add_apply,le_neg,← le_sub_iff_add_le']
    exact tariff_le.trans (by linarith [gap i])

private lemma radius (hx : Speed C u v X) (c : ℝ)
    (mm : Moderate u m) (mn : Moderate u (fun i => N i))
    (my : Moderate u (fun i => y i)) :
    ∃ D : I → ℤ, Moderate u (fun i => D i) ∧ (∀ i, (1:ℝ) ≤ D i) ∧
      (∀ i, (hx.valid i).atl.wide.ceil ≤ D i) ∧
      ∀ i (k : ℕ), (y i : ℝ) + (|m i| + rate (v i) c *
        (1 + |((N i + 2 * 2^k : ℕ) : ℝ)|)) ≤ 2^k * D i := by
  have mc : Moderate u (fun i => (hx.valid i).atl.wide.ceil) :=
    hx.basic_ceil.moderate.mono hx.poly
  let r i := |(y i : ℝ)| + |m i| + rate (v i) c * (3 + N i)
  have mr : Moderate u r := (my.abs.add mm.abs).add
    (((rate_expLin v c).moderate.mono hx.poly).mul ((Moderate.const u 3).add mn))
  refine ⟨_,(((Moderate.const u 1).max mc).max mr).ceil,
    fun _ => ((le_max_left ..).trans (le_max_left ..)).trans (Int.le_ceil _),
    fun _ => ((le_max_right ..).trans (le_max_left ..)).trans (Int.le_ceil _),
    fun i k => ?_⟩

  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_max_right ..).trans (Int.le_ceil _)) (by positivity))
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  unfold r
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _), mul_add (2^k), ← add_assoc, mul_left_comm _ (rate ..)]
  refine add_le_add ((add_le_add (le_abs_self _) le_rfl).trans
    (le_mul_of_one_le_left (by positivity) h)) (mul_le_mul_of_nonneg_left ?_ (rate_pos ..).le)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (N i)]

/-- Quantitative prefix estimate. -/
lemma resolution (h : hx.Forecast m c F) (mm : Moderate u m)
    (mn : Moderate u (fun i => N i)) (mp : Moderate u (fun i => (p i).sizeR))
    (my : Moderate u (fun i => y i)) :
    ∃ (D : I → ℤ) (e : I → ℝ), Moderate u (fun i => D i) ∧
      (∀ i, 0 ≤ e i) ∧ Relief u (fun i => N i) e ∧
      ∀ i {a} ha {R : Raw C.R.A} (x : R ⟶ (hx.valid i).atl.wide.E a),
        Point.rate (y i) (localAt (p i) (pre x ((F i).put ha))) ≤
        Point.rate (D i) (localAt (p i) (plant _ ha x)) + e i := by
  obtain ⟨D,md,dpos,dc,dy⟩ := radius hx c mm mn my
  obtain ⟨q,mq,ne⟩ := scratch u p
  let d (i : I) (k : ℕ) := (2:ℝ)^k * D i
  let b i k z := anchor (Finsupp.single (q i) (3 * d i k) + z) (p i) (d i k)
  let Ω := Σ (i : I) (k : ℕ), {z // height Place.sizeR z ≤ d i k ∧
    (hx.valid i).atl.wide.High (b i k z)}
  let r (g : Ω) := g.1
  let k (g : Ω) := g.2.1
  let w (g : Ω) := |u (r g)| + Bound.ell (2^k g)
  have e : Poly w (fun g => u (r g)) :=
    (Poly.refl w).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have mt : Moderate w (fun g => 2^k g) :=
    (Poly.refl w).of_le' fun _ =>
      (abs_of_nonneg (ell_nonneg _)).le.trans (le_add_of_nonneg_left (abs_nonneg _))
  have md' := mt.mul ((md.comp r).mono e)
  have mz : SmallPole Place.sizeR w (fun g => g.2.2.val) :=
    md'.of_le' fun g =>
      (abs_of_nonneg (height_nonneg ..)).le.trans g.2.2.property.1
  have mb : SmallPole Place.sizeR w (fun g => b (r g) (k g) g.2.2.val) :=
    ((SmallPole.single ((mq.comp r).mono e) ((Moderate.const w 3).mul md')).add mz).anchor
      ((mp.comp r).mono e) md'
  have mn' : Moderate w (fun g => ((N (r g) + 2 * 2^k g : ℕ) : ℝ)) := by
    push_cast
    exact ((mn.comp r).mono e).add ((Moderate.const w 2).mul mt)
  obtain ⟨P,bound⟩ := (h.test r e).blur ((mm.comp r).mono e) mn' mb
    (fun g => g.2.2.property.2) (y:=fun g => y (r g)) (p:=fun g => p (r g)) fun g => by
      unfold b
      rw [anchor.same,neg_neg]
      exact dy ..
  obtain ⟨Q,sink⟩ := Relief.absorb P
  refine ⟨D, fun i => Real.exp (-N i + Q |u i|), md, fun _ => Real.exp_nonneg _,
    ⟨Q,fun _ => le_rfl⟩,fun i _ h _ x => (F i).doubling _ _ _ (ne i)
      (dpos i) (dc i) ?_ h x⟩
  intro n z hz ha
  refine (bound ⟨i,n,z,hz,ha⟩).trans (Real.exp_le_exp.mpr ?_)
  dsimp only [w,k,r]
  rw [abs_of_nonneg (by positivity : 0 ≤ |u i| + Bound.ell (2^n))]
  push_cast
  have ne : (n:ℝ) + 1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self
  linarith only [sink _ (abs_nonneg (u i)) (2^n) (by positivity),ne,
    show (0:ℝ) ≤ 2^n by positivity]

lemma modulus (h : hx.Forecast m c F) (i) (p) : (F i).Modulus p := by
  intro l ε pos
  let w (n : ℕ) := Bound.ell n
  have mn : Moderate w (fun n => n) := Poly.refl w
  obtain ⟨D,e,_,nn,d,b⟩ :=
    (h.test (fun _ => i) (.const w _)).resolution (.const ..) mn
      (p:=fun _ => p) (.const ..) (y:=fun _ => l) (.const ..)
  obtain ⟨n,en⟩ := ((d.tendsto_zero nn (.refl _) tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds pos)).exists
  exact ⟨D n, fun {_} ha _ x => (b n ha x).trans (add_le_add le_rfl en)⟩

end Forecast
end BSD.P4.Ribbon.Speed

end OAI.NumberTheory.BirchSwinnertonDyer
