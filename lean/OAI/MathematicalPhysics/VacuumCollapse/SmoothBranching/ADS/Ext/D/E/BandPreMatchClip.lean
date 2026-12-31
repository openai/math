module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Motion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Chord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPurse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Small utilities for summing over invoices

In particular, the full digit entropy cost of summing over moderately-priced
Chits is cheap, even counting unneeded older or future dates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Place

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

omit [Forecast] [Zoom] in
theorem card_dot_bound : Fintype.card Dot ≤ Rung.order := by
  let f : Dot → Fin 5 ⊕ Tag
    | .head => .inl 0
    | .cash => .inl 1
    | .knot => .inl 2
    | .tick => .inl 3
    | .echo => .inl 4
    | .foil i => .inr i
  refine (Fintype.card_le_of_injective f ?_).trans ?_
  · rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) <;> simp [f]
  · rw [Fintype.card_sum, Fintype.card_fin, dims.card_tag]
    change 5 + 2 * dims.base ≤ dims.order
    have := dims.base_bound
    have := dims.big
    omega

omit [Zoom] in
theorem Index.card_bound (m : Menu) : (Fintype.card (Index m) : ℝ) ≤ (Real.log m.ratio) ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  eprice [Rung.steps_bound m, card_dot_bound]

theorem Chit.card_cart (m : Menu) :
    Nat.card (Cart.Index (Chit m K)) = Fintype.card (Index m) := by
  change Nat.card ((_ : Index m) × Unit) = _
  simp

private theorem entropy (b : Book) (hp : 0 < b.f) (p : ℝ) :
    p - b.i 9 ≤ p + Nat.card (Cart.Index (Chit b.page K)) * min (-b.i 4) 0 := by
  rw [Chit.card_cart]
  eprice [hp, Index.card_bound b.page]

variable [IntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Entropy cost for summing over coherent invoice digits. -/
theorem Book.price_chit (b : Book) (hp : 0 < b.f) {f : Chit b.page K → A}
    (hl : LiftsOn f gridZ.set)
    (hs : ∀ x, CartInt x → f x ≠ 0 → Price (-b.i 4) x)
    {p : ℝ} (hb : ∀ x, CartInt x → Price p (f x)) :
    Price (p - b.i 9) (integralZ gridZ f) :=
  (price_gridZ hl hb hs).mono (entropy b hp p)

end Place
end

section
namespace Band.Pre

open ZoomCalc
variable [Zoom]
variable {X R : Type} [Reps X R]
variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

variable {u : Set X} {g : X → A}

private theorem clip_lt {f h : X → K} (hl : LiftsOn g u) (hh : LiftsOn h u)
    (hf : LiftsOn f {x ∈ u | g x ≠ 0})
    (hb : ∀ p : ℝ, ∃ q, ∀ x ∈ u, High q (g x) → High p (f x)) :
    DetectOn u fun x => f x < h x := by
  have hn : DetectOn u fun x => g x ≠ 0 := .ne hl (.const 0)
  have hlt : DetectOn u fun x => g x ≠ 0 ∧ f x < h x :=
    hn.and_then (.lt hf (hh.mono fun _ hx => hx.1))
  choose q hq using hb
  have he : DetectOn u fun x => ∃ n : ℕ, High (q n) (g x) ∧ mon n < h x :=
    .exists_countable fun n => .and (.high hl _) (.lt (.const _) hh)
  refine (hlt.or he).congr fun x hx => ?_
  constructor
  · rintro (h'|⟨n, hg, hm⟩)
    · exact h'.2
    exact (lt_of_abs_lt (hq n x hx hg).abs_lt_mon).trans hm
  intro h'
  by_cases hg : g x ≠ 0
  · exact .inl ⟨hg, h'⟩
  have hz := not_not.mp hg
  have z : f x = 0 := zero_of_price fun p => (hq p x hx (hz ▸ .zero)).price
  obtain ⟨p, hp⟩ := exists_mon_lt (z ▸ h')
  obtain ⟨n, hn⟩ := exists_nat_gt p
  have lo := lt_of_abs_lt ((ExactPrice.mon (n : ℝ)).price.high hn).abs_lt_mon
  exact .inr ⟨n, hz ▸ .zero, lo.trans hp⟩

variable {B T : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]

/-- Extend liftability past the guard's zeros if strict smallness forces
strict smallness. E.g., to multiply a liftable letter by a uniformly bounded
weight which is liftable only on the support of the letter. -/
theorem clip {f : X → B} (hl : LiftsOn g u) (hf : LiftsOn f {x ∈ u | g x ≠ 0})
    (hb : ∀ p : ℝ, ∃ q, ∀ x ∈ u, High q (g x) → High p (f x)) :
    LiftsOn f u := by
  refine .of_coord (.pi fun i => liftsOn_iff_graph.mpr ?_)
  let v : Set (X × K) := u ×ˢ Set.univ
  let f' : X × K → K := fun x => Cart.coord (f x.1) i
  have l : LiftsOn (fun x => g x.1) v :=
    hl.comp (.fst .id) (fun _ h => h.1)
  have ok : LiftsOn f' {x ∈ v | g x.1 ≠ 0} :=
    (hf.coord.apply i).comp (.fst .id) fun _ h => ⟨h.1.1, h.2⟩
  constructor
  · refine (clip_lt l (.neg (.snd .id)) ok.neg ?_).congr (fun _ _ => neg_lt_neg_iff)
    intro p
    obtain ⟨q, hq⟩ := hb p
    exact ⟨q, fun x hx h => (Cart.high_iff.mp (hq _ hx.1 h) i).neg⟩
  · refine clip_lt l (.snd .id) ok fun p => ?_
    obtain ⟨q, hq⟩ := hb p
    exact ⟨q, fun _ hx h => Cart.high_iff.mp (hq _ hx.1 h) i⟩

end Band.Pre
end

section
open ZoomCalc G.Head
open scoped Classical ComplexConjugate

/-! ## Budget-to-range and conjugation -/

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

namespace Engine.Aurora

variable {f σ : ℝ} {g : Roll m K} {h : G.Hue m} {row : Row m K}

theorem Raw.tight_of_register (p : Raw f g σ h row)
    (reg : g.Register f) (s : σ ∈ Set.Icc 0 1) : g.Tight h row.hard :=
  p.tight ((khuge_iff reg.limit_pos.le).mpr reg.growing)
    (mul_pos reg.tau_pos (reg.mesh_pos h)).le s

theorem Raw.harmonic_of_register (p : Raw f g σ h row)
    (reg : g.Register f) (s : σ ∈ Set.Icc 0 1) : Roll.Harmonic f h row.mask :=
  p.harmonic reg.pos s.2

theorem RawBudget.range {z : Score m K} (p : RawBudget f g σ z)
    (reg : g.Register f) (s : σ ∈ Set.Icc 0 1) (unison : ∀ i, (z.hard i).Unison) :
    g.Range f z :=
  ⟨fun i => ⟨(p i).tight_of_register reg s, unison i⟩, fun i => (p i).harmonic_of_register reg s⟩

theorem Jar.dyeG_neg {b : Place.Book} (j : Jar b) (d : SeatPoint) (s : Score b.page K) :
    j.dyeG d (-s) = conj (j.dyeG d s) := by
  unfold Jar.dyeG
  dsimp only
  congr 1
  simp only [Roll.loop, Roll.tone, Score.active, Bool.false_eq_true, ↓reduceIte,
    Score.hard_neg, neg_ne_zero, Score.masks_neg, Roll.voice, Roll.sing, Score.mask_neg,
    neg_mul, Roll.music_line, map_neg, map_mul, map_prod, map_sum, KC.conj_ofK,
    KC.conj_phase, KC.conj_wave]
end Engine.Aurora
end

section
namespace Band.Pre

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom] [GenericTheory] [IntegrationTheory]

section CompactGrid
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [Request] [Design] [Forecast] [GenericTheory] in
theorem compact_grid (p : ℝ) :
    ∃ t : Set A, CompactZ t ∧ t ⊆ gridZ.set ∧ ∀ x ∈ gridZ.set, Price p x → x ∈ t := by
  let r := mon (p-1)
  refine ⟨(gridBoxZ (Cart.const (-r)) (Cart.const r)).set, MeasureZ.Finite.compact_set, ?_, ?_⟩
  · exact fun _ x => (mem_gridBoxZ_set.mp x).1
  intro x hx e
  have g i : -r ≤ Cart.coord x i ∧ Cart.coord x i ≤ r :=
    abs_le.mp <| (((Cart.price_coord.mpr e) i).high (sub_lt_self p one_pos)).abs_lt_mon.le
  exact mem_gridBoxZ_set.mpr ⟨hx, fun i => by simpa using (g i).1, fun i => by simpa using (g i).2⟩

end CompactGrid

/-- Paying the entropy bill for decoding *one edge in one cell*. The sale
estimate is used for each chatter separately. The delivery estimate sums
the leading term over all coherent chatter, but wants a fixed phase slot ξ;
so switch their order of integration, using joint lifts and bounded support. -/
theorem decoding (b : Book) (hp : 0 < b.f)
    {f : Chit b.page K → Fin 2 → KC} (hf : LiftsOn f gridZ.set)
    {g : Chit b.page K → K → KC} (hg : LiftsOn (Function.uncurry g) (gridZ.set ×ˢ unitZ.set))
    (supp : ∀ x, CartInt x → ¬ Price (-b.i 4) x → f x = 0 ∧ g x = 0)
    (letter : KC) {stamp : K → K} (hs : LiftsOn stamp unitZ.set) (hsum : integralZ unitZ stamp = 1)
    {col : Fin 2 → KC} {p q r : ℝ} (c : Price r col)
    (sale : ∀ x, CartInt x → Price (p + b.i 9) (f x - integralZ unitZ (g x) • col))
    (delivery : ∀ ξ ∈ unitZ.set, Price q ((∫ᶻ x, g x ξ ∂gridZ) - stamp ξ • letter))
    (pay : p ≤ q + r) :
    Price p (integralZ gridZ f - letter • col) := by
  obtain ⟨t, ht, ht', ht''⟩ := compact_grid (A := Chit b.page K) (-b.i 4)
  have sg : SupportZ (Function.uncurry g) (gridZ.set ×ˢ unitZ.set) := by
    refine ⟨_, ht.prod MeasureZ.Finite.compact_set, Set.prod_mono ht' (Set.Subset.refl _), ?_⟩
    rintro ⟨x, ξ⟩ hx h
    refine ⟨ht'' x hx.1 ?_, hx.2⟩
    by_contra e
    exact h (congrFun (supp x hx.1 e).2 ξ)
  let z := ∫ᶻ x, integralZ unitZ (g x) ∂gridZ
  have h : Price p (integralZ gridZ f - z • col) := by
    dsimp only [z]
    rw [← integralZ_csmul_const, ← integralZ_sub, ← add_sub_cancel_right p (b.i 9)]
    refine b.price_chit hp (hf.sub (hg.integralZ_finite.csmul (.const _))) ?_ sale
    intro x hx n
    by_contra e
    apply n
    rw [(supp x hx e).1, (supp x hx e).2]
    simp
  have hl : LiftsOn (fun ξ => ∫ᶻ x, g x ξ ∂gridZ) unitZ.set := by
    refine LiftsOn.integralZ ?_ sg.family_swap
    exact hg.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)
  have hr : Price q (z - letter) := by
    have m : Price 0 (unitZ : MeasureZ K).mass := by rw [unitZ_mass]; exact .one
    have e := price_integralZ_finite m (hl.sub (hs.smul (.const letter))) delivery
    rwa [zero_add, integralZ_sub, ← integralZ_swap hg sg, integralZ_smul_const, hsum, one_smul] at e
  rw [← sub_add_sub_cancel _ (z • col), ← sub_smul]
  exact h.add ((hr.smul c).mono pay)

end Band.Pre
end

namespace Band.Pre

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! Regularity of the (Ore) frame-change matrix and its inverse,
factored out to avoid carrying Ear/geometric data here. -/

namespace Bridges

def heading (u : KV 4) (d : Fin 2 → KV 4) : KMat 2 2 :=
  let P := SW.pols fun i => d i - (d i 3 / u 3) • u
  Matrix.of fun i j => ![(P i 1 1 - P i 2 2) / 2, P i 1 2] j

def orient (J : KMat 4 4) (L : K) (du : KV 4) (C : Fin 2 → KV 4) : KMat 2 2 :=
  heading (Jᵀ *ᵥ du) (fun i => L⁻¹ • (Jᵀ *ᵥ C i))

def flag (n r L : K) (J : KMat 4 4) (du : KV 4) (C : Fin 2 → KV 4) (A : K) : KMat 2 2 :=
  let κ := r * (Jᵀ *ᵥ du) 3
  (-(n^3/(2*κ)) * A * (L^2/|J.det|)) • orient J L du C

theorem inv_scale (s : K) (M : KMat 2 2) : (s • M)⁻¹ = s⁻¹ • M⁻¹ := by
  by_cases z : s = 0
  · simp [z]
  have h : (s • (1 : KMat 2 2))⁻¹ = s⁻¹ • (1 : KMat 2 2) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ z, one_smul])
  simpa [smul_mul_assoc, h, mul_smul_comm] using Matrix.mul_inv_rev (s • 1) M

variable {X : Type} {s : Set X}

section Hol
variable [Arcs X] [ArcTheory]

omit [ArcTheory] in
private theorem hol_div_const {f : X → K} (h : Hol f s) (r : K) : Hol (fun x => f x / r) s := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

theorem hol_heading {p : ℝ} {u : X → KV 4} {d : X → Fin 2 → KV 4} (hu : Hol u s)
    (hu3 : ∀ x ∈ s, ExactPrice p (u x 3))
    (hd : ∀ i, Hol (fun x => d x i) s) : Hol (fun x => heading (u x) (d x)) s := by
  let v x i := d x i - (d x i 3 / u x 3) • u x
  have hv (i k) : Hol (fun x => v x i k) s :=
    ((hd i).sub ((((hd i).apply 3).div (hu.apply 3) hu3).smul hu)).apply k
  have h i a b : Hol (fun x => SW.pols (v x) i a b) s := by
    fin_cases i
    · exact ((hv 0 a).mul (hv 0 b)).sub ((hv 1 a).mul (hv 1 b))
    exact ((hv 0 a).mul (hv 1 b)).add ((hv 1 a).mul (hv 0 b))
  refine hol_matrix_iffZ.mpr fun i j => ?_
  fin_cases j
  · exact hol_div_const ((h i 1 1).sub (h i 2 2)) 2
  · exact h i 1 2

/-- Only need analyticity for fixed candle, ray, k and tick; in particular
n and r are constants for this purpose. -/
theorem hol_flag_inv
    {p : ℝ} (n r L : K)
    {J : X → KMat 4 4} (hJ : Hol J s) (hdet : Hol (fun x => |(J x).det|) s)
    {du : X → KV 4} (hdu : Hol du s)
    {C : X → Fin 2 → KV 4} (hC : Hol C s)
    {A : X → K} (hA : Hol A s) (hp : ∀ x ∈ s, ExactPrice 0 (A x))
    (hu3 : ∀ x ∈ s, ExactPrice p (((J x)ᵀ *ᵥ du x) 3))
    (hd : ∀ x ∈ s, ExactPrice 0 (orient (J x) L (du x) (C x)).det) :
    Hol (fun x => (flag n r L (J x) (du x) (C x) (A x))⁻¹) s := by
  have hu := hJ.transposeZ.mulVecZ hdu
  have ho := hol_heading hu hu3 (fun i => (Hol.const L⁻¹).smul (hJ.transposeZ.mulVecZ (hC.apply i)))
  unfold flag
  simp only [inv_scale, mul_inv, inv_div, inv_neg]
  apply Hol.smul _ (ho.matrix_invZ hd)
  apply Hol.mul _ (hol_div_const hdet _)
  apply Hol.mul _ (hA.inv hp)
  exact (hol_div_const ((Hol.const _).mul ((Hol.const _).mul (hu.apply 3))) _).neg

end Hol

section Lifts
variable {R : Type} [Reps X R]

theorem lifts_heading {u : X → KV 4} {d : X → Fin 2 → KV 4} (hu : LiftsOn u s)
    (hu3 : ∀ x ∈ s, u x 3 ≠ 0)
    (hd : ∀ i, LiftsOn (fun x => d x i) s) : LiftsOn (fun x => heading (u x) (d x)) s := by
  let v x i := d x i - (d x i 3 / u x 3) • u x
  have hv (i k) : LiftsOn (fun x => v x i k) s :=
    ((hd i).sub ((((hd i).apply 3).div (hu.apply 3) hu3).smul hu)).apply k
  have h i a b : LiftsOn (fun x => SW.pols (v x) i a b) s := by
    fin_cases i
    · exact ((hv 0 a).mul (hv 0 b)).sub ((hv 1 a).mul (hv 1 b))
    exact ((hv 0 a).mul (hv 1 b)).add ((hv 1 a).mul (hv 0 b))
  refine LiftsOn.matrix fun i j => ?_
  fin_cases j
  · exact ((h i 1 1).sub (h i 2 2)).div (.const 2) (by intros; norm_num)
  · exact h i 1 2

omit [Zoom] in
theorem lifts_prod {B S : Type} [Reps B S] [CommMonoid B] [Mul S] [RepsMul B S]
    {ι : Type} {t : Finset ι} {f : ι → X → B} (h : ∀ i, LiftsOn (f i) s) :
    LiftsOn (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i _ hi e => simp only [Finset.prod_insert hi]; exact (h i).mul e

theorem lifts_det {n : Type} [Fintype n] [DecidableEq n] {M : X → Matrix n n K}
    (h : LiftsOn M s) : LiftsOn (fun x => (M x).det) s := by
  simp only [Matrix.det_apply']
  exact .sum fun i _ => .mul (.const _) (lifts_prod fun j => h.entry (i j) j)

theorem lifts_inv {M : X → KMat 2 2}
    (h : LiftsOn M s) (hd : ∀ x ∈ s, (M x).det ≠ 0) :
    LiftsOn (fun x => (M x)⁻¹) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  refine ((lifts_det h).inv hd).smul ?_
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h.entry 1 1
  · exact (h.entry 0 1).neg
  · exact (h.entry 1 0).neg
  · exact h.entry 0 0

theorem lifts_flag
    {n r L : X → K} (hn : LiftsOn n s) (hr : LiftsOn r s) (hL : LiftsOn L s)
    (hr' : ∀ x ∈ s, r x ≠ 0) (hL' : ∀ x ∈ s, L x ≠ 0)
    {J : X → KMat 4 4} (hJ : LiftsOn J s) (hdet : ∀ x ∈ s, (J x).det ≠ 0)
    {du : X → KV 4} (hdu : LiftsOn du s)
    {C : X → Fin 2 → KV 4} (hC : LiftsOn C s)
    {A : X → K} (hA : LiftsOn A s)
    (hu3 : ∀ x ∈ s, ((J x)ᵀ *ᵥ du x) 3 ≠ 0) :
    LiftsOn (fun x => flag (n x) (r x) (L x) (J x) (du x) (C x) (A x)) s := by
  have hj : LiftsOn (fun x => (J x)ᵀ) s := .matrix fun i j => hJ.entry j i
  have hu := hj.mulVec hdu
  have ho := lifts_heading hu hu3 (fun i => (hL.inv hL').smul (hj.mulVec (hC.apply i)))
  unfold flag
  refine LiftsOn.smul (.mul (.mul (.neg ((hn.pow 3).div ?_ ?_)) hA) ((hL.pow 2).div ?_ ?_)) ho
  · exact .mul (.const _) (hr.mul (hu.apply 3))
  · exact fun x hx => mul_ne_zero (by norm_num) (mul_ne_zero (hr' x hx) (hu3 x hx))
  · exact (lifts_det hJ).abs
  · exact fun x hx => abs_ne_zero.mpr (hdet x hx)

end Lifts

theorem flag_rot (R : KMat 4 4) (h : Rᵀ * R = 1)
    (n r L : K) (J : KMat 4 4) (du : KV 4) (C : Fin 2 → KV 4) (A : K) :
    flag n r L (R * J) (R *ᵥ du) (fun i => R *ᵥ C i) A = flag n r L J du C A := by
  have h' := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h'
  have dr : |R.det| = 1 := by
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by simpa [sq] using h') |>.trans abs_one
  simp only [flag, orient, Matrix.transpose_mul, Matrix.mulVec_mulVec,
    mul_assoc, h, mul_one, Matrix.det_mul, abs_mul, dr, one_mul]

end Bridges

end Band.Pre

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
