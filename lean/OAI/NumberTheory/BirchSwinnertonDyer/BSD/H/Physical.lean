module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stairs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.MaskAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Recover a record from one tent

Generic nonarchimedean price comparison, before taking any limits.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Flat
open scoped Classical

variable {E P K I Λ D : Type} [Finite Λ]

private theorem factorFace [Field K] (p : TF P K) (C : Factor P K Λ)
    {L : Layout P I} {a b : Λ → I → K}
    (d : I → ℤ) (hd : L.fmt.ASep d)
    (ha : ∀ l i, a l i ≠ 0 → d i ≤ 0)
    (hb : ∀ l i, b l i = if d i = 0 then a l i else 0) :
    (C * Factor.of L b).price p ≤ (C * Factor.of L a).price p := by
  induction C using Factor.induction with
  | of J M c =>
    rw [Factor.of_mul, Factor.of_mul, Factor.price_of, Factor.price_of]
    let e : J × I → ℤ := fun x => d x.2
    let A : J × I → K := fun x => ∑ᶠ l, c l x.1 * a l x.2
    have face : (fun x : J × I => ∑ᶠ l, c l x.1 * b l x.2) =
        {x | e x = 0}.indicator A := by
      funext x
      by_cases h : d x.2 = 0 <;> simp [hb,h,e,A]
    rw [face]
    apply p.price_face _ A e 0 hd.snd
    intro x hx
    by_contra h
    have z (l : Λ) : a l x.2 = 0 := not_ne_iff.mp (mt (ha l _) h)
    exact hx (by simp [A, z])


private theorem finsum_into {J : Type} [AddCommMonoid K] {a : I → K} {b : J → K}
    (f : I → J) (hi : Function.Injective f) (h : ∀ i, b (f i) = a i)
    (hz : ∀ j ∉ Set.range f, b j = 0) :
    ∑ᶠ i, a i = ∑ᶠ j, b j := by
  rw [← finsum_emb_domain' hi a]
  apply finsum_congr
  intro j
  split_ifs with hj
  · rw [← h, Classical.choose_spec hj]
  · exact (hz j hj).symm


namespace Keypad

variable [NormedField K] [Fintype D]
variable (k : Keypad D K) (z : Λ → D)

private def board (x y : P) (t h c : ℝ) : Layout P (ℕ × ℕ) :=
  (Layout.leg x (fun n : ℕ => -h/t*n)).prod (Layout.leg y (fun n : ℕ => -c/t*n))

private def sheet (D : Type) (x y : P) (t h c : ℝ) : Layout P (D × ℕ × ℕ) :=
  (Layout.leg x 0).prod (board x y t h c)

private def buttons (x : Λ → K) (l : Λ) (i : ℕ × ℕ) : K :=
  moment (x l) i.1 i.2

private def tiles (l : Λ) (j : D × ℕ × ℕ) : K :=
  k.read j.1 j.2.1 (z l) j.2.2

private def kernel (i : ℕ × ℕ) (j : D × ℕ × ℕ) : K :=
  (k.stair j.1 j.2.1).coeff i.1 * (if i.2 = j.2.2 then 1 else 0)


private theorem sep_kernel (x y : P) (t h h' c : ℝ) :
    ((board x y t h c).fmt.prod (sheet D x y t h' c).fmt).Sep
      (fun r => k.kernel r.1 r.2) := by
  unfold kernel
  apply Format.Sep.mul
  · apply Format.Local.sep (p := x)
    intro r s e
    simp only [e.1.1 rfl, e.2.1 rfl, e.2.2.1 rfl]
  · apply Format.Local.sep (p := y)
    intro r s e
    simp only [e.1.2 rfl, e.2.2.2 rfl]

private theorem finite_kernel (j : D × ℕ × ℕ) :
    (Function.support (fun i => k.kernel i j)).Finite := by
  apply ((k.stair j.1 j.2.1).support.finite_toSet.prod
    (Set.finite_singleton j.2.2)).subset
  rintro i hi
  change k.kernel i j ≠ 0 at hi
  simp only [kernel, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero,
    not_or] at hi
  exact ⟨Polynomial.mem_support_iff.mpr hi.1, by simpa using hi.2⟩

omit [Finite Λ] in
private theorem kernel_apply (l : Λ) (j : D × ℕ × ℕ) :
    k.tiles z l j = ∑ᶠ i, buttons (k.key ∘ z) l i * k.kernel i j := by
  rw [tiles, read_sum]
  apply finsum_into (fun n => (n, j.2.2))
  · exact fun _ _ h => congrArg Prod.fst h
  · simp [kernel, buttons]
  · intro i h
    have dne : i.2 ≠ j.2.2 := fun e => h ⟨i.1, Prod.ext rfl e.symm⟩
    simp [kernel, dne]

private theorem kernel_score [IsUltrametricDist K]
    (x y : P) {p : TF P K} {t h : ℝ} (hp : p.AtTemp t) (ht : 0 < t)
    (hh : 0 ≤ h) (c : ℝ) (i : ℕ × ℕ) (j : D × ℕ × ℕ) :
    p.logVal (k.kernel i j) ≤ ↑(Fintype.card D * h/t +
      (board x y t h c).score i -
      (sheet D x y t (Fintype.card D * h) c).score j) := by
  by_cases e : i.2 = j.2.2
  · rw [kernel, _root_.ite_eq_left e, mul_one]
    by_cases z : (k.stair j.1 j.2.1).coeff i.1 = 0
    · simp [z]
    apply ((hp.nonpos_iff ht).mpr (k.norm_coeff ..)).trans
    have b : (i.1 : ℝ) ≤ Fintype.card D * ((j.2.1 : ℝ) + 1) := by
      exact_mod_cast (k.coeff_bound _ _ _ z).le
    apply WithBot.coe_le_coe.mpr
    simp only [board, sheet, Layout.prod_score, Layout.leg_score, Pi.zero_apply, e]
    linear_combination (h/t) * b
  · simp [kernel, e]


private theorem face_price (x y : P) (p : TF P K) (C : Factor P K Λ) (t w c : ℝ) :
    (C * Factor.record x z *
      Factor.of (board x y t w c) (buttons 0)).price p ≤
      (C * Factor.of (sheet D x y t w c) (k.tiles z)).price p := by
  rw [mul_assoc, Factor.record_def, Factor.of_mul]
  apply factorFace p C (L := sheet D x y t w c)
    (fun j => (j.2.1 : ℤ) + -(j.2.2 : ℤ))
  · apply Format.ASep.add
    · apply Format.Local.asep (p := x)
      intro i j h
      simp only [h.2.1 rfl]
    · apply Format.Local.asep (p := y)
      intro i j h
      simp only [h.2.2 rfl]
  · rintro l ⟨a,i,j⟩ hne
    change k.read a i (z l) j ≠ 0 at hne
    change (i : ℤ) + -(j : ℤ) ≤ 0
    by_contra! h
    rw [k.read_le _ _ (by omega), _root_.ite_eq_right (by omega)] at hne
    exact hne rfl
  · rintro l ⟨a,i,j⟩
    simp only [buttons,tiles,Pi.zero_apply,moment_zero]
    by_cases e : i = j
    · subst j
      simp [k.read_le _ _ le_rfl,eq_comm]
    · simp [e, show (i : ℤ) + -(j : ℤ) ≠ 0 by omega]


omit [Finite Λ] in
private theorem raw (t : ℝ) (f : E → P) (u : Λ → K) (x y : E) (h c : ℝ) :
    (Mask.tent (x,-h) (y,c)).raw t f u =
      Factor.of (board (f x) (f y) t h c) (buttons u) := by
  rw [Mask.raw_tent]
  apply Factor.of_congr rfl
  intro l i
  rw [buttons,moment,add_comm]

variable [IsUltrametricDist K] {t h : ℝ} {p : TF P K}

private theorem raw_price (hp : p.AtTemp t) (ht : 0 < t)
    (C : Factor P K Λ) (f : E → P) (x y : E) (hh : 0 ≤ h) (c : ℝ) :
    (C * Factor.record (f x) z *
      (Mask.tent (x,-(Fintype.card D * h)) (y,c)).raw t f 0).price p ≤
      (C * (Mask.tent (x,-h) (y,c)).raw t f (k.key ∘ z)).price p +
        ↑(Fintype.card D * h/t) := by
  rw [raw,raw]
  apply (k.face_price ..).trans
  refine Factor.price_kernel p C k.kernel (k.sep_kernel _ _ _ _ _ _)
    (k.kernel_score _ _ hp ht hh _) ?_ (k.kernel_apply z)
  intro l j
  exact (k.finite_kernel j).subset (fun _ h => right_ne_zero_of_mul h)


variable [MetricSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

private theorem adjust (a b : EReal) (δ u v : ℝ) (h : a ≤ b + δ) :
    a + ↑(-v) ≤ b + ↑(-u) + ↑(δ + (u-v)) := by
  apply (add_le_add_left h _).trans_eq
  rw [add_assoc,add_assoc,← EReal.coe_add,← EReal.coe_add]
  congr 2
  ring

/-- Physical recovery, including adjustment of the baseline. -/
public theorem recover (hr : p.Realizes) (hp : p.AtTemp t) (ht : 0 < t)
    (C : Factor P K Λ) {f : E → P} (hf : Isometry f)
    (x y : E) (hh : 0 ≤ h) {c : ℝ} (hc : 0 < c) :
    let T := fun w => Mask.tent (x,-w) (y,c)
    let H := Fintype.card D * h
    (C * Factor.record (f x) z).price p ≤
      (C * (T h).fac t f (k.key ∘ z)).price p +
        ↑(H/t + ((T h).base t - (T H).base t)) := by
  intro T H
  have good : (T H).Proper :=
    (Mask.tent_proper ..).mpr (Or.inl (by
      change -H < c
      have : 0 ≤ H := by unfold H; positivity
      linarith))
  apply (Mask.le_price_fac hr ht hf good _ 0).trans
  unfold Mask.fac
  rw [← mul_assoc, Factor.price_mul_cash, ← mul_assoc, Factor.price_mul_cash]
  exact adjust _ _ _ _ _ (k.raw_price z hp ht C f x y hh c)


open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem proper (x y : E) (hh : 0 ≤ h) {c : ℝ} (hc : 0 < c) :
    (Mask.tent (x,-h) (y,c)).Proper :=
  (Mask.tent_proper ..).mpr (Or.inl (by change -h < c; linarith))

omit [Nontrivial E] in
private theorem baseBound (x y : E) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ h w : ℝ, 0 ≤ h → 0 ≤ w →
      (Mask.tent (x,-h) (y,c)).base t - (Mask.tent (x,-w) (y,c)).base t ≤ w * C := by
  let s := {q | c ≤ ⟪x,q⟫ - ⟪y,q⟫}
  let u : E → ℝ := s.indicator (fun _ => 1)
  have hs : IsClosed s := isClosed_le continuous_const (by fun_prop)
  have hu : Integrable u Lam := by
    unfold u
    rw [integrable_indicator_iff hs.measurableSet]
    refine integrableOn_const ?_
    exact Lam_finite (hs.isOpen_compl.mem_nhds (by simpa [s] using hc)) |>.ne
  refine ⟨(∫ q, u q ∂Lam) + 1, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_nu hu).eventually (gt_mem_nhds (lt_add_one _))] with t ht bound
  intro h w hh hw
  have ih := (proper x y hh hc).integrable_beta ht
  have iw := (proper x y hw hc).integrable_beta ht
  apply le_trans _ (mul_le_mul_of_nonneg_left bound.le hw)
  rw [Mask.base, Mask.base, ← integral_sub ih iw, ← integral_const_mul]
  apply integral_mono (ih.sub iw) ((integrable_nu t hu).const_mul w)
  intro q
  simp only [Pi.sub_apply,Mask.tent_beta, posPart_def, Pair.eval, u, s,
    Set.indicator_apply, _root_.Set.mem_ofPred_eq]
  clear * - hh hw hc
  split_ifs <;> simp only [mul_one,mul_zero] <;> grind

/-- Recovery with error uniform for large temperature. -/
public theorem recovery (x y : E) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ᶠ t in atTop, ∀ h : ℝ, 0 ≤ h →
      ∀ p : TF P K, p.Realizes → p.AtTemp t →
      ∀ f : E → P, Isometry f →
      ∀ C : Factor P K Λ, (C * Factor.record (f x) z).price p ≤
        (C * (Mask.tent (x,-h) (y,c)).fac t f (k.key ∘ z)).price p + ↑(B * h) := by
  obtain ⟨B, hb⟩ := baseBound x y hc
  refine ⟨Fintype.card D * (1 + B), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hb] with t ht bound
  intro h hh p hr hp f hf C
  apply (k.recover z hr hp (zero_lt_one.trans_le ht) C hf x y hh hc).trans
  apply add_le_add_right
  apply EReal.coe_le_coe_iff.mpr
  have hw : 0 ≤ Fintype.card D * h := by positivity
  exact (add_le_add (div_le_self hw ht) (bound _ _ hh hw)).trans_eq (by ring)

end Keypad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
