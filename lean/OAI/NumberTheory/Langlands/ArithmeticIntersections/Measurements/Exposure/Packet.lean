module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Fair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cut.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Show
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Extended digit packets in displacement convention
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Reel Digit MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D]

structure Parcel (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] where
  t : ℝ
  b : ℝ
  hb : 0 ≤ b
  I : Type
  [finite : Finite I]
  r : I → Row p D
  h : I → Plane → ℝ≥0∞
  lsc i : LowerSemicontinuous (h i)
  fin i : (∫⁻ q, h i q ∂Λ Plane) < ∞

attribute [instance] Parcel.finite

namespace Parcel

variable (P : Parcel p D)

def base (q : Plane) := P.b * q.re⁺

lemma nonneg (q) : 0 ≤ P.base q := mul_nonneg P.hb (posPart_nonneg _)

lemma continuous : Continuous P.base := by unfold base; fun_prop

def step (i : P.I) (n : ℕ) (q : Plane) :=
  P.base q + ExtendedTest.clip (P.h i) n q

lemma valid_step (i n) : IsDepth (P.step i n) := by
  have e := (ExtendedTest.depth_clip (P.lsc i) n).lsc
  simp only [posPart_eq_self.mpr (show 0 ≤ ExtendedTest.clip _ _ _ from ENNReal.toReal_nonneg)] at e
  exact IsDepth.of_lsc (P.continuous.lowerSemicontinuous.add e)

def cut : Cut p D where
  I := P.I × ℕ
  r x := P.r x.1
  d x := P.step x.1 x.2
  valid x := P.valid_step x.1 x.2

def clip : Clip p D where
  t := P.t
  b := P.b
  hb := P.hb
  home := P.cut
  nonneg _ _ := add_nonneg (P.nonneg _) ENNReal.toReal_nonneg

/-- Explicit folded thresholds, W:fold with h through its finite levels. -/
theorem demand (i n j q) :
    P.clip.demand (i,n) j q =
    P.b * q.re⁺ + P.t * q.im +
    (p:ℝ)^j * ExtendedTest.clip (P.h i) n (((p:ℝ)^j)⁻¹ • q) := by
  have hp := Clip.amp p j
  have e : P.base (((p:ℝ)^j)⁻¹ • q) = ((p:ℝ)^j)⁻¹ * P.base q := by
    rw [base,Complex.smul_re,smul_eq_mul]
    have u := mul_max_of_nonneg q.re 0 (inv_pos.mpr hp).le
    rw [mul_zero] at u
    change P.b * max _ 0 = _
    rw [← u,mul_left_comm]
    rfl
  change P.t * q.im + (p:ℝ)^j * P.step i n _ = _
  rw [step,e,mul_add,mul_inv_cancel_left₀ hp.ne',← add_assoc,base,add_comm (P.t * _)]

variable {N : Type} (a : Apt N)

def request : Request p N D P.I Bool where
  a := a
  t := P.t
  v
    | false => 0
    | true => P.b
  r i := (P.r i).reading
  f i q := ENNReal.ofReal (P.base q) + P.h i q

lemma request_base (q) :
    ENNReal.ofReal (P.base q) ≤ (P.request a).support q := by
  rcases le_total 0 q.re with h|h
  · refine le_iSup_of_le true ?_
    change _ ≤ ENNReal.ofReal ⟪(P.b : Plane),q⟫
    simp [base,posPart_eq_self.mpr h,mul_comm]
  · simp [base,posPart_eq_zero.mpr h]

lemma request_fair : (P.request a).Fair := by
  refine ⟨⟨⟨false,rfl⟩,fun _ => (P.r _).valid_reading,fun i => ?_⟩,fun i => ?_⟩
  · exact (ENNReal.continuous_ofReal.comp P.continuous).lowerSemicontinuous.add (P.lsc i)
  refine lt_of_le_of_lt (lintegral_mono fun q => ?_) (P.fin i)
  exact tsub_le_iff_left.mpr (add_le_add (P.request_base a q) le_rfl)

lemma request_depth (i q) :
    (⨆ n, ENNReal.ofReal (P.step i n q)) = (P.request a).f i q := by
  simp_rw [step,ENNReal.ofReal_add (P.nonneg _) (show 0 ≤ ExtendedTest.clip _ _ _ from ENNReal.toReal_nonneg)]
  rw [← ENNReal.add_iSup, ExtendedTest.iSup_clip]
  rfl

variable (c : LocalScene p N)

lemma request_recs : (P.request a).recs c =
    c.D.record (0,P.t) id ⊔ c.D.record (a.atTime P.t P.b) id := by
  apply eq_of_forall_ge_iff
  intro z
  simp [Request.recs,request,Bool.forall_bool,Apt.atTime]

variable [Nontrivial N] [VerticalSystem] [TestAPI]

lemma step_eq (i) :
    (⨆ n, c.test a P.t (P.r i).reading (P.step i n)) =
      c.etest a P.t (P.r i).reading ((P.request a).f i) := by
  have g := (P.r i).valid_reading
  apply eq_of_forall_ge_iff
  intro z
  rw [← (c.etest ..).pull_id, c.etest_le_iff g ((P.request_fair a).depth i)]
  simp only [iSup_le_iff,c.test_le_iff_id g (P.valid_step i _),
    Spectrum.accepts_iff _ g (P.valid_step i _),forall_and,forall_const,← ae_all_iff]
  simp only [← P.request_depth, iSup_le_iff]

lemma exact : (P.request a).exactObs c = P.clip.state c a := by
  rw [Request.exactObs, request_recs]
  change (_ ⊔ _) ⊔ (⨆ i, c.etest a P.t (P.r i).reading ((P.request a).f i)) =
    (_ ⊔ ⨆ i : P.I × ℕ, c.test a P.t (P.r i.1).reading (P.step i.1 i.2)) ⊔ _
  simp_rw [← P.step_eq, iSup_prod']
  exact sup_right_comm ..

omit [TestAPI] in
lemma center :
    c.D.record (0,P.t) id ≤ P.clip.state c a :=
  le_sup_of_le_left le_sup_left

end Parcel


variable {N : Type} [Nontrivial N] [VerticalSystem] {I J : Type} [Finite I] [Finite J]
variable (c : LocalScene p N)

lemma request_finite [TestAPI] (R : Request p N D I J) (h : R.Fair) :
    (c.D.record (0,0) id).gap (R.exactObs c) ≠ ∞ := by
  let := Fintype.ofFinite I
  have g := Request.gap_all c h.toValid ∅ (fun _ => ∅) (by simp)
  rw [Request.rough, Finset.sup_empty, sup_bot_eq] at g
  refine ne_of_lt (((c.D.record (0,0) id).gap_triangle (R.recs c) _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨lt_top_iff_ne_top.mpr (Clip.gap_join fun _ => Clip.gap_record c _ _),
      g.trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)⟩))
  rw [Request.deficit,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono fun _ =>
    tsub_le_tsub_left (le_max_left ..) _).trans_lt (h.cheap i))

namespace Show

variable (P : I → Parcel p D)
variable (a : Apt N)

def purchase :=
  c.D.record (0,0) id ⊔ ⨆ i, ((P i).request a).exactObs c

def fold (A : Axes p D) (o : Copy.Octave p) :=
  splice (Parcel.clip ∘ P) A o

omit [Finite I] in
lemma as_play [TestAPI] : purchase c P a = play (Parcel.clip ∘ P) c a := by
  simp [purchase,play,Parcel.exact]


omit [Finite I] in
theorem origin [TestAPI] (i) (hi : (P i).t = 0) :
    purchase c P a = ⨆ i, ((P i).request a).exactObs c := by
  refine sup_eq_right.mpr (le_iSup_of_le i ?_)
  rw [Parcel.exact]
  simpa [hi] using (P i).center a c

lemma finite_price [TestAPI] : (purchase c P a).val.price ≠ ⊤ := by
  let z := c.D.record (0,0) (id : D → D)
  have hx : c.Held z (0,0) id := c.held_iff.mpr le_rfl
  have g := price_gap hx (purchase c P a)
  intro ht
  rw [ht,purchase] at g
  unfold z at g
  rw [Scene.price_record_id,EReal.toENNReal_zero,zero_add,EReal.toENNReal_top,State.gap_sup] at g
  exact (Clip.gap_join fun i => request_finite c _ ((P i).request_fair a)) (top_unique g)

structure Conclusion (A : Axes p D) (o : Copy.Octave p) : Prop where
  exchange : purchase c P a = ((fold P A o).request a 0).exactObs c
  price : (purchase c P a).val.price = (fold P A o).bill
  fin : (fold P A o).bill < ∞
  adds {J : Type} [Finite J] (Q : J → Parcel p D)
      (incl : Set.range P ⊆ Set.range Q)
      (eq : (fold P A o).length =ᵐ[Λ Plane] (fold Q A o).length) :
    purchase c P a = purchase c Q a
  gross (i) : ((P i).request a).Managed
  net : ((fold P A o).request a 0).Managed

/-- W:packets. -/
theorem packets [DigitLaws] [SaveAPI] [PPower p D]
    (A : Axes p D) (o : Copy.Octave p) : Conclusion c P a A o := by
  have price : (purchase c P a).val.price = (fold P A o).bill := by
    rw [as_play]
    exact showing _ A o c a
  have fin : (fold P A o).bill ≠ ∞ := by
    intro ht
    rw [ht] at price
    exact finite_price c P a price
  refine ⟨?_,price,lt_top_iff_ne_top.mpr fin,?_,
    fun i => ((P i).request_fair a).managed, ?_⟩
  · rw [as_play,Cut.request_exact]
    exact play_eq _ A o c a
  · intro J _ Q incl he
    rw [as_play,as_play]
    refine play_eq_of_add _ A o c a _ ?_ he ?_
    · rw [Set.range_comp, Set.range_comp]
      exact Set.image_mono incl
    · rw [← as_play]
      exact finite_price c P a
  · exact Cut.request_managed _ _ _ o (fun i => (P i.1).clip.on A o i.2) fin

end Show
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
