module

public import OAI.Analysis.Langlands.Age.Stencil
public import OAI.Analysis.Langlands.Age.Tape
import OAI.MeasureTheory.Langlands.LogLayer
import OAI.NumberTheory.Langlands.JumpBasic

/-!
# Uniform budget criterion

`Near.Tail`: on a fixed time window the jump measure sees at most
`O(m+1+log(1/r))` mass of displacements that are not `r`-near.
For an exponentially priced stencil this gives a linear energy budget
for any coded window profile, proportional to squared peak.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup ArithmeticIntersections _root_.MeasureTheory Set Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Bad displacements in the window. -/
def Near.outlier (near : Near G) (L r : ℝ) : Set (TimeGroup G) :=
  {z ∈ window G L | ¬ ∀ x, near r x (x*z)}

/-- Tail including the finite-level contribution. -/
def Near.Tail (near : Near G) (Ω : Measure (TimeGroup G)) (L C m : ℝ) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) 1, Ω (near.outlier L r) ≤
    ENNReal.ofReal (C * (1+m + Real.log (2 / r)))

variable {D : Type} {key : TimeGroup G → D} {near : Near G}
  {m L C T B R : ℝ} {Ω : Measure (TimeGroup G)} {f : Age G}

namespace Panel

open MeasureTheory.Langlands

variable (p : Panel key m L T f.sig)
include p

private theorem support : ∃ a b, b-a ≤ L ∧ ∀ z, z ∉ band G a b → f.sig z = 0 := by
  obtain ⟨a,b,c,_,_,l,_,_,e⟩ := p.window
  exact ⟨a,b,l,fun z (h : _ ∉ Ioc a b) => by rw [e z,sig_box,ite_eq_right h,mul_zero]⟩

private theorem span : SpanLE f.sig L := by
  obtain ⟨a,b,l,e⟩ := p.support
  intro x hx y hy
  have xx : x ∈ band G a b := not_not.mp (mt (e x) hx)
  have yy : y ∈ band G a b := not_not.mp (mt (e y) hy)
  rw [abs_le]
  constructor <;> linarith [xx.1,xx.2,yy.1,yy.2]

private theorem signal : IsSignal f.sig := by
  refine Compact.isSignal_sig ⟨m, fun z hz => ?_⟩
  have e := p.out (mt abs_le.mp hz)
  simpa [sig_apply,(rt_pos z).ne'] using e

omit p in
private theorem integral_bound {a b} (len : b-a ≤ L) (l : 0 ≤ L) (t : 0 ≤ T)
    {F : TimeGroup G → ℝ} (e : ∀ z, z ∉ band G a b → F z = 0)
    (h : ∀ z ∈ band G a b, |F z| ≤ T) :
    |∫ z, F z ∂kappa G| ≤ T*L := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero e]
  exact (norm_setIntegral_le_of_norm_le_const (f := F) (μ := kappa G) (by simp [band_mass]) h).trans
    (mul_le_mul_of_nonneg_left (band_real len l) t)

private theorem corr_le : |corr f.sig f.sig 1| ≤ T^2 * L := by
  obtain ⟨a,b,l,e⟩ := p.support
  rw [corr_one]
  refine integral_bound l p.width (sq_nonneg _) (fun z hz => by simp [e z hz]) ?_
  intro z _
  rw [abs_pow]
  gcongr
  exact p.peak _

private theorem pole_le :
    poleCost f.sig ≤ Real.exp (L/2) * (T*L)^2 := by
  obtain ⟨a,b,l,e⟩ := p.support
  have np := p.nonneg
  have nl := p.width
  rw [poleCost]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine le_trans (b := T*Real.exp (-a/2)*L * (T*Real.exp (b/2)*L))
    (mul_le_mul (integral_bound l nl (by positivity)
        (fun z hz => by simp [e z hz]) (fun z hz => ?_))
      (integral_bound l nl (by positivity)
        (fun z hz => by simp [e z hz]) (fun z hz => ?_))
      (abs_nonneg _) (by positivity)) ?_
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    gcongr
    · exact p.peak z
    · exact hz.1.le
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    gcongr
    · exact p.peak z
    · exact hz.2
  · refine le_trans (b := Real.exp (-a/2 + b/2)*(T*L)^2) ?_ ?_
    · rw [Real.exp_add]; exact le_of_eq (by ring)
    · gcongr; linarith

private theorem jump_small (h : Stencil near m key B) (g : near.Flows)
    {r} (hr : 0 < r) {z} (hz : ∀ x, near r x (x*z)) :
    jump f.sig z ≤ 2*T^2 * (2*(B+4)+L) * r := by
  have np := p.nonneg
  have i := ((f.regular.integrable.comp_mul_right z).sub f.regular.integrable).norm
  calc
    _ ≤ ∫ x, 2*T*‖f.sig (x*z)-f.sig x‖ ∂kappa G := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        (i.const_mul _) (ae_of_all _ fun x => ?_)
      change (f.sig (x*z)-f.sig x)^2 ≤ 2*T*|f.sig (x*z)-f.sig x|
      rw [← sq_abs,sq]
      gcongr
      exact (abs_sub ..).trans (by linarith [p.peak (x*z),p.peak x])
    _ ≤ 2*T*(T * (2*(B+4)+L)*r) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (p.displace h g hr _ hz) (by positivity)
    _ = _ := by ring

omit p in
private theorem layer_extra {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} {M : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (mp : 0 ≤ M) (me : AEMeasurable F μ) (hn : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ M)
    (hs : ∀ r ∈ Ioc (0:ℝ) 1, μ {x | M * Real.exp (R*(1+m)) * r < F x} ≤
      ENNReal.ofReal (C * (1+m + Real.log (2/r)))) :
    ∫ x, F x ∂μ ≤ C * M * ((3+R)*(1+m)) := by
  rcases mp.eq_or_lt with e|mp
  · have : F = 0 := funext fun x => le_antisymm ((hb x).trans e.ge) (hn x)
    simp [this,← e]
  let S := M * Real.exp (R*(1+m))
  let D := S * Real.exp (1+m)
  have ms : M ≤ S := le_mul_of_one_le_right mp.le (Real.one_le_exp (by positivity))
  have sp : 0 < S := mp.trans_le ms
  have sd : S ≤ D := le_mul_of_one_le_right sp.le (Real.one_le_exp (by positivity))
  have dp := sp.trans_le sd
  by_cases hi : Integrable F μ
  swap; rw [integral_undef hi]; positivity
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  refine
    ((log_layer mp (ms.trans sd) hc me hn hb ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  · intro t ht
    have tp := ht.1
    have h := hs (t/S) ⟨by positivity,(div_le_one sp).mpr (ht.2.trans ms)⟩
    rw [show 2 / (t / D) = Real.exp (1+m) * (2 / (t/S)) by unfold D; field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    simpa only [show M * Real.exp (R*(1+m)) * (t/S) = t from mul_div_cancel₀ t sp.ne']
      using h
  · unfold D S
    rw [Real.log_div (by positivity) mp.ne']
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

omit p
/-- Fixed coefficient in the budget. -/
def coefficient (L C R : ℝ) : ℝ :=
  2 * (Real.exp (L/2) * L^2 + |jumpCoeff L| * L +
    C * (2 * (10+2*L)) * (3+R) / 4)

theorem coefficient_pos (l : 0 < L) (c : 0 ≤ C) (r : 0 ≤ R) :
    0 < coefficient L C R := by unfold coefficient; positivity
include p

theorem bound {M : Score G} {μ}
    (e : M.Hears μ) (hj : HasJumpFormula (fun F => spectralEnergy μ (fun z => F z)) Ω)
    (g : near.Flows) (h : Stencil near m key B) (tail : near.Tail Ω L C m)
    (l : 0 < L) (c : 0 ≤ C) (r : 0 ≤ R) (n : 0 ≤ m) (b : B ≤ Real.exp (R*(1+m))) :
    ‖M.vec f‖ ^ 2 ≤ coefficient L C R * (1+m)*T^2 := by
  have cap (z) : jump f.sig z ≤ 2*T^2*(10+2*L) := by
    refine (jump_le p.signal z).trans ?_
    have := (le_abs_self _).trans p.corr_le
    linarith [sq_nonneg T]
  have odd (q) (hq : q ∈ Ioc (0:ℝ) 1) :
      Ω.restrict (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.window G L) {z | 2*T^2*(10+2*L)*Real.exp (R*(1+m))*q < jump f.sig z} ≤
        ENNReal.ofReal (C * (1+m + Real.log (2/q))) := by
    rw [Measure.restrict_apply' (s := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.window G L) (measurableSet_le
      pitch_preserving.measurable.norm measurable_const : MeasurableSet (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.window G L))]
    refine le_trans (measure_mono ?_) (tail q hq)
    rintro z ⟨gt,w⟩
    refine ⟨w,fun hz => (not_lt.mpr ((p.jump_small h g hq.1 hz).trans ?_)) gt⟩
    rw [mul_assoc (2*T^2) (10+2*L)]
    have qp := hq.1
    have : 1 ≤ Real.exp (R*(1+m)) := Real.one_le_exp (by positivity)
    gcongr
    linarith [mul_le_mul_of_nonneg_left this l.le]
  have ji := layer_extra n c r (by positivity)
    (continuous_jump p.signal).aemeasurable (jump_nonneg _) cap odd
  have fin : cost μ f ≠ ⊤ := by rw [e];simp
  have eq := hj.eq l p.signal p.span fin
  change (cost μ f).toReal = _ at eq
  rw [← e.Q_eq,Score.Q, ← corr_one] at eq
  have add : 1 ≤ 1+m := le_add_of_nonneg_right n
  have po := p.pole_le.trans (le_mul_of_one_le_right (by positivity) add)
  have cr := (le_abs_self _).trans ((abs_mul (jumpCoeff L) _).le.trans
    ((mul_le_mul_of_nonneg_left p.corr_le (abs_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) add)))
  unfold coefficient
  linear_combination 2*eq + 2*po + 2*cr + ji/2

end Panel

private theorem signs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} (x : ι → E) (s : Finset ι) :
    ∃ d : ι → ℝ, (∀ i, |d i| = 1) ∧ ∑ i ∈ s, ‖x i‖^2 ≤ ‖∑ i ∈ s, d i • x i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,e,h⟩ := ih
    let y := ∑ i ∈ s, d i • x i
    have h' : ∃ c : ℝ, |c| = 1 ∧ ‖x i‖^2 + ‖y‖^2 ≤ ‖c • x i + y‖^2 := by
      by_cases k : ‖x i‖^2 + ‖y‖^2 ≤ ‖x i + y‖^2
      · exact ⟨1, by simp, by simpa⟩
      · refine ⟨-1, by simp, ?_⟩
        rw [neg_one_smul,show -x i + y = -(x i - y) by abel, norm_neg]
        linarith [parallelogram_law_with_norm ℝ (x i) y]
    obtain ⟨c,ec,hc⟩ := h'
    refine ⟨Function.update d i c,fun j => by by_cases eq : j=i <;> simp [eq,e,ec],?_⟩
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Function.update_self]
    have : ∑ j ∈ s, Function.update d i c j • x j = y :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [this]
    exact (add_le_add le_rfl h).trans hc

theorem Panel.list_bound {M : Score G} {μ}
    (e : M.Hears μ) (hj : HasJumpFormula (fun F => spectralEnergy μ (fun z => F z)) Ω)
    (g : near.Flows) (h : Stencil near m key B) (tail : near.Tail Ω L C m)
    (l : 0 < L) (c : 0 ≤ C) (r : 0 ≤ R) (n : 0 ≤ m) (tight : B ≤ Real.exp (R*(1+m)))
    {a b v : ℝ} (ha : -m ≤ a) (hb : b ≤ m) (len : b-a ≤ L) (hv : |v| ≤ 1)
    {ι : Type} [Fintype ι] (f : ι → Age G) (w : ι → D → ℝ)
    (hw : ∀ i z, f i z = w i (key z)*box v a b z)
    (bt : ∀ z, ∑ i, |(f i).sig z| ≤ T) :
    ∑ i, ‖M.vec (f i)‖ ^ 2 ≤ coefficient L C R * (1+m)*T^2 := by
  obtain ⟨d,hd,le⟩ := signs (fun i => M.vec (f i)) Finset.univ
  simp_rw [← map_smul, ← map_sum] at le
  refine le.trans (Panel.bound ?_ e hj g h tail l c r n tight)
  refine ⟨⟨a,b,v,ha,hb,len,hv,fun k => ∑ i, d i * w i k,fun z => ?_⟩,
    fun z => ?_, l.le⟩
  · rw [sig_sum,Finset.sum_mul,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sig_apply,sig_apply,smul_apply,hw]
    ring
  · rw [sig_sum,Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa only [sig_smul,Pi.smul_apply,smul_eq_mul,abs_mul,hd,one_mul] using bt z

end OAI.Analysis.Langlands.Age
