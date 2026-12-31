module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDebt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.Profile.TranslateCont

/-!
# From actual projections to germ contact

First apply the exact row projection law on exactly matched layers.
Then perturb the moving lower-frequency layer back to one translated
along the germ-*limit* label. The error tends to zero by continuity,
after dividing lengths by δ. Replacing actual kernels by specializations
also adds only a negligible error by the window property.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Multiplicative TimeGroup Filter Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable {p : Nat.Primes} {h : P.Eval p → G}
variable {w L' H a b r : ℝ}

/-- Actual projection penalty. -/
def loss (l : t.Label G) (p) (e : P.Eval p) (w B C : ℝ) (F Y : Profile G) :=
  e.gap ((P.projDepth p B C (t.T w).obj).push (l.actual p w (depthLo p B) 0 F))
    (l.actual p w (depthLo p C) 0 Y)

lemma Row.exact_losses (rh : l.Row p h) (e : P.Eval p)
    (hw : 0 ≤ w) (pl : 0 < L') (hl : L' ≤ H)
    {U : Cell G} (hu : ∀ z ∈ U, scale z ∈ Icc L' H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (pr : 0 < r) (hr : r < a+b) :
    let s : TimeGroup G := (ofAdd (logPrime p),h e)
    let F := U.layer a ⊔ (U.layer b).right s⁻¹
    let J := U.layer (a+b-r)
    let cost := l.loss p e w (H*(a+b)) (L'*r) F
    cost J = 0 ∧ cost (J.right s⁻¹) = 0 := by
  intro s
  have d := deltaPrime_positive p
  have pc := mul_pos pl pr
  have cb := mul_le_mul hl hr.le pr.le (pl.le.trans hl)
  have ord : depthLo p (H*(a+b)) ≤ depthLo p (L'*r) :=
    neg_le_neg (mul_le_mul_of_nonneg_right cb d.le)
  have neg : depthLo p (L'*r) ≤ 0 := neg_nonpos.mpr (mul_pos pc d).le
  have pay (z : TimeGroup G) (hz : 0 < U.layer (a+b-r) z) :
      (U.layer a z + U.layer b z) * aperture p z (z*s⁻¹) ≤ 0-depthLo p (H*(a+b)) ∧
      0-depthLo p (L'*r) ≤ (U.layer a z + U.layer b z - U.layer (a+b-r) z) *
        aperture p z (z*s⁻¹) := by
    rw [Cell.coe_layer] at hz
    have mem : z ∈ (U : Set (TimeGroup G)) := by
      by_contra h
      rw [indicator_of_notMem h] at hz
      exact lt_irrefl _ hz
    obtain ⟨lo,hi⟩ := hu z mem
    have p1 : (1:ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.one_lt.le
    have ss : scale s = (p : ℕ) := Real.exp_log (zero_lt_one.trans_le p1)
    have ap : aperture p z (z*s⁻¹) = scale z * deltaPrime p := by
      change logPrime p * min (scale z) (scale (z*s⁻¹)) = _
      rw [scale_mul,scale_inv,ss,min_eq_right (mul_le_of_le_one_right (pl.le.trans lo)
        (inv_le_one_of_one_le₀ p1)), deltaPrime]
      ring
    simp only [Cell.coe_layer,indicator_of_mem mem, max_eq_left ha,max_eq_left hb,
      max_eq_left (sub_nonneg.mpr hr.le), sub_sub_cancel, depthLo, ap, zero_sub, neg_neg]
    constructor
    · rw [← mul_assoc,mul_comm (a+b)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hi (add_nonneg ha hb)) d.le
    · rw [← mul_assoc r, mul_comm r]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right lo pr.le) d.le
  dsimp only [loss]
  constructor
  · refine rh.project e hw ord neg (j := -1) (by decide) _ _ _ ?_
    intro z
    rw [zpow_neg,zpow_one]
    dsimp only
    change (0 < _ → (_ + (U.layer b).right s⁻¹ (z*s⁻¹)) * _ ≤ _ ∧ _)
    rw [right_apply,mul_inv_cancel_right]
    exact pay z
  · rw [sup_comm]
    refine rh.project e hw ord neg (j := 1) (by decide) _ _ _ ?_
    intro z
    rw [zpow_one]
    dsimp only
    simp only [right_apply,inv_inv]
    have eq : aperture p z (z*s) = aperture p (z*s) z := by
      rw [aperture,aperture,min_comm]
    have py := pay (z*s)
    rw [mul_inv_cancel_right,← eq,add_comm (U.layer a _)] at py
    exact py


variable [LengthComplete R.G] [EvalRank]
variable {B C : ℝ}

def pen (l : t.Label G) (q : PPoint P) (w B C) (f g Y) :=
  q.scaledGap
    ((P.projDepth q.1 B C (t.T w).obj).push
      (l.spKernel q.1 w (depthLo q.1 B) 0 f ⊓ l.spKernel q.1 w (depthLo q.1 B) 0 g))
    (l.spKernel q.1 w (depthLo q.1 C) 0 Y)

lemma ValidAt.pen_le (q : PPoint P) {h : P.Eval q.1 → G} (v : l.ValidAt q.1 h)
    (hw : 0 ≤ w) (pb : 0 < B) (pc : 0 < C) {F Y' : Profile G}
    (zero : l.loss q.1 q.2 w B C F Y' = 0) (f g Y) :
    l.pen q w B C f g Y ≤
      B * t.mult * dist (f ⊔ g) F + (C * t.mult * dist Y' Y +
        l.evalDebt q.1 w (depthLo q.1 C) 0 Y q.2 / deltaPrime q.1) := by
  let e : P.Eval q.1 := q.2
  let π := P.projDepth q.1 B C (t.T w).obj
  let A (r) := l.actual q.1 w (depthLo q.1 r) 0
  have loc (r) := P.isLocal q.1 (depthLo q.1 r) 0 (t.T w).obj
  have d := deltaPrime_positive q.1
  have le (r) (pr : 0 < r) (u v' : Profile G) :
      e.gap (A r u) (A r v') ≤ r * t.mult * dist u v' * deltaPrime q.1 := by
    refine ((e.gap_le_dx (loc r) ..).trans (v.actual_eval_dx_le e hw ..)).trans_eq ?_
    rw [width,depthLo,zero_sub,neg_neg,max_eq_left (mul_pos pr d).le]
    ring
  unfold pen PPoint.scaledGap
  rw [div_le_iff₀ d,add_mul,add_mul, div_mul_cancel₀ _ d.ne']
  refine (e.gap_triangle (loc C) _ (π.push (A B F)) _).trans (add_le_add ?_ ?_)
  · refine (e.gap_push (loc B) (loc C) ..).trans ((e.gap_mono (loc B) ?_ le_rfl).trans
      (le B pb _ _))
    dsimp only [A]
    rw [(v.actual_laws hw ..).sup]
    exact inf_le_inf (v.sp_le_actual hw ..) (v.sp_le_actual hw ..)
  · refine (e.gap_triangle (loc C) _ (A C Y') _).trans ?_
    rw [show e.gap _ (A C Y') = 0 from zero,zero_add]
    exact (e.gap_triangle (loc C) _ (A C Y) _).trans (add_le_add (le C pc _ _) le_rfl)

lemma germ_projects (win : l.Window m)
    (valid : ∀ p ∈ m.retained, l.ValidAt p (m.h p))
    (γ : ReturnGerm P) (hs : γ.Selected m.sample)
    (hw : 0 ≤ w) (pb : 0 < B) (pc : 0 < C)
    (f g Y : ℝ → Profile G) (F Y' : PIndex P → Profile G)
    (zero : ∀ i : PIndex P, i.2.1 ∈ m.retained →
      l.loss i.2.1 i.2.2 w B C (F i) (Y' i) = 0)
    (tf : Tendsto (fun i : PIndex P => dist (f i.1 ⊔ g i.1) (F i)) γ.filter (𝓝 0))
    (ty : Tendsto (fun i : PIndex P => dist (Y' i) (Y i.1)) γ.filter (𝓝 0))
    (j : Profile G) (mem : ∀ n, Y n = j ∨ Y n = j.right (tauBack n)) :
    γ.Projects (t.T w) B C (fun n => l.kernel w (f n)) (fun n => l.kernel w (g n))
      (fun n => l.kernel w (Y n)) := by
  change limUnder γ.filter (fun i => l.pen i.2 w B C (f i.1) (g i.1) (Y i.1)) = 0
  have ht := win.tendsto_evalDebt γ hs hw pc (isCompact_singleton (x := j))
    (fun i => Y i.1) (Eventually.of_forall fun i => by
      simpa only [image_singleton, mem_union,mem_singleton_iff] using mem i.1)
  have lim := (tf.const_mul (B*t.mult)).add ((ty.const_mul (C*t.mult)).add ht)
  rw [mul_zero,mul_zero,add_zero,add_zero] at lim
  refine Tendsto.limUnder_eq (squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ lim)
  · exact div_nonneg (Place.Eval.gap_nonneg _ (P.isLocal ..) _ _) (deltaPrime_positive _).le
  · filter_upwards [(m.selected_sample γ).mp hs] with i hi
    exact (valid _ hi).pen_le i.2 hw pb pc (zero i hi) ..

variable [HaveTapeRow] [T2Space G] [SecondCountableTopology G]

public lemma source_contact (win : l.Window m)
    (valid : ∀ p ∈ m.retained, l.ValidAt p (m.h p)) :
    l.source.Contact m.sample 1 := by
  intro γ hs w hw L' H pl hl U hu a b r ha hb pr hr
  let z := γ.theta m.sample
  let u (n : ℝ) := z⁻¹ * tauBack n
  let s (i : PIndex P) : TimeGroup G := (ofAdd (logPrime i.2.1),m.h i.2.1 i.2.2)
  have s_inv (i) : (s i)⁻¹ = (m.sample.theta i)⁻¹ * tauBack i.1 := by
    apply Prod.ext
    · change ofAdd (- logPrime i.2.1) = ofAdd (-(logPrime i.2.1 - i.1) + -i.1)
      congr 1
      ring
    · exact (mul_one _).symm
  have near (g : Profile G) :
      Tendsto (fun i => dist (g.right (s i)⁻¹) (g.right (u i.1))) γ.filter (𝓝 0) := by
    simp only [s_inv,u,right_mul,dist_right]
    have ct : Continuous (g.right) := continuous_right continuous_const continuous_id
    simpa [z,Function.comp_def] using
      (((ct.tendsto _).comp (γ.tendsto_theta m.sample).inv).dist (tendsto_const_nhds
        (x := g.right z⁻¹)))
  let f (_ : ℝ) := U.layer a
  let g (n) := (U.layer b).right (u n)
  let F (i) := U.layer a ⊔ (U.layer b).right (s i)⁻¹
  have tf : Tendsto (fun i : PIndex P => dist (f i.1 ⊔ g i.1) (F i)) γ.filter (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (near (U.layer b))
    dsimp only [F,f,g]
    rw [dist_comm,sup_comm,sup_comm (U.layer a)]
    exact dist_sup_le ..
  have zero := fun i : PIndex P => fun hi : i.2.1 ∈ m.retained =>
    (valid _ hi).row.exact_losses i.2.2 hw pl hl hu ha hb pr hr
  let J := U.layer (a+b-r)
  have pb := mul_pos (pl.trans_le hl) (pr.trans hr)
  have pc := mul_pos pl pr
  simp only [KernelSource.LayerContact,one_mul]
  constructor
  · exact germ_projects win valid γ hs hw pb pc f g (fun _ => J) F (fun _ => J)
      (fun i hi => (zero i hi).1) tf (by simp) J (fun _ => .inl rfl)
  · exact germ_projects win valid γ hs hw pb pc f g (fun n => J.right (u n)) F
      (fun i => J.right (s i)⁻¹) (fun i hi => (zero i hi).2) tf (near J) (J.right z⁻¹)
      (fun _ => .inr (right_mul ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
