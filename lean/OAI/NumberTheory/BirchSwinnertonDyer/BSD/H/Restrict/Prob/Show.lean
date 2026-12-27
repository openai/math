module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Concert

/-!
# Decision show

A forkable family of events with a backing packet on each leaf.
Every packet gives the scores of the observations in this event's
footprint, and of a designated witness read (a visible linear combination).
Query the entire show with a score: each leaf separately can supply a
packet containing the query and the scores on the leaf's footprint.
No joint law of query with witness required.

Debt principle: the gap between a join of high witness levels and a
query level is bounded below by the total query-packet probabilities
of landing in the event with high witness read but low query.

We actually use a budget based on graded sizes of a fixed anchor and
intersection rather than the gap of the two graded cuts; this additive
budget simplifies the valuation calculation.

Also: tilt by linear combinations. Compatibility. Kraft tail bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

open SharedCat P2 ProbabilityTheory MeasureTheory Real Set History

set_option maxHeartbeats 15000

section Debt

variable {Y K : Type} [CompleteLattice Y]

private def span (mic : K → Score Y) : History K → Y × Y
  | [] => (⊥,⊤)
  | (i,t,true) :: h =>
    let (a,b) := span mic h
    (a, ((mic i).level t ⊓ b) ⊔ a)
  | (i,t,false) :: h =>
    let (a,b) := span mic h
    (((mic i).level t ⊓ b) ⊔ a, b)

private lemma span_node (mic : K → Score Y) (f : K → Score Y) {s : Set K}
    (e : ∀ i ∈ s, f i = mic i) {h : History K} (on : On h s) :
    Score.Node f (fun i (x : K → ℝ) => x i) (span mic h).1 (span mic h).2 (box h) := by
  induction h with
  | nil => exact .root
  | cons q h ih =>
    obtain ⟨i,t,b⟩ := q
    obtain ⟨hi,h'⟩ := on_cons.mp on
    cases b
    · have hc : {x : K → ℝ | t ≤ x i}ᶜ = {x | x i < t} := by ext; simp
      simpa [span,box,e i hi,hc] using (ih h').miss i t
    · simpa [span,box,e i hi] using (ih h').hit i t

variable [MetricSpace Y] [LengthLattice Y]

private def debit (mic : K → Score Y) (a b : Y) (h : History K) : ℝ :=
  size ((a ⊓ (span mic h).2) ⊔ (span mic h).1) -
    size (((a ⊓ b) ⊓ (span mic h).2) ⊔ (span mic h).1)

private lemma budget_debit (mic : K → Score Y) (a b : Y) : Budget (debit mic a b) := by
  constructor
  · exact fun _ => sub_nonneg.mpr (size_mono (sup_le_sup_right (inf_le_inf_right _ inf_le_left) _))
  intro h i t
  have rewrite (z u v : Y) (uv : u ≤ v) :
      size ((z ⊓ v) ⊔ u) = size (z ⊓ v) - size (z ⊓ u) + size u := by
    rw [← sub_eq_iff_eq_add, ← dirDist_eq_size_sup_sub, dirDist,
      inf_assoc,inf_eq_right.mpr uv]
  have e (l : History K) : (span mic l).1 ≤ (span mic l).2 :=
    (span_node mic mic (s := univ) (fun _ _ => rfl) (fun _ _ => trivial)).le
  simp only [debit,rewrite _ _ _ (e _)]
  simp only [span]
  exact le_of_eq (by ring)

end Debt

structure Show (Y K L : Type) [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [Fintype K] where
  port : K
  mic : K → Score Y
  feet : L → Set K
  scene : L → Set (K → ℝ)
  read : L → StrongDual ℝ (K → ℝ)
  back : L → Take Y K
  fork : Forkable feet scene
  meas : ∀ l, MeasurableSet (scene l)
  visible : ∀ l, DependsOn (· ∈ scene l) (feet l)
  audible : ∀ l, DependsOn (read l) (feet l)
  sync : ∀ l i, i ∈ feet l → (back l).mic i = mic i
  std : ∀ l, cvs (back l).law (read l) (read l) = 1
  ae_exact : ∀ l, ∀ᵐ x ∂(back l).law, read l x = coord port x

variable {Y K L : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [Fintype K]

namespace Show

variable (d : Show Y K L)

/-- Witness score designated by this leaf. -/
def witness (l : L) : Score Y := (d.back l).mic d.port

structure Loan (q : Score Y) (v : L → Take Y K) : Prop where
  sync : ∀ l i, i ∈ d.feet l → (v l).mic i = d.mic i
  port : ∀ l, (v l).mic d.port = q

variable {d} {q : Score Y} {v : L → Take Y K}

theorem Loan.debt [Fintype L] (h : d.Loan q v) (a : Y) (s t : ℝ)
    (high : ∀ l, (d.witness l).level s ≤ a) :
    ∑ l, (v l).law.real
      ((d.scene l ∩ {x | coord d.port x < t}) ∩ {x | s ≤ d.read l x}) ≤
      dirDist a (q.level t) := by
  let b := q.level t
  let A (l) := {x | s ≤ d.read l x}
  let P := {x | coord d.port x < t}
  let Q := {x | coord d.port x < s}
  have ma (l) : MeasurableSet (A l) :=
    (d.read l).continuous.measurable measurableSet_Ici
  have mp : MeasurableSet P := measurable_pi_apply _ measurableSet_Iio
  have mq : MeasurableSet Q := measurable_pi_apply _ measurableSet_Iio
  have bg := budget_debit d.mic a b
  rw [show dirDist a (q.level t) = debit d.mic a b [] by simp [b,debit,span,dirDist]]
  have hf : Forkable d.feet (fun l => d.scene l ∩ P ∩ A l) :=
    d.fork.mono fun _ _ hx => hx.1.1
  refine hf.spend bg (fun l => (v l).law) (fun l => ((d.meas l).inter mp).inter (ma l)) _ ?_
  intro l _
  let u := d.back l
  have fit : Fits (debit d.mic a b) (d.feet l)
      (fun B => (v l).law.real (B ∩ P) - u.law.real (B ∩ Q)) := by
    intro g on
    have vp := span_node d.mic _ (h.sync l) on
    have up := span_node d.mic _ (d.sync l) on
    dsimp only
    change (v l).law.real (_ ∩ {x | x d.port < t}) - u.law.real (_ ∩ {x | x d.port < s}) ≤ _
    rw [← (v l).plays (vp.miss d.port t), ← u.plays (up.miss d.port s),
      sub_sub_sub_cancel_left, h.port]
    exact sub_le_sub (size_mono (sup_le_sup_right (inf_le_inf_right _ (high l)) _))
      (size_mono (sup_le_sup_right (inf_le_inf_right _ inf_le_right) _))
  have dep : DependsOn (· ∈ A l) (d.feet l) := by
    intro x y e
    simp [A,d.audible l e]
  intro g on
  refine le_trans ?_ (fit.localize bg mp mq (ma l) dep g on)
  have hz : u.law.real (box g ∩ A l ∩ Q) = 0 := by
    rw [measureReal_eq_zero_iff, ← compl_mem_ae_iff]
    filter_upwards [d.ae_exact l] with x hx
    rintro ⟨⟨_,ha⟩,hq⟩
    change s ≤ d.read l x at ha
    change coord d.port x < s at hq
    exact hq.not_ge (ha.trans hx.le)
  dsimp only
  rw [hz, sub_zero]
  exact measureReal_mono fun _ hx => ⟨⟨hx.1,hx.2.2⟩,hx.2.1.2⟩

/-- Witness pool covers all leaves. -/
def Covers (d : Show Y K L) {W : Type} (w : W → Score Y) :=
  ∀ l, d.witness l ∈ Set.range w

/-- Leaf dividend at a threshold. -/
def dividend (d : Show Y K L) (t : ℝ) (l : L) : ℝ :=
  (d.back l).law.real (d.scene l ∩ {x | t ≤ d.read l x})

lemma dividend_nonneg (d : Show Y K L) (T : ℝ) (l : L) : 0 ≤ d.dividend T l :=
  measureReal_nonneg

namespace Loan
variable [CompleteSpace Y]

lemma share (h : d.Loan q v) (l) : Share (v l).law (d.back l).law (d.feet l) :=
  (v l).share _ (fun i hi => by rw [h.sync l i hi,d.sync l i hi])

lemma std (h : d.Loan q v) (l) : cvs (v l).law (d.read l) (d.read l) = 1 := by
  rw [(h.share l).cvs_eq (d.audible l) (d.audible l), d.std]

lemma against (h : d.Loan q v) (l) {i} (hi : i ∈ d.feet l) :
    cvs (v l).law (d.read l) (coord i) = (d.witness l).inner (d.mic i) := by
  rw [(h.share l).cvs_eq (d.audible l) (show DependsOn (coord i) (d.feet l) from
      fun _ _ e => e i hi),
    witness, ← d.sync _ _ hi, ← Take.cvs_mic,cvs_eq,cvs_eq]
  simp only [covariance, ←avg_eq,Take.avg_zero]
  refine integral_congr_ae ?_
  filter_upwards [d.ae_exact l] with x hx
  rw [hx]

lemma dividend_eq (h : d.Loan q v) (t l) :
    d.dividend t l = (v l).law.real (d.scene l ∩ {x | t ≤ d.read l x}) := by
  symm
  refine congrArg ENNReal.toReal ((h.share l).measure_eq
    ((d.meas l).inter ((d.read l).continuous.measurable measurableSet_Ici)) ?_)
  intro x y e
  simp only [mem_inter_iff,d.visible l e]
  show (_ ∧ t ≤ d.read l x) = (_ ∧ t ≤ d.read l y)
  rw [d.audible l e]

variable {W : Type} [Fintype W] {w : W → Score Y} [Fintype L]

/-- Chernoff over forkable leaves, costing only the size of a witness pool.
Tilt can be by any fixed linear combination (common coefficients). -/
lemma tail (h : d.Loan q v) (cover : d.Covers w) (z : ℝ)
    (H : L → StrongDual ℝ (K → ℝ))
    (span : ∃ a b : ℝ, ∀ l, H l = a • d.read l + b • coord d.port)
    (A : L → Set (K → ℝ)) (ma : ∀ l, MeasurableSet (A l))
    (hz : ∀ l x, x ∈ A l → z ≤ H l x - cg (v l).law (H l)) :
    ∑ l, (v l).law.real (d.scene l ∩ A l) ≤ exp (-z) * Fintype.card W := by
  classical
  obtain ⟨a,b,hH⟩ := span
  let μ l := (v l).law
  let ν := fun l => shift (μ l) (H l)
  calc
    _ ≤ exp (-z) * ∑ l, (ν l).real (d.scene l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => le_trans
        (real_le_shift (μ l) (H l) ((d.meas l).inter (ma l)) (fun x hx => hz l x hx.2)) ?_
      exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (exp_pos _).le
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      choose tag ht using cover
      rw [←Finset.sum_fiberwise _ tag]
      refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_) (by simp)
      refine d.fork.kraft ν d.meas _ ?_
      intro l hl l' hl' B mb dep
      refine Share.measure_eq ?_ mb dep
      have e : d.witness l = d.witness l' := by
        rw [← ht,← ht,(Finset.mem_filter.mp hl).2,(Finset.mem_filter.mp hl').2]
      have hs : Share (v l).law (v l').law (d.feet l ∩ d.feet l') :=
        (v l).share _ (fun i hi => by rw [h.sync _ _ hi.1, h.sync _ _ hi.2])
      refine hs.tilted fun i hi => ?_
      rw [hH,hH]
      simp only [map_add,add_apply,map_smul,smul_apply,h.against l hi.1,h.against l' hi.2,e,
        Take.cvs_mic,h.port,h.sync _ _ hi.1,h.sync _ _ hi.2]

end Loan
end Show
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob
