module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.Scalar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Unlock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StabilityOfSingleAngleFormulas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.ProbeFourierCoefficientsOfSymbols
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.Point

/-!
# Stability of probe spectra

The grading by degree, pointwise standard spectrum, uniform spectrum.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Asymptotic

open Filter Topology PressureFeedback NonlinearStack DifferentialLayer SymbolAlgebra

variable [Scale]

structure SafeKit {I : Type} [Fintype I] [DecidableEq I]
    (w : World I) (k : I) : Prop extends Pantry.TameLaw (w.Safe k) where
  indep {f} : A.Indep k f → w.Safe k f
  sane {f} : w.Safe k f → w.Sane k f

namespace Prism
open scoped FastCol

variable {I : Type} [Fintype I] [DecidableEq I] {w : World I}

/-!
## Pointwise standard spectrum

Each restriction along a line has only standard frequencies. A closed
condition by continuity of Fourier coefficients. Under derivatives it
suffices to differentiate such a coefficient.
-/

section
variable (hw : w.OK) (k : I)
open Set

lemma path_iff (P : (𝓡 → 𝓡) → Prop) (f : w.Sym) :
    (∀ t ∈ w.U, ∀ x ∈ w.W, ∀ θ : I → 𝓡,
      P (fun ξ => f (w.here (t, x, θ + Pi.single k ξ)))) ↔
    ∀ p ∈ w.S, P (line k p f) := by
  have e t x θ : line k (t, x, θ) f = _ := funext (line_mk k t x θ f)
  simp only [Prod.forall, w.mem_S, e]
  exact ⟨fun h t x θ u => h t u.1 x u.2 θ, fun h t ht x hx θ => h t x θ ⟨ht, hx⟩⟩

lemma sane_iff {f : w.Sym} :
    w.Sane k f ↔ ∀ p ∈ w.S, StdBandR (line k p f) :=
  path_iff k StdBandR f

include hw
variable {f g : w.Sym}

lemma sane_lineCF : w.Sane k f ↔
    ∀ p ∈ w.S, ∀ m ∈ cInt, (¬ ∃ j : ℤ, m = j) → lineCF hw k p m f = 0 := by
  rw [sane_iff]
  constructor
  · exact fun h p hp _ => (h p hp).tail
  · exact fun h p hp =>
      ⟨(line_ni hw k p f).ofReal, line_periodic hw k hp f, fun {m} => h p hp m⟩

lemma sane_closed : IsClosed {f : w.Sym | w.Sane k f} := by
  simp only [sane_lineCF hw, ofPred_forall]
  repeat' refine isClosed_iInter (fun _ => ?_)
  exact isClosed_eq (lineCF ..).continuous continuous_const

private lemma sane_dirDerivWithin (h : w.Sane k f) (v)
    (e : ∀ p ∈ w.S, g (w.here p) = dirDerivWithin univ v (fun q => f (w.here q)) p) :
    w.Sane k g := by
  rw [sane_iff] at h ⊢
  intro p hp
  simpa only [line_dirDerivWithin k hp v e] using
    StdBandR.cd hw.open_S (line_reg hw k f) h hp v

private lemma sane_avg (h : w.Sane k f) (j : I) :
    w.Sane k (A.avg j f) := by
  rw [sane_lineCF hw] at h ⊢
  intro p hp m hm ne
  rw [lineCF_avg hw k hp]
  simp only [h _ (line_mem j hp _) m hm ne]
  simp

private lemma sane_prim (h : w.Sane k f) : w.Sane k (A.prim f) := by
  rw [sane_lineCF hw] at h ⊢
  intro p hp m hm ne
  rw [lineCF_prim hw k hp]
  refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans (by simp)
  exact fun t ht => h (t, p.2) ⟨hw.ord.uIcc_subset hw.start hp.1 ht, hp.2⟩ m hm ne

private lemma sane_start (h : w.Sane k f) :
    w.Sane k (A.start f) := by
  rw [sane_iff]; intro p hp
  have e (x) : line k p (A.start f) x = line k (w.start, p.2) f x := by
    unfold line
    rw [hw.initial _ (line_mem k hp _)]
    simp [ea]
  rw [funext e]
  exact (sane_iff k).mp h _ ⟨hw.start, hp.2⟩

omit hw

lemma sane_const (a : 𝓡) : w.Sane k (A.const a) :=
  (sane_iff k).mpr (fun _ _ => StdBandR.const _)

private lemma sane_add (hf : w.Sane k f) (hg : w.Sane k g) : w.Sane k (f + g) :=
  (sane_iff k).mpr (fun p hp => ((sane_iff k).mp hf p hp).add ((sane_iff k).mp hg p hp))

lemma sane_mul (hf : w.Sane k f) (hg : w.Sane k g) : w.Sane k (f * g) :=
  (sane_iff k).mpr (fun p hp => ((sane_iff k).mp hf p hp).mul ((sane_iff k).mp hg p hp))

include hw

lemma sane_indep (h : A.Indep k f) : w.Sane k f :=
  (sane_iff k).mpr (fun p hp => ((indep_tint k hw).mp h p hp).band)

private lemma sane_deriv (v) (hf : w.Sane k f) : w.Sane k (A.deriv v f) := by
  rw [← hw.aim_back v]
  exact sane_dirDerivWithin hw k hf _ (fun _ => hw.deriv _ _)

private lemma sane_curved {D : DifferentialLayer.Der w.Sym}
    (h : Curved D) (hf : w.Sane k f) : w.Sane k (D f) := by
  induction h with
  | dx | da => exact sane_deriv hw k _ hf
  | zero => exact sane_const k 0
  | add _ _ ih ih' => exact sane_add k ih ih'
  | smul _ h ih => exact sane_mul k (sane_indep hw k (h.indep k)) ih

omit hw

lemma saneInv {J} {s : Score w J} (hs : s.OK) (i) : (s.cell i).Inv1 (w.Sane k) where
  zero := sane_const k 0
  one := sane_const k 1
  add _ _ := sane_add k
  neg _ h := by rw [← neg_one_mul]; exact sane_mul k (sane_const k (-1)) h
  mul _ _ := sane_mul k
  rat _ _ h := sane_mul k (sane_const k _) h
  closed := sane_closed hs.world k
  d _ _ := sane_curved hs.world k (hs.curved_partials ..)
  b _ _ := sane_curved hs.world k (hs.curved_fast ..)
  dt _ := sane_deriv hs.world k _
  prim _ := sane_prim hs.world k
  init _ := sane_start hs.world k
  avg _ := Score.avg_induction (fun j _ _ h => sane_avg hs.world k h j)

end

/-! ## Preserving the analytic grading. -/

section

variable {M : Mark w.Sym} (h : FlowMark M)
include h

private lemma curved {F : DifferentialLayer.Der w.Sym} (g : Curved F) {f} (hf : M.ok f) :
    M.ok (fun z => F (f z)) :=
  h.map g.clm (fun a x => (g.shift a x).symm) hf

private lemma avgList (l : List I) {f} (hf : M.ok f) : M.ok (fun z => w.avgList l (f z)) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact h.map (w.avgCL i) (fun a => w.shift_avg a i) ih

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.FlowMark.cell
    (one : M.ok (fun _ => 1)) {J} {s : Score w J} (hs : s.OK) (i) :
    M.CellOK (s.cell i) where
  toLaws := h.toLaws
  one := one
  mul {_ _} := h.mul
  rat a f hf := by
    simpa only [Rat.cast_smul_eq_qsmul] using h.smul (a : 𝓡) hf
  avg {_} := avgList h _
  prim {_} := h.map w.primCL w.shift_prim
  d j {_} := curved h (hs.curved_partials i j)
  b j {_} := curved h (hs.curved_fast i j)

omit h
variable (k : I)

lemma flow (hw : w.OK) : FlowMark (w.prism k) where
  toLaws := laws k
  mul := ok_mul k
  map L e _ hf := by
    rw [ok_grade k hw] at hf ⊢
    exact (grade hw k).marked_map _ L (fun _ x => (e _ x).symm) hf

lemma ok_cell {J} {s : Score w J} (hs : s.OK) (i) : (w.prism k).CellOK (s.cell i) :=
  (flow k hs.world).cell (ok_const k 1) hs i

lemma ok_back (hw : w.OK) (L : DifferentialLayer.State w.Sym →L[𝓡] LayerSplice.Knob w.Sym)
    (comm : ∀ a x, let p := w.shift (Pi.single k a)
      L (DifferentialLayer.mapS p x) =
        (DifferentialLayer.mapV p (L x).1, DifferentialLayer.mapS p (L x).2))
    {f} (hf : (w.prism k).state.ok f) :
    (w.prism k).knob.ok (fun z => L (f z)) := by
  rw [ok_state k hw] at hf
  rw [ok_knob k hw]
  exact (stateGrade hw k).marked_map _ L comm hf

end

/-!
## Safety and projections

Define mode selectors by **finite alias sums** of shifted symbols.
These respect general closed conditions stable by rotation, addition,
and scalar multiplication from the unit ball (no cost even when
sampling larger and larger grids). On the subspace with uniform
standard spectrum (in the sense of the closed span of finite spectra),
they converge to actual projections in symbol norm.
The same norm estimate on modes yields reconstruction.
-/

variable (hw : w.OK) (k : I)

open Finset DFT

variable {f : w.Sym}

lemma tint_safe {s} (h : Tint k s f) : w.Safe k f := by
  exact subset_closure (show f ∈ {g | ∃ s, Tint k s g} from ⟨s, h⟩)

include hw

lemma safe_sane (h : w.Safe k f) : w.Sane k f := by
  refine closure_minimal ?_ (sane_closed hw k) h
  rintro g ⟨_, sp⟩
  exact (sane_iff k).mpr (fun p hp => (sp p hp).band)

private lemma norm_via_lineCF (h : w.Sane k f) {C : ℝ}
    (e : ∀ p ∈ w.S, ∀ m : ℤ, ‖lineCF hw k p m f‖ ≤ C) : ‖f‖ ≤ C :=
  hw.norm_le.mpr fun p hp => by
    simpa using ((sane_iff k).mp h p hp).norm_le (e p hp) 0

private lemma dist_via_lineCF (h : w.Sane k f) {g} (j : w.Sane k g) {C : ℝ}
    (e : ∀ p ∈ w.S, ∀ m : ℤ, ‖lineCF hw k p m f - lineCF hw k p m g‖ ≤ C) : dist f g ≤ C := by
  have sub : w.Sane k (f - g) := by
    rw [sane_iff] at *
    exact fun p hp => (h p hp).sub (j p hp)
  rw [dist_eq_norm]
  exact norm_via_lineCF hw k sub (by simpa only [map_sub])

private lemma safe_tail (h : w.Safe k f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ∈ w.S, ∀ m : ℤ, N < m.natAbs → ‖lineCF hw k p m f‖ ≤ ε := by
  obtain ⟨g, ⟨s, hs⟩, d⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨s.sup id, fun p hp m hm => ?_⟩
  have z : lineCF hw k p m g = 0 :=
    (hs p hp).off m (fun h => hm.not_ge (le_sup (f := id) h))
  have l := norm_lineCF hw k p m (f - g)
  rw [map_sub, z, sub_zero] at l
  exact l.trans (by simpa [dist_eq_norm] using d.le)

private lemma lineCF_move {p} (hp : p ∈ w.S) {m : 𝓡} (hm : m ∈ cInt) (x : 𝓡) (f : w.Sym) :
    lineCF hw k p m (move w k x f) = cchar 1 m x * lineCF hw k p m f := by
  rw [← lineCF_slide hw k hp hm]
  have e (a : 𝓡) : line k p (move w k x f) a = line k (p + x • ea k) f a :=
    (meter_move k hw (line_mem k hp a) f x).trans (by unfold line; rw [add_right_comm])
  simp only [lineCF_apply, e]

omit hw

def filterMode (k : I) (n N : ℕ) : w.Sym →L[𝓡] w.Sym :=
  ∑ j ∈ range (count N), weight {n} N (0 - node N j) • move w k (node N j)

lemma filterMode_apply (n N) (f : w.Sym) :
    filterMode k n N f =
      ∑ j ∈ range (count N), weight {n} N (0 - node N j) • move w k (node N j) f := by
  simp only [filterMode, _root_.sum_apply, smul_apply]

private lemma commute_shift (a b) (f : w.Sym) :
    w.shift a (w.shift b f) = w.shift b (w.shift a f) := by
  rw [w.shift_shift, w.shift_shift, add_comm]

lemma filterMode_comm (n N) (a) (f : w.Sym) :
    w.shift a (filterMode k n N f) = filterMode k n N (w.shift a f) := by
  have e x : w.shift a (move w k x f) = move w k x (w.shift a f) := commute_shift _ _ _
  simp only [filterMode_apply, map_sum, map_smul, e]

private def response (n N : ℕ) (m : 𝓡) : 𝓒 :=
  ∑ j ∈ range (count N), (weight {n} N (0 - node N j) : 𝓒) * cchar 1 m (node N j)

private lemma response_norm (n N) (m) : ‖response n N m‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun _ _ => by
    rw [norm_mul, norm_algebraMap', norm_cchar, mul_one]
    exact norm_weight ..)

private lemma response_low {n N} (hn : n ≤ N) (m : ℤ) (hm : m.natAbs ≤ N) :
    response n N m = if m.natAbs = n then 1 else 0 := by
  rw [response, weighted _ _ (by simpa) _ _ hm]
  simp

include hw

private lemma lineCF_filter (n N) {p} (hp : p ∈ w.S) {m} (hm : m ∈ cInt) (f : w.Sym) :
    lineCF hw k p m (filterMode k n N f) = response n N m * lineCF hw k p m f := by
  simp only [response, sum_mul, filterMode_apply, map_sum, map_smul, lineCF_move hw k hp hm,
    Algebra.smul_def _ (cchar _ _ _ * _), mul_assoc]

private lemma filter_sane (n N) (h : w.Sane k f) : w.Sane k (filterMode k n N f) := by
  rw [sane_lineCF hw] at h ⊢
  intro p hp m hm ne
  rw [lineCF_filter _ _ _ _ hp hm, h p hp m hm ne, mul_zero]

/-- Mode projection (correct on safe inputs). -/
def project (n : ℕ) (f : w.Sym) : w.Sym :=
  limUnder atTop (fun N => filterMode k n N f)

lemma tendsto_project (h : w.Safe k f) (n) :
    Tendsto (fun N => filterMode k n N f) atTop (𝓝 (project k n f)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr (fun ε hε => ?_)))
  obtain ⟨M, e⟩ := safe_tail hw k h (half_pos hε)
  have ok N := filter_sane hw k n N (safe_sane hw k h)
  refine ⟨max M n, fun j hj l hl =>
    (dist_via_lineCF hw k (ok j) (ok l) ?_).trans_lt (half_lt_self hε)⟩
  intro p hp m
  simp only [lineCF_filter _ _ _ _ hp (intCast_mem _ _)]
  by_cases hm : M < m.natAbs
  · rw [← sub_mul, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (e p hp m hm)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (response_norm ..) (by rw [norm_neg]; exact response_norm ..))
  · rw [response_low (by omega) m (by omega), response_low (by omega) m (by omega),
      sub_self, norm_zero]
    exact (half_pos hε).le

private lemma lineCF_project (h : w.Safe k f) (n) {p} (hp : p ∈ w.S) (m : ℤ) :
    lineCF hw k p m (project k n f) = if m.natAbs = n then lineCF hw k p m f else 0 := by
  refine tendsto_nhds_unique (((lineCF ..).continuous.tendsto _).comp (tendsto_project hw k h n))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop m.natAbs]
  intro N hn hm
  rw [Function.comp_apply, lineCF_filter _ _ _ _ hp (intCast_mem _ _), response_low hn _ hm]
  simp

lemma project_tint (h : w.Safe k f) (n) : Tint k {n} (project k n f) := by
  have sane : w.Sane k (project k n f) :=
    (sane_closed hw k).mem_of_tendsto (tendsto_project hw k h n)
      (.of_forall (fun _ => filter_sane hw k _ _ (safe_sane hw k h)))
  exact fun p hp => ⟨(sane_iff k).mp sane _ hp, fun m hm =>
    (lineCF_project hw k h n hp m).trans (ite_eq_right (by simpa using hm))⟩

lemma tint_partial (h : w.Safe k f) (s : Finset ℕ) :
    Tint k s (∑ n ∈ s, project k n f) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact (grade hw k).zero
  | @insert n s hn ih =>
    rw [sum_insert hn]
    exact (grade hw k).add
      ((grade hw k).mono (project_tint hw k h n) (by simp))
      ((grade hw k).mono ih (subset_insert ..))

lemma reconstruct (h : w.Safe k f) : HasSum (fun n => project k n f) f := by
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  obtain ⟨M, e⟩ := safe_tail hw k h (half_pos hε)
  refine ⟨range (M + 1), fun s hs => ?_⟩
  have ok := safe_sane hw k (tint_safe k (tint_partial hw k h s))
  refine (dist_via_lineCF hw k ok (safe_sane hw k h) ?_).trans_lt (half_lt_self hε)
  intro p hp m
  simp only [map_sum, lineCF_project hw k h _ hp, sum_ite_eq]
  split
  · rw [sub_self, norm_zero]
    exact (half_pos hε).le
  · rename_i he
    rw [zero_sub, norm_neg]
    exact e p hp m (lt_of_not_ge (fun h => he (hs (mem_range.mpr (by omega)))))

variable {g : w.Sym}

omit hw

private lemma safe_mul (hf : w.Safe k f) (hg : w.Safe k g) : w.Safe k (f * g) := by
  refine map_mem_closure₂ continuous_mul hf hg ?_
  rintro a ⟨s, hs⟩ b ⟨t, ht⟩
  refine ⟨range (s.sup id + t.sup id + 1), tint_mul k hs ht ?_⟩
  intro m n hm hn
  have e := le_sup (f := id) hm
  have e' := le_sup (f := id) hn
  exact mem_range.mpr (Nat.lt_succ_of_le ((Int.natAbs_add_le ..).trans (Nat.add_le_add e e')))

private lemma safe_add (hf : w.Safe k f) (hg : w.Safe k g) : w.Safe k (f + g) := by
  refine map_mem_closure₂ continuous_add hf hg ?_
  rintro a ⟨s, hs⟩ b ⟨t, ht⟩
  exact ⟨s ∪ t, fun p hp =>
    Spectrum.add ((hs p hp).mono subset_union_left) ((ht p hp).mono subset_union_right)⟩

include hw

private lemma safe_map (L : w.Sym →L[𝓡] w.Sym)
    (e : ∀ a x, w.shift a (L x) = L (w.shift a x)) (hf : w.Safe k f) :
    w.Safe k (L f) := by
  refine map_mem_closure L.continuous hf ?_
  rintro a ⟨s, hs⟩
  exact ⟨s, (grade hw k).map (grade hw k) L (fun _ x => (e _ x).symm) hs⟩

private lemma safe_curved {F : DifferentialLayer.Der w.Sym}
    (g : Curved F) (hf : w.Safe k f) : w.Safe k (F f) :=
  safe_map hw k g.clm (fun a x => (g.shift a x).symm) hf

private lemma safe_indep (h : A.Indep k f) : w.Safe k f :=
  tint_safe k ((indep_tint k hw).mp h)

lemma safeKit : SafeKit w k where
  closed := isClosed_closure
  const a := safe_indep hw k ((Label.constant a).indep k)
  add := safe_add k
  mul := safe_mul k
  shift a := safe_map hw k (slide w a) (fun _ => commute_shift _ _)
  avg j := safe_map hw k (w.avgCL j) (fun a => w.shift_avg a j)
  anti j := safe_map hw k (w.antiCL j) (fun a => w.shift_anti a j)
  prim := safe_map hw k w.primCL w.shift_prim
  dx j := safe_curved hw k (.dxLabel j)
  da j := safe_curved hw k (.daAngle j)
  indep := safe_indep hw k
  sane := safe_sane hw k

end PressureFeedback.Asymptotic.Prism

end

end OAI.MathematicalPhysics.NavierStokes
