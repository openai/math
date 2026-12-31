module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Gain
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Soft
public import OAI.NumberTheory.Langlands.BlochKato.Ding

/-!
# Equivalence of the span read with full translate asymptotics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model} {p : Nat.Primes}

namespace Permit

local notation "ofR" => ENNReal.ofReal

private theorem pick {α : Type} [MeasurableSpace α] {μ : Measure α}
    {L : Filter ℝ} [L.NeBot] (le : L ≤ atTop) (f : ℝ → α → ℝ≥0∞)
    (fm : ∀ t, AEMeasurable (f t) μ)
    (d : Tendsto (fun t => ∫⁻ z, f t z ∂μ) L (𝓝 0)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ᵐ z ∂μ,
      Tendsto (fun n => f (T n) z) atTop (𝓝 0) := by
  obtain ⟨e,ep,es⟩ := ENNReal.exists_pos_sum_of_countable (ε := ⊤) (by simp) ℕ
  have h (n : ℕ) : ∃ t, (n:ℝ) ≤ t ∧ (∫⁻ z, f t z ∂μ) < e n :=
    (((eventually_ge_atTop (n:ℝ)).filter_mono le).and
      (d.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr (ep n))))).exists
  choose T t v using h
  refine ⟨T, tendsto_atTop_mono t tendsto_natCast_atTop_atTop, ?_⟩
  have fin : (∫⁻ z, ∑' n, f (T n) z ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun n => fm (T n))]
    exact (ENNReal.tsum_le_tsum (fun n => (v n).le)).trans_lt es
  filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun n => fm (T n))) fin.ne]
    with z hz
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne

variable {b : Basin F p} {k : PhasePair G p → F}
  {P : SimpleFunc (PhasePair G p) (Curve b.m)}

def Full (R : Radar F) (b : Basin F p) (P : PhasePair G p → Curve b.m)
    (k : PhasePair G p → F) : Prop :=
  ∀ᵐ z ∂legMeasure G p, ∀ s : b.m.Index,
    Trail s.val (fun t => R.j p z (F.triangle p s.val t (k z))
      (b.Y z s (t+(P z).eval s.val))) 0 0


theorem Allowed.le (hk : Allowed R M k) : ∀ᵐ z ∂legMeasure G p, k z ≤ M.val := by
  obtain ⟨_,_,h⟩ := hk.rectangle
  exact h.mono fun _ v => v.2

private theorem measurable (jet : R.JetLaws) (hp : p ∈ B.good)
    (h : Centered R M b) (hk : Allowed R M k)
    {s : b.m.Index} {t} (l : SimpleFunc (PhasePair G p) (Band s.val t)) :
    AEMeasurable (fun z => ofR (s.val/t) * R.j p z (span p (l z) (k z))
      (b.Y z s (t+(P z).eval s.val))) (legMeasure G p) :=
  aemeasurable_const.mul ((hk.soft.span l jet hp).gap
    (Soft.bind P (x := fun a z => b.Y z s (t+a.eval s.val)) (fun _ => h.soft _ _)) jet hp)

section
open Section.Fam
variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

theorem full (jet : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (h : Centered R M b) (hk : Allowed R M k) (r : Read R b P k) : Full R b P k := by
  obtain ⟨L,nb,le,d⟩ := r
  obtain ⟨c,bnd⟩ := h.bounded
  refine ae_all_iff.mpr fun s => ?_
  let f (z : PhasePair G p) (t : ℝ) := R.j p z (F.triangle p s.val t (k z))
    (b.Y z s (t+(P z).eval s.val))
  have upper (δ : ℝ) (hd : 0 < δ) :
      ∀ᵐ z ∂legMeasure G p, ∀ u, Trail s.val (f z) 0 u → u ≤ δ := by
    choose l v using net F p s.pos hd
    let ls (t : ℝ) := SimpleFunc.const (PhasePair G p) (l t)
    obtain ⟨T,lim,de⟩ := pick le _ (fun t => measurable (P := P) jet hp h hk (ls t))
      (d s ls)
    filter_upwards [de,bnd,h.floats] with z hz hb hr
    exact fun _ tr => grid_limit hd (hb s) (jet.film_model hp z hm) s.pos (hr s).rolls tr
      l (fun t ht => v t ht _) lim hz
  obtain ⟨u,_,up,ut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  filter_upwards [ae_all_iff.mpr (fun n => upper _ (up n)), bnd, h.floats, hk.le] with z hz hb hr hl
  obtain ⟨w,t⟩ := gain (hb s) (jet.film_model hp z hm) s.pos (hr s).rolls hl ((P z).eval s.val)
  exact t.cast rfl ((ge_of_tendsto' ut (fun n => hz n w t)).antisymm (t.nonneg s.pos))

end


private theorem slab {s t e : ℝ} {g : Gap F} {x : F} (f : Film g p x 1)
    (hs : 0 < s) (ht : 1 ≤ t) (he : 0 ≤ e) :
    ofR (s/t) * g (F.triangle p s t x) (F.triangle p s (t+e) x) ≤ ofR (e+e^2) := by
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [← ENNReal.add_le_add_iff_right
    (show ofR (s/t) * g x (F.triangle p s t x) ≠ ⊤ from by
      rw [f.triangle hs tp.le]; exact ENNReal.mul_ne_top (by simp) (by simp))]
  rw [add_comm, ← mul_add, g.add (F.triangle_le ..)
    (F.triangle_anti p s (le_add_of_nonneg_right he) _), f.triangle hs (by positivity),
    f.triangle hs tp.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg e)]


open Section.Fam
variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

theorem read (jet : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible)
    (h : Centered R M b) (hk : Allowed R M k) (r : Full R b P k) : Read R b P k := by
  refine ⟨atTop, inferInstance, le_rfl, fun s l => ?_⟩
  obtain ⟨c,bnd⟩ := h.bounded
  obtain ⟨e,ev⟩ := (P.map (fun a => a.eval s.val + c)).exists_forall_le
  let d := max e 0
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ : PhasePair G p, 0 ∂legMeasure G p by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ofR (d+d^2))
    (.of_forall fun t => measurable jet hp h hk _) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    filter_upwards [bnd,hk.le] with z hb hl
    refine le_trans (mul_le_mul' le_rfl ((R.j p z).mono
      ((span_le s.pos _).trans (F.triangle_mono p _ _ hl)) ?_))
      (slab (jet.film_model hp z hm) s.pos ht (le_max_right ..))
    refine (F.triangle_anti p _ ?_ _).trans (hb s _).1
    rw [add_assoc]
    exact add_le_add le_rfl ((ev z).trans (le_max_left ..))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  · filter_upwards [r] with z hz
    have w := (hz s).enn_limit s.pos
    rw [ENNReal.ofReal_zero] at w
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
      (fun _ => zero_le) (fun _ => mul_le_mul' le_rfl ((R.j p z).mono_left (span_le s.pos _)))

end Permit

end OAI.NumberTheory.Langlands.BlochKato.Sheets
