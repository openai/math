module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Advance

/-!
# Colength and remainder

Pass to general tests. Locally one takes an increasing join at the
output. In windows this is replaced by a remainder estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Filter MeasureTheory Reading VerticalSystem
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]
variable {K : Plane → Submodule (AinfC p) (X → AinfC p)}

section Local
variable {c : LocalScene p N} {L : Type} [Finite L] [Nonempty L] {s : State c.D.data L} {x : L → X}

lemma colength (hx : c.Held s (0,t) x) {ι : Type} [Finite ι]
    {r : ι → Reading p X} {f : ι → Plane → ℝ}
    (hr : ∀ i, (r i).Valid) (hf : ∀ i, IsDepth (f i))
    (hb : ∀ i q, K q ≤ (r i).ball (f i q)) :
    s.gap (⨆ i, (c.test a t (r i) (f i)).pull x) ≤
    ∫⁻ q, (c.spectrum s).capacity a t x q (K q) ∂Λ Plane := by
  choose v hv using fun i => exists_wave (target_lsc (hf i))
  have eq i := ((hv i).realizes (a:=a) (t:=t) (c:=c) (hr i)).eq
  simp only [eq, State.pull_iSup]
  let z i n := (part c a t (r i) (v i n)).pull x
  have hm : Monotone (fun n => ⨆ i, z i n) :=
    fun _ _ h => iSup_mono fun i => State.pull_mono x (part_mono _ _ _ _ ((hv i).mono h))
  rw [iSup_comm,s.gap_iSup_of_directed _ hm.directed_le]
  refine iSup_le fun n => ?_
  have e : c.constState (⨆ i, z i n) = ⨆ i, c.constState (z i n) := by
    funext; rw [iSup_apply]; rfl
  rw [← c.gap_const,e]
  have g i : Advance a t x K (c.constState (z i n)) :=
    advance_part (w:=c.window) (hr i) (hb i) ((hv i).le n)
  exact (advance_join g).le hx

lemma colength_balls (hx : c.Held s (0,t) x) {ι : Type} [Finite ι]
    {r : ι → Reading p X} {f : ι → Plane → ℝ}
    (hr : ∀ i, (r i).Valid) (hf : ∀ i, IsDepth (f i)) :
    s.gap (⨆ i, (c.test a t (r i) (f i)).pull x) ≤
    ∫⁻ q, (c.spectrum s).capacity a t x q (balls r (fun i => f i q)) ∂Λ Plane :=
  colength hx hr hf (fun i _ => iInf_le _ i)

/-- Error in completing a wave, given a baseline. -/
def error (mass : ℝ) (f g : Plane → ℝ) (v : Finset Patch) : ℝ≥0∞ :=
  ENNReal.ofReal mass * ∫⁻ q, target f q - max (target g q) (hull v q) ∂Λ Plane

variable {g : Plane → ℝ}

lemma remainder (hr : r.Valid) (hf : IsDepth f) (hg : IsDepth g)
    (h : (c.test a t r g).pull x ≤ s)
    {v} (hv : (part c a t r v).pull x ≤ s) :
    s.gap ((c.test a t r f).pull x) ≤ error r.weight f g v := by
  have h₁ := (local_iff hr hg).mp h
  have h₂ := (part_le hr v).mp hv
  have cost := colength (a:=a) (K:=fun q => r.ball (f q)) h₂.1
    (fun _ : Unit => hr) (fun _ => hf) (fun _ _ => le_rfl)
  rw [iSup_const] at cost
  refine cost.trans ?_
  rw [error,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_ne_zero.mono fun q hq => ?_)
  exact (Capacity.ball_cost _ hr _).trans (mul_le_mul' le_rfl
    (tsub_le_tsub_left (max_le (h₁.2 q hq) (h₂.2 q)) _))

omit [VerticalSystem] [VerticalSystem.Law] [DigitLaws] [ProfileAPI] in
lemma Wave.error_tendsto {v} (hw : Wave (target f) v) (mass : ℝ)
    (hf : IsDepth f) (hg : IsDepth g)
    (hi : Integrable (fun q => (f q - (g q)⁺)⁺) (Λ Plane)) :
    Tendsto (fun n => error mass f g (v n)) atTop (𝓝 0) := by
  have hb : (∫⁻ q, target f q - target g q ∂Λ Plane) ≠ ∞ := by
    simpa only [target,depth_ofReal_posPart, ENNReal.ofReal_sub _ (posPart_nonneg _)]
      using ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ => posPart_nonneg _)).mp
        hi.hasFiniteIntegral).ne
  have H := hw.deficit (b:=target f) (g:=target g) (Measure.AbsolutelyContinuous.refl _)
    hf.measurable_ofReal hg.measurable_ofReal (fun _ => ENNReal.ofReal_ne_top) hb
  simp only [tsub_eq_zero_of_le (le_max_right _ _), lintegral_zero] at H
  simpa [error] using ENNReal.Tendsto.const_mul H (.inr (ENNReal.ofReal_ne_top (r:=mass)))

end Local

variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}

lemma window_error (hr : r.Valid) (hf : IsDepth f) {g} (hg : IsDepth g)
    (h : w.Free s (w.pull x (w.test a t r g)))
    {v} (hv : w.pull x (fun n => part (w.c n) a t r v) ≤ s) :
    w.gap s (w.pull x (w.test a t r f)) ≤ error r.weight f g v := by
  let s' := s ⊔ w.pull x (w.test a t r g)
  have hs : w.Free s s' := w.free_sup.mpr ⟨.refl ..,h⟩
  refine (hs.gapLim_left _).trans (State.gapLim_le (.of_forall fun n => ?_))
  exact remainder hr hf hg le_sup_right ((hv n).trans le_sup_left)

lemma window_colength (hx : w.Held s (0,t) x) {ι : Type} [Finite ι]
    {r : ι → Reading p X} {f : ι → Plane → ℝ}
    (hr : ∀ i, (r i).Valid) (hf : ∀ i, IsDepth (f i))
    (ha : ∀ i, w.Affordable s a t x (r i) (f i)) :
    w.gap s (⨆ i, w.pull x (w.test a t (r i) (f i))) ≤
    ∫⁻ q, (w.spectrum s).capacity a t x q (Reading.balls r (fun i => f i q)) ∂Λ Plane := by
  choose g hg free hi using ha
  choose v hv using fun i => exists_wave (target_lsc (hf i))
  let := Fintype.ofFinite ι
  let K q := Reading.balls r (fun i => f i q)
  let D n i := error (r i).weight (f i) (g i) (v i n)
  have ht : Tendsto (fun n => ∑ i, D n i) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (hv i).error_tendsto (r i).weight (hf i) (hg i) (hi i)
  change _ ≤ pot a t x K s
  rw [← add_zero (pot ..)]
  refine ge_of_tendsto' (ht.const_add _) fun n => ?_
  let z i := w.pull x (fun j => part (w.c j) a t (r i) (v i n))
  refine (w.gap_triangle _ (s ⊔ ⨆ i, z i) _).trans (add_le_add ?_ ?_)
  · exact (State.gapLim_sup ..).le.trans ((advance_join fun i =>
      advance_part (hr i) (fun _ => iInf_le _ i) ((hv i).le n)).le hx)
  · refine (gap_family _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact window_error (hr i) (hf i) (hg i)
      ((free i).mono le_sup_left le_rfl) ((le_iSup z i).trans le_sup_right)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
