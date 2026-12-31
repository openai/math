module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Staff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.InkCal.CalLocal

-- internal

/-!
# Punctured subprincipal calculus

This API certifies *local* operator expansions through
two terms. With finite propagation it gives positivity in *global* quadratic
forms whose leading order may cancel on taking real part.

Here ℓ counts propagation budget; leaf 1; compose by sum; may use through 6.
The estimates are stated for positive period k (in fact trivial at zero
with zero-period sums when the form definition applies).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

open scoped Matrix.Norms.Elementwise

open InkCal -- internal

open Torus (cvol) -- internal

/-- A localizable operator with its subprincipal sheet.
m,c are order and amplitude. -/
def Cal (r : DSS.Regime) (k : ℋ ℕ) (ℓ : ℕ) (m : ℝ) (c : ℋ ℝ)
    (F : ℋ (Met → Met)) (a : ℋ (Loc → Sheet)) : Prop := /-impl-/
  ∃ w : ℋ Book, Local r k ℓ m c F a w

/-- A localizable quadratic form with its subprincipal sheet. -/
def Form (r : DSS.Regime) (k : ℋ ℕ) (m : ℝ) (c : ℋ ℝ)
    (Q : ℋ (Met → ℝ)) (a : ℋ (Loc → Sheet)) : Prop := /-impl-/
  ∃ w : ℋ Book,
    (∀ i : ℋ ℤ, Expansion r m c (w i)) ∧
    (∀ i : ℋ ℤ, Ev (Matches (w i) i a)) ∧
    ∀ f : ℋ Met, Ev (Test k f) →
      Ev (cvol 4 * Q f = ∑ i ∈ Finset.range k, score (w i).full (sample i f))

variable {r : DSS.Regime} {k : ℋ ℕ} {ℓ ℓ' : ℕ} {m n : ℝ} {c d : ℋ ℝ}

theorem Sharp.cal_op {p : ℋ (Loc → Staff)}
    (hp : Sharp r m c p) (hr : Ev (Reality k p)) :
    Cal r k 1 m c (op p) (left p) := /-impl-/
  ⟨_, local_left matrixSplit matrixL hp hr (Ev.all (matrix_assembly p))⟩

theorem Sharp.cal {p : ℋ (Loc → ℂ)}
    (hp : Sharp r m c p) (hr : Ev (DSS.realSym p ∧ DSS.echoSym k p)) :
    Cal r k 1 m c (DSS.op p) (scalar p) := /-impl-/ by
  simp_rw [← scalar_left]
  exact ⟨_, local_left scalarSplit scalarL hp (hr.mono fun h => scalar_reality h)
    (Ev.all (scalar_assembly p))⟩

theorem cal_sub {p : ℋ (Loc → Staff)}
    (hp : r.S (m-1) c p) (hr : Ev (Reality k p)) :
    Cal r k 1 m c (op p) (fun z => Sheet.sub (p z)) := /-impl-/
  ⟨_, local_low matrixSplit matrixL hp hr (Ev.all (matrix_assembly p))⟩

theorem cal_sub_scalar {p : ℋ (Loc → ℂ)}
    (hp : r.S (m-1) c p) (hr : Ev (DSS.realSym p ∧ DSS.echoSym k p)) :
    Cal r k 1 m c (DSS.op p) (fun z => Sheet.sub (p z • 1)) := /-impl-/
  ⟨_, local_low scalarSplit scalarL hp (hr.mono fun h => scalar_reality h)
    (Ev.all (scalar_assembly p))⟩

variable {F G : ℋ (Met → Met)} {Q P : ℋ (Met → ℝ)} {a b : ℋ (Loc → Sheet)}

theorem Cal.comp (ha : Cal r k ℓ m c F a) (hb : Cal r k ℓ' n d G b) :
    Cal r k (ℓ+ℓ') (m+n) (c*d) (F ∘ G) (fun z => Sheet.hash (a z) (b z)) := /-impl-/ by
  obtain ⟨w, h⟩ := ha
  obtain ⟨v, h'⟩ := hb
  exact ⟨_, h.comp h'⟩

-- begin internal

private lemma sample_rich {f : ℋ Met} (hf : Ev (Test k f)) (i : ℋ ℤ) : Rich (sample i f) :=
  rich_of_quick (hf.mono fun hf => input_quick hf DSS.window_χBig i)

-- end internal

/-- Localize the pairing. Algebraically the two placements of the shutter
represent the same global form, and their average has a simple sheet. -/
theorem Cal.form (ha : Cal r k ℓ m c F a) (hb : Cal r k ℓ' n d G b)
    (hl : ℓ ≤ 6 := by decide) (hl' : ℓ' ≤ 6 := by decide) :
    Form r k (m+n) (c*d) (fun f => pair k (F f) (G f))
      (fun z => Sheet.test z.1 (a z) (b z)) := /-impl-/ by
  obtain ⟨w, h⟩ := ha
  obtain ⟨v, h'⟩ := hb
  have he := fun i : ℋ ℤ => sandwich_expansion (h.expand i) (h'.expand i)
  refine ⟨fun i => average (sandwich (w i) (v i)),
    fun i => (he i).average', fun i => ?_, fun f hf => ?_⟩
  · evt [h.align i, h'.align i] with ha hb
    exact ha.matches hb
  have hid : Ev (∀ i, score (average (sandwich (w i) (v i))).full (sample i f) =
      (1/2 : ℝ) *
        (innerR (Snapshot.preview w i f)
            (run (pane volumePane).full (Snapshot.vignette v i f)) +
          innerR (Snapshot.vignette w i f)
            (run (pane volumePane).full (Snapshot.preview v i f)))) := by
    rw [Ev.forall_iff]; intro i
    have hx := sample_rich hf i
    have hy : Rich (input shutter i f) :=
      rich_of_quick (hf.mono fun hf => input_quick hf win_shutter i)
    evt [hf, score_average (he i) hx,
      sandwich_pair (h.expand i) (h'.expand i) hx hy,
      sandwich_pair (h.expand i) (h'.expand i) hy hx] with hf h₁ h₂ h₃
    rw [h₁, pane_shutter hf i, h₂, h₃]; rfl
  evt [hid, h.snapshot hl, h'.snapshot hl', hf] with hid hw hv hf
  simp_rw [hid]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    ← hw.pair_identity hv hf, ← hw.pair_identity' hv hf]
  ring

theorem Cal.mono (ha : Cal r k ℓ m c F a) (hl : ℓ ≤ ℓ') (hm : m ≤ n) (hc : r.g.Dom c d) :
    Cal r k ℓ' n d F a := /-impl-/ by
  obtain ⟨w, h⟩ := ha
  exact ⟨w, h.mono hl hm hc⟩

theorem Cal.add (ha : Cal r k ℓ m c F a) (hb : Cal r k ℓ m c G b) :
    Cal r k ℓ m c (F+G) (a+b) := /-impl-/ by
  obtain ⟨w, h⟩ := ha
  obtain ⟨v, h'⟩ := hb
  exact ⟨_, h.add h'⟩

theorem Cal.zero : Cal r k ℓ m c 0 0 := /-impl-/
  ⟨_, .zero⟩

theorem Form.mono (ha : Form r k m c Q a) (hm : m ≤ n) (hc : r.g.Dom c d) :
    Form r k n d Q a := /-impl-/ by
  obtain ⟨w, h, hm', he⟩ := ha
  exact ⟨w, fun i => (h i).mono hm hc, hm', he⟩

theorem Form.add (ha : Form r k m c Q a) (hb : Form r k m c P b) :
    Form r k m c (Q+P) (a+b) := /-impl-/ by
  obtain ⟨w, h, hm, he⟩ := ha
  obtain ⟨v, h', hm', he'⟩ := hb
  refine ⟨w+v, fun i => (h i).add (h' i), fun i => ?_, fun f hf => ?_⟩
  · evt [hm i, hm' i] with hm hm'
    exact hm.add hm'
  have hv : Ev (∀ i,
      score (w i + v i).full (sample i f) =
        score (w i).full (sample i f) + score (v i).full (sample i f)) :=
    Ev.forall_iff.mpr fun i => score_add (sample_rich hf i) (h i).full (h' i).full
  evt [hv, he f hf, he' f hf] with hv he he'
  simp only [Pi.add_apply, mul_add, he, he', hv, Finset.sum_add_distrib]

open Torus (br)

-- begin internal

private lemma rearrange {v e b x d q C y : ℝ} (hp : 0 < v)
    (h : e * (b*x) - v*q ≤ d*(C*y)) :
    e*b/v*x - (C/v*d)*y ≤ q := by
  field_simp; linarith only [h]

/-- Uniformize the losses on a patch, then sum the estimates. -/
private theorem collect
    {w : ℋ Book} {s t η β : ℝ} (hη : 0 ≤ η)
    (hb : ∀ {κ : ℕ} {f : Met}, Test κ f →
      β * Mn κ s f ^ 2 ≤
        ∑ i ∈ Finset.range κ, VectorScale.norm s (input DSS.χ i f) ^ 2)
    (he : ∀ f : ℋ Met, Ev (Test k f) →
      Ev (cvol 4 * Q f = ∑ i ∈ Finset.range k, score (w i).full (sample i f)))
    (h : ∀ (i : ℋ ℤ) (x : ℋ Data), Rich x →
      r.g.Dom
        (max (η * VectorScale.norm s (run (pane DSS.χ).full x) ^ 2 - score (w i).full x) 0)
        (c * VectorScale.norm t x ^ 2)) :
    ∃ C : ℋ ℝ, r.g.Dom C c ∧ Ev (∀ f, Test k f →
      (η * β / cvol 4) * Mn k s f ^ 2 - C * Mn k t f ^ 2 ≤ Q f) := by
  obtain ⟨D, hD, hupper⟩ := sample_upper t
  obtain ⟨d, hd, hl⟩ := Gauge.Dom.uniform (G := r.g) (I := ℤ × Met) (E := ℝ)
    (p := fun v : ℤ × Met => Test k v.2)
    (x := fun v => max
      (η * VectorScale.norm s (run (pane DSS.χ).full (sample v.1 v.2)) ^ 2 -
        score (w v.1).full (sample v.1 v.2)) 0)
    (a := fun v => c * VectorScale.norm t (sample v.1 v.2) ^ 2)
    (fun (v : ℋ (ℤ × Met)) hv => h v.1 _ (sample_rich hv v.1))
  refine ⟨(D / cvol 4) * (d * |c|),
    (((hd.mul_real (Gauge.Dom.refl (a := c)).norm).congr_right
      (Ev.all (one_mul _))).const_mul _), ?_⟩
  rw [Ev.forall_iff]; intro f
  rw [Ev.imp_iff]; intro hf
  evt [hf, he f hf, hl] with hf he hl
  have hs :=
    calc
      η * (β * Mn k s f ^ 2) - cvol 4 * Q f ≤
          η * (∑ i ∈ Finset.range k, VectorScale.norm s (input DSS.χ i f) ^ 2) -
            cvol 4 * Q f := sub_le_sub_right (mul_le_mul_of_nonneg_left (hb hf) hη) _
      _ ≤ d * |c| * ∑ i ∈ Finset.range k, VectorScale.norm t (sample i f) ^ 2 := by
        rw [he, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h := hl.2 ((i : ℤ), f) hf
        dsimp only at h
        rw [pane_χ hf, Real.norm_of_nonneg (le_max_right _ _), abs_mul, abs_pow,
          sq_abs, ← mul_assoc] at h
        exact (le_max_left _ _).trans h
      _ ≤ d * |c| * (D * Mn k t f ^ 2) := mul_le_mul_of_nonneg_left (hupper hf)
          (mul_nonneg (zero_le_one.trans hl.1) (abs_nonneg _))
  exact rearrange (Torus.cvol_pos 4) hs

-- end internal

/-- Perturbative estimate, allowing a little extra order. -/
theorem Form.bound (ha : Form r k m c Q a)
    (hk : Ev (0 < k))
    (s : ℝ) (hm : m ≤ 2*s + 1 + (r.ρ - r.δ))
    (ha₀ : Ev (∀ z : Loc, z.1 ≠ 0 → star (a z).a = -(a z).a))
    (ha₁ : Ev (∀ z : Loc, z.1 ≠ 0 → ∀ v,
      -|c| * br z.2 ^ (2*s) * (∑ i, ‖v i‖ ^ 2) ≤
        (dotProduct (star v) ((a z).q.mulVec v)).re)) :
    ∃ C : ℋ ℝ, r.g.Dom C c ∧ Ev (∀ f, Test k f →
      -C * Mn k s f ^ 2 ≤ Q f) := /-impl-/ by
  let _ := hk -- period zero is harmless in this local estimate
  have hform := ha.mono (show m ≤ 2*s + gain r + 1 by unfold gain; linarith only [hm]) .refl
  obtain ⟨w, h, hmatch, he⟩ := hform
  obtain ⟨b, _, hb⟩ := input_lower s
  obtain ⟨C, hC, hq⟩ := collect (r := r) (c := c) (t := s) (η := 0) le_rfl hb he
    (fun i x hx => by
      simp only [zero_mul, zero_sub]
      exact matched_bound (h i) (hmatch i) ha₀ hx ha₁)
  simp only [zero_mul, zero_div, zero_sub, ← neg_mul] at hq
  exact ⟨C, hC, hq⟩

/-- Coercive modulo compact errors in the ordinary calculus.
The leading lower-bound constant is independent of upper seminorms. -/
theorem form_positive (s δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (k : ℋ ℕ) (Q : ℋ (Met → ℝ)) (a : ℋ (Loc → Sheet)),
      Ev (0 < k) →
      Form (DSS.standard ordinary) k (2*s+1) 1 Q a →
      Ev (∀ z : Loc, z.1 ≠ 0 → star (a z).a = -(a z).a) →
      (∃ R : ℝ, Ev (∀ z : Loc, z.1 ≠ 0 → R ≤ br z.2 → ∀ v,
        δ * br z.2 ^ (2*s) * (∑ i, ‖v i‖ ^ 2) ≤
          (dotProduct (star v) ((a z).q.mulVec v)).re)) →
      ∃ C : ℝ, Ev (∀ f, Test k f →
        η * Mn k s f ^ 2 - C * Mn k (s-0.5) f ^ 2 ≤ Q f) := /-impl-/ by
  obtain ⟨η, hη, hpos⟩ := matched_positive s δ hδ
  obtain ⟨b, hb, hb'⟩ := input_lower s
  refine ⟨η * b / cvol 4, div_pos (mul_pos hη hb) (Torus.cvol_pos _), ?_⟩
  rintro k Q a _ ⟨w, h, hmatch, he⟩ ha₀ ⟨R, ha₁⟩
  obtain ⟨C, hC, hq⟩ := collect (r := std) (c := 1) (t := s - 0.5) hη.le hb' he
    (fun i _ hx => hpos (h i) (hmatch i) ha₀ hx ha₁)
  obtain ⟨D, hD⟩ := hC
  simp only [Real.norm_eq_abs, abs_one, mul_one] at hD
  refine ⟨D, ?_⟩
  evt [hD, hq] with hD hq
  intro f hf
  exact (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hD) (sq_nonneg _))).trans (hq f hf)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
