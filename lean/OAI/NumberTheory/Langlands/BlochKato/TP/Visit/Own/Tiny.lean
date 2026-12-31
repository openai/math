module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Margin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Neon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Whole
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets

/-!
# The fee at infinity is invisible

We are aiming to propagate blindness (via finite shaves) from vertex y
to vertex x on our zoom equations.
There may be a tiny cost for pushing the test at x; the `tiny` lemma
allows us to compensate by going up to a positive-width
price (just above the zero-width boundary). We can prove an actual
vanishing, even on a growing batch, via the whole batch length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open _root_.Filter Studio Scale Gait
open scoped Studio.Slices Studio.RowGrowth
open scoped _root_.Topology
open Function

section

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private def block (d : Desk K) (x : ℕ) (r : ℝ) : Paint K :=
  rect (d.zero x) + mark x (Pole.pin K (r • Pin.base (.infinite default)))

private theorem width (d : Desk K) (P : Packets K) (x : ℕ) (r : ℝ) (i : ℕ) :
    (P.bed d.b).w (block d x r) i = if i = x then r else d.width i := by
  rw [block, Bed.w_add, Bed.w_rect]
  by_cases h : i = x
  · simp [h, d.zero_width]
  · simp [h, Desk.zero, Desk.width]

private theorem vol (d : Desk K) (P : Packets K) (pos : ∀ i, 0 < d.b i) (x : ℕ) :
    ∃ C, ∀ r : ℝ, 0 ≤ r → Raw.vol P d.b (block d x r) = r * C := by
  let s := d.v.support.erase x
  refine ⟨(d.b x)⁻¹ * ∏ i ∈ s, max (d.width i) 0 / d.b i, fun r hr => ?_⟩
  unfold Raw.vol
  simp only [width]
  rw [finprod_eq_prod_of_mulSupport_subset (s := insert x s)]
  · rw [Finset.prod_insert (by simp [s]), ite_eq_left rfl, max_eq_left hr, div_eq_mul_inv, ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1])
  · intro i hi
    by_contra hx
    simp only [Finset.mem_coe, Finset.mem_insert, s, Finset.mem_erase, Finsupp.mem_support_iff,
      not_or, not_and, not_not] at hx
    exact hi (by simp [hx.1, Desk.width, hx.2 hx.1, (pos i).le, (pos i).ne'])

variable {I : Batch} {d : Desk K}

private theorem gap (h : d.Valid) (x : ℕ) (t : ℝ) (ht : d.width x ≤ t) :
    HP.const I (d.flush x t) ⊓ tagInf = 0 := by
  have ht0 : 0 ≤ (HB.const I t) :=
    HB.nonneg_const ((h.warm x).le.trans ht)
  have e : HP.const I (d.flush x t) ≤ HP.stamp (window d.S) (HB.const I t) := by
    rw [HP.stamp_const]
    exact REC.hpc_mono (sub_le_self _ (h.header_nonneg x))
  apply le_antisymm _ (le_inf ((h.nice_flush ht).neat I).1 tagInf_nonneg)
  rw [inf_comm]
  refine (inf_le_inf_left _ e).trans_eq (HP.tag_inf_stamp _ _ ?_ delta_nonneg ht0)
  exact .of_forall fun _ _ => by simp

end

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {I : Batch} {A : Aura K} {d : Desk K}

/-- Whole batch length is zero at width n⁻². -/
private theorem vanish (h : A.Sound R) (base : A.b = d.b) (hd : d.Valid)
    (size : ∀ n, Fintype.card (I n) = n + 1) (x : ℕ) :
    Subsingleton ((A.dust I).X.W (d.start I x + mark x tagInf)) := by
  let f (n : ℕ) (_ : I n) := block d x ((n : ℝ)⁻¹ ^ 2)
  have draw : Draw (d.start I x + mark x tagInf) f :=
    (d.draw_start I x).add (((HB.draw_invScale.pow 2).tag _).mark x)
  have tab : A.Tableau (d.start I x + mark x tagInf) f := by
    refine ⟨by simp [d.start_rect], ?_, draw⟩
    rw [Aura.hbar, base, draw.high]
    refine .of_forall fun n i => ⟨fun j => ?_, fun j => ?_⟩
    · simp [f, block]
    · change 0 ≤ (A.P.bed d.b).w (block _ _ _) _
      rw [width]
      split
      · positivity
      · exact (hd.warm _).le
  have lim : Tendsto (sheetMass A.P A.b f) uf.f (𝓝 0) := by
    obtain ⟨C, hc⟩ := vol d A.P (by rw [← base]; exact A.D.pos) x
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [base, sheetMass, finsum_eq_sum_of_fintype, f, hc _ (sq_nonneg _),
      Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul, Real.dist_eq, sub_zero]
    growth [huge_N, hε]
  obtain ⟨stone, len⟩ := h.tableau_X_size I tab lim
  exact stone.subsingleton_of_length_eq_zero (by simp [len])

/-- Tiny-fee criterion, on a rectangular frame with sound pricing. -/
theorem tiny (h : A.Sound R) (base : A.b = d.b) (fr : d.Framed (A.dust I).X)
    (size : ∀ n, Fintype.card (I n) = n + 1) :
    Tiny d (A.dust I).X := by
  intro x t ht
  have disj : (A.dust I).X.CRT (d.start I x - price d I x t) (mark x tagInf) := by
    rw [price, d.leaf_fee]
    obtain ⟨_, al⟩ := fr.aligned
    exact al.covered x (gap fr.toValid x t ht)
  exact tiny_inj disj (fr.van_start x 1) (vanish h base fr.toValid size x)

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
