module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.BlochKato.Invoice
import OAI.NumberTheory.Langlands.BlochKato.Engine.Expose
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Span detection pays the grade budget

Recovery conditions in Paper 9 endgames guarantee prefix coercivity on a
hidden register.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Analysis.Langlands ArithmeticGeometry.Langlands MeasureTheory.Langlands

open Reel TimeGroup Set _root_.MeasureTheory

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {d : B.D}

private theorem deg_rel_lower (hd : 0 ≤ d) {s : Set G} (hs : MeasurableSet s)
    {g : ℝ → ℝ} (ig : Integrable g)
    (h : ∀ᵐ z ∂kappa G, z.2 ∈ s → g z.1.toAdd ≤ B.age d z) :
    (∫ x, g x) * (haarProb G).real s ≤ B.D.deg d false := by
  let f : Multiplicative ℝ → ℝ := fun x => g x.toAdd
  let a : G → ℝ := s.indicator (fun _ => 1)
  have ia : Integrable a (haarProb G) := (integrable_const _).indicator hs
  have fi : Integrable f := ig
  rw [B.deg_eq]
  apply le_add_of_le_of_nonneg _ (B.mass_nonneg ((B.side _).nonneg hd))
  rw [Surface.moment_h, Age.H_def, show (∫ x, g x) = ∫ x, f x from rfl,
    show (haarProb G).real s = ∫ x, a x ∂haarProb G by simp [a, integral_indicator hs],
    ← integral_prod_mul]
  refine integral_mono_ae (fi.mul_prod ia) (B.age d).integrable ?_
  filter_upwards [h] with z hz
  change f z.1 * a z.2 ≤ _
  by_cases e : z.2 ∈ s
  · rw [show a _ = 1 from indicator_of_mem e _, mul_one]
    exact hz e
  · rw [show a _ = 0 from indicator_of_notMem e _, mul_zero]
    exact B.age.nonneg hd z

private theorem deg_axis_lower (hd : 0 ≤ d) (i : Bool) (p : Nat.Primes)
    {s : Set G} (hs : MeasurableSet s) (a : ℝ)
    (h : ∀ᵐ z ∂phaseMeasure G p, z.val.2 ∈ s → a ≤ B.depth p (B.side i d) z) :
    a * (haarProb G).real s * logPrime p ≤ B.D.deg d i := by
  rw [B.deg_eq]
  have hm := Surface.moment_mono (B.age.nonneg hd)
  rw [map_zero] at hm
  refine le_add_of_nonneg_of_le (hm i) ?_
  have hx := (B.side i).nonneg hd
  have e : B.prime p (B.depth p (B.side i d)) ≤ B.side i d := by
    intro q
    change B.depth q (B.prime p (B.depth p (B.side i d))) ≤ _
    by_cases eq : q = p
    · subst q
      rw [B.depth_prime]
      exact le_rfl
    · rw [B.depth_prime_ne eq]
      exact hx q
  refine le_trans ?_ (B.mass_mono e)
  rw [B.mass_prime]
  let t : Set (Phase G p) := {z | z.val.2 ∈ s}
  have ht : MeasurableSet t := (measurable_subtype_coe.snd) hs
  have m : (phaseMeasure G p).real t = logPrime p * (haarProb G).real s := by
    have e : Subtype.val '' t =
        (Multiplicative.toAdd ⁻¹' Ico 0 (logPrime p)) ×ˢ s := by
      exact subset_antisymm (image_subset_iff.mpr fun z hz => ⟨z.property,hz⟩)
        (fun z hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩)
    unfold Measure.real phaseMeasure
    rw [(MeasurableEmbedding.subtype_coe (measurableSet_phaseSet G p)).comap_apply,
      e, kappa, Measure.prod_prod,
      preserving_toAdd.measure_preimage measurableSet_Ico.nullMeasurableSet]
    simp [(logPrime_pos p).le]
  rw [mul_right_comm, mul_assoc, ← m, mul_comm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator ht]
  refine integral_mono_ae ((integrable_const _).indicator ht)
    (Mask.integrable _ (B.m_le p)) ?_
  filter_upwards [h] with z hz
  by_cases he : z ∈ t
  · exact (indicator_of_mem he _).trans_le (hz he)
  · exact (indicator_of_notMem he _).trans_le ((hx p) z)

variable {A M : ALab finiteKit} {E : Engine B} {P : Plan E.remote (A.prod M).lab}
  {a b c : ℝ}

private theorem pays_from_cells {S : Set A} (ha : 0 < a) (hb : 0 < b) (i : Bool) (u : P.both → ℝ)
    (pay : c ≤ (if i then b else a) * P.both.avg u)
    (lo : ∀ k d, Invoice A M P S i k d → u k ≤ B.D.deg d i) :
    PaysBill A M P a b c S := by
  intro d hd
  have nn j : 0 ≤ earnings P j (d j) :=
    P.both.avg_nonneg fun k => B.D.deg_nonneg (hd j k).nonneg j
  have earned : P.both.avg u ≤ earnings P i (d i) :=
    P.both.avg_le fun k => lo k _ (hd i k)
  apply pay.trans
  cases i
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left earned ha.le) (mul_nonneg hb.le (nn _))
  · exact le_add_of_nonneg_of_le (mul_nonneg ha.le (nn _)) (mul_le_mul_of_nonneg_left earned hb.le)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {n m k : ℕ}
  {B : Surface (C.G k)} {E : Engine B}
  {M : ALab finiteKit} {P : Plan E.remote ((hiddenLab D n m k).lab.prod M.lab)}
  {a b c : ℝ}

private theorem rel_peels (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hr : E.PrefixRel D n m M P a c hk) :
    Peels (hiddenLab D n m k) D.ℓ.val (PaysBill (hiddenLab D n m k) M P a b c) := by
  obtain ⟨Y,δ,g,_,span,ig,hg,pay,h⟩ := hr
  refine peels_of_span hk span fun r hr S hs detects => ?_
  refine pays_from_cells ha hb false (fun _ => (∫ x, g x) * δ)
    (by rw [Lottery.avg_const]; rwa [mul_assoc] at pay) ?_
  let s := {l | C.paint (C.tr k l) = 1 ∧
      (Y.O k (C.label k l)⁻¹).map (Word.reduce hk) = r}
  have ht : MeasurableSet s := by
    refine ((isOpen_discrete {x | x = 1}).preimage (C.paint.continuous.comp (C.tr k).continuous)
      |>.measurableSet).inter ?_
    exact ((isOpen_discrete {x | (Y.O k x⁻¹).map (Word.reduce hk) = r}).preimage
      (C.label k).continuous).measurableSet
  intro j d hd
  apply (mul_le_mul_of_nonneg_left hr (integral_nonneg hg)).trans
  refine deg_rel_lower hd.nonneg ht ig ?_
  filter_upwards [hd.rel,h] with z eq hz he
  rw [eq]
  exact le_challenge hs fun y hy => hz he.1 y (detects y hy _ he.2)

private theorem axis_peels (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hr : E.PrefixAxis D n m M P a b c) :
    Peels (hiddenLab D n m k) D.ℓ.val (PaysBill (hiddenLab D n m k) M P a b c) := by
  obtain ⟨p,R,δ,u,_,span,hu,pay,h⟩ := hr
  refine peels_of_span hk (span hk) fun r hr S hs detects => ?_
  let t (i : Bool) :=
    {l | ((if i then R.ver else R.hor) (C.geom k p l)).map (Word.reduce hk) = r}
  obtain ⟨i,hi⟩ : ∃ i, δ ≤ (haarProb (C.G k)).real (t i) :=
    hr.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have cg : Continuous (C.geom k p) :=
    ((C.label k).continuous.comp ((continuous_id.mul continuous_const).mul continuous_id.inv)).inv
  have ht : MeasurableSet (t i) :=
    ((isOpen_discrete {x | ((if i then R.ver else R.hor) x).map (Word.reduce hk) = r}).preimage
      cg).measurableSet
  refine pays_from_cells ha hb i (fun j => u i (P.key i j) * δ * logPrime p) ?_ ?_
  · rw [Lottery.avg_mul, Lottery.avg_mul, P.both_key]
    exact pay i
  intro j d hd
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (hu i _)) (logPrime_pos p).le).trans
  refine deg_axis_lower hd.nonneg i p ht _ ?_
  filter_upwards [hd.axis p,h i (P.key i j)] with z eq hz he
  rw [eq]
  exact le_challenge hs fun y hy => hz y (detects y hy _ he)

theorem api_of_em_heat [EN.EmHeatTheorem] : PrefixAPI where
  prefix_bound hk hw hs hv hr :=
    prefix_invoices hw hs hv (hr.elim (rel_peels hk hv.ha hv.hb) (axis_peels hk hv.ha hv.hb))

end OAI.NumberTheory.Langlands.BlochKato.Engine
