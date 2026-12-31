module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# The increment envelope

The *infimum* of the positive excesses, integrated against `Λ`, is
a convenient single formula even when individual `Λ` integrals
diverge or secured rays squeeze to lower-dimensional sets.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open _root_.MeasureTheory Bose Scalar TopologicalSpace
open scoped ENNReal

attribute [local fun_prop] ENNReal.continuous_ofReal

variable {P : AffineEnd Plane → Prop} {f : AffineEnd Plane}

@[expose] public section

/-- Intercept condition (compares values at zero). -/
def Covered (P : AffineEnd Plane → Prop) (f : AffineEnd Plane) : Prop :=
  ∀ c, c < f.2 → ∃ g, P g ∧ c < g.2

/-- Positive excess over the secured affines. -/
def excess (P : AffineEnd Plane → Prop) (f : AffineEnd Plane) (z : Plane) :=
  ⨅ g, ⨅ (_ : P g), ENNReal.ofReal (aff f z - aff g z)

/-- The envelope budget. -/
def incrementCost (P : AffineEnd Plane → Prop) (f : AffineEnd Plane) :=
  ∫⁻ z, excess P f z ∂(Λ Plane)

/-- Lower the intercept. -/
abbrev lowerBy (g : AffineEnd Plane) (ε : ℝ) : AffineEnd Plane :=
  (g.1, g.2 - ε)

theorem Covered.of_le {g} (hg : P g) (h : f.2 ≤ g.2) : Covered P f :=
  fun _ hc => ⟨g,hg,hc.trans_le h⟩

theorem excess_le {g} (h : P g) (z) :
    excess P f z ≤ ENNReal.ofReal (aff f z - aff g z) :=
  iInf₂_le g h

theorem free_edge (h : f ∈ closure {g | P g}) : Covered P f ∧ incrementCost P f = 0 := by
  constructor
  · intro c hc
    have ho : IsOpen {g : AffineEnd Plane | c < g.2} := isOpen_lt continuous_const continuous_snd
    obtain ⟨g,hg,hP⟩ := mem_closure_iff.mp h _ ho hc
    exact ⟨g,hP,hg⟩
  · have e (z) : excess P f z = 0 := by
      have : IsClosed {g | excess P f z ≤ ENNReal.ofReal (aff f z - aff g z)} :=
        isClosed_le continuous_const (by unfold aff; fun_prop)
      have hle : excess P f z ≤ ENNReal.ofReal (aff f z - aff f z) :=
        closure_minimal (fun g hg => excess_le hg z) this h
      simpa using hle
    simp [incrementCost,e]

end

variable [NuAPI]

private theorem cost_aux
    {R : ℝ} (h : incrementCost P f < ENNReal.ofReal R)
    (b : ℝ) {ε : ℝ} (hp : 0 ≤ ε)
    {k} (hk : P k) (hk' : f.2-ε/2 < k.2) :
    ∃ (n : ℕ) (r : AffineEnd Plane) (v : Fin (n+1) → AffineEnd Plane),
      P r ∧ (∀ i, P (v i)) ∧
      (∀ i, (lowerBy (v i) (ε/2)).2 ≤ (lowerBy r (ε/2)).2) ∧
      (lowerBy f ε).2 < (lowerBy r (ε/2)).2 ∧
      incrementPrice b (lowerBy r (ε/2)) (fun i => lowerBy (v i) (ε/2))
        (lowerBy f ε) < R := by
  have : Nonempty (Subtype P) := ⟨⟨k,hk⟩⟩
  let v := (fun n => (denseSeq (Subtype P) n).val)
  let w : ℕ → AffineEnd Plane := fun n => if n = 0 then k else v (n-1)
  have hw (i) : P (w i) := by
    unfold w; split
    · exact hk
    · exact Subtype.property (denseSeq (Subtype P) _)
  let A i := lowerBy (w i) (ε/2)
  let B := lowerBy f ε
  let V (n : ℕ) (i : Fin (n+1)) := A i
  choose j hj hj' using fun n => Finset.univ.exists_max_image
    (fun i => (V n i).2) Finset.univ_nonempty
  let root n := V n (j n)
  have hv n i : (V n i).2 ≤ (root n).2 := hj' n i (Finset.mem_univ i)
  have hB n : B.2 < (root n).2 := by
    refine lt_of_lt_of_le ?_ (hv n 0)
    simp [V,A,w,B]; linarith
  let p n := peak (root n) (V n)
  have key n i (hi : i ≤ n) (z) : aff (A i) z ≤ p n z :=
    ((peak_le_iff ..).mp (le_refl (p n z))).2 ⟨i,Nat.lt_succ_of_le hi⟩
  have mp n m (le : n ≤ m) (z) : p n z ≤ p m z := by
    have hv' (i) : aff (V n i) z ≤ p m z :=
      key m i ((Nat.lt_succ_iff.mp i.isLt).trans le) z
    exact (peak_le_iff ..).mpr ⟨hv' _,hv'⟩
  let F n z := ENNReal.ofReal (max (aff B z - p n z) 0)
  have mf n : Measurable (F n) := by
    apply Continuous.measurable
    unfold F p peak aff
    fun_prop
  have af : Antitone F := by
    intro i j le z
    unfold F; gcongr
    exact mp i j le z
  have ef n : ∫⁻ z, F n z ∂(nu Plane b) =
      ENNReal.ofReal (incrementPrice b (root n) (V n) B) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_increment _ _ _ (hB n))
      (.of_forall fun _ => le_max_right ..)).symm
  have bound z : ⨅ n, F n z ≤ excess P f z := by
    apply le_iInf₂
    intro g hg
    have hu (x : Subtype P) :
        ⨅ n, F n z ≤ ENNReal.ofReal (aff f z - aff x.val z) := by
      induction x using (denseRange_denseSeq (Subtype P)).induction_on with
      | hp => exact isClosed_le continuous_const (by unfold aff; fun_prop)
      | ih i =>
        apply iInf_le_of_le (i+1)
        unfold F
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
        refine ENNReal.ofReal_le_ofReal
          ((sub_le_sub le_rfl (key (i+1) _ le_rfl z)).trans ?_)
        simp [A,w,B,v,aff]
        linarith
    exact hu ⟨g,hg⟩
  have hi : (⨅ n, ∫⁻ z, F n z ∂(nu Plane b)) ≤ incrementCost P f := by
    rw [← lintegral_iInf mf af (by rw [ef]; finiteness)]
    exact lintegral_mono' ((NuAPI.law Plane).le b) bound
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp (hi.trans_lt h)
  rw [ef] at hn
  refine ⟨n,w (j n),fun i => w i,hw _,fun i => hw _,hv n,hB n,?_⟩
  exact lt_of_not_ge fun hge => hn.not_ge (ENNReal.ofReal_le_ofReal hge)

/-- Given strict slack above envelope cost, realize a bound on the
discounted increment price at the chosen depth from finitely many
secured affines at slightly discounted intercepts. -/
public theorem incrementCost_finite (hc : Covered P f)
    {R : ℝ} (h : incrementCost P f < ENNReal.ofReal R)
    (b : ℝ) {ε : ℝ} (hp : 0 < ε) :
    ∃ (n : ℕ) (r : AffineEnd Plane) (v : Fin (n+1) → AffineEnd Plane),
      P r ∧ (∀ i, P (v i)) ∧
      (∀ i, (lowerBy (v i) (ε/2)).2 ≤ (lowerBy r (ε/2)).2) ∧
      (lowerBy f ε).2 < (lowerBy r (ε/2)).2 ∧
      incrementPrice b (lowerBy r (ε/2)) (fun i => lowerBy (v i) (ε/2))
        (lowerBy f ε) < R := by
  obtain ⟨k,hk,hk'⟩ := hc (f.2-ε/2) (by linarith)
  exact cost_aux h b hp.le hk hk'

/-- If the intercept is strictly covered, no discount needed. -/
public theorem incrementCost_strict (hc : ∃ k, P k ∧ f.2 < k.2)
    {R : ℝ} (h : incrementCost P f < ENNReal.ofReal R) (b : ℝ) :
    ∃ (n : ℕ) (r : AffineEnd Plane) (v : Fin (n+1) → AffineEnd Plane),
      P r ∧ (∀ i, P (v i)) ∧
      (∀ i, (v i).2 ≤ r.2) ∧ f.2 < r.2 ∧ incrementPrice b r v f < R := by
  obtain ⟨k,hk,hk'⟩ := hc
  simpa only [zero_div, lowerBy, sub_zero, Prod.mk.eta] using
    cost_aux h b le_rfl hk (by simpa using hk')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

/-! Bounds on ray regions. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open _root_.MeasureTheory Bose Scalar TopologicalSpace Filter
open scoped ENNReal RealInnerProductSpace

variable {P : AffineEnd Plane → Prop} {f : AffineEnd Plane}

private theorem ray {h : AffineEnd Plane}
    (hr : ∃ g, ∀ t : ℝ, 0 ≤ t → P (g + t • h))
    (hn : h.1 ≠ 0) :
    ∀ᵐ z ∂(Λ Plane), ¬ (aff h z < 0) → excess P f z = 0 := by
  have ae' : ∀ᵐ z ∂(Λ Plane), ⟪h.1,z⟫ ≠ -h.2 := by
    rw [ae_Λ, ae_iff]
    simp only [ne_eq, not_not]
    exact volume_inner_eq (.inl hn)
  filter_upwards [ae'] with z hz hm
  have hp : 0 < aff h z := lt_of_le_of_ne (not_lt.mp hm)
    (Ne.symm (fun e => hz ((eq_neg_iff_add_eq_zero).mpr e)))
  obtain ⟨g,hg⟩ := hr
  obtain ⟨t,ht⟩ := exists_gt (max 0 ((aff f z - aff g z) / aff h z))
  rw [max_lt_iff, div_lt_iff₀ hp] at ht
  apply nonpos_iff_eq_zero.mp
  apply (excess_le (hg t ht.1.le) z).trans
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, aff_add]
  simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, aff, real_inner_smul_left, mul_add] using
    (show aff f z - (aff g z + t * aff h z) ≤ 0 by linarith [ht.2])

variable {s : Finset (AffineEnd Plane)} (hn : ∀ h ∈ s, h.1 ≠ 0)
  (hr : ∀ h ∈ s, ∃ g, ∀ t : ℝ, 0 ≤ t → P (g + t • h))

include hn hr

public theorem cost_ray :
    incrementCost P f =
      ∫⁻ z in {z | ∀ h ∈ s, aff h z < 0}, excess P f z ∂(Λ Plane) := by
  have hm : MeasurableSet {z | ∀ h ∈ s, aff h z < 0} := by
    rw [Set.ofPred_forall]
    simp only [Set.ofPred_forall]
    exact (isOpen_biInter_finset (fun _ _ =>
      isOpen_lt (by unfold aff; fun_prop) continuous_const)).measurableSet
  rw [← lintegral_indicator hm]
  apply lintegral_congr_ae
  have ha : ∀ᵐ z ∂(Λ Plane), ∀ h : s, ¬ (aff h z < 0) → excess P f z = 0 :=
    ae_all_iff.mpr fun h => ray (hr h h.property) (hn h h.property)
  filter_upwards [ha] with z hz
  unfold Set.indicator
  split
  · rfl
  · rename_i h
    by_contra he
    exact h (fun r hr => of_not_not (fun hb => he (hz ⟨r,hr⟩ hb)))

public theorem cost_ray_le {g} (hg : P g) :
    incrementCost P f ≤
      ∫⁻ z in {z | ∀ h ∈ s, aff h z < 0}, ENNReal.ofReal (aff f z - aff g z) ∂(Λ Plane) := by
  rw [cost_ray hn hr]
  exact lintegral_mono (excess_le hg)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
