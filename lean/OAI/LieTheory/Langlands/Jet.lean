module

public import OAI.LieTheory.Langlands.Ops
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Jets and smooth norms
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open Langlands NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

section Slice
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma contDiffAt_iteratedFDeriv_slice {f : D × E → F} {x : D × E}
    (hf : ContDiffAt ℝ n f x) {i : ℕ} (hi : m + i ≤ n) :
    ContDiffAt ℝ m (fun p : D × E => iteratedFDeriv ℝ i (fun z => f (p.1, z)) p.2) x := by
  induction i generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Prod.mk.eta]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt.comp _
      (hf.of_le (by simpa using hi))
  | succ i ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hmi : m + 1 + i ≤ n := by
      rw [add_right_comm, add_assoc, ← Nat.cast_succ]
      exact hi
    let a (p : D × E) := iteratedFDeriv ℝ i (fun z => f (p.1, z))
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => E) F).symm.contDiff.contDiffAt.comp x
      (ContDiffAt.fderiv (f := a) (x₀ := x) ?_ contDiffAt_snd le_rfl)
    have hb : ContDiffAt ℝ (m + 1)
        (fun p : (D × E) × E => (p.1.1, p.2)) (x, x.2) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    exact (ih hmi).comp _ hb

end Slice

variable {f k : G → E}

lemma IsC.of_nat_le {d i : ℕ} (hf : IsC d f) (hle : i ≤ d) : IsC i f :=
  hf.of_le (by exact_mod_cast hle)

lemma Smooth.isC (hf : Smooth f) (d : ℕ) : IsC d f :=
  hf.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))

@[simp]
lemma leftJet_zero (i : ℕ) (g : G) :
    leftJet i (fun _ => (0 : E)) g = 0 := by
  rw [leftJet, iteratedFDeriv_fun_zero, Pi.zero_apply]

lemma leftJet_add {i : ℕ} (hf : IsC i f) (hk : IsC i k) (g : G) :
    leftJet i (fun x => f x + k x) g = leftJet i f g + leftJet i k g :=
  iteratedFDeriv_add_apply (hf g).contDiffAt (hk g).contDiffAt

lemma leftJet_neg (i : ℕ) (f : G → E) (g : G) :
    leftJet i (fun x => -f x) g = -leftJet i f g :=
  iteratedFDeriv_neg_apply

lemma leftJet_sub {i : ℕ} (hf : IsC i f) (hk : IsC i k) (g : G) :
    leftJet i (fun x => f x - k x) g = leftJet i f g - leftJet i k g :=
  iteratedFDeriv_sub_apply (hf g).contDiffAt (hk g).contDiffAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E]

lemma leftJet_const_smul {i : ℕ} (hf : IsC i f) (c : 𝕜) (g : G) :
    leftJet i (fun x => c • f x) g = c • leftJet i f g :=
  iteratedFDeriv_const_smul_apply (hf g).contDiffAt

lemma leftJet_clm {i : ℕ} (hf : IsC i f) (L : E →L[ℝ] F) (g : G) :
    leftJet i (fun x => L (f x)) g =
      L.compContinuousMultilinearMap (leftJet i f g) :=
  L.iteratedFDeriv_comp_left (hf g).contDiffAt le_rfl

lemma leftJet_comp_mul_left (i : ℕ) (f : G → E) (a g : G) :
    leftJet i (fun x => f (a * x)) g = leftJet i f (a * g) := by
  simp only [leftJet, mul_assoc]

lemma smoothNorm_le {d : ℕ} {C : ℝ} (h : ∀ i ≤ d, ∀ g, ‖leftJet i f g‖ ≤ C) :
    smoothNorm d f ≤ C := by
  have : Nonempty {i : ℕ // i ≤ d} := ⟨⟨d, le_rfl⟩⟩
  exact ciSup_le fun g => ciSup_le fun i => h _ i.2 g

lemma smoothNorm_nonneg (d : ℕ) (f : G → E) : 0 ≤ smoothNorm d f :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

@[simp]
lemma smoothNorm_zero (d : ℕ) : smoothNorm d (fun _ : G => (0 : E)) = 0 :=
  (smoothNorm_le (by simp)).antisymm (smoothNorm_nonneg ..)

@[simp]
lemma smoothNorm_neg (d : ℕ) (f : G → E) :
    smoothNorm d (fun x => -f x) = smoothNorm d f := by
  simp only [smoothNorm, leftJet_neg, norm_neg]

lemma smoothNorm_const_smul {d : ℕ} (hf : IsC d f) (c : 𝕜) :
    smoothNorm d (fun x => c • f x) = ‖c‖ * smoothNorm d f := by
  simp only [smoothNorm, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr! 2 with g
  congr! 2 with i
  rw [leftJet_const_smul (hf.of_nat_le i.2), norm_smul]

lemma smoothNorm_comp_mul_left (d : ℕ) (f : G → E) (a : G) :
    smoothNorm d (fun x => f (a * x)) = smoothNorm d f := by
  simp only [smoothNorm, leftJet_comp_mul_left]
  exact (Equiv.mulLeft a).iSup_comp
    (g := fun g => ⨆ i : {i : ℕ // i ≤ d}, ‖leftJet i.1 f g‖)

variable [IsMatrixLie G]

lemma leftJet_congr {g : G} (h : f =ᶠ[𝓝 g] k) (i : ℕ) :
    leftJet i f g = leftJet i k g := by
  have ht : Tendsto (fun X => g * LieAlg.exp X) (𝓝 0) (𝓝 g) := by
    simpa using (plotAt_coord (n := 0) g 0).1.tendsto
  exact ((h.comp_tendsto ht).iteratedFDeriv ℝ i).eq_of_nhds

lemma leftJet_eq_zero {g : G} (h : g ∉ tsupport f) (i : ℕ) :
    leftJet i f g = 0 :=
  (leftJet_congr (notMem_tsupport_iff_eventuallyEq.mp h) i).trans (leftJet_zero ..)

lemma support_leftJet (i : ℕ) (f : G → E) :
    Function.support (leftJet i f) ⊆ tsupport f :=
  fun _ h => by_contra fun hn => h (leftJet_eq_zero hn i)

lemma tsupport_leftJet (i : ℕ) (f : G → E) :
    tsupport (leftJet i f) ⊆ tsupport f :=
  closure_minimal (support_leftJet i f) (isClosed_tsupport _)

lemma _root_.OAI.LieTheory.Langlands.HasCompactSupport.leftJet (hs : HasCompactSupport f) (i : ℕ) :
    HasCompactSupport (leftJet i f) :=
  hs.mono' (support_leftJet i f)

lemma IsC.leftJet (hf : IsC n f) {i : ℕ} (hi : m + i ≤ n) :
    IsC m (leftJet i f) := by
  intro g
  let q (p : LieAlg G × LieAlg G) := f (g * p.1.exp * p.2.exp)
  have hq : ContDiff ℝ n q :=
    contDiff_iff_contDiffAt.mpr fun p =>
      hf.comp_plotAt (((plotAt_coord g p.1).comp contDiffAt_fst).mul
        (plotAt_exp.comp contDiffAt_snd))
  exact (contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_iteratedFDeriv_slice hq.contDiffAt hi).comp (contDiff_id.prodMk contDiff_const)

lemma IsC.continuous_leftJet (hf : IsC n f) {i : ℕ} (hi : i ≤ n) :
    Continuous (Langlands.leftJet i f) :=
  (hf.leftJet (by rwa [zero_add] : (0 : WithTop ℕ∞) + i ≤ n)).continuous

lemma norm_leftJet_zero (f : G → E) (g : G) : ‖leftJet 0 f g‖ = ‖f g‖ := by
  rw [leftJet, norm_iteratedFDeriv_zero, LieAlg.exp_zero, mul_one]

variable {d : ℕ}

lemma norm_leftJet_le_smoothNorm (hf : IsC d f) (hs : HasCompactSupport f)
    {i : ℕ} (hi : i ≤ d) (g : G) :
    ‖leftJet i f g‖ ≤ smoothNorm d f := by
  let I := {j : ℕ // j ≤ d}
  have : Finite I := Set.finite_Iic d
  have : Nonempty I := ⟨⟨i, hi⟩⟩
  choose c hc using fun j : I => (hs.leftJet j.1).exists_bound_of_continuous
    (hf.continuous_leftJet (by exact_mod_cast j.2))
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  unfold smoothNorm
  refine le_ciSup_of_le ?_ g ?_
  · exact ⟨b, Set.forall_mem_range.mpr fun x =>
      ciSup_le fun j : I => (hc j x).trans (hb (Set.mem_range_self j))⟩
  · exact le_ciSup (Set.finite_range (fun j : I => ‖leftJet j.1 f g‖)).bddAbove (⟨i, hi⟩ : I)

lemma norm_le_smoothNorm (hf : IsC d f) (hs : HasCompactSupport f) (g : G) :
    ‖f g‖ ≤ smoothNorm d f := by
  rw [← norm_leftJet_zero]
  exact norm_leftJet_le_smoothNorm hf hs (Nat.zero_le d) g

lemma smoothNorm_mono (hf : IsC d f) (hs : HasCompactSupport f)
    {e : ℕ} (hle : e ≤ d) : smoothNorm e f ≤ smoothNorm d f :=
  smoothNorm_le fun _ hi => norm_leftJet_le_smoothNorm hf hs (hi.trans hle)

lemma smoothNorm_add_le (hf : IsC d f) (hk : IsC d k) (hs : HasCompactSupport f)
    (ht : HasCompactSupport k) :
    smoothNorm d (fun x => f x + k x) ≤ smoothNorm d f + smoothNorm d k := by
  refine smoothNorm_le fun i hi g => ?_
  rw [leftJet_add (hf.of_nat_le hi) (hk.of_nat_le hi)]
  exact (norm_add_le ..).trans (add_le_add
    (norm_leftJet_le_smoothNorm hf hs hi _) (norm_leftJet_le_smoothNorm hk ht hi _))

lemma smoothNorm_sub_le (hf : IsC d f) (hk : IsC d k) (hs : HasCompactSupport f)
    (ht : HasCompactSupport k) :
    smoothNorm d (fun x => f x - k x) ≤ smoothNorm d f + smoothNorm d k := by
  simpa only [sub_eq_add_neg, smoothNorm_neg] using smoothNorm_add_le hf hk.neg hs ht.neg

end OAI.LieTheory.Langlands
