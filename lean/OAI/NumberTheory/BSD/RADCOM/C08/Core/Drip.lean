module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Cells

/-!
# Cell geometry for cumulative gain

Work at a slightly lower potential f ≪ F. Partition a test profile
into small cells; on each, build a monotone path of profiles. At each
placement θ with positive f at a moved representative, find a
single high-side buffer giving fusion of **all** the little steps
of the path. Also control its height and mass with respect to F.

Provides the induction principle used to build a credit.
-/

@[expose] public section
set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Profile
open MeasureTheory

variable {G : QGroup} {F f P Q : Profile G}

/-- Load factor in error budget. -/
def dripLoad (F Q : Profile G) : ℝ :=
  Q.mass + F.height * (kappa G).real Q.support

lemma dripLoad_nonneg (F Q : Profile G) : 0 ≤ F.dripLoad Q :=
  add_nonneg Q.mass_nonneg (mul_nonneg F.height_nonneg measureReal_nonneg)

lemma dripLoad_zero (F : Profile G) : F.dripLoad 0 = 0 := by simp [dripLoad]

lemma sup_eq_sum_of_disjoint (h : Disjoint P Q) : P ⊔ Q = P + Q := by
  have e : (P ⊔ Q) + (P ⊓ Q) = P + Q := ext fun _ => max_add_min ..
  rwa [show P ⊓ Q = 0 from h.eq_bot, add_zero] at e

lemma dripLoad_sup (F : Profile G) (h : Disjoint P Q) :
    F.dripLoad (P ⊔ Q) = F.dripLoad P + F.dripLoad Q := by
  unfold dripLoad
  rw [support_sup, sup_eq_sum_of_disjoint h, mass_add,
    measureReal_union ((disjoint_iff_support_disjoint ..).mp h) Q.measurableSet_support
      P.isBounded_support.measure_lt_top.ne Q.isBounded_support.measure_lt_top.ne,
    mul_add, add_add_add_comm]

/-- Frequency-weighted profile at moved placement. -/
def dripRate (f : Profile G) (u : Z G) : Profile G :=
  (f.weight Z.R Z.continuous_R (fun z => z.R_pos.le)).ltv u⁻¹

lemma dripRate_apply (f : Profile G) (u θ : Z G) :
    f.dripRate u θ = (u * θ).R * f (u * θ) := by
  rw [dripRate, ltv_apply, inv_inv]
  rfl

lemma mass_dripRate (f : Profile G) (u : Z G) :
    (f.dripRate u).mass = f.comass := by
  rw [dripRate, mass_ltv]
  rfl

/-- A finite path growing a profile, with simultaneous fusion certificates. -/
structure Drip (F f Q : Profile G) (u : Z G) (N : ℕ) (q : ℕ → Profile G) : Prop where
  pos : 0 < Q u
  start : q 0 = 0
  grow (i) : q i ≤ q (i+1)
  finish : q N = Q
  buffer (θ) : 0 < f.dripRate u θ →
    0 < F (u*θ) ∧ ∃ (B : ℝ) (H : Profile G),
      f.dripRate u θ ≤ B ∧
      B < (u*θ).R * (F (u*θ) + Q u) ∧
      H ≤ F ∧
      H.mass * B ≤ F.dripRate u θ * F.dripLoad Q ∧
      ∀ i < N, ∀ z, 0 < (q (i+1)).rt θ z →
        (q (i+1)).rt θ z + f.dripRate u θ / z.R ≤ min (H z + (q i).rt θ z) (B / z.R)

private lemma step_path (Q : Profile G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (q : ℕ → Profile G), q 0 = 0 ∧ (∀ i, q i ≤ q (i+1)) ∧ q N = Q ∧
      (∀ i < N, q (i+1) ≤ Q) ∧ (∀ i z, q (i+1) z ≤ q i z + δ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Q.height / δ)
  have hpos : (0:ℝ) < N := (div_nonneg Q.height_nonneg hδ.le).trans_lt hN
  refine ⟨N, fun i => Q.scale (i / (N : ℝ)), by simp,
    fun i => scale_mono_right _ (by gcongr; exact Nat.le_succ _),
    by simp only [div_self hpos.ne', scale_one], ?_, ?_⟩
  · intro i hi
    exact (Q.scale_mono_right (show ((i+1:ℕ):ℝ) / N ≤ 1 from
      (div_le_one hpos).mpr (by exact_mod_cast hi))).trans_eq Q.scale_one
  · intro i z
    rw [scale_apply_of_nonneg _ (by positivity), scale_apply_of_nonneg _ (by positivity),
      Nat.cast_add, Nat.cast_one, add_div, add_mul, one_div, ← div_eq_inv_mul]
    exact add_le_add le_rfl ((div_le_iff₀' hpos).mpr
      ((Q.le_height z).trans ((div_lt_iff₀ hδ).mp hN).le))

private lemma area (Q F : Profile G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ Q.support, c ≤ Q z + F.height) :
    (kappa G).real Q.support * c ≤ F.dripLoad Q := by
  let S := step Q.support F.height
  have e : step Q.support c ≤ Q + S :=
    step_le _ fun z hz => by
      rw [add_apply, show S z = F.height from step_apply_of_mem Q.measurableSet_support
        Q.isBounded_support F.height_nonneg hz]
      exact h z hz
  have hle := mass_mono e
  dsimp only [S] at hle
  rw [dripLoad, mul_comm F.height]
  rwa [mass_step_of_nonneg Q.measurableSet_support Q.isBounded_support hc,
    mass_add, mass_step_of_nonneg Q.measurableSet_support Q.isBounded_support F.height_nonneg]
    at hle

private lemma drip_small (hf : f ≪ₚ F) (hl : F.Lsc) (P : Profile G) :
    ∃ ε > 0, ∀ ⦃Q : Profile G⦄, Q ≤ P → ∀ u, 0 < Q u →
      (∀ y ∈ Q.support, dist u y ≤ ε ∧ |Q u - Q y| ≤ ε) →
        ∃ N q, F.Drip f Q u N q := by
  obtain ⟨r,hr,slack⟩ := hf.slack hl
  let δ := r/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hd',ratio⟩ := Z.exists_R_mul_le (G := G) (max f.height P.height) hd
  refine ⟨min δ d, lt_min hd hd', ?_⟩
  intro Q hQ u hu small
  obtain ⟨N,q,start,grow,finish,bnd,jump⟩ := step_path Q hd
  refine ⟨N,q,hu,start,grow,finish,?_⟩
  intro θ
  rw [dripRate_apply, dripRate_apply]
  set v := u * θ
  rw [mul_pos_iff_of_pos_left v.R_pos]
  intro hv
  -- Buffer of constant height a on the translated support.
  have near y (hy : y ∈ Q.support) : dist v (y * θ) ≤ min δ d := by
    rw [show v = u * θ from rfl, dist_mul_right]
    exact (small y hy).1
  have osc y (hy : y ∈ Q.support) : Q u - Q y ≤ δ ∧ Q y - Q u ≤ δ :=
    abs_sub_le_iff.mp ((small y hy).2.trans (min_le_left ..))
  let a := f v + 2*δ
  have ha : 0 < a := by unfold a; positivity

  have le y (hy : y ∈ Q.support) : a + δ ≤ F (y * θ) := by
    rw [show a + δ = f v + r by unfold a δ; ring]
    exact slack hv ((near y hy).trans ((min_le_left ..).trans
      (by unfold δ; linarith only [hr])))
  have ha' : a < F v := (lt_add_of_pos_right _ hd).trans_le (le u (Q.mem_support.mpr hu))
  let c := a + Q u
  have hc : 0 < c := add_pos ha hu
  refine ⟨ha.trans ha', v.R * c, (step Q.support a).rt θ,
    mul_le_mul_of_nonneg_left (by dsimp only [c,a]; linarith only [hd,hu]) v.R_pos.le,
    mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ha' le_rfl)
      v.R_pos, ?_, ?_, ?_⟩
  · rw [← rt_le_rt _ _ θ⁻¹, rt_inv_cancel]
    apply step_le
    intro y hy
    rw [rt_apply, inv_inv]
    exact (le_add_of_nonneg_right hd.le).trans (le y hy)
  · rw [mass_rt, mass_step_of_nonneg Q.measurableSet_support Q.isBounded_support ha.le]
    have harea := area Q F hc.le fun y hy => by
      dsimp only [c]
      linarith only [le y hy, (osc y hy).1, F.le_height (y*θ)]
    calc
      _ = (v.R * a) * ((kappa G).real Q.support * c) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha'.le v.R_pos.le) harea
        (mul_nonneg measureReal_nonneg hc.le) (mul_nonneg v.R_pos.le (F.nonneg v))

  · intro i hi z
    simp only [rt_apply]
    set y := z * θ⁻¹
    intro hz
    have hq := bnd i hi y
    have hy := Q.mem_support.mpr (hz.trans_le hq)
    have n : dist v z ≤ d := by
      have e := near y hy
      rw [show y * θ = z from inv_mul_cancel_right ..] at e
      exact e.trans (min_le_right ..)
    rw [step_apply_of_mem Q.measurableSet_support Q.isBounded_support ha.le hy]
    apply le_min
    · have h1 := (div_le_iff₀' z.R_pos).mpr
        (ratio n hv.le ((f.le_height v).trans (le_max_left ..)))
      dsimp only [a]
      linarith only [jump i y, h1]
    · rw [le_div_iff₀' z.R_pos, mul_add, mul_div_cancel₀ _ z.R_pos.ne']
      have h2 := ratio ((dist_comm ..).trans_le n) hz.le
        (hq.trans ((hQ y).trans ((P.le_height y).trans (le_max_right ..))))
      apply (add_le_add h2 le_rfl).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ v.R_pos.le
      dsimp only [c, a]
      linarith only [(osc y hy).2,hq]

private lemma piece_union (P : Profile G) {a b : Set (Z G)}
    (ha : MeasurableSet a) (hb : MeasurableSet b) :
    P.piece (a ∪ b) = P.piece a ⊔ P.piece b := by
  ext z
  by_cases hx : z ∈ a <;> by_cases hy : z ∈ b <;>
    simp [piece_apply _ (ha.union hb), piece_apply _ ha, piece_apply _ hb,
      hx,hy,max_eq_left (P.nonneg z),max_eq_right (P.nonneg z)]

private lemma piece_support (P : Profile G) : P.piece P.support = P := by
  ext z
  by_cases hz : z ∈ P.support
  · exact piece_apply_of_mem _ P.measurableSet_support hz
  · rw [piece_apply_of_notMem _ hz, eq_zero_of_notMem_support _ hz]

/-- To prove a predicate stable under disjoint unions of profiles, we
may assume a single cell with path/drip data. -/
lemma drip_induction (hf : f ≪ₚ F) (hl : F.Lsc)
    (p : Profile G → Prop) (zero : p 0)
    (sup : ∀ P Q, Disjoint P Q → p P → p Q → p (P ⊔ Q))
    (cell : ∀ Q u N q, F.Drip f Q u N q → p Q)
    (P : Profile G) : p P := by
  obtain ⟨ε,hε,h⟩ := drip_small hf hl P
  rw [← piece_support P]
  apply cell_induction P.measurableSet_support (measurable_id.prodMk P.measurable)
    _ hε (fun a => p (P.piece a))
  · intro a b _ _ ha hb dis h1 h2
    rw [piece_union P ha hb]
    refine sup _ _ ?_ h1 h2
    rw [disjoint_iff_support_disjoint, support_piece P ha, support_piece P hb]
    exact dis.mono Set.inter_subset_left Set.inter_subset_left
  · intro a sub ha osc
    rcases a.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · rwa [show P.piece ∅ = 0 from ext fun _ => piece_apply_of_notMem _ (Set.notMem_empty _)]
    have e := P.piece_apply_of_mem ha hu
    have small y (hy : y ∈ (P.piece a).support) :
        dist u y ≤ ε ∧ |P.piece a u - P.piece a y| ≤ ε := by
      rw [support_piece P ha] at hy
      rw [e, P.piece_apply_of_mem ha hy.1]
      exact max_le_iff.mp (osc hu hy.1).le
    obtain ⟨N,q,d⟩ := h P.piece_le u (by rw [e]; exact P.mem_support.mp (sub hu)) small
    exact cell _ _ _ _ d
  · refine (P.isCompact_closure_support.prod
      (isCompact_Icc (a := 0) (b := P.height))).totallyBounded.subset ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨subset_closure hx, P.nonneg _, P.le_height _⟩

end OAI.NumberTheory.BSD.RADCOM.Profile
