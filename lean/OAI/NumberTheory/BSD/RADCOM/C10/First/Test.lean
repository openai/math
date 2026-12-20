module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockAlgebra

/-!
# Finite rotor test implies the slope upper bound

Work pointwise in the sample. The rotor estimate for a single probe
also bounds all finite costs by local Lipschitz control of rank.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open Filter Topology Set

variable {s : Kit} {D : Type}

@[expose] public def Frame.stay (f : Frame D) : Ext f f 0 where
  pe := .refl _
  free := PinEmb.free_refl _
  X_eq := by change f.X.select id = _; simp [HMat.select, QMat.select_id]
  B_eq := by change QMat.select id * f.B = _; simp [QMat.select_id]

variable {Y : s.N.Ob} [s.RotorLaw]

section
variable [Fintype D]
public lemma Frame.exists_good (f : Frame D) (p : Params D) (U : Term s f.P Y) :
    ∃ T > p.t, ∃ r : Rotor s f p.z, Good p T f.stay r (le_refl 0) U := by
  obtain ⟨T,hT,h⟩ := Kit.RotorLaw.exists_rotor (s := s) f p
  obtain ⟨r,hr⟩ := h f.stay
  exact ⟨T,hT,r,hr le_rfl U⟩

lemma Frame.test (f : Frame D) (U : Term s f.P Y)
    {c t δ : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 ≤ t)
    (hd : 0 < δ) (h : δ * t * (Fintype.card D + 1 : ℝ) ≤ c / 4) :
    δ * (1 - c) * f.cost f.X t U ≤ U.rk f.X - U.rk (f.X + δ • f.B.cov) := by
  have lim : Tendsto (fun ε : ℝ => (U.rk f.X - U.rk (f.X + δ • f.B.cov)) + ε * Y.rk)
      (𝓝[>] 0) _ := tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
  simp only [zero_mul, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨_,_,_,hg⟩ := f.exists_good ⟨δ,t,c,3,ε,hd,ht,hc,hc',le_rfl,hε,h⟩ U
  simpa only [Frame.atZ,add_zero] using hg.test

public lemma small (D : Type) [Fintype D] {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * t * (Fintype.card D + 1 : ℝ) ≤ c / 4 :=
  ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const t).mul_const _).eventually
    (ge_mem_nhds (by simp; positivity))

end

section
variable {I : Type} [Fintype I] {P : Pins I} [s.Law]

omit [s.RotorLaw] in
public lemma rk_secant_bound (U : Term s P Y) {K : Set (HMat I)} (hK : IsCompact K)
    (h : ∀ X ∈ K, P.Legal X) {Z : HMat I} (hz : 0 ≤ Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      |U.rk X - U.rk (X + t • Z)| ≤ t * C := by
  have hc := (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image
    (continuous_fst.add (continuous_snd.smul (continuous_const (y := Z))))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (U.locallyLipschitzOn_rk.mono (by
      rintro _ ⟨⟨X,t⟩, ⟨hx,ht⟩, rfl⟩
      exact (h X hx).mono (le_add_of_nonneg_right (smul_nonneg ht.1 hz))))
  refine ⟨L * ‖Z‖, by positivity, fun X hx t ht => ?_⟩
  rw [← Real.dist_eq]
  refine (hL.dist_le_mul X ⟨(X,0), ⟨hx, by simp⟩, by simp⟩ (X + t • Z) ⟨(X,t), ⟨hx,ht⟩, rfl⟩).trans_eq ?_
  rw [dist_comm, dist_self_add_left, norm_smul_of_nonneg ht.1, mul_left_comm]

public lemma F_bound (U : Term s P Y) {K : Set (HMat I)} (hK : IsCompact K)
    (h : ∀ X ∈ K, P.Legal X) (z : QCol I) :
    ∃ C : ℝ, ∀ X ∈ K, ∀ t, 0 ≤ t → ‖U.F X z t t‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := rk_secant_bound U hK h z.cov_nonneg
  refine ⟨2 * C, fun X hx t ht => ?_⟩
  rw [Real.norm_of_nonneg (U.F_nonneg (h X hx) z ht ht)]
  let f : Frame Unit := ⟨I,P,z,X,h X hx⟩
  obtain ⟨δ,hδ,hd⟩ := ((small Unit (by norm_num : (0:ℝ) < 1/2) t).and
    (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).exists
  have b := f.test U (by norm_num) (by norm_num) ht hd.1 hδ
  have e : f.cost f.X t U = U.F X z t t := by
    simp [Frame.cost, QMat.unitCol_unit]
    rfl
  rw [e] at b
  apply le_of_mul_le_mul_left _ hd.1
  linarith [b.trans ((le_abs_self _).trans (hC X hx δ ⟨hd.1.le,hd.2⟩))]

public lemma F_limit (U : Term s P Y) {X : HMat I} (h : P.Legal X) (z : QCol I) :
    Tendsto (fun t => U.F X z t t) atTop (𝓝 (-U.h X z)) := by
  rw [Term.h, neg_neg]
  obtain ⟨C,hC⟩ := F_bound U (K := {X}) isCompact_singleton (by simpa) z
  have hb : BddAbove (range fun t : Ici (0 : ℝ) => U.F X z t t) :=
    ⟨C, by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (hC X rfl t t.2)⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨t,ht⟩ := exists_lt_of_lt_ciSup ha
    filter_upwards [eventually_ge_atTop (t : ℝ)] with r hr
    exact ht.trans_le (U.F_mono h z t.2 t.2 hr hr)
  · intro a ha
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact (le_ciSup hb ⟨r,hr⟩).trans_lt ha

end

namespace Frame
variable [Fintype D] [s.Law] (f : Frame D) (U : Term s f.P Y)

/-- Total cost for all the frame probes. -/
@[expose] public def total : ℝ :=
  -∑ i : D, U.h f.X (f.B * QMat.unitCol i)

public lemma cost_limit : Tendsto (fun t => f.cost f.X t U) atTop (𝓝 (f.total U)) := by
  rw [total, ← Finset.sum_neg_distrib]
  exact tendsto_finsetSum _ fun i _ => F_limit U f.legal _

public lemma cost_le {t : ℝ} (ht : 0 ≤ t) : f.cost f.X t U ≤ f.total U := by
  refine ge_of_tendsto (f.cost_limit U) ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  exact Finset.sum_le_sum fun i _ => U.F_mono f.legal _ ht ht hr hr

@[expose] public def drop (δ : ℝ) : ℝ :=
  (U.rk f.X - U.rk (f.X + δ • f.B.cov)) / δ

/-- Slope upper bound (lower bound on rank drop). -/
public lemma le_drop {b : ℝ} (hb : b < f.total U) :
    ∀ᶠ δ in 𝓝[>] 0, b < f.drop U δ := by
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop 0).and
    ((f.cost_limit U).eventually (lt_mem_nhds hb))).exists
  have lim : Tendsto (fun c => (1 - c) * f.cost f.X t U)
      (𝓝[>] 0) (𝓝 (f.cost f.X t U)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (a := 0) tendsto_id).const_sub 1).mul_const (f.cost f.X t U)
  obtain ⟨c,hc,hc'⟩ := ((lim.eventually (lt_mem_nhds ht')).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  filter_upwards [self_mem_nhdsWithin, small D hc'.1 t] with δ hd h
  refine hc.trans_le ((le_div_iff₀' hd).2 ?_)
  rw [← mul_assoc]
  exact f.test U hc'.1 hc'.2 ht hd h

end Frame
end OAI.NumberTheory.BSD.RADCOM.C10.Wing
