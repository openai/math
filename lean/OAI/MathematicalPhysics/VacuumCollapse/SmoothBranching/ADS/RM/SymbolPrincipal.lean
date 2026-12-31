module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDomain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoMatcalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Algebra of principal symbols

First part of the proof of the `SymbolAPI` contract (smooth calculus
for ADS XLocal). Here we handle uniqueness, linearity,
the example of frame derivatives, composition and commutators.
The key tool is localized testing on modulated plane waves
(see `Principal.test`). For instance, to detect order drops it suffices
to know the exact response symbols on small interiors of all patches;
this avoids dealing with terms from boundaries or overlapping patches
in the Poisson bracket formula. Quantization and extraction are separate.

Most lemmas have a suffix P to distinguish these implementation details
from the API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Matcalc Ultra.Auction

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter
open scoped Topology

variable {I J K : Type} {b c : Budget} {A B : Hy ℝ} {m n : ℝ}

theorem SymbolAt.rewriteP {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x p : Hy (V d)} {f g : Hy (PS d → E)}
    (h : SymbolAt b A m f x p) (he : Ev (∀ z, g z = f z)) : SymbolAt b A m g x p :=
  h.congr (he.mono fun hi => Eventually.of_forall hi)

theorem brk_factsP {d : ℕ} (p : Hy (V d)) :
    Ev (1 ≤ brk p) ∧ brk p ≐ 1 + ‖p‖ := by
  have h : Ev (1 ≤ brk p ∧ ‖p‖ ≤ brk p ∧ brk p ≤ 1 + Fintype.card (Fin d) * ‖p‖) :=
    .of_forall ⟨one_le_brk _, norm_le_brk _, brk_le _⟩
  aprice [h]

theorem SymbolAt.lowP {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x p : Hy (V d)} {f : Hy (PS d → E)}
    (h : SymbolAt b A m f x p) (n : ℝ) (hp : ‖p‖ ≲ 1) : SymbolAt b A n f x p :=
  h.mono_weight (by aprice [hp, brk_factsP p])

def mulVecP :
    Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] V 4 →L[ℝ] V 4 :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

theorem mulVec_boundP {M : Hy (Matrix (Fin 4) (Fin 4) ℝ)}
    (h : ‖M‖ ≲[.base] 1) (p : Hy (V 4)) : ‖M *ᵥ p‖ ≲ ‖p‖ := by
  have g : Ev (‖M *ᵥ p‖ ≤ ‖mulVecP‖ * ‖M‖ * ‖p‖) :=
    .of_forall (mulVecP.le_opNorm₂ M p)
  aprice [g, h]

theorem freq_cmpP [LocalGeoAPI] (s : Hy Patch) {x : Hy (V 4)}
    (hx : Ev (‖x‖ ≤ 25 / 64)) (p : Hy (V 4)) :
    ‖s.freq x *ᵥ p‖ ≐ ‖p‖ := by
  refine ⟨mulVec_boundP (Patch.jet_freq s _ hx).val p, ?_⟩
  simpa [Matrix.mulVec_mulVec, Patch.cot_freq] using
    mulVec_boundP (Patch.jet_cot s _ hx).val (s.freq x *ᵥ p)

-- Keep a uniform set of low-level assumptions for internal lemmas
-- used to implement the contract.

set_option linter.unusedSectionVars false

section

variable [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
  [SymbolAlg] [TorAPI] [BealsAPI]
variable [HPeriod] [Fintype I] [Fintype J] [Fintype K]
variable {T U : Hy (COp I J)} {a g : Hy (FSym I J)}
variable {s : Hy Patch} {x p : Hy (V 4)}

namespace Principal

theorem adjustP (h : Principal b A m T a) (hb : A ≲[b] B) (hm : m ≤ n) :
    Principal b B n T a :=
  ⟨h.smooth.adjust hb hm, h.symbol.adjust hb hm,
    fun s x p hx hp => (h.test s x p hx hp).adjust hb (by linarith)⟩

theorem mono_budgetP (h : Principal b A m T a) (hb : b ≤ c) :
    Principal c A m T a :=
  ⟨h.smooth.mono_budget hb, h.symbol.mono_budget hb,
    fun s x p hx hp => (h.test s x p hx hp).mono_budget hb⟩

theorem rewriteP (h : Principal b A m T a) (he : Ev (U = T)) (hs : Ev (g = a)) :
    Principal b A m U g := by
  refine ⟨h.smooth.congr (he.mono fun h => h.symm), h.symbol.congr hs,
    fun s x p hx hp => (h.test s x p hx hp).rewriteP ?_⟩
  filter_upwards [he, hs] with i h₁ h₂ z
  rw [h₁, h₂]

theorem zeroP : Principal b A m (fun [UIdx] => (0 : COp I J)) 0 := by
  refine ⟨.zero, .zero, fun s x p hx hp => SymbolAt.zero.rewriteP (.of_forall ?_)⟩
  simp [Patch.probe_zero, Patch.inChart]

theorem addP (h : Principal b A m T a) (k : Principal b A m U g) :
    Principal b A m (T + U) (a + g) := by
  refine ⟨h.smooth.add k.smooth, h.symbol.add k.symbol, fun s x p hx hp =>
    ((h.test s x p hx hp).add (k.test s x p hx hp)).rewriteP (.of_forall ?_)⟩
  intro i z
  rw [Patch.probe_add]
  simp only [Pi.sub_apply, Pi.add_apply, Patch.inChart]
  abel

theorem subP (h : Principal b A m T a) (k : Principal b A m U g) :
    Principal b A m (T - U) (a - g) := by
  refine ⟨h.smooth.sub k.smooth, h.symbol.sub k.symbol, fun s x p hx hp =>
    ((h.test s x p hx hp).sub (k.test s x p hx hp)).rewriteP (.of_forall ?_)⟩
  intro i z
  simp only [Patch.probe_sub, Pi.sub_apply, Patch.inChart]
  abel

theorem negP (h : Principal b A m T a) : Principal b A m (-T) (-a) := by
  simpa using zeroP.subP h

theorem sumP {α : Type} {V : Hy (α → COp I J)} {f : Hy (α → FSym I J)} {s : Finset α}
    (h : ∀ i ∈ s, Principal b A m (V i) (f i)) :
    Principal b A m (∑ i ∈ s, V i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zeroP
  | @insert i s hi ih =>
    have k := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using (h i (by simp)).addP k

theorem smulP (h : Principal b A m T a) (z : Hy ℂ) :
    Principal b (‖z‖ * A) m (z • T) (z • a) := by
  have hz : ‖z‖ ≲[b] ‖z‖ := .refl _
  refine ⟨h.smooth.smul z, ((Symbol.const hz).smul h.symbol).of_le (by simp),
    fun s x p hx hp =>
      (((SymbolAt.const hz).smul (h.test s x p hx hp)).of_le
        (show 0 + (m - 1) ≤ m - 1 by simp)).rewriteP (.of_forall ?_)⟩
  simp [Patch.probe_smul, Patch.inChart, smul_sub]

theorem rsmulP (h : Principal b A m T a) (z : Hy ℝ) :
    Principal b (z * A) m (z • T) (z • a) := by
  have k : Principal b (|z| * A) m (z • T) (z • a) := by
    simpa using h.smulP (fun [UIdx] => z)
  exact k.adjustP (by aprice []) le_rfl

end Principal

theorem Symbol.testP (h : Symbol b A m a) (hx : Ev (‖x‖ ≤ 1 / 8))
    (hp : Ev (1 < ‖s.freq x *ᵥ p‖)) : SymbolAt b A m (s.inChart a) x p :=
  h.inChart s x p (hx.mono fun h => h.trans (by norm_num)) hp

theorem Smooth.testP (h : Smooth b A m T) (s : Hy Patch) (hx : Ev (‖x‖ ≤ 1 / 8)) (p : Hy (V 4)) :
    SymbolAt b A m (s.probe meshCap T) x p :=
  h.probe (bump_meshCap _) s x p (by norm_num) hx

namespace Principal

theorem principal_zeroP (h : Smooth b A (m - 1) T) : Principal b A m T 0 := by
  refine ⟨?_, .zero, fun s x p hx _ => (h.testP s hx p).rewriteP (.of_forall ?_)⟩
  · exact h.adjust (.refl _) (by linarith)
  simp [Patch.inChart]

theorem replaceP (h : Principal b A m T a) (hs : Symbol b A (m - 1) (a - g)) :
    Principal b A m T g := by
  refine ⟨h.smooth, ?_, fun s x p hx hp =>
    ((h.test s x p hx hp).add (hs.testP hx hp)).rewriteP (.of_forall ?_)⟩
  · exact (h.symbol.sub (hs.of_le (by linarith))).congr (.of_forall (by intro i; funext; simp))
  simp [Patch.inChart]

theorem congrP (h : Principal b A m T a) (he : Ev (T = U))
    (hs : Ev (∀ q p, 1 < ‖p‖ → a q p = g q p)) :
    Principal b A m U g := by
  refine (h.replaceP (Symbol.zero.congr_high ?_)).rewriteP
    (he.mono fun hi => hi.symm) (.of_forall rfl)
  filter_upwards [hs] with i hi q p hp
  exact sub_eq_zero.mpr (hi q p hp)

theorem congr_highP (h : Principal b A m T a) (hs : Symbol b A m g) (R : ℝ)
    (he : Ev (∀ q p, R < ‖p‖ → a q p = g q p)) :
    Principal b A m T g := by
  have k := h.symbol.sub hs
  apply h.replaceP
  refine ⟨k.per, fun s x p hx hp => ?_⟩
  by_cases hl : ‖p‖ ≲ 1
  · exact (k.jet s x p hx hp).lowP _ hl
  have hr : Ev (R < ‖p‖) := by aprice [hl]
  refine SymbolAt.zero.congr ?_
  filter_upwards [hr, he] with i hr he
  filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hr)]
    with z hz
  exact sub_eq_zero.mpr (he _ _ hz)

theorem lowerP (h : Principal b A m T a) (hs : Symbol b A (m - 1) a) :
    Smooth b A (m - 1) T := by
  apply h.smooth.lower_probe
  intro s x p hx
  by_cases hl : ‖p‖ ≲ 1
  · exact (h.smooth.testP s hx p).lowP _ hl
  have hp : Ev (1 < ‖s.freq x *ᵥ p‖) := by
    have g := freq_cmpP s (hx.mono fun h => h.trans (by norm_num)) p
    aprice [hl, g]
  exact ((h.test s x p hx hp).add (hs.testP hx hp)).rewriteP (.of_forall (by simp))

theorem small_test (hper : Ev (∀ p, 1 < ‖p‖ → Per (fun q => a q p)))
    (h : ∀ (s : Hy Patch) (x p : Hy (V 4)), Ev (‖x‖ ≤ 1 / 8) →
      Ev (1 < ‖s.freq x *ᵥ p‖) → SymbolAt b A m (s.inChart a) x p) :
    Symbol b A m a := by
  refine ⟨hper, fun s x p hx hp => ?_⟩
  let t : Hy Patch := meshChart (Patch.cover_mesh (s.pt x)).choose
  let y : Hy (V 4) := t.focus (s.pt x)
  have hv : Ev (t.valid (s.pt x)) :=
    .of_forall (Patch.cover_mesh (s.pt x)).choose_spec.1
  have hy : Ev (‖y‖ ≤ 1 / 8) :=
    .of_forall ((Patch.cover_mesh (s.pt x)).choose_spec.2.trans (by norm_num))
  have k := h t y (t.cot y *ᵥ p) hy (by
    simpa [Matrix.mulVec_mulVec, Patch.freq_cot] using hp)
  refine (SymbolAt.rechart s t x p k
    (hx.mono fun h => h.trans (by norm_num)) hv
    (hy.mono fun h => h.trans (by norm_num))).congr ?_
  filter_upwards [hv, hp, hper] with i hv hp hper
  have hcont : Continuous (fun z : PS 4 => s.pt z.1) :=
    s.cd_pt.continuous.comp continuous_fst
  filter_upwards [hcont.continuousAt.eventually (t.isOpen_valid.mem_nhds hv),
    continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hp)] with z hv hp
  simp only [Patch.inChart, Matrix.mulVec_mulVec, Patch.freq_cot, Matrix.one_mulVec]
  have w := (hper _ hp).wrap
  rw [← w, ← w (t.pt _), cdist_zero_iff.mp (t.pt_focus hv)]

theorem uniqueP (h : Principal b A m T a) (k : Principal b A m T g) :
    Symbol b A (m - 1) (a - g) := by
  refine small_test ((h.symbol.sub k.symbol).per) (fun s x p hx hp => ?_)
  exact ((k.test s x p hx hp).sub (h.test s x p hx hp)).rewriteP
    (.of_forall (by simp [Patch.inChart]))

theorem homog_uniqueP (h : Principal b A m T a) (k : Principal b A m T g)
    (ha : Ev (FrameHomog m a)) (hg : Ev (FrameHomog m g)) :
    Ev (∀ q p, p ≠ 0 → a q p = g q p) := by
  obtain ⟨C, _, _, hc⟩ := b.uniform
    (fun y : ESU × V 4 => 1 < ‖y.2‖) (fun y => ‖a y.1 y.2 - g y.1 y.2‖)
    (fun y => A * ‖y.2‖ ^ (m - 1))
    (fun y hy => ((h.uniqueP k).val y.1 y.2 hy).trans
      (by
        refine b.of_bound (Bound.rfl.mul ?_)
        generalize m - 1 = t
        aprice [hy, brk_factsP y.2]))
  filter_upwards [hc, ha, hg] with i hc ha hg q p hp
  have hp' := norm_pos_iff.mpr hp
  by_contra hn
  have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let D := C * (|A| * ‖p‖ ^ (m - 1))
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 1 < r * ‖p‖ ∧ D < r * ‖a q p - g q p‖ := by
    simp only [← div_lt_iff₀ hp', ← div_lt_iff₀ hn']
    simp_rw [← max_lt_iff]
    exact exists_gt _
  have hr0 : 0 < r := pos_of_mul_pos_left (one_pos.trans hr) hp'.le
  have eq : ‖r • p‖ = r * ‖p‖ := (norm_smul ..).trans (by simp [abs_of_pos hr0])
  apply (mul_lt_mul_of_pos_left hr' (Real.rpow_pos_of_pos hr0 (m - 1))).not_ge
  rw [← mul_assoc, ← Real.rpow_add_one hr0.ne', sub_add_cancel]
  calc
    _ = |‖a q (r • p) - g q (r • p)‖| := by
      rw [ha q p hp r hr0, hg q p hp r hr0, ← smul_sub, abs_norm, norm_smul]
      simp [abs_of_pos (Real.rpow_pos_of_pos hr0 m)]
    _ ≤ C * |A * ‖r • p‖ ^ (m - 1)| := hc (q, r • p) (eq ▸ hr)
    _ = _ := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        eq, Real.mul_rpow hr0.le hp'.le]
      dsimp [D]
      ring

end Principal

end

/-! ## How operators respond to the plane waves -/

theorem Patch.probe_mulVecP [Period] [Fintype I] (s : Patch) (d : V 4 → ℝ)
    (T : COp I J) (z : PS 4) (v : I → ℂ) :
    s.probe d T z *ᵥ v = (conj (plusExp z.2 z.1) * s.half z.1) •
      toFn (T (s.plane d z.2 v)) (s.pt z.1) := by
  classical
  let L : (I → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun v := (conj (plusExp z.2 z.1) * s.half z.1) •
        toFn (T (s.plane d z.2 v)) (s.pt z.1)
      map_add' := by
        intro v w
        have e : s.plane d z.2 (v + w) = s.plane d z.2 v + s.plane d z.2 w := by
          unfold Patch.plane
          rw [← map_add]
          congr 1
          funext q
          simp only [Patch.pushFn, Pi.add_apply]
          split <;> simp [smul_add]
        simp [e, MatOp.ap_add, smul_add]
      map_smul' := by
        intro c v
        have e : s.plane d z.2 (c • v) = c • s.plane d z.2 v := by
          unfold Patch.plane
          rw [← map_smul]
          congr 1
          funext q
          simp only [Patch.pushFn, Pi.smul_apply]
          split
          · rw [smul_comm _ c v, smul_comm _ c]
          · simp
        simp [e, smul_comm _ c] }
  have eq : s.probe d T z = LinearMap.toMatrix' L := by
    ext j i
    rw [LinearMap.toMatrix'_apply, Patch.probe_apply]
    have e : unit i = Pi.single i 1 := by ext; simp [unit_apply, Pi.single_apply]
    rw [e]; rfl
  exact eq ▸ L.toMatrix'_mulVec v

theorem ev_matrixP [Fintype I] {M N : Hy (Matrix J I ℂ)}
    (h : ∀ v : Hy (I → ℂ), Ev (M *ᵥ v = N *ᵥ v)) : Ev (M = N) := by
  classical
  have k : Ev (∀ v, M *ᵥ v = N *ᵥ v) := ev_forall.mpr h
  exact k.mono fun h => Matrix.ext_of_mulVec_single fun _ => h _

theorem plusExp_cancelP (p x : V 4) : conj (plusExp p x) * plusExp p x = 1 := by
  rw [plusExp, ← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem plane_valueP [Period] [LocalGeoAPI] (s : Patch) (v : I → ℂ)
    {x : V 4} (hx : ‖x‖ ≤ 1 / 6) (p : V 4) :
    s.pushFn meshCap (fun y => plusExp p y • v) (s.pt x) =
      plusExp p x • ((s.half x : ℂ)⁻¹) • v := by
  rw [Patch.pushFn, ite_eq_left (s.valid_pt _),
    s.focus_pt (hx.trans (by norm_num))]
  dsimp
  rw [meshCap_eq_one hx, smul_comm]
  rw [one_div, ← Complex.ofReal_inv, Complex.coe_smul]

variable [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
  [SymbolAlg] [TorAPI] [BealsAPI]
variable [HPeriod] [Fintype I] [Fintype J] [Fintype K]
variable {T U : Hy (COp I J)} {a g : Hy (FSym I J)}
variable {s : Hy Patch} {x p : Hy (V 4)}

theorem response_oneP [DecidableEq I] (s : Hy Patch) :
    Ev (∀ x, ‖x‖ ≤ 1 / 6 → ∀ p,
      s.probe meshCap (1 : COp I I) (x, p) = 1) := by
  apply ev_forall.mpr
  intro x
  apply ev_imp.mpr
  intro hx
  apply ev_forall.mpr
  intro p
  apply ev_matrixP
  intro v
  filter_upwards [hx, (bump_meshCap .base).fn_plane s p v] with i hx hf
  rw [Patch.probe_mulVecP, MatOp.one_ap, hf, plane_valueP _ _ hx]
  have h : (s.half x : ℂ) ≠ 0 := by exact_mod_cast (s.half_pos x).ne'
  dsimp
  rw [smul_smul, smul_smul, mul_right_comm _ _ (plusExp _ _), plusExp_cancelP,
    one_mul, mul_inv_cancel₀ h, one_smul, Matrix.one_mulVec]

theorem response_leftP {d : Hy (V 4 → ℝ)} {f : Hy (ESU → Matrix K J ℂ)}
    (hd : Bump b 1 d) (hf : Coeff b B f) (h : Ready Full Full T) (s : Hy Patch) :
    Ev (∀ z, s.probe d (matrixOp f ⊚ T) z =
      f (s.pt z.1) * s.probe d T z) := by
  apply ev_forall.mpr
  intro z
  apply ev_matrixP
  intro v
  have hu := hd.full_plane s z.2 v
  have g := hf.smooth_matrixOp.ready.mul_ap h hu
  have k := h.ap hu
  filter_upwards [g, k.rep, hf.per, hf.memLp (p := ⊤), hf.cm 0, k.cm 0]
    with i g kr fp fm fc kc
  have eq := (kr.mat fp fm).toFn_eq (fc.continuous.matrix_mulVec kc.continuous)
  rw [Patch.probe_mulVecP, g, eq, ← Matrix.mulVec_mulVec, Patch.probe_mulVecP,
    Matrix.mulVec_smul]

theorem Principal.principal_matrixOpP {f : Hy (ESU → Matrix J I ℂ)} (hf : Coeff b A f) :
    Principal b A 0 (matrixOp f) (fun q _ => f q) := by
  classical
  refine ⟨hf.smooth_matrixOp, Symbol.posOnly hf.per ?_,
    fun s x p hx _ => SymbolAt.zero.congr ?_⟩
  · exact fun s x hx => Patch.jet_of_coeff s hf (hx.mono fun h => h.trans (by norm_num))
  · have r := response_leftP (bump_meshCap b) hf (Ready.one Full.testDom) s
    filter_upwards [r, response_oneP (I := I) s, hx] with i r h hx
    filter_upwards [continuous_fst.norm.continuousAt.eventually
      (ge_mem_nhds (show ‖x‖ < 1 / 6 by linarith))] with z hz
    rw [Pi.sub_apply, sub_eq_zero, ← MatOp.mul_one (matrixOp f), r,
      show s.probe meshCap (1 : COp I I) z = 1 from h z.1 hz z.2, Matrix.mul_one]
    rfl

theorem Principal.oneP [DecidableEq I] :
    Principal b 1 0 (fun [UIdx] => (1 : COp I I)) (fun _ _ => 1) := by
  have c : Coeff b 1 (fun _ => (1 : Matrix I I ℂ)) := Coeff.const (by aprice [])
  exact (principal_matrixOpP c).rewriteP (.of_forall matrixOp_one.symm) (.of_forall rfl)

theorem Principal.principal_scalarOpP [DecidableEq I]
    {f : Hy (ESU → ℂ)} (hf : Coeff b A f) :
    Principal b A 0 (scalarOp (I := I) f) (fun q _ => f q • 1) :=
  (principal_matrixOpP hf.scalarMat).rewriteP (.of_forall (scalarOp_eq _))
    (.of_forall (by simp [scalarMat_eq]))

theorem response_scalarP {d : Hy (V 4 → ℝ)} {f : Hy (ESU → ℂ)}
    (hd : Bump b 1 d) (hf : Coeff b B f) (h : Ready Full Full T) (s : Hy Patch) :
    Ev (∀ z, s.probe d (scalarOp f ⊚ T) z =
      f (s.pt z.1) • s.probe d T z) := by
  classical
  filter_upwards [response_leftP hd hf.scalarMat h s] with i he z
  rw [scalarOp_eq, he, scalarMat_eq, Matrix.smul_mul, Matrix.one_mul]

theorem response_rightP {d : Hy (V 4 → ℝ)} (hd : Bump b 1 d)
    (h : Ready Full Full T) (M : Hy (Matrix I K ℂ)) (s : Hy Patch) :
    Ev (∀ z, s.probe d (T ⊚ matrixOp (fun _ => M)) z = s.probe d T z * M) := by
  have hf : Coeff b ‖M‖ (fun _ => M) := Coeff.const (.refl _)
  apply ev_forall.mpr
  intro z
  apply ev_matrixP
  intro v
  have hu := hd.full_plane s z.2 v
  filter_upwards [h.mul_ap hf.smooth_matrixOp.ready hu, hu.rep, hd.fn_plane s z.2 v,
    hf.per, hf.memLp (p := ⊤)] with i g hr hu fp fm
  have eq : matrixOp (fun _ => M) (s.plane d z.2 v) = s.plane d z.2 (M *ᵥ v) := by
    rw [← (hr.mat fp fm).coeff_eq, hu]
    unfold Patch.plane
    congr 1
    funext q
    simp only [Patch.pushFn]
    split
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    · exact Matrix.mulVec_zero M
  rw [Patch.probe_mulVecP, g, eq, ← Matrix.mulVec_mulVec, Patch.probe_mulVecP]

/-! ## Frame derivatives -/

private theorem carrier_rule (s : Patch) (x p : V 4) (i : Fin 4)
    (f g : ESU → Arr I) (hf : CmAt ESU 1 f (s.pt x)) (hg : CmAt ESU 1 g (s.pt x))
    (he : ∀ᶠ y in 𝓝 x, f (s.pt y) = plusExp p y • g (s.pt y)) :
    Ederiv i f (s.pt x) = plusExp p x • Ederiv i g (s.pt x) +
      (plusExp p x * (Complex.I * (s.freq x *ᵥ p) i)) • g (s.pt x) := by
  have D (f : ESU → Arr I) (hf : CmAt ESU 1 f (s.pt x)) :
      Ederiv i f (s.pt x) = fderiv ℝ (fun y => f (s.pt y)) x (s.freq x i) := by
    rw [s.deriv_pt hf]
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext
    simp [Pi.single_apply]
  let L : V 4 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun y := Complex.I * (p ⬝ᵥ y)
      map_add' := by simp [dotProduct_add, mul_add]
      map_smul' := by simp [dotProduct_smul, Complex.real_smul, mul_left_comm] }
  have hp : HasFDerivAt (plusExp p) (plusExp p x • L) x := L.hasFDerivAt.cexp
  have dg := (((s.cmAt_pt (by simp)).mp hg).differentiableAt one_ne_zero).hasFDerivAt
  rw [D _ hf, D _ hg, ((hp.smul dg).congr_of_eventuallyEq he).fderiv]
  have e : L (s.freq x i) = Complex.I * (s.freq x *ᵥ p) i := by
    change Complex.I * ↑(p ⬝ᵥ s.freq x i) = _
    rw [dotProduct_comm]
    rfl
  simp [e]

private theorem frame_response [DecidableEq I] (s : Hy Patch) (i : Fin 4) :
    Ev (∀ x, ‖x‖ < 1 / 6 → ∀ p,
      s.probe meshCap (frameOp (I := I) i) (x, p) =
        s.probe meshCap (frameOp i) (x, 0) + (Complex.I * (s.freq x *ᵥ p) i) • 1) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun p => ev_matrixP fun v => ?_
  have hp := (bump_meshCap .base).full_plane s p v
  have h0 := (bump_meshCap .base).full_plane s (fun [UIdx] => 0) v
  filter_upwards [hx, hp.cm 1, hp 4, (bump_meshCap .base).fn_plane s p v, h0.cm 1, h0 4,
    (bump_meshCap .base).fn_plane s (fun [UIdx] => 0) v] with j hx hc hp hf hc' h0 hf'
  have e (y : V 4) : plusExp 0 y = 1 := by simp [plusExp]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Patch.probe_mulVecP, Patch.probe_mulVecP, ← Ederiv_toFn hp, ← Ederiv_toFn h0,
    carrier_rule s x p i _ _ hc.cmAt hc'.cmAt]
  swap
  · filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds hx)]
      with y hy
    rw [hf, hf', plane_valueP s v hy, plane_valueP s v hy, e, one_smul]
  have nh : (s.half x : ℂ) ≠ 0 := by exact_mod_cast (s.half_pos x).ne'
  dsimp
  rw [hf', plane_valueP s v hx.le, e, one_smul, map_one, one_mul, smul_add]
  simp only [smul_smul]
  rw [mul_right_comm _ _ (plusExp p x), plusExp_cancelP, one_mul]
  congr 2
  conv_lhs =>
    rw [← mul_assoc, ← mul_assoc, mul_right_comm _ _ (plusExp p x),
      plusExp_cancelP, one_mul, mul_right_comm, mul_inv_cancel₀ nh, one_mul]

theorem Principal.principal_frameOpP [DecidableEq I] (b : Budget) (i : Fin 4) :
    Principal b 1 1 (frameOp (I := I) i) (fun _ p => (Complex.I * p i) • 1) := by
  have h := Smooth.frameOp (I := I) (b := b) i
  refine ⟨h, ?_, fun s x p hx _ => ?_⟩
  · have g : Symbol b 1 1 (fun _ p => Complex.I * p i) :=
      Symbol.map (Complex.I • Complex.ofRealCLM) (Symbol.coord _)
    have k : Symbol b 1 0 (fun _ _ => (1 : Matrix I I ℂ)) := Symbol.const (by aprice [])
    simpa using g.smul k
  · have fr : AllJetAt b 1 (fun y => s.probe meshCap (frameOp (I := I) i) (y, 0)) x := by
      simpa [brk_zero] using (h.testP s hx 0).freeze
    rw [sub_self]
    refine (SymbolAt.posOnly fr p).congr ?_
    filter_upwards [hx, frame_response (I := I) s i] with j hx g
    filter_upwards [continuous_fst.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < 1 / 6 by linarith))] with ⟨y, q⟩ hy
    exact sub_eq_of_eq_add (g y hy q)

/-! ## Composition

To calculate at a point, insert a scalar cutoff (W) between the factors
and use the torus formula on this product. The defect from the insertion
has smoothing local symbol at the point: if (T) has output killed by
a smaller cutoff `χ`, the product (ST) can be replaced by `[χ,S] T`
there, and we iterate.
-/

variable {S : Hy (COp J K)}

private theorem kill_gain (h : Smooth b A m S) (k : Smooth b B n T)
    {χ : Hy (ESU → ℂ)} (hc : Coeff b 1 χ) (hv : Ev (scalarOp χ ⊚ T = 0))
    (hx : Ev (‖x‖ ≤ 1 / 8)) (he : Ev (∀ᶠ y in 𝓝 x, χ (s.pt y) = 1)) (l : ℕ) :
    SymbolAt b (A * B) (m + n - l) (s.probe meshCap (S ⊚ T)) x p := by
  induction l generalizing m S with
  | zero => simpa using (h.mul k).testP s hx p
  | succ l ih =>
    have d := h.comm_scalarOp hc
    simp only [one_mul] at d
    rw [Nat.cast_succ, show m + n - (l + 1) = m - 1 + n - l by ring]
    apply (ih d).congr
    have eq : Ev ((scalarOp χ ⊚ S - S ⊚ scalarOp χ) ⊚ T =
        scalarOp χ ⊚ (S ⊚ T)) := by
      matcalc [hv] using [h.ready, k.ready, (hc.smooth_scalarOp (I := K)).ready,
        (hc.smooth_scalarOp (I := J)).ready]
    filter_upwards [response_scalarP (bump_meshCap b) hc (h.mul k).ready s, eq, he] with i g eq he
    filter_upwards [continuous_fst.continuousAt.eventually he] with z hz
    rw [eq, g, hz, one_smul]

private theorem insert_cap (h : Smooth b A m S) (k : Smooth b B n T) (s : Hy Patch)
    (hx : Ev (‖x‖ ≤ 1 / 8)) (p : Hy (V 4)) :
    ∃ V : Hy (COp I K), Smooth b (A * B) (m + n) V ∧
      SymbolAt b (A * B) (m + n - 2) (s.probe meshCap (S ⊚ T) - s.probe meshCap V) x p ∧
      Ev (s.pull meshCap ⊚ V ⊚ (s.pull meshCap)† =
        (s.pull meshCap ⊚ S ⊚ (s.pull meshCap)†) ⊚ s.pull meshCap ⊚ T ⊚ (s.pull meshCap)†) := by
  let w : Hy (ESU → ℂ) := fun q => ↑(s.weight meshCap q * s.weight meshCap q)
  have d := bump_meshCap (n := 4) b
  have f := d.coeff_weight s
  have hw : Coeff b 1 w := by simpa [w] using (f.mul f).ofReal
  have mT : Smooth b B n (scalarOp w ⊚ T) := by
    simpa using hw.smooth_scalarOp.mul k
  refine ⟨_, h.mul mT, ?_, ?_⟩
  · obtain ⟨e, he, h1, h0⟩ := exists_cube_cap (n := 4) (show 1 / 7 < (1 / 6:ℝ) by norm_num)
    let χ : Hy (ESU → ℂ) := fun q => ↑(s.weight e q)
    have hc : Coeff b 1 χ :=
      ((Bump.of_standard b he (show 1 / 6 < 25 / 64 by norm_num)
        (fun x h => h0 x h.le)).coeff_weight s).ofReal
    have ge : Ev (∀ᶠ y in 𝓝 x, χ (s.pt y) = 1) := by
      filter_upwards [hx] with i hx
      filter_upwards [continuous_norm.continuousAt.eventually
        (ge_mem_nhds (show ‖x‖ < 1 / 7 by linarith))] with y hy
      simp [χ, Patch.weight, Patch.valid_pt, s.focus_pt (hy.trans (by norm_num)), h1 y hy]
    have e₀ : Ev (scalarOp (I := J) χ ⊚ scalarOp w = scalarOp χ) := by
      filter_upwards [hc.memLp (p := 2), hw.memLp (p := 2)] with i hc hw
      rw [scalarOp_mul_scalarOp hc hw]
      congr 1
      funext q
      simp only [χ, w, Patch.weight]
      split
      · rcases le_total ‖s.focus q‖ (1 / 6) with hy | hy
        · simp [meshCap_eq_one hy]
        · simp [h0 _ hy]
      · simp
    have ev : Ev (scalarOp χ ⊚ (T - scalarOp w ⊚ T) = 0) := by
      matcalc [e₀] using [k.ready, (hw.smooth_scalarOp (I := J)).ready,
        (hc.smooth_scalarOp (I := J)).ready]
    simpa only [MatOp.mul_sub, Patch.probe_sub, Nat.cast_ofNat] using
      kill_gain (p := p) h (k.sub mT) hc ev hx ge 2
  · have e₀ : Ev ((s.pull meshCap)† ⊚ s.pull meshCap = scalarOp (I := J) w) :=
      d.cubeCut.mono fun hi => s.dag_pull hi hi
    matcalc [e₀] using [h.ready, k.ready, d.ready_pull (I := I) s,
      d.ready_pull (I := J) s, d.ready_pull (I := K) s,
      (hw.smooth_scalarOp (I := J)).ready]

def pairGrad (f : MSym 4 J K) (g : MSym 4 I J) : MSym 4 I K :=
  fun z => ∑ i, pξ i f z * px i g z

theorem pull_germP (s : Hy Patch) (T : Hy (COp I J)) (hx : Ev (‖x‖ ≤ 1 / 8)) (p : Hy (V 4)) :
    Ev (s.probe meshCap T =ᶠ[𝓝 (x, p)] s.pullSym meshCap meshCap T) := by
  filter_upwards [hx] with i hx
  filter_upwards [continuous_fst.norm.continuousAt.eventually
    (ge_mem_nhds (show ‖x‖ < 1 / 6 by linarith))] with z hz
  rw [Patch.pullSym_apply, intoCube_eq (hz.trans_lt (by norm_num)), meshCap_eq_one hz, one_smul]

theorem response_productP (h : Smooth b A m S) (k : Smooth b B n T) (s : Hy Patch)
    (hx : Ev (‖x‖ ≤ 1 / 8)) (p : Hy (V 4)) :
    SymbolAt b (A * B) (m + n - 2)
      (fun z => s.probe meshCap (S ⊚ T) z - s.probe meshCap S z * s.probe meshCap T z +
        Complex.I • pairGrad (s.probe meshCap S) (s.probe meshCap T) z) x p := by
  obtain ⟨V, v, low, e⟩ := insert_cap h k s hx p
  have d := bump_meshCap (n := 4) b
  refine (low.add (((h.pullSym d d s).product (k.pullSym d d s) (v.pullSym d d s) ?_).jet x p)).congr ?_
  · intro r t
    refine RMB.zero.congr ?_
    filter_upwards [v.pull_eq d d s, h.pull_eq d d s, k.pull_eq d d s, e] with i a g l e
    rw [← a, ← g, ← l, e, sub_self]
  · filter_upwards [pull_germP s S hx p, pull_germP s T hx p, pull_germP s V hx p] with i gs at' av
    filter_upwards [gs.eventuallyEq_nhds, at'.eventuallyEq_nhds, av] with z gs at' av
    simp only [Pi.sub_apply, pairGrad, pξ, px, gs.fderiv_eq, at'.fderiv_eq,
      gs.self_of_nhds, at'.self_of_nhds, av]
    abel

theorem SymbolAt.pairGradP {f : Hy (MSym 4 J K)} {g : Hy (MSym 4 I J)}
    (hf : SymbolAt b A m f x p) (hg : SymbolAt b B n g x p) :
    SymbolAt b (A * B) (m + n - 1) (pairGrad f g) x p :=
  SymbolAt.sum fun i _ => ((hf.pξ i).mul (hg.px i)).of_le (by linarith)

theorem SymbolAt.i_mulP {f : Hy (MSym 4 I J)} (hf : SymbolAt b A m f x p) :
    SymbolAt b A m (fun z => Complex.I • f z) x p := by
  simpa using (SymbolAt.const (show ‖Complex.I‖ ≲[b] 1 by aprice [])).smul hf

theorem response_mulP (h : Smooth b A m S) (k : Smooth b B n T) (s : Hy Patch)
    (hx : Ev (‖x‖ ≤ 1 / 8)) (p : Hy (V 4)) :
    SymbolAt b (A * B) (m + n - 1)
      (fun z => s.probe meshCap (S ⊚ T) z - s.probe meshCap S z * s.probe meshCap T z) x p :=
  (((response_productP h k s hx p).of_le (by linarith)).sub
    ((h.testP s hx p).pairGradP (k.testP s hx p)).i_mulP).rewriteP (.of_forall (by simp))

theorem Principal.mulP {f : Hy (FSym J K)}
    (h : Principal b A m S f) (k : Principal b B n T a) :
    Principal b (A * B) (m + n) (S ⊚ T) (fun q p => f q p * a q p) := by
  refine ⟨h.smooth.mul k.smooth, h.symbol.mul k.symbol, fun s x p hx hp => ?_⟩
  have e := response_mulP h.smooth k.smooth s hx p
  have r₁ := (h.test s x p hx hp).mul (k.smooth.testP s hx p)
  have r₂ := (h.symbol.testP hx hp).mul (k.test s x p hx hp)
  refine ((e.add (r₁.of_le (by linarith))).add (r₂.of_le (by linarith))).rewriteP ?_
  simp only [Pi.sub_apply, Patch.inChart, Matrix.sub_mul, Matrix.mul_sub]
  exact .of_forall (by intros; abel)

theorem Principal.dagP (h : Principal b A m T a) :
    Principal b A m T† (fun q p => (a q p)ᴴ) := by
  refine ⟨h.smooth.dag, h.symbol.conjTranspose, fun s x p hx hp => ?_⟩
  have d := bump_meshCap (n := 4) b
  refine ((((h.smooth.pullSym d d s).adjoint (h.smooth.dag.pullSym d d s)
    ?_).jet x p).add (h.test s x p hx hp).conjTranspose).congr ?_
  · have assoc : Ev (s.pull meshCap ⊚ T† ⊚ (s.pull meshCap)† =
        (s.pull meshCap ⊚ T ⊚ (s.pull meshCap)†)†) := by
      matcalc using [h.smooth.ready, d.ready_pull (I := I) s, d.ready_pull (I := J) s]
    filter_upwards [h.smooth.pull_eq d d s, h.smooth.dag.pull_eq d d s, assoc] with i l r e
    rwa [← r, ← l]
  · filter_upwards [pull_germP s T hx p, pull_germP s T† hx p] with i gt gd
    filter_upwards [gt, gd] with z et ed
    simp [et, ed, Patch.inChart]

namespace Principal

variable [DecidableEq I] {v : Hy (ESU → V 4)}

theorem principal_diffOpP (h : Coeff b A v) :
    Principal b A 1 (diffOp (I := I) v)
      (fun q p => (Complex.I * ((v q ⬝ᵥ p : ℝ) : ℂ)) • 1) := by
  have g (i : Fin 4) : Principal b A 1
      (scalarOp (fun p => (v p i : ℂ)) ⊚ frameOp (I := I) i)
      (fun q p => ((v q i : ℂ) • (1 : Matrix I I ℂ)) * ((Complex.I * p i) • (1 : Matrix I I ℂ))) := by
    simpa using (principal_scalarOpP (I := I) (h.apply i).ofReal).mulP (principal_frameOpP b i)
  refine (sumP (s := Finset.univ) (fun i _ => g i)).rewriteP
    (.of_forall (diffOp_def _)) (.of_forall ?_)
  intro w; funext q p
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_left_comm]

theorem principal_momOpP (h : Coeff b A v) :
    Principal b A 1 (momOp (I := I) v) (fun q p => (v q ⬝ᵥ p) • 1) := by
  have g := principal_diffOpP (I := I) h
  unfold momOp
  refine (((g.subP g.dagP).smulP (-Complex.I / 2)).adjustP ?_ le_rfl).rewriteP
    (.of_forall rfl) (.of_forall ?_)
  · aprice []
  · intro w; funext q p
    rw [← Complex.coe_smul]
    simp only [Pi.smul_apply, Pi.sub_apply, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, ← sub_smul, smul_smul]
    congr 1
    apply Complex.ext <;> simp
    ring

end Principal

/-! ## Commutators -/

theorem SymbolAt.diff_nearP {f : Hy (MSym 4 I J)} (h : SymbolAt b A m f x p) :
    Ev (∀ᶠ z in 𝓝 (x, p), DifferentiableAt ℝ f z) := by
  filter_upwards [h.cd 1] with i h
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.differentiableAt (by simp)

theorem pairGrad_lowP {f f' : Hy (MSym 4 J K)} {g g' : Hy (MSym 4 I J)}
    (hf : SymbolAt b A m f x p) (hg : SymbolAt b B n g x p)
    (hf' : SymbolAt b A m f' x p) (hg' : SymbolAt b B n g' x p)
    (kf : SymbolAt b A (m - 1) (f - f') x p) (kg : SymbolAt b B (n - 1) (g - g') x p) :
    SymbolAt b (A * B) (m + n - 2) (fun z => pairGrad f g z - pairGrad f' g' z) x p := by
  refine (((kf.pairGradP hg).of_le (by linarith)).add
    ((hf'.pairGradP kg).of_le (by linarith))).congr ?_
  filter_upwards [hf.diff_nearP, hf'.diff_nearP, hg.diff_nearP, hg'.diff_nearP]
    with i h h' k k'
  filter_upwards [h, h', k, k'] with z h h' k k'
  simp only [pairGrad, px, pξ, fderiv_sub h h', fderiv_sub k k',
    sub_apply, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib]
  abel

private theorem response_expansion {f : Hy (FSym J K)}
    (h : Principal b A m S f) (k : Principal b B n T a)
    (hx : Ev (‖x‖ ≤ 1 / 8)) (hp : Ev (1 < ‖s.freq x *ᵥ p‖)) :
    SymbolAt b (A * B) (m + n - 2) (fun z =>
        Complex.I •
          (s.probe meshCap (S ⊚ T) z - s.probe meshCap S z * s.inChart a z
            - s.inChart f z * s.probe meshCap T z + s.inChart f z * s.inChart a z) -
        pairGrad (s.inChart f) (s.inChart a) z) x p := by
  have e := response_productP h.smooth k.smooth s hx p
  have d := h.test s x p hx hp
  have d' := k.test s x p hx hp
  have g := pairGrad_lowP (h.smooth.testP s hx p) (k.smooth.testP s hx p)
    (h.symbol.testP hx hp) (k.symbol.testP hx hp) d d'
  refine ((e.add ((d.mul d').of_le (by linarith))).i_mulP.add g).rewriteP (.of_forall ?_)
  intro i z
  simp only [Pi.sub_apply, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  abel

private theorem diff_comm {f : MSym 4 I I} {z : PS 4} (v : PS 4) (M : Matrix I I ℂ)
    (h : DifferentiableAt ℝ f z)
    (he : ∀ᶠ y in 𝓝 z, f y * M = M * f y) :
    fderiv ℝ f z v * M = M * fderiv ℝ f z v := by
  classical
  let L := (LinearMap.mulLeft ℝ M).toContinuousLinearMap
  let R := (LinearMap.mulRight ℝ M).toContinuousLinearMap
  have eq : R ∘ f =ᶠ[𝓝 z] L ∘ f := he
  exact DFunLike.congr_fun (((R.hasFDerivAt.comp z h.hasFDerivAt).congr_of_eventuallyEq
    eq.symm).unique (L.hasFDerivAt.comp z h.hasFDerivAt)) v

theorem Patch.freq_contP (s : Patch) :
    Continuous (fun z : PS 4 => s.freq z.1 *ᵥ z.2) :=
  (s.contDiff_freq.continuous.comp continuous_fst).matrix_mulVec continuous_snd

variable {f g' : Hy (FSym I I)} {Y Z : Hy (COp I I)}

private theorem poisson_chart (hf : Symbol b A m f) (hg : Symbol b B n g') (s : Hy Patch)
    (hc : Ev (∀ q p, 1 < ‖p‖ → ∀ q' p', 1 < ‖p'‖ →
      f q p * g' q' p' = g' q' p' * f q p)) :
    Ev (∀ z : PS 4, ‖z.1‖ ≤ 25 / 64 → 1 < ‖s.freq z.1 *ᵥ z.2‖ →
      s.inChart (poisson f g') z =
        pairGrad (s.inChart f) (s.inChart g') z - pairGrad (s.inChart g') (s.inChart f) z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hx => ev_imp.mpr fun hp => ?_
  filter_upwards [hp, hc,
    (hf.inChart s _ _ hx hp).diff, (hg.inChart s _ _ hx hp).diff,
    (hf.jet_big s _ _ hx hp).cd 1, (hg.jet_big s _ _ hx hp).cd 1]
    with i hp hc df dg rf rg
  rw [s.poisson_inChart z rf rg, Finset.sum_sub_distrib, pairGrad, pairGrad]
  congr 1
  have hr := s.freq_contP.norm.continuousAt.eventually (lt_mem_nhds hp)
  refine Finset.sum_congr rfl fun i _ => diff_comm _ _ df ?_
  filter_upwards [hr] with y hy
  symm
  unfold pξ
  apply diff_comm _ _ dg
  filter_upwards [hr] with w hw
  exact (hc _ _ hy _ _ hw).symm

namespace Principal

theorem comm_smooth_aux (h : Principal b A m Y f) (k : Principal b B n Z g')
    (hc : Ev (∀ q p, 1 < ‖p‖ → f q p * g' q p = g' q p * f q p)) :
    Smooth b (A * B) (m + n - 1) (Y ⊚ Z - Z ⊚ Y) := by
  apply ((h.mulP k).subP ((k.mulP h).adjustP (by aprice []) (by linarith))).lowerP
  exact Symbol.zero.congr_high (hc.mono fun h q p hp => sub_eq_zero.mpr (h q p hp))

private theorem comm_aux (h : Principal b A m Y f) (k : Principal b B n Z g')
    (hc : Ev (∀ q p, 1 < ‖p‖ → ∀ q' p', 1 < ‖p'‖ →
      f q p * g' q' p' = g' q' p' * f q p))
    (hf : ∀ s : Hy Patch, Ev (∀ q p, 1 < ‖p‖ → ∀ z,
      f q p * s.probe meshCap Z z = s.probe meshCap Z z * f q p))
    (hg : ∀ s : Hy Patch, Ev (∀ q p, 1 < ‖p‖ → ∀ z,
      g' q p * s.probe meshCap Y z = s.probe meshCap Y z * g' q p)) :
    Principal b (A * B) (m + n - 1) (Complex.I • (Y ⊚ Z - Z ⊚ Y)) (poisson f g') := by
  have low := comm_smooth_aux h k (hc.mono fun h _ _ hp => h _ _ hp _ _ hp)
  refine ⟨(low.smul Complex.I).adjust (by simpa using Budget.Bound.refl _) le_rfl,
    h.symbol.poisson k.symbol, fun s x p hx hp => ?_⟩
  rw [show m + n - 1 - 1 = m + n - 2 by ring]
  refine ((response_expansion h k hx hp).sub
    ((response_expansion k h hx hp).adjust (by aprice []) (by linarith))).congr ?_
  filter_upwards [poisson_chart h.symbol k.symbol s hc, hc, hf s, hg s, hp, hx]
    with i hpz hc hf hg hp hx
  filter_upwards [s.freq_contP.norm.continuousAt.eventually (lt_mem_nhds hp),
    continuous_fst.norm.continuousAt.eventually (ge_mem_nhds (hx.trans_lt
      (show 1 / (8:ℝ) < 25 / 64 by norm_num)))] with z hp hx
  rw [Patch.probe_smul, Patch.probe_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
    hpz z hx hp]
  unfold Patch.inChart
  rw [hf _ _ hp, hg _ _ hp, hc _ _ hp _ _ hp]
  simp only [smul_add, smul_sub]
  abel

theorem scalar_commP (h : Principal b A m Y f) (k : Principal b B n Z g')
    (hf : Ev (∀ q p, 1 < ‖p‖ → ∀ M, f q p * M = M * f q p))
    (hg : Ev (∀ q p, 1 < ‖p‖ → ∀ M, g' q p * M = M * g' q p)) :
    Principal b (A * B) (m + n - 1) (Complex.I • (Y ⊚ Z - Z ⊚ Y)) (poisson f g') :=
  comm_aux h k (hf.mono fun h _ _ hp _ _ _ => h _ _ hp _)
    (fun _ => hf.mono fun h _ _ hp _ => h _ _ hp _)
    (fun _ => hg.mono fun h _ _ hp _ => h _ _ hp _)

private theorem response_comm (h : Smooth b A m Z)
    (hc : Ev (∀ q p, 1 < ‖p‖ →
      matrixOp (fun _ => f q p) ⊚ Z = Z ⊚ matrixOp (fun _ => f q p))) (s : Hy Patch) :
    Ev (∀ q p, 1 < ‖p‖ → ∀ z,
      f q p * s.probe meshCap Z z = s.probe meshCap Z z * f q p) := by
  refine ev_forall.mpr fun q => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have hf : Coeff b ‖f q p‖ (fun _ => f q p) := Coeff.const (.refl _)
  filter_upwards [hp, hc, response_leftP (bump_meshCap b) hf h.ready s,
    response_rightP (bump_meshCap b) h.ready (f q p) s] with i hp hc l r z
  rw [← l, ← r, hc _ _ hp]

theorem commP (h : Principal b A m Y f) (k : Principal b B n Z g')
    (hc : Ev (∀ q p, 1 < ‖p‖ → ∀ q' p', 1 < ‖p'‖ →
      f q p * g' q' p' = g' q' p' * f q p))
    (hf : Ev (∀ q p, 1 < ‖p‖ →
      matrixOp (fun _ => f q p) ⊚ Z = Z ⊚ matrixOp (fun _ => f q p)))
    (hg : Ev (∀ q p, 1 < ‖p‖ →
      matrixOp (fun _ => g' q p) ⊚ Y = Y ⊚ matrixOp (fun _ => g' q p))) :
    Principal b (A * B) (m + n - 1) (Complex.I • (Y ⊚ Z - Z ⊚ Y)) (poisson f g') :=
  comm_aux h k hc (response_comm k.smooth hf) (response_comm h.smooth hg)

end Principal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
