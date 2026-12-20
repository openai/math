module
public import OAI.NumberTheory.BSD.C10.Decouple.API
public import OAI.NumberTheory.BSD.C10.Project.Sharp
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
public import OAI.NumberTheory.BSD.C10.Stage.Template
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C10.Project.Cone
import OAI.NumberTheory.BSD.C10.Project.Rays

set_option autoImplicit false

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Matrix Quaternion Matrix.Norms.Frobenius RealInnerProductSpace
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10

open Project PConfig QHerm

variable {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
variable {E : e.External} {I : Idx} {Ω : Sample}

namespace PConfig

variable {p : PConfig} {X : QHerm p.A}
variable [Decouple]

theorem kernel_h_deriv (hX : p.OK X) (B : Matrix p.A I ℍ) (V : Formula e p.cfg E)
    (hV : ∀ {Z : QHerm I}, 0 ≤ Z →
      ∀ᶠ t : ℝ in 𝓝[>] 0, p.rank (X + t • Z.cong B) V = p.rank X V)
    {C r} (f : Face C p.cfg r) (x : Exit r) :
    ∃ Q : QHerm I,
      (∀ u, Q.eval u = p.h X (B * u) (V ⊓ Formula.exitPull f x ⊥)) ∧
      ∀ {Z}, 0 ≤ Z → HasDerivWithinAt
        (fun t : ℝ => p.rank (X + t • Z.cong B) (V ⊓ Formula.exitPull f x ⊥))
        ⟪Q,Z⟫ (Ici 0) 0 := by
  classical
  let K := V ⊓ Formula.exitPull f x ⊥
  simp only [← cong_smul]
  apply ray_tangent (f := fun Z => p.rank (X + Z.cong B) K)
  intro J _ u
  obtain ⟨Y, hu, hY⟩ := as_probe_matrix u
  rw [hasRightDeriv_iff, ← hY]
  simp only [cong_smul, cong_cong, zero_smul, cong_zero, add_zero]
  simpa only [Matrix.mul_assoc, hu] using
    p.tendsto_div_ker hX (.of J) (B * Y) V
      (by rw [← cong_cong]; exact hV (cong_nonneg zero_le_one _)) f x

theorem eventually_div_lt_probe (hX : p.OK X) (b : QCol p.A)
    (V : Formula e p.cfg E) {c : ℝ} (hc : p.h X b V < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    (p.rank (X + t • rankOne b) V - p.rank X V) / t < c := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have hb : cong 1 b = rankOne b := QHerm.ext (by simp [rankOne])
  rw [← hb]
  refine (p.eventually_div_le hX .unit b V (c := d) ?_).mono fun _ h => h.trans_lt hd'
  have e : b * QCol.e () = b := Matrix.ext fun _ _ => QCol.mul_e_apply ..
  simpa [e] using hd

variable [QueryAPI]

theorem h_nonpos (hX : p.OK X) (b : QCol p.A) (V : Formula e p.cfg E) :
    p.h X b V ≤ 0 :=
  neg_nonpos.mpr ((p.capFinite hX b V).nonneg (W_ok hX b))

theorem h_zero_of_rank_const (hX : p.OK X) (b : QCol p.A) (V : Formula e p.cfg E)
    (hV : ∀ᶠ t : ℝ in 𝓝[>] 0, p.rank (X + t • rankOne b) V = p.rank X V) :
    p.h X b V = 0 := by
  refine (h_nonpos hX b V).antisymm ?_
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := (hV.and (eventually_div_lt_probe hX b V h)).exists
  simp [ht] at ht'

variable [DSL]

theorem usc_h {α : Type*} [TopologicalSpace α] (V : Formula e p.cfg E)
    {X : α → QHerm p.A} {b : α → QCol p.A}
    (hx : Continuous X) (hb : Continuous b) (hX : ∀ a, p.OK (X a)) :
    UpperSemicontinuous (fun a => p.h (X a) (b a) V) := by
  apply LowerSemicontinuous.neg
  rw [← lowerSemicontinuousOn_univ_iff]
  apply lowerSemicontinuousOn_capSup (fun a _ => p.capFinite (hX a) (b a) V)
  intro u _
  apply Continuous.continuousOn
  apply Continuous.sub
  · exact continuous_const.mul ((rank_locallyLipschitzOn _ V).continuousOn.comp_continuous hx hX)
  · exact (W_locallyLipschitz _).continuousOn.comp_continuous
      (hx.prodMk (hb.prodMk continuous_const)) hX

end PConfig

namespace XStage

variable [DSL]
variable (s : XStage I Ω) {Z₀ : QHerm I}

section
omit [e.Queryable]

/-- Uniform slope bound along a fixed direction.
Also applies outside PSD cone. -/
private theorem slopes (hZ₀ : s.Legal Z₀) (V : Formula e s.cfg E) (Z : QHerm I) :
    ∃ C : ℝ, RayOK
      (fun t x => s.p.rank (s.varX (Z₀ + t • Z) x) V) C := by
  obtain ⟨C,hC⟩ := ray_lipschitz s.p.isOpen_ok (s.continuous_varX_right Z₀) hZ₀
    (rank_locallyLipschitzOn _ V)
  simp only [varX_add, cong_smul]
  exact ⟨_,hC _⟩

/-- Integrate ray derivatives. -/
theorem rho_right_of_deriv (hZ₀ : s.Legal Z₀)
    {Z : QHerm I} {V : Formula e s.cfg E} {d : Ω → ℝ}
    (hd : ∀ x, HasDerivWithinAt
      (fun t : ℝ => s.p.rank (s.varX (Z₀ + t • Z) x) V) (d x) (Ici 0) 0) :
    Integrable d Ω.law ∧ HasDerivWithinAt
      (fun t : ℝ => s.rho (Z₀ + t • Z) V) (Ω.mean d) (Ici 0) 0 := by
  obtain ⟨_,h⟩ := s.slopes hZ₀ V Z
  exact h.deriv hd

theorem rho_tangent_of_deriv (hZ₀ : s.Legal Z₀)
    {V : Formula e s.cfg E} (Q : Ω → QHerm I)
    (hQ : ∀ x {Z : QHerm I}, 0 ≤ Z → HasDerivWithinAt
      (fun t : ℝ => s.p.rank (s.varX (Z₀ + t • Z) x) V) ⟪Q x,Z⟫ (Ici 0) 0) :
    ∃ d : QHerm I, (∀ u, d.eval u = Ω.mean (fun x => (Q x).eval u)) ∧
      ∀ {Z}, 0 ≤ Z → HasDerivWithinAt
        (fun t : ℝ => s.rho (Z₀ + t • Z) V) ⟪d,Z⟫ (Ici 0) 0 := by
  obtain ⟨d, hd⟩ := dual_cone (f := fun Z => Ω.mean (fun x => ⟪Q x,Z⟫))
    (fun _ _ => by simp [inner_add_right])
    (fun _ _ => by simp [real_inner_smul_right])
  refine ⟨d, fun u => ?_, fun {Z} hZ => ?_⟩
  · simpa using (hd (rankOne_nonneg u)).symm
  · rw [← hd hZ]
    exact (s.rho_right_of_deriv hZ₀ (fun x => hQ x hZ)).2

/-- Certification of Sharp. -/
theorem sharp_of_pointwise (V : Formula e s.cfg E)
    (σ : Ω → QCol I → ℝ) (hc : LowerSemicontinuous (Function.uncurry σ))
    (hl : ∀ x u, s.p.HasLift (s.X x) (s.B * u) V (σ x u))
    (hd : ∀ x, ∃ Q : QHerm I, (∀ u, Q.eval u = σ x u) ∧
      ∀ {Z}, 0 ≤ Z → HasDerivWithinAt (fun t : ℝ => s.p.rank (s.varX (t • Z) x) V)
        ⟪Q,Z⟫ (Ici 0) 0) :
    ∃ d, s.Sharp V d := by
  choose Q he hQ using hd
  obtain ⟨d,hm,hd⟩ := s.rho_tangent_of_deriv s.legal_zero (V := V) Q
    (fun x _ h => by simp only [zero_add]; exact hQ x h)
  simp only [zero_add] at hd
  refine ⟨d,hd,σ,hc,?_,fun u => by simp [hm, he],hl⟩
  intro u
  refine (s.rho_right_of_deriv s.legal_zero (Z := rankOne u) (V := V) ?_).1
  intro x
  simpa [he] using hQ x (rankOne_nonneg u)

end
variable [Decouple] [QueryAPI]
variable (hZ₀ : s.Legal Z₀) (V : Formula e s.cfg E)

section
variable (u : QCol I)
include hZ₀

omit [Decouple] in
private theorem negF (v : ℝ) :
    Continuous (fun x => - s.p.F (s.varX Z₀ x) (s.B * u) V v v) :=
  (s.F_continuous_sample hZ₀ u V v v).neg

private theorem cap_limit :
    Integrable (fun x => s.p.h (s.varX Z₀ x) (s.B * u) V) Ω.law ∧
    Tendsto (fun v => s.F Z₀ u V v v) atTop
      (𝓝 (-Ω.mean (fun x => s.p.h (s.varX Z₀ x) (s.B * u) V))) := by
  obtain ⟨C,hC⟩ := s.slopes hZ₀ V (rankOne u)
  have hb (x) : -C ≤ s.p.h (s.varX Z₀ x) (s.B * u) V := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ :=
      (hC.bound.and (eventually_div_lt_probe (hZ₀ x) _ V h)).exists
    apply ht'.not_ge
    simpa only [s.varX_add, cong_smul, cong_rankOne, zero_smul, add_zero] using
      (abs_le.mp (ht x)).1
  have h := Ω.mean_of_bounded_convergence (.of_forall fun v =>
    s.negF hZ₀ V u v) C
    ((eventually_ge_atTop 0).mono fun v hv x => by
      rw [abs_neg, abs_of_nonneg ((s.p.W_ok (hZ₀ x) _).capCost_nonneg _ hv hv)]
      exact ((s.p.capFinite (hZ₀ x) _ V).le hv).trans (neg_le_neg_iff.mp (hb x)))
    (fun x => ((s.p.capFinite (hZ₀ x) _ V).tendsto (s.p.W_ok (hZ₀ x) _)).neg)
  refine ⟨h.1, ?_⟩
  simp_rw [s.F_eq]
  simpa only [Sample.mean_neg, neg_neg, PConfig.h] using h.2.neg

theorem integrable_h :
    Integrable (fun x => s.p.h (s.varX Z₀ x) (s.B * u) V) Ω.law :=
  (s.cap_limit hZ₀ V u).1

theorem capFinite : CapFinite (s.rho Z₀) (s.W Z₀ u) V :=
  CapFinite.of_tendsto (s.W_ok hZ₀ u) (s.cap_limit hZ₀ V u).2

theorem mean_h :
    Ω.mean (fun x => s.p.h (s.varX Z₀ x) (s.B * u) V) =
      - capSup (s.rho Z₀) (s.W Z₀ u) V :=
  by rw [capSup_eq_of_tendsto (s.W_ok hZ₀ u) (s.cap_limit hZ₀ V u).2, neg_neg]

end

include hZ₀ in
/-- Integrated first variation bound; upper Dini derivative on any PSD ray
is bounded by the sum of negative limiting caps, in any
presentation of the ray as a sum of probe rank-one directions. -/
theorem eventually_div_lt {J : Type} [Fintype J] (u : J → QCol I) {c : ℝ}
    (hc : ∑ j, - capSup (s.rho Z₀) (s.W Z₀ (u j)) V < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (s.rho (Z₀ + t • ∑ j, rankOne (u j)) V - s.rho Z₀ V) / t < c := by
  classical
  obtain ⟨Y,hu,hY⟩ := as_probe_matrix u
  rw [← hY]
  obtain ⟨C,hC⟩ := s.slopes hZ₀ V (cong 1 Y)
  obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_finsetSum _ fun j _ =>
      ((s.capFinite hZ₀ V (u j)).tendsto (s.W_ok hZ₀ _)).neg).eventually
        (gt_mem_nhds hc))).exists
  have h := Ω.eventually_lt_mean_upper hC.continuous C hC.bound
    (continuous_finsetSum Finset.univ fun j _ => s.negF hZ₀ V (u j) v)
    (fun x r hr => by
      simp only [s.varX_add, cong_smul, cong_cong, zero_smul, add_zero]
      obtain ⟨d,hd,hd'⟩ := exists_between hr
      apply (s.p.eventually_div_le (hZ₀ x) (.of J) _ V ?_).mono fun _ h => h.trans_lt hd'
      simp only [Matrix.mul_assoc, hu]
      exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ =>
        neg_le_neg ((s.p.capFinite (hZ₀ x) _ V).le hv)) hd)
    c (by simpa only [Sample.mean_sum, Sample.mean_neg, ← s.F_eq] using hv')
  simpa only [Sample.mean_div_const, Sample.mean_sub, zero_smul, add_zero, rho] using h

include hZ₀ in
theorem deriv_le {J : Type} [Fintype J] (u : J → QCol I) {d : ℝ}
    (hd : HasDerivWithinAt
      (fun t : ℝ => s.rho (Z₀ + t • ∑ j, rankOne (u j)) V) d (Ici 0) 0) :
    d ≤ ∑ j, - capSup (s.rho Z₀) (s.W Z₀ (u j)) V := by
  rw [hasRightDeriv_iff] at hd
  simp only [zero_smul, add_zero] at hd
  exact le_of_forall_gt_imp_ge_of_dense fun _ h =>
    le_of_tendsto hd ((s.eventually_div_lt hZ₀ V u h).mono fun _ h => h.le)

variable {s V} {d : QHerm I}

theorem Sharp.eval_le (h : s.Sharp V d) (u : QCol I) :
    d.eval u ≤ - capSup (s.rho 0) (s.W 0 u) V := by
  simpa using s.deriv_le s.legal_zero V (fun _ : Unit => u) (d := d.eval u)
    (by simpa using h.deriv (rankOne_nonneg u))

theorem Sharp.nonpos (h : s.Sharp V d) : d ≤ 0 := by
  refine QHerm.le_iff.mpr fun u => (h.eval_le u).trans ?_
  rw [eval_zero, neg_nonpos]
  exact (s.capFinite s.legal_zero V u).nonneg (s.W_ok s.legal_zero u)

end XStage
end OAI.NumberTheory.BSD.C10

/-! ## Transport sharpness -/

namespace OAI.NumberTheory.BSD.C10
variable {e : Engine} {E F : e.External} {I : Idx} {Ω : Sample} {d : QHerm I}

namespace XStage.Sharp
variable {s t : XStage I Ω} {V : Formula e s.cfg E}

theorem grow (h : s.Sharp V d) (a : E.Slot F) {r : ℝ}
    (hv : F.lim.vol = E.lim.vol * r) :
    s.Sharp (V.grow a) (r • d) :=
  (h.cyl_of_vol a.aux (a.fac.lim.vol_eq.trans hv)).iso a.fac

theorem grow_one (h : s.Sharp V d) (a : E.Slot F)
    (hv : F.lim.vol = E.lim.vol) :
    s.Sharp (V.grow a) d := by
  simpa only [one_smul] using h.grow a (r := 1) (by rwa [mul_one])

end XStage.Sharp

variable [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]

namespace XStage.Sharp

theorem tr {s t : XStage I Ω} {V : Formula e s.cfg E}
    (h : s.Sharp V d) (f : s.Emb t) :
    t.Sharp (V.tr f.hom) d where
  deriv hZ := (h.deriv hZ).congr_of_mem
    (fun _ ha => f.rho_tr (t.legal_of_nonneg (smul_nonneg ha hZ)) V) self_mem_Ici
  lift := by
    obtain ⟨σ,hc,hi,hm,hl⟩ := h.lift
    refine ⟨σ,hc,hi,hm,fun x u => .embed f.emb ?_⟩
    rw [f.X]
    specialize hl x u
    rw [← f.B] at hl
    exact hl

end XStage.Sharp

namespace XSystem

variable (S : XSystem e Ω) {i j : S.Sel}

theorem sharp_lift (h : i ≤ j) {V : S.Tpl i I E} (hV : (S.space i I).Sharp V d) :
    (S.space j I).Sharp (S.lift h V) d := by
  rw [lift_apply]
  exact (hV.tr (S.stepPow h I)).grow_one _ (by rw [total_vol,total_vol])

variable {S}

theorem Widen.sharp_capture {t : XStage I (Ω.pow I)} {f : (S.space i I).Emb t}
    (w : S.Widen f F) (hv : F.lim.vol = 1)
    {V : Formula e t.cfg (S.total i I E ⊗ₓ F)} (hV : t.Sharp V d) :
    (S.space w.j I).Sharp (w.capture V) d := by
  rw [Widen.capture_apply]
  exact (hV.tr w.emb).grow_one _ (by rw [w.vol E,hv,inv_one,mul_one])

end XSystem
end OAI.NumberTheory.BSD.C10
