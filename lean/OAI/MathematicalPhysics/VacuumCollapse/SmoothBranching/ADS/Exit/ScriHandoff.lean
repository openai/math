module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIHits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise.Vessel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBaseBlend

/-!
# Calibrated curves: handoff

Return results of the fiberwise scri calculation in the form of
approximate identities of the fields, for use in actual exit
coordinates. Then specialize to the reference model (exact identities).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section
namespace Fiberwise

open Set Filter Ultra ZoomCalc
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Rate
variable [Zoom]

/-- The given estimate holds with any tolerance past some flat threshold. -/
def Rate (p : Hy (ℝ → Prop)) : Prop :=
  ∃ t : Hy ℝ, Flat t ∧ Ev (∀ ε, t ≤ ε → p ε)

namespace Rate
variable {p q : Hy (ℝ → Prop)}

theorem get (h : Rate p) : ∃ t : Hy ℝ, Flat t ∧ Ev (p t) :=
  let ⟨t,f,g⟩ := h
  ⟨t, f, g.mono fun a => a t le_rfl⟩

theorem lift (h : Rate p) (g : Ev (∀ ε, p ε → q ε)) : Rate q := by
  obtain ⟨t,f,k⟩ := h
  refine ⟨t,f,?_⟩
  filter_upwards [g,k] with _ g k ε e
  exact g ε (k ε e)

theorem pair (h : Rate p) (g : Rate q) : Rate (fun ε => p ε ∧ q ε) := by
  obtain ⟨t,f,a⟩ := h
  obtain ⟨u,g,b⟩ := g
  rcases ev_or.mp (show Ev (t ≤ u ∨ u ≤ t) from .of_forall (le_total ..)) with hu|ht
  · refine ⟨u,g,?_⟩
    filter_upwards [hu,a,b] with _ h a b ε e using ⟨a ε (h.trans e), b ε e⟩
  · refine ⟨t,f,?_⟩
    filter_upwards [ht,a,b] with _ h a b ε e using ⟨a ε e, b ε (h.trans e)⟩

theorem finite {ι : Type*} [Fintype ι] {p : ι → Hy (ℝ → Prop)} (h : ∀ i, Rate (p i)) :
    Rate (fun ε => ∀ i, p i ε) := by
  classical
  suffices ∀ s : Finset ι, Rate (fun ε => ∀ i ∈ s, p i ε) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, .zero, .of_forall (by simp)⟩
  | @insert i s _ ih =>
    refine ((h i).pair ih).lift (.of_forall ?_)
    rintro _ ε ⟨hi,hs⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    · exact hs j hj

theorem by_flat {G : Type*} [NormedAddCommGroup G] {x y : Hy G} (h : Flat ‖x-y‖) :
    Rate (fun ε => Match ε x y) :=
  ⟨_, h, .of_forall (fun _ lt => lt)⟩

end Rate

end Rate

section Bridge

variable [Zoom]

theorem match_reads {A G : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A G] [NormedAddCommGroup G] [NormedSpace ℝ G] [RepsCart A G]
    {x y : Hy G} {a b : A}
    (h : Reads a x) (g : Reads b y) (e : a = b) :
    Rate (fun ε => Match ε x y) :=
  .by_flat ((h.flat_norm_sub_iff g).mpr e)

theorem match_reads_zero {A G : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A G] [NormedAddCommGroup G] [NormedSpace ℝ G] [RepsCart A G]
    {x : Hy G} {a : A} (h : Reads a x) (e : a = 0) :
    Rate (fun ε => Match ε x 0) :=
  match_reads h .zero e

variable [Arena] {m n k : ℕ}

theorem RW.matches {v w : RawV k} {a b : Vec k}
    (h : RW m v a) (g : RW n w b) (c : Spot) (e : a = b) :
    Rate (fun ε => Match ε (v c.p) (w c.p)) :=
  match_reads (h.reads c) (g.reads c) (congrArg _ e)

theorem RW.toZero {v : RawV k} {a : Vec k}
    (h : RW m v a) (c : Spot) (e : a = 0) :
    Rate (fun ε => Match ε (v c.p) 0) :=
  h.matches (RW.zero (n := 0)) c e

theorem Realizes.matches {f g : Raw} {a b : R}
    (h : Realizes m f a) (g' : Realizes n g b) (c : Spot) (e : a = b) :
    Rate (fun ε => Match ε (f c.p) (g c.p)) :=
  match_reads (h.reads c) (g'.reads c) (congrFun e c)

theorem Realizes.toZero {f : Raw} {a : R} (h : Realizes m f a) (c : Spot) (e : a = 0) :
    Rate (fun ε => Match ε (f c.p) 0) :=
  h.matches (Realizes.zero (n := 0)) c e

theorem Realizes.toOne {f : Raw} {a : R} (h : Realizes m f a) (c : Spot) (e : a = 1) :
    Rate (fun ε => Match ε (f c.p) 1) :=
  h.matches (Realizes.one (n := 0)) c e

end Bridge

local infixr:50 " &₁ " => Rate.pair

namespace Vessel

open Dawn Stage
variable [Vessel]

/-! ### Frame identities -/

theorem rate_gram (c : Spot) : Rate (lace.Gram f c.p) := by
  refine Rate.lift (
    (RW.sum (s := Finset.univ) fun i => (realizes_E i).smul (rx 9 i)).toZero c radial_E &₁
    (Rate.finite fun i => Rate.finite fun j => ((realizes_E i).ip (realizes_E j)).matches
      ((rproj 9 i j).mul ((rr' 9).pow 2)) c (EE i j)) &₁
    (Rate.finite fun i => ((realizes_E i).ip realizes_I).toZero c (EI i)) &₁
    (Rate.finite fun i => ((realizes_E i).ip realizes_V).toZero c (E_v i)) &₁
    (Rate.finite fun i => ((realizes_E i).ip realizes_N).toZero c (EN i)) &₁
    (Rate.finite fun i => ((realizes_E i).ip realizes_L).toZero c (EL i)) &₁
    (realizes_I.ip realizes_I).toZero c II &₁
    (realizes_I.ip realizes_V).toZero c Iv &₁
    (realizes_I.ip realizes_N).toZero c IN &₁
    (realizes_I.ip realizes_L).toOne c IL &₁
    (realizes_V.ip realizes_V).toZero c Stage.vv &₁
    (realizes_V.ip realizes_N).toOne c vN &₁
    (realizes_V.ip realizes_L).toZero c vL &₁
    (realizes_N.ip realizes_N).toOne c NN &₁
    (realizes_N.ip realizes_L).toZero c NL &₁
    (realizes_L.ip realizes_L).toZero c LL) (.of_forall ?_)
  rintro _ ε ⟨a,b,c',d,e,f,g,h,i,j,k,l,m,n,o,p⟩
  refine ⟨a, ?_, c',d,e,f,g,h,i,j,k,l,m,n,o,p⟩
  simpa only [div_eq_mul_inv, inv_pow] using b

theorem rate_stf (c : Spot) {H : RawM 3 3} {a : Fin 3 → Fin 3 → R}
    (h : RM 9 H (Matrix.of a)) (g : TT a) :
    Rate (Lace.STF (sp c.p) (H c.p)) := by
  have ht : Reads (snapM c (Matrix.of a)) (H c.p)ᵀ := by
    intro i j
    change Reads (a i j c) _
    rw [g.symm]
    exact (h.reads c).entry j i
  have tr : Realizes 9 (fun p => (H p).trace) (∑ i, a i i) :=
    Realizes.sum fun i => h i i
  have zero : Matrix.of a *ᵥ x = 0 := by
    funext i
    change ∑ j, a i j * x j = 0
    rw [← g.radial_x i]
    exact Finset.sum_congr rfl (fun j _ => by rw [g.symm, mul_comm])
  exact Rate.lift (match_reads ht (h.reads c) rfl &₁ tr.toZero c g.tr &₁
    (h.mv (rx 9)).toZero c zero) (.of_forall (fun _ h => ⟨h.1,h.2.1,h.2.2⟩))

theorem rate_news (c : Spot) : Rate (fun ε =>
    Match ε (pd 0 (lace.P f) c.p) ((c.p 0) • pd 0 (lace.Q f) c.p)) := by
  refine match_reads (a := Matrix.of fun i j => d 0 (P i j) c)
    (fun i j => matrix_d_read i j realizes_P c) ?_ rfl
  intro i j
  change Reads (d 0 (P i j) c) _
  rw [news]
  exact ((rs 0).reads c).mul (matrix_d_read i j realizes_Q c)

theorem rate_curvature (c : Spot) (i j : Fin 3) : Rate (fun ε =>
    Match ε (rad (sp c.p) ^ 2 • (lace.field f c.p i *ᵥ lace.E f c.p j))
      (pd 0 (lace.Q f) c.p i j • lace.ξ c.p)) := by
  refine match_reads (((rr 0).reads c).pow 2 |>.smul
    ((read_field c i).mulVec ((realizes_E j).reads c)))
    ((matrix_d_read i j realizes_Q c).smul (realizes_ξ.reads c)) ?_
  simpa only [snap_smul, snap_mv, Pi.pow_apply] using congrArg (snap c) (curvature i j)

theorem realizes_zeta (i : Fin 3) :
    Realizes 8 (fun p => lace.zeta f p i) (ζ i) :=
  (realizes_L.D i.succ).ip (realizes_N.mono (by decide))

theorem angular (c : Spot) (i : Fin 3) : Flat ‖lace.angularN f c.p i‖ := by
  have sum := RW.sum (s := Finset.univ) fun j =>
    (realizes_E j).smul ((rproj 9 i j).sub (realizes_P i j))
  have rhs := (sum.mono (by decide : 8 ≤ 9)).sub
    ((realizes_I.mono (by decide)).smul (realizes_zeta i))
  exact (((realizes_N.D i.succ).reads c).flat_norm_sub_iff (rhs.reads c)).mpr
    (congrArg _ (angular_N i))

theorem rate_angular (c : Spot) (i : Fin 3) : Rate (fun ε =>
    Match ε (Cartan.D (lace.A f) (lace.L f) c.p i.succ)
      (lace.zeta f c.p i • lace.vel c.p -
        ∑ j, lace.Q f c.p i j • lace.E f c.p j)) := by
  have sum := RW.sum (s := Finset.univ) fun j => (realizes_E j).smul (realizes_Q i j)
  have rhs := ((realizes_V.mono (by decide : 8 ≤ 9)).smul (realizes_zeta i)).sub
    (sum.mono (by decide))
  exact (realizes_L.D i.succ).matches rhs c (angular_L i)

theorem rate_frame (c : Spot) : Rate (lace.Laws f c.p) := by
  refine Rate.lift (
    rate_gram c &₁
    realizes_ξ.matches (realizes_I.add (realizes_V.smul (rs 9))) c xi &₁
    (realizes_ξ.D 0).matches realizes_V c dxi &₁
    (Rate.finite fun (i : Fin 3) => (realizes_ξ.D i.succ).matches
      ((realizes_E i).smul (rs 9)) c (Dawn.dξ i)) &₁
    (Rate.finite fun i => (realizes_I.D i).toZero c (Stage.di i)) &₁
    (realizes_V.D 0).toZero c dV &₁
    (Rate.finite fun i => ((realizes_E i).D 0).toZero c (dE i)) &₁
    (realizes_N.D 0).toZero c dN &₁
    (realizes_L.D 0).toZero c dL &₁
    (Rate.finite fun i => Rate.finite fun j => (realizes_TF i j).matches
      ((realizes_V.smul (realizes_P i j)).add (realizes_I.smul (realizes_Q i j)))
      c (TF_split i j)) &₁
    rate_stf c realizes_P P_tt &₁ rate_stf c realizes_Q Q_tt &₁
    Rate.finite (rate_angular c) &₁ rate_news c &₁
    Rate.finite (fun i => Rate.finite (rate_curvature c i))) (.of_forall ?_)
  rintro _ ε ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩

/-! ### Tip -/

theorem rate_lor (hf : Full) {c : Spot} (hc : AtZero c) :
    Rate (fun ε => Match ε (pull (eta 4) lace.alignment) (eta 4)) := by
  have h := read_lor hf hc
  have ht : Reads (lor c)ᵀ lace.alignmentᵀ := fun i j => h.entry j i
  exact match_reads ((ht.mul reads_η).mul h) reads_η ((apex hf).lorentz hc)

theorem reads_tx {a : K} {b : Fin 3 → K} {u : Hy ℝ} {v : Hy (V 3)}
    (h : Reads a u) (g : Reads b v) :
    Reads (Fin.cons a b : Fin 4 → K) (tx u v) :=
  Fin.cases h (fun i => g.apply i)

theorem rate_e (hf : Full) {c : Spot} (hc : AtZero c) (i : Fin 3) :
    Rate (fun ε => Match ε (rad (sp c.p) • Cartan.middle (lace.E f c.p i))
      (lace.alignment *ᵥ tx 0 (screen (sp c.p) i))) := by
  have rp : Reads (snap c (proj i)) (screen (sp c.p) i) :=
    fun j => (rproj 0 i j).reads c
  refine match_reads (((rr 0).reads c).smul (reads_mid ((realizes_E i).reads c)))
    ((read_lor hf hc).mulVec (reads_tx Reads.zeroK rp)) ?_
  rw [← mid_e, Dawn.e, snap_smul, map_smul]

theorem rate_tip (hf : Full) (x : Hy (V 3)) (hi : ‖x‖ ≲ 1) (lo : 1 ≲ ‖x‖) :
    Rate (lace.AtTip f x) := by
  obtain ⟨C, _, h⟩ := hi
  obtain ⟨y,hn⟩ := exists_near_of_norm_le (show Ev (‖x‖ ≤ C) by simpa using h)
  have hy : y ≠ 0 := fun e =>
    (near_zero_iff.mp (by simpa only [e, norm_zero] using hn.norm)) lo
  let c : Spot := ⟨_, hf hn hy⟩
  let b := sampleSpot hf (axis_ne 0)
  have hc : AtZero c := .of_forall rfl
  have hb : AtZero b := .of_forall rfl
  have zero : snapM c (Matrix.of P) = 0 := by
    ext i j
    exact (apex hf).vanish c hc i j
  have rl := read_lor hf hc
  have rt := (rθ 0).reads c
  refine Rate.lift (
    match_reads (rpos.reads c) (rpos.reads b) (tip_pos hf hc hb) &₁
    match_reads (rlam.reads c) (rlam.reads b) (tip_lam hf hc hb) &₁
    match_reads_zero (realizes_P.reads c) zero &₁ rate_lor hf hc &₁
    match_reads (reads_mid (realizes_V.reads c)) (rl.mulVec (reads_tx Reads.oneK.neg rt))
      (mid_V c) &₁
    match_reads (reads_mid (realizes_N.reads c)) (rl.mulVec (reads_tx Reads.zeroK rt))
      (mid_N c) &₁
    Rate.finite (rate_e hf hc)) (.of_forall ?_)
  rintro _ ε ⟨a,b',c',d,e,f,g⟩
  exact ⟨a,b',c',d,e,f,g⟩

theorem to_large {a : Hy ℝ} (h : Flat a) : a ≺[depth.large] 1 := by
  rw [← wide_eq]
  exact h

theorem paid {p : Hy (ℝ → Prop)} (h : Rate p) :
    ∃ ε : Hy ℝ, ε ≺[depth.large] 1 ∧ Ev (p ε) :=
  let ⟨ε,f,a⟩ := h.get
  ⟨ε,to_large f,a⟩

end Vessel

open Vessel

theorem scriAPI [CoastAPI] [PadAPI] [CurveAPI] [Cartan.GaugeAPI] : ScriAPI where
  frame b p a := by
    let := ship b p
    exact paid (rate_frame ⟨_, a⟩)
  side b p a h := by
    let := ship b p
    exact to_large (match_side ⟨_, a⟩ h)
  tip x b q hi lo := by
    obtain ⟨_,p⟩ := (PadAPI.pad b.valid b.pos).exists
    let := ship b p
    exact paid (rate_tip (full q) x hi lo)

theorem angularAPI [CoastAPI] [CurveAPI] [Cartan.GaugeAPI] : AngularAPI where
  angular b p a i := by
    let := ship b p
    exact to_large (angular ⟨_, a⟩ i)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Exit.Fiberwise.scriAPI SmoothBranching.ADS.Exit.Fiberwise.angularAPI

end Fiberwise
end

open Set Filter Ultra Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Exact frame for the reference model -/

namespace ExactFrame
open SmoothBranching.Extensions

theorem target {G : Type*} [SeminormedAddCommGroup G] {u v : G} {t : Hy ℝ} (ht : t ≺ 1)
    (h : Ev (Match t u v)) : Match 0 u v :=
  ge_of_tendsto (near_zero_iff.mpr ht).tendsto h

section
variable {ε : Hy ℝ} {a : Lace} {f : Rig} {c : V 4} (he : ε ≺ 1)
include he

theorem gram (h : Ev (a.Gram f c ε)) : a.Gram f c 0 where
  radial := target he (h.mono fun g => g.radial)
  ee i j := target he (h.mono fun g => g.ee i j)
  ei i := target he (h.mono fun g => g.ei i)
  ev i := target he (h.mono fun g => g.ev i)
  en i := target he (h.mono fun g => g.en i)
  el i := target he (h.mono fun g => g.el i)
  ii := target he (h.mono fun g => g.ii)
  iv := target he (h.mono fun g => g.iv)
  iN := target he (h.mono fun g => g.iN)
  il := target he (h.mono fun g => g.il)
  vv := target he (h.mono fun g => g.vv)
  vn := target he (h.mono fun g => g.vn)
  vl := target he (h.mono fun g => g.vl)
  nn := target he (h.mono fun g => g.nn)
  nl := target he (h.mono fun g => g.nl)
  ll := target he (h.mono fun g => g.ll)

theorem stf {x M} (h : Ev (Lace.STF x M ε)) : Lace.STF x M 0 where
  symm := target he (h.mono fun g => g.symm)
  trace := target he (h.mono fun g => g.trace)
  radial := target he (h.mono fun g => g.radial)

theorem laws (h : Ev (a.Laws f c ε)) : a.Laws f c 0 where
  gram := gram he (h.mono fun g => g.gram)
  stfP := stf he (h.mono fun g => g.stfP)
  stfQ := stf he (h.mono fun g => g.stfQ)
  ξ := target he (h.mono fun g => g.ξ)
  dξ := target he (h.mono fun g => g.dξ)
  dξ_ang i := target he (h.mono fun g => g.dξ_ang i)
  dI i := target he (h.mono fun g => g.dI i)
  dV := target he (h.mono fun g => g.dV)
  dE i := target he (h.mono fun g => g.dE i)
  dN := target he (h.mono fun g => g.dN)
  dL := target he (h.mono fun g => g.dL)
  tf i j := target he (h.mono fun g => g.tf i j)
  angular i := target he (h.mono fun g => g.angular i)
  news := target he (h.mono fun g => g.news)
  curvature i j := target he (h.mono fun g => g.curvature i j)

theorem at_tip {x} (h : Ev (a.AtTip f x ε)) : a.AtTip f x 0 where
  pos := target he (h.mono fun g => g.pos)
  lam := target he (h.mono fun g => g.lam)
  P := target he (h.mono fun g => g.P)
  lor := target he (h.mono fun g => g.lor)
  vel := target he (h.mono fun g => g.vel)
  N := target he (h.mono fun g => g.N)
  E i := target he (h.mono fun g => g.E i)

end

theorem sigma {f : Rig} {l : Sleeve} {c : V 4} (hit : l.Hits f c)
    (h : (f.cal l).Laws f c 0) :
    (f.cal l).sigma f c = 0 ∧
    (f.cal l).P f c = c 0 • (f.cal l).Q f c := by
  let a := f.cal l
  let u := l.side f c
  have hu : c 0 * pair u (a.vel c) = -1 := by
    have e := congrArg (pair u) ((match_zero ..).mp h.ξ)
    rw [Lace.ξ, pair_add_right, pair_smul_right, hit.side_X, mul_zero, hit.side_I,
      pair_smul_right] at e
    exact eq_neg_of_add_eq_zero_right e.symm
  have nz : c 0 ≠ 0 := left_ne_zero_of_mul (hu.trans_ne (by norm_num))
  have un : pair u (a.N f c) = 0 := by
    rw [Lace.N, pair_smul_right, pair_sum_right]
    simp only [u, a, hit.side_J, Finset.sum_const_zero, mul_zero]
  have eq : a.P f c = c 0 • a.Q f c := by
    ext i j
    have e : pair u (a.TF f c i j) = 0 := by
      rw [Lace.TF, pair_add_right, hit.side_J, pair_smul_right, un, mul_zero, zero_add]
    rw [(match_zero ..).mp (h.tf i j), pair_add_right, pair_smul_right, pair_smul_right,
      hit.side_I, mul_one] at e
    rw [Matrix.smul_apply, smul_eq_mul]
    linear_combination -(c 0) * e + a.P f c i j * hu
  exact ⟨by rw [Lace.sigma, eq, inv_smul_smul₀ nz, sub_self], eq⟩

theorem still_at {f : Rig} {l : Sleeve} {c : V 4}
    (hit : ∀ᶠ b in 𝓝 c, l.Hits f b)
    (h : ∀ᶠ b in 𝓝 c, (f.cal l).Laws f b 0)
    (dq : DifferentiableAt ℝ ((f.cal l).Q f) c) :
    (f.cal l).sigma f c = 0 ∧ (f.cal l).P f c = 0 := by
  let a := f.cal l
  have eq : a.P f =ᶠ[𝓝 c] (fun b : V 4 => b 0) • a.Q f :=
    hit.mp (h.mono fun _ hl ht => (sigma ht hl).2)
  have e := eq.pd_eq (i := 0)
  rw [pd_smul (differentiableAt_apply ..) dq, pd_proj, ite_eq_left rfl, one_smul,
    (match_zero ..).mp h.self_of_nhds.news] at e
  have q : a.Q f c = 0 := add_eq_right.mp e.symm
  have s := sigma hit.self_of_nhds h.self_of_nhds
  exact ⟨s.1, by rw [s.2, q, smul_zero]⟩

theorem collar [CoastAPI] [PadAPI] [ScriAPI] {m : Model} {k} (h : m.Valid k)
    (lo : 32 ≤ k) {c} (hc : c ∈ m.Face) :
    ∀ᶠ d in 𝓝 c, m.line.Laws m.f d 0 ∧ DifferentiableAt ℝ (m.line.Q m.f) d := by
  obtain ⟨ρ,z,b⟩ := h.base_blend lo
  obtain ⟨δ,p⟩ := (PadAPI.pad h b.pos).exists
  have mem : ∀ᶠ d in 𝓝 c, d ∈ m.Arcs δ :=
    ((CoastAPI.coast h).isOpen_arcs δ).mem_nhds (m.face_subset p.pos hc)
  filter_upwards [mem] with d hd
  have arc : m.Arc δ d := Model.arc_iff.mpr ⟨_, hd, Near.const d⟩
  obtain ⟨_,he,w⟩ := ScriAPI.frame b p arc
  refine ⟨laws he.strict w, ?_⟩
  have reg := (p.margin hd).regular hd.1 h.low_one
  exact (reg.cd_Q ((show (1:ℕ∞ω) + 2 ≤ 32 by decide).trans lo)).differentiableAt one_ne_zero

end ExactFrame

theorem frameAPI [CoastAPI] [PadAPI] [ScriAPI] [HitsAPI] : FrameAPI where
  frame h lo _ hc := (ExactFrame.collar h lo hc).mono fun _ g => g.1
  tip h lo q x hx := by
    obtain ⟨_,_,b⟩ := h.base_blend lo
    have low : 1 ≲ ‖x‖ := .of_at ‖x‖⁻¹ (.of_forall (by
      intro; rw [abs_one, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]))
    obtain ⟨_,he,w⟩ := ScriAPI.tip x b q (.const _) low
    exact ExactFrame.at_tip he.strict w
  still h lo c hc a s := by
    have hit := HitsAPI.hits (show Sleeve.Lit _ _ _ c from ⟨a, s⟩) lo
    filter_upwards [hit.eventually_nhds, (ExactFrame.collar h lo hc).eventually_nhds] with _ hit g
    exact ExactFrame.still_at hit (g.mono fun _ h => h.1) g.self_of_nhds.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.frameAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
