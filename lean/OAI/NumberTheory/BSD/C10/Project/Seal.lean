module
public import OAI.NumberTheory.BSD.C10.Project.Tangent
public import OAI.NumberTheory.BSD.C10.Project.Projection
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.Project.CapFinite
import OAI.NumberTheory.BSD.C10.DSL.RankInstall
import OAI.NumberTheory.BSD.C10.Project.Rays
import OAI.NumberTheory.BSD.C10.DSL.TiltDeriv
import OAI.NumberTheory.BSD.C09.Quaternion.Calculus

set_option autoImplicit false

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Matrix Quaternion Matrix.Norms.Frobenius RealInnerProductSpace
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10
open PConfig QHerm Project

variable [QueryAPI] {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
variable {I : Idx} {Ω : Sample} {E : e.P.External}

namespace PConfig.Hatch

variable {p q : PConfig} {f : p.Emb q} (g : Hatch f) (x : Exit g.install.pack)
  {Y : QHerm q.A} {X : QHerm p.A} {U : Formula e p.cfg E}

theorem lift_replay (h : g.Exposes Y 1 X)
    (hy : q.OK Y) {B : Matrix q.A I ℍ} (hf : g.Free Y B) (u : QCol I) {d : ℝ}
    (hl : p.HasLift X (B.submatrix f.anc id * u) U d) :
    q.HasLift Y (B * u) (g.drop x U) d := by
  have hl' : g.install.post.HasLift (g.install.up Y) (g.install.jet Y * (B * u))
      (U.tr g.over.hom) d := by
    apply HasLift.embed g.over
    rw [h.up, ← Matrix.mul_assoc, hf.jet, g.over_anc]
    exact hl
  have ht : (g.install.tilt Y).eval (B * u) = 0 := by
    rw [QHerm.eval, ← Matrix.mul_assoc, hf, Matrix.zero_mul, inner_zero_right]
  have z := hl'.image g.install h.pd x 0 fun ε hε =>
    ⟨0, le_rfl, (neg_nonpos.mpr
      ((W_ok (g.install.ok_up hy h.pd) _).capCost_nonneg _ le_rfl le_rfl)).trans
        (add_nonneg le_rfl hε.le)⟩
  rw [h.res, one_smul, det_one, one_pow, ht, mul_zero, zero_mul, sub_zero, sub_zero,
    one_mul] at z
  exact z

end PConfig.Hatch

namespace XStage

theorem sharp_replay [DSL] {s t : XStage I Ω}
    {f : s.p.Emb t.p} (g : Hatch f) (x : Exit g.install.pack)
    (hx : x.aux = fun _ => 1)
    (hB : t.B.submatrix f.anc id = s.B)
    (h : ∀ Z w, g.Exposes (t.varX Z w) 1 (s.varX Z w))
    (hf : ∀ w, g.Free (t.X w) t.B)
    {U : Formula e s.cfg E} {d : QHerm I} (hs : s.Sharp U d) :
    t.Sharp (g.drop x U) d where
  deriv {Z} hZ := by
    refine (hs.deriv hZ).congr_of_mem ?_ self_mem_Ici
    intro a ha
    refine Ω.mean_congr fun w => ?_
    rw [(h _ _).rank_drop x (t.legal_of_nonneg (smul_nonneg (mem_Ici.mp ha) hZ) w) hx,
      (h 0 w).vol_one e x hx, mul_one]
  lift := by
    obtain ⟨σ,hc,hi,hm,hl⟩ := hs.lift
    refine ⟨σ,hc,hi,hm,fun w u => ?_⟩
    have h0 := h 0 w
    rw [varX_zero,varX_zero] at h0
    exact g.lift_replay x h0 (t.ok w) (hf w) u (hB.symm ▸ hl w u)

end XStage

variable [DSL]

namespace PConfig.Install

omit [e.Queryable] [QueryAPI] in
/-- Derivative for an installation exit image. -/
theorem image_deriv {p : PConfig} (i : p.Install) {X} (hx : p.OK X)
    (h : (i.res X).PD) (D : QHerm p.A)
    (x : Exit i.pack) (U : Formula e i.post.cfg E)
    {d k : ℝ}
    (hd : HasDerivWithinAt
      (fun t : ℝ => i.post.rank (i.up X + t • D.cong (i.jet X)) U) d (Ici 0) 0)
    (hk : HasDerivWithinAt
      (fun t : ℝ => i.post.rank (i.up X + t • D.cong (i.jet X))
        (U ⊓ Formula.exitPull i.face x ⊥)) k (Ici 0) 0) :
    HasDerivWithinAt
      (fun t : ℝ => p.rank (X + t • D) (U.exitMap i.face x))
      ((i.res X).det ^ e.a * (d - k) -
        e.a * ⟪i.tilt X,D⟫ * p.rank X (U.exitMap i.face x))
      (Ici 0) 0 := by
  have hu := i.ok_up hx h
  have td := (i.hasDerivAt_up_line h D).hasDerivWithinAt (s := Ici 0)
  have hd' := deriv_ray_path hu.eventually (rank_locallyLipschitzOn _ _) td (by simp) hd
  have hk' := deriv_ray_path hu.eventually (rank_locallyLipschitzOn _ _) td (by simp) hk
  have dh := ((i.hasDerivAt_res_det_pow_line h D e.a).hasDerivWithinAt).mul (hd'.sub hk')
  rw [i.rank_exitMap hx h]
  refine (dh.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici).congr_deriv ?_
  · have tl : Tendsto (fun t : ℝ => X + t • D) (𝓝[≥] 0) (𝓝 X) := by
      simpa using (show ContinuousWithinAt (fun t : ℝ => X + t • D) (Ici 0) 0 by
        fun_prop).tendsto
    filter_upwards [tl hx.eventually, tl (i.isOpen_res.mem_nhds h)] with t ht ht'
    exact i.rank_exitMap ht ht' x U
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    ring

end PConfig.Install

namespace PConfig.Hatch

variable {p q : PConfig} {f : p.Emb q} (g : Hatch f) (x : Exit g.install.pack)
    {Y : QHerm q.A}
    (hy : q.OK Y) (h : (g.install.res Y).PD)
    (B : Matrix q.A I ℍ) (fr : g.Frozen Y B) (U : Formula e p.cfg E)

include hy h fr
omit [e.Queryable] [QueryAPI] in
/-- Transported formula has constant rank under post-installation
linearized variations from frozen probe rows. -/
theorem frozen_rank {Z : QHerm I} (hZ : 0 ≤ Z) (t : ℝ) (ht : 0 ≤ t) :
    g.install.post.rank
      (g.install.up Y + t • Z.cong (g.install.jet Y * B)) (U.tr g.over.hom) =
    g.install.post.rank (g.install.up Y) (U.tr g.over.hom) := by
  have ok := g.install.ok_up hy h
  have ok' := ok.mono (le_add_of_nonneg_right
    (smul_nonneg ht (cong_nonneg hZ (g.install.jet Y * B))))
  rw [g.over.rank_tr ok', g.over.rank_tr ok, submatrix_add, submatrix_smul]
  have : (Z.cong (g.install.jet Y * B)).submatrix g.over.anc = 0 := by
    change Z.cong ((g.install.jet Y * B).submatrix g.over.anc id) = 0
    rw [fr]
    apply QHerm.ext
    simp
  rw [this, smul_zero, add_zero]

/-- Pointwise candidate lift and tangent value of a drop. -/
def rate (Y : QHerm q.A) (u : QCol I) : ℝ :=
  (g.install.res Y).det ^ e.a *
    -g.install.post.h (g.install.up Y) (g.install.jet Y * (B * u))
      (U.tr g.over.hom ⊓ Formula.exitPull g.install.face x ⊥) -
  e.a * (g.install.tilt Y).eval (B * u) * q.rank Y (g.drop x U)

omit hy [QueryAPI] [DSL] [e.Good] [e.N.Master] [e.Queryable] in
theorem lift_rate (u : QCol I) :
    q.HasLift Y (B * u) (g.drop x U) (g.rate x B U Y u) := by
  simp only [rate, ← zero_sub]
  refine HasLift.image g.install h x _ ?_ (HasLift.embed g.over ?_)
  · intro ε hε
    rw [PConfig.h, add_comm _ ε, ← sub_eq_add_neg, ← neg_sub]
    refine Exists.imp (fun t ht => ⟨ht.1, neg_le_neg ht.2.le⟩)
      (exists_lt_of_lt_capSup (sub_lt_self _ hε))
  · rw [← Matrix.mul_assoc]
    change p.HasLift _ ((g.install.jet Y * B).submatrix g.over.anc id * u) U 0
    rw [fr, Matrix.zero_mul]
    exact .zero ..

variable [Decouple]

omit [QueryAPI] in
theorem deriv_rate :
    ∃ Q : QHerm I, (∀ u, Q.eval u = g.rate x B U Y u) ∧
      ∀ {Z}, 0 ≤ Z →
      HasDerivWithinAt (fun t : ℝ => q.rank (Y + t • Z.cong B) (g.drop x U))
        ⟪Q,Z⟫ (Ici 0) 0 := by
  obtain ⟨K,he,hd⟩ := kernel_h_deriv (g.install.ok_up hy h) (g.install.jet Y * B)
    (U.tr g.over.hom) (fun hZ => eventually_mem_nhdsWithin.mono fun _ ht =>
      g.frozen_rank hy h B fr U hZ _ (mem_Ioi.mp ht).le) g.install.face x
  refine ⟨(g.install.res Y).det ^ e.a • -K -
    ((e.a:ℝ) * q.rank Y (g.drop x U)) • (g.install.tilt Y).cong Bᴴ, ?_, ?_⟩
  · intro u
    rw [eval_sub, eval_smul, eval_neg, eval_smul, eval_cong, Matrix.conjTranspose_conjTranspose,
      he, Matrix.mul_assoc, rate, mul_right_comm (e.a : ℝ)]
  · intro Z hZ
    rw [inner_sub_left, real_inner_smul_left, inner_neg_left, real_inner_smul_left,
      inner_cong_left, Matrix.conjTranspose_conjTranspose, mul_right_comm (e.a : ℝ),
      ← zero_sub]
    apply g.install.image_deriv hy h
    · refine (hasDerivWithinAt_const _ _
        (g.install.post.rank (g.install.up Y) (U.tr g.over.hom))).congr_of_mem ?_ self_mem_Ici
      intro t ht
      rw [cong_cong]
      exact g.frozen_rank hy h B fr U hZ t ht
    · rw [cong_cong]
      exact hd hZ

end PConfig.Hatch

namespace XStage

theorem sharp_frozen [Decouple]
    {p : PConfig} (s : XStage I Ω) {f : p.Emb s.p}
    (g : Hatch f) (x : Exit g.install.pack) (U : Formula e p.cfg E)
    {r : QHerm g.install.aux.ix} (hr : r.PD)
    (h : ∀ w, g.install.res (s.X w) = r)
    (fr : ∀ w, g.Frozen (s.X w) s.B) :
    ∃ d, s.Sharp (g.drop x U) d := by
  have pd (w) : (g.install.res (s.X w)).PD := (h w).symm ▸ hr
  apply s.sharp_of_pointwise _ (fun w => g.rate x s.B U (s.X w))
  · change LowerSemicontinuous (fun a : Ω × QCol I => g.rate x s.B U (s.X a.1) a.2)
    simp only [Hatch.rate, h, sub_eq_add_neg]
    have cx : Continuous (fun a : Ω × QCol I => s.X a.1) := by fun_prop
    have cfn {T : Type} [TopologicalSpace T] (g : QHerm s.A → T)
        (hg : ∀ w, ContinuousAt g (s.X w)) :
        Continuous (fun a : Ω × QCol I => g (s.X a.1)) := by
      have : Continuous (fun w => g (s.X w)) :=
        continuous_iff_continuousAt.mpr fun _ => (hg _).comp s.cont.continuousAt
      exact this.comp continuous_fst
    apply LowerSemicontinuous.add
    · have sc {α : Type} [TopologicalSpace α] {f : α → ℝ} {b : ℝ}
          (hb : 0 ≤ b) (hf : UpperSemicontinuous f) :
          LowerSemicontinuous (fun a => b * -f a) :=
        (continuous_const.mul continuous_id').comp_lowerSemicontinuous hf.neg
          (fun _ _ he => mul_le_mul_of_nonneg_left he hb)
      apply sc (pow_nonneg hr.det_pos.le _)
      apply usc_h
      · exact cfn _ (fun w => g.install.continuousAt_up (pd w))
      · have hz : Continuous (fun a : Ω × QCol I => g.install.jet (s.X a.1)) :=
          cfn _ (fun w => g.install.continuousAt_jet (pd w))
        fun_prop
      · exact fun _ => g.install.ok_up (s.ok _) (pd _)
    · refine Continuous.lowerSemicontinuous
        (((continuous_const.mul ?_).mul ?_).neg)
      · have hz : Continuous (fun a : Ω × QCol I => g.install.tilt (s.X a.1)) :=
          cfn _ (fun w => g.install.continuousAt_tilt (pd w))
        fun_prop
      · exact (rank_locallyLipschitzOn _ _).continuousOn.comp_continuous cx (fun _ => s.ok _)
  · exact fun w => g.lift_rate x (pd w) s.B (fr w) U
  · intro w
    simp only [varX, cong_smul]
    exact g.deriv_rate x (s.ok w) (pd w) s.B (fr w) U

end XStage
end OAI.NumberTheory.BSD.C10
