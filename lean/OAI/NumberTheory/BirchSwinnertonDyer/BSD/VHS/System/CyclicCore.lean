module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Plot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
The cyclic criterion assuming constancy of the subspace volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open BSD.Common.TruncPath

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {U : Set ℂ} {a : U}

namespace System

open Volume

variable (V : System ι a)

def plot (f : ℂ → Univ a) : Plot ι := ⟨V.w,V.BC,V.F ∘ f⟩

def degree (u : Univ a) := polarGrading V.w V.BC (V.F u)

lemma good_event {f : ℂ → Univ a} {z : ℂ} (hf : PlotAt f z) :
    ∀ᶠ t in 𝓝 z, (V.plot f).Good t := by
  filter_upwards [eventually_eventually_nhds.mpr hf.continuous,hf.analytic.eventually_analyticAt]
    with t c a
  exact V.goodAt ⟨c,a⟩

def Charts {U : Set ℂ} (a : U) : Prop :=
  ∀ u : Univ a, ∃ (f : ℂ → Univ a) (z : ℂ), f z = u ∧ PlotAt f z ∧ map f (𝓝 z) = 𝓝 u

def ConstantVolume : Prop :=
  ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] {L : Matrix ι κ ℂ},
    Full L → (∀ γ, ∃ R : Matrix κ κ ℂ, V.MC γ * L = L * R ∧ ‖R.det‖ = 1) →
    ∃ c, ∀ u : Univ a, logVol L (V.metric u) = c

private lemma local_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ch : Charts a) {p : Univ a → E}
    (h : ∀ (f : ℂ → Univ a) z, PlotAt f z →
      ∀ᶠ t in 𝓝 z, ∀ v, Jet t v (p ∘ f) 0) :
    IsLocallyConstant p := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  obtain ⟨f,z,rfl,plot,m⟩ := ch u
  rw [← m, eventually_map]
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp (h f z plot)
  filter_upwards [Metric.ball_mem_nhds z hr] with t ht
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := p ∘ f)
    (convex_ball z r).isPreconnected
    (fun _ hs => (ok hs 0).an.differentiableAt.differentiableWithinAt)
    (fun _ hs => ContinuousLinearMap.ext (fun v => (ok hs v).der))
    ht (Metric.mem_ball_self hr)

private lemma lap_zero {f : ℂ → ℝ} {c : ℝ} (h : ∀ t, f t = c) (z : ℂ) :
    lap f z = 0 := by
  rw [funext h]
  unfold lap dd; simp

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma frozen (ch : Charts a) {L : Matrix ι κ ℂ} (full : Full L)
    {c : ℝ} (vol : ∀ u, logVol L (V.metric u) = c) :
    let P := proj L ∘ V.metric
    IsLocallyConstant P ∧
      IsLocallyConstant (fun u => P u * V.degree u - V.degree u * P u) := by
  intro P
  have calcBoth (f : ℂ → Univ a) (z) (p : PlotAt f z) :
      ∀ᶠ t in 𝓝 z, ∀ v, Jet t v (P ∘ f) 0 ∧
        Jet t v (fun s => P (f s) * V.degree (f s) - V.degree (f s) * P (f s)) 0 := by
    let X := V.plot f
    filter_upwards [eventually_eventually_nhds.mpr (V.good_event p)] with t h v
    have hz := h.self_of_nhds
    have hm := Plot.harmonic h
    have r := hz.regular
    have e : lap (logVol L ∘ X.h) t = 0 := lap_zero (fun s => vol (f s)) t
    have j : Jet t v (proj L ∘ X.h) 0 :=
      ⟨(full.jet_proj r v).an, full.dd_proj r hm e v⟩
    have k := (jet v hz.an_H).adjust (hz.dd_eq v)
    refine ⟨j,((j.mul k).sub (k.mul j)).adjust ?_⟩
    dsimp only [Function.comp_apply,X]
    rw [zero_mul,zero_add,mul_zero,add_zero,mul_smul_comm,smul_mul_assoc,
        full.comm r hm e,sub_self]
  exact ⟨local_of_zero ch (fun f z p => (calcBoth f z p).mono fun _ ht v => (ht v).1),
    local_of_zero ch (fun f z p => (calcBoth f z p).mono fun _ ht v => (ht v).2)⟩

local notation "S" => Matrix ι ι ℂ

private lemma comm_zero {h g H : S} (hg : White h g) (ph : Pair h H H)
    {L : Matrix ι κ ℂ} (full : Full L)
    (z : (proj L h * H - H * proj L h) * L = 0) :
    proj L h * H = H * proj L h := by
  let P := proj L h
  let D := P*H-H*P
  have zp : D * P = 0 := by
    change D * L = 0 at z
    change D * proj L h = _
    rw [proj,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,z]
    simp
  have p : Pair h P P := pair_proj hg.herm
  have cross : Pair h (P*D) ((H*P-P*H)*P) :=
    p.mul ((p.mul ph).sub (ph.mul p))
  have y : (H*P-P*H)*P = 0 := by rw [← neg_sub,neg_mul,zp,neg_zero]
  have pz : P*D = 0 := hg.met_unit.mul_left_cancel (by rw [cross,y]; simp)
  have sq : P*P = P := proj_sq (full.unit hg)
  unfold D at zp pz
  rw [sub_mul,mul_assoc H,sq,sub_eq_zero] at zp
  rw [mul_sub,← mul_assoc,sq,sub_eq_zero,← mul_assoc] at pz
  exact pz.trans zp

private lemma degree_pair (u : Univ a) :
    Pair (V.metric u) (V.degree u) (V.degree u) := by
  have g := V.ortho u
  apply g.white.pair_iff.mpr
  rw [degree,observe_def,g.grading,mat_inv_mul_cancel g.isUnit]
  simp

variable [PreconnectedSpace (Univ a)]

private lemma preserves (ch : Charts a) {L : Matrix ι κ ℂ} (full : Full L)
    {c : ℝ} (vol : ∀ u, logVol L (V.metric u) = c)
    (kill : ∀ k, ∃ u, V.degree u *ᵥ L.col k = 0) (u : Univ a) :
    let P := proj L ∘ V.metric
    P u * V.degree u = V.degree u * P u := by
  intro P
  let D := fun u => P u * V.degree u - V.degree u * P u
  have co : IsLocallyConstant D := (V.frozen ch full vol).2
  apply comm_zero (V.ortho u).white (V.degree_pair u) full
  change D u * L = 0
  ext i k
  obtain ⟨s,hs⟩ := kill k
  rw [co.apply_eq_of_preconnectedSpace u s]
  change (D s *ᵥ L.col k) i = 0
  have e : P s *ᵥ L.col k = L.col k := by
    have pe : P s * L = L := proj_span (full.unit (V.ortho s).white)
    exact congrArg (·.col k) pe
  unfold D
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,e,hs,mulVec_zero,sub_self]
  rfl

omit [PreconnectedSpace (Univ a)] in
private lemma stable {P : S} {u : Univ a} (hp : P * V.degree u = V.degree u * P)
    (p : ℤ) :
    V.F u p ≤ (V.F u p).comap P.mulVecLin := by
  have o := V.ortho u
  have h := V.polar u
  conv_lhs => rw [o.flag]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  let x := (V.frame u).col i
  have mem : V.degree u *ᵥ x = (V.w i : ℂ) • x :=
    (h.pure_iff_grading ..).mp (o.col_mem_pure i)
  change P *ᵥ x ∈ V.F u p
  apply o.toFrames.antitone hi
  apply h.pure_le
  apply (h.pure_iff_grading ..).mpr
  change V.degree u *ᵥ P *ᵥ x = _
  rw [mulVec_mulVec,← hp,← mulVec_mulVec,mem,mulVec_smul]

private def live (P : S) (p : ℤ) : Set (Univ a) :=
  {u | ¬ V.F u p ≤ LinearMap.ker P.mulVecLin}

omit [PreconnectedSpace (Univ a)] in
private lemma live_open (ch : Charts a) (P : S) (p : ℤ) :
    IsOpen (V.live P p) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨f,z,rfl,plot,m⟩ := ch u
  rw [← m]
  obtain ⟨g,an,frames⟩ := (V.regular plot).1
  have center : Frames V.w (V.F (f z)) (g z) := frames.self_of_nhds
  have : ∃ i, p ≤ V.w i ∧ P *ᵥ (g z).col i ≠ 0 := by
    by_contra! h
    apply hu
    rw [center.flag]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  obtain ⟨i,hi,n⟩ := this
  change ∀ᶠ t in 𝓝 z, f t ∈ V.live P p
  have t := tendsto_mulVec (tendsto_const_nhds (x := P)) (tendsto_col an.continuousAt i)
  filter_upwards [frames,t.eventually_ne n] with y fy ny
  exact fun h => ny (h (fy.antitone hi (fy.col_mem i)))

omit [PreconnectedSpace (Univ a)] in
private lemma live_nonempty (p : ℤ) (span : (⨆ u, V.F u p) = ⊤)
    {P : S} (n : P ≠ 0) : (V.live P p).Nonempty := by
  by_contra e
  have h (u) : V.F u p ≤ LinearMap.ker P.mulVecLin :=
    by_contradiction fun ne => e ⟨u,ne⟩
  have t := iSup_le h
  rw [span] at t
  apply n
  ext i j
  have z : P *ᵥ (1 : S).col j = 0 := t Submodule.mem_top
  change (P * 1).col j = _ at z
  rw [mul_one] at z
  exact congrFun z i

private lemma from_line (ch : Charts a) (p : ℤ)
    (line : ∀ u, Module.finrank ℂ (V.F u p) ≤ 1) (span : (⨆ u, V.F u p) = ⊤)
    {P : S} (pp : P*P = P) (hp : ∀ u, P * V.degree u = V.degree u * P)
    (n : P ≠ 0) : P = 1 := by
  by_contra ne
  let Q := 1 - P
  obtain ⟨s,hs⟩ := V.live_nonempty p span n
  obtain ⟨t,ht⟩ := V.live_nonempty p span
    (show Q ≠ 0 from sub_ne_zero.mpr (Ne.symm ne))
  have cover : univ ⊆ V.live P p ∪ V.live Q p := by
    intro u _
    by_contra k
    have z : V.F u p ≤ LinearMap.ker P.mulVecLin :=
      by_contradiction fun n => k (Or.inl n)
    have z' : V.F u p ≤ LinearMap.ker Q.mulVecLin :=
      by_contradiction fun n => k (Or.inr n)
    have bot : V.F u p = ⊥ := by
      refine bot_unique fun x hx => ?_
      have e : (1-P) *ᵥ x = 0 := z' hx
      rw [sub_mulVec,one_mulVec, show P *ᵥ x = 0 from z hx, sub_zero] at e
      exact e
    have e := Submodule.finrank_eq_zero.mpr bot
    rw [(V.ortho u).toFrames.finrank,← (V.ortho s).toFrames.finrank] at e
    apply hs
    rw [Submodule.finrank_eq_zero.mp e]
    exact bot_le
  obtain ⟨u,_,hu,hu'⟩ := isPreconnected_univ _ _ (V.live_open ch P p)
    (V.live_open ch Q p) cover ⟨s,trivial,hs⟩ ⟨t,trivial,ht⟩
  have : ∃ x ∈ V.F u p, P *ᵥ x ≠ 0 := by
    by_contra! k
    exact hu k
  obtain ⟨x,hx,nx⟩ := this
  have py := V.stable (hp u) p hx
  have eq : Submodule.span ℂ {P *ᵥ x} = V.F u p :=
    Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem]; exact py)
      (by rw [finrank_span_singleton nx]; exact line u)
  apply hu'
  rw [← eq,Submodule.span_singleton_le_iff_mem]
  change (1-P) *ᵥ P *ᵥ x = 0
  rw [mulVec_mulVec,sub_mul,one_mul,pp,sub_self,zero_mulVec]

theorem cyclic_of_vol (ch : Charts a) (cv : V.ConstantVolume) (p : ℤ)
    (line : ∀ u, Module.finrank ℂ (V.F u p) ≤ 1) (span : (⨆ u, V.F u p) = ⊤)
    (x : ι → ℚ) (hx : x ≠ 0)
    (u : Univ a) (hxu : (fun i => (x i : ℂ)) ∈ V.F u 0) :
    Submodule.span ℚ (range fun γ => extendMat ℚ (V.M γ) *ᵥ x) = ⊤ := by
  apply V.span_if_surjective x hx
  intro κ _ _ _ L full orbit det
  obtain ⟨c,vol⟩ := cv full det
  let P := proj L ∘ V.metric
  have kill (k : κ) : ∃ y, V.degree y *ᵥ L.col k = 0 := by
    obtain ⟨γ,e⟩ := orbit k
    have mem : L.col k ∈ V.F (γ • u) 0 := by
      rw [V.equivariant,e]
      exact mulVec_mem_pushFil _ hxu
    have real : star (L.col k) = L.col k := by
      rw [e]
      ext i
      simp [mulVec,dotProduct,System.MC,extendMat]
    have pu := (V.opposed _).pure_real_zero real mem
    have eq := ((V.polar _).pure_iff_grading ..).mp pu
    exact ⟨γ • u,by simpa [degree] using eq⟩
  have co := (V.frozen ch full vol).1
  have hp (y) : P u * V.degree y = V.degree y * P u := by
    rw [show P u = P y from co.apply_eq_of_preconnectedSpace _ _]
    exact V.preserves ch full vol kill y
  have gram := full.unit (V.ortho u).white
  have n : P u ≠ 0 := by
    intro z
    have e : P u * L = L := proj_span gram
    obtain ⟨J,j⟩ := full
    have zero : L = 0 := e.symm.trans (by rw [z,Matrix.zero_mul])
    rw [zero,Matrix.mul_zero] at j
    exact zero_ne_one j
  have identity := V.from_line ch p line span (proj_sq gram) hp n
  exact ⟨((Volume.gram L (V.metric u))⁻¹ * Lᴴ) * V.metric u,
    by rw [← Matrix.mul_assoc,← Matrix.mul_assoc]; exact identity⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
