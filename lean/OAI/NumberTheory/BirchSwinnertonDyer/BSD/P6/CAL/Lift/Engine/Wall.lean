module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Tiles
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A maximum principle with barriers
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

open InnerProductSpace

variable {U : Set ℍ} {x y : ℍ}

private theorem holomorphic {f : ℍ → ℂ} {d}
    (h : Writes f x d 0) :
    DifferentiableAt ℂ (f ∘ ofComplex) x := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨h.has.differentiableAt,?_⟩
  rw [h.has.fderiv,stroke_apply,stroke_apply,smul_eq_mul]
  ring

/-- If the D derivative is holomorphic we have harmonicity. -/
theorem writes_harmonic {f d : ℍ → ℂ} (hx : U ∈ 𝓝 x)
    (hf : ∀ v ∈ U, ∃ b, Writes f v (d v) b)
    (hd : ∀ v ∈ U, ∃ e, Writes d v e 0) :
    HarmonicAt (f ∘ ofComplex) x := by
  obtain ⟨r,hr,S⟩ := Metric.mem_nhds_iff.mp (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hx)
  let s := Metric.ball (x : ℂ) r
  have n : s ∈ 𝓝 (x : ℂ) := Metric.ball_mem_nhds _ hr
  have dh : DifferentiableOn ℂ (fun w => d (ofComplex w) / (2*ii)) s := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := S hw
    obtain ⟨_,h⟩ := hd y hy
    exact ((holomorphic h).div_const _).differentiableWithinAt
  obtain ⟨F,H⟩ := dh.isExactOn_ball
  let g (v : ℍ) := F v
  have dh' : ∀ w ∈ s, HasDerivAt (g ∘ ofComplex) (d (ofComplex w) / (2*ii)) w := by
    intro w hw
    apply (H w hw).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    obtain ⟨v,hv,rfl⟩ := S hz
    rw [Function.comp_apply,ofComplex_apply]
  have dg : DifferentiableOn ℂ (g ∘ ofComplex) s := fun w hw =>
    (dh' w hw).differentiableAt.differentiableWithinAt

  have k : DifferentiableOn ℂ ((fun v => conj (f v - g v)) ∘ ofComplex) s := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := S hw
    obtain ⟨_,j⟩ := hf v hv
    apply DifferentiableAt.differentiableWithinAt
    refine holomorphic ((j.sub (Writes.hol (dh' v hw))).cnj.adjust rfl ?_)
    rw [ofComplex_apply,mul_div_cancel₀ _ (by simp),sub_self,map_zero]
  have := ((k.analyticAt n).harmonicAt.comp_CLM
    Complex.conjCLE.toContinuousLinearMap).add (dg.analyticAt n).harmonicAt
  convert this using 1
  funext z
  simp

theorem connected (hc : Uᶜ.Countable) : IsConnected U := by
  let p (w : ℂ) := pt w.re (Real.exp w.im)
  have hi : Function.Injective p := by
    intro v w h
    unfold p at h
    apply Complex.ext
    · simpa only [pt_re _ (Real.exp_pos _)] using congrArg re h
    · apply Real.exp_injective
      simpa only [pt_im _ (Real.exp_pos _)] using congrArg im h
  have hs : Function.Surjective p := by
    intro x
    refine ⟨⟨x.re,Real.log x.im⟩, ?_⟩
    change pt x.re (Real.exp (Real.log x.im)) = _
    rw [Real.exp_log x.im_pos]
    exact isEmbedding_coe.injective (Complex.ext (pt_re _ x.im_pos) (pt_im _ x.im_pos))
  have k := (hc.preimage hi).isConnected_compl_of_one_lt_rank (by norm_num)
  rw [preimage_compl,compl_compl] at k
  rw [← image_preimage_eq U hs]
  refine k.image p (fun x _ => ContinuousAt.continuousWithinAt ?_)
  exact pt_cont (by fun_prop) (by fun_prop) (Real.exp_pos _)

def Ringing (f : ℍ → ℝ) (U : Set ℍ) : Prop :=
  ∀ x ∈ U, HarmonicAt (f ∘ ofComplex) x

variable {f g : ℍ → ℝ}

theorem Ringing.ct (hf : Ringing f U) (hx : x ∈ U) : ContinuousAt f x := by
  have h := (hf x hx).1.continuousAt.comp continuous_coe.continuousAt
  simpa only [Function.comp_def,ofComplex_apply] using h

private theorem max_harm {F : ℂ → ℝ} {z}
    (hh : HarmonicAt F z) (hm : IsLocalMax F z) :
    F =ᶠ[𝓝 z] fun _ => F z := by
  obtain ⟨_,hr,b⟩ := Metric.isOpen_iff.mp (_root_.InnerProductSpace.isOpen_setOfPred_harmonicAt _) z hh
  obtain ⟨G,a,e⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun _ hw => b hw)
  have n := Metric.ball_mem_nhds z hr
  have ez := e (mem_of_mem_nhds n)
  let H w := Complex.exp (G w)
  have k : IsLocalMax (norm ∘ H) z := by
    filter_upwards [hm,n] with w hw h
    simpa only [Function.comp_apply,H,Complex.norm_exp,e h,ez,Real.exp_le_exp] using hw
  have d : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ H w := by
    filter_upwards [n] with w h
    exact (a w h).differentiableAt.cexp
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax d k,n] with w hw h
  simpa only [H,Complex.norm_exp,e h,ez,Real.exp_injective.eq_iff] using hw

theorem Ringing.const (hf : Ringing f U) (hc : IsConnected U) (hx : x ∈ U)
    (hm : IsLocalMax f x) (hy : y ∈ U) :
    f y = f x := by
  have a : AnalyticOnNhd ℝ (f ∘ ofComplex) (UpperHalfPlane.coe '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact _root_.HarmonicAt.analyticAt (hf z hz)
  have m : IsLocalMax (f ∘ ofComplex) (x : ℂ) := by
    filter_upwards [(near x).eventually hm] with w hw
    simpa using hw
  have := a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (hc.isPreconnected.image _ continuous_coe.continuousOn)
    (mem_image_of_mem _ hx) (max_harm (hf x hx) m) (mem_image_of_mem _ hy)
  simpa using this

/-- Bounded above by an attained value on U. -/
def Tether (f : ℍ → ℝ) (U V : Set ℍ) : Prop :=
  ∃ x ∈ U, ∀ y ∈ V ∩ U, f y ≤ f x

variable {V W : Set ℍ}

theorem Tether.mono (h : Tether f U V) (hs : W ⊆ V) : Tether f U W :=
  h.imp (fun _ => And.imp_right (fun k y hy => k y ⟨hs hy.1,hy.2⟩))

theorem Tether.union (h : Tether f U V) (k : Tether f U W) :
    Tether f U (V ∪ W) := by
  obtain ⟨x,hx,a⟩ := h
  obtain ⟨y,hy,b⟩ := k
  rcases le_total (f x) (f y) with l | l
  · exact ⟨y,hy,fun z hz => hz.1.elim (fun i => (a z ⟨i,hz.2⟩).trans l)
      (fun i => b z ⟨i,hz.2⟩)⟩
  · exact ⟨x,hx,fun z hz => hz.1.elim (fun i => a z ⟨i,hz.2⟩)
      (fun i => (b z ⟨i,hz.2⟩).trans l)⟩

theorem tether_compact (hf : Ringing f U) (hn : U.Nonempty)
    (hc : IsCompact V) (hv : V ⊆ U) :
    Tether f U V := by
  rcases V.eq_empty_or_nonempty with rfl | h
  · simpa [Tether, Set.Nonempty] using hn
  obtain ⟨x,hx,b⟩ := hc.exists_isMaxOn h (fun _ h =>
    (hf.ct (hv h)).continuousWithinAt)
  exact ⟨x,hv hx,fun _ h => b h.1⟩

def slab (g : ℍ → ℝ) (U : Set ℍ) (a b : ℝ) : Set ℍ :=
  {x ∈ U | g x ∈ Icc a b}

theorem barrier (ho : IsOpen U) (hc : IsConnected U)
    (hf : Ringing f U) (hg : Ringing g U) {a M : ℝ}
    (hm : ∀ x ∈ U, a ≤ g x → f x ≤ M)
    (hr : ∀ b ≥ a, ∃ K : Set ℍ, IsCompact K ∧ K ⊆ slab g U a b ∧
      ∀ x ∈ slab g U a b, ∃ y ∈ K, f x = f y ∧ g x = g y) :
    Tether f U {x | a ≤ g x} := by
  obtain ⟨E,ce,se,re⟩ := hr a le_rfl
  obtain ⟨p,hp,wp⟩ := tether_compact hf hc.nonempty ce (fun _ h => (se h).1)
  refine ⟨p,hp,fun x hx => ?_⟩
  change a ≤ g x ∧ x ∈ U at hx
  suffices h : ∀ ε : ℝ, 0 < ε →
      f x - ε*g x ≤ max (f p - ε*g p) (f p - ε*a) by
    have c : Continuous (fun ε => f x - ε*g x) := by fun_prop
    have d : Continuous (fun ε => max (f p - ε*g p) (f p - ε*a)) := by fun_prop
    simpa using le_of_tendsto_of_tendsto (b := 𝓝[>] (0:ℝ))
      c.continuousWithinAt d.continuousWithinAt
      (eventually_nhdsWithin_of_forall h)

  intro ε hε
  let F z := f z - ε * g z
  have hF : Ringing F U := fun z hz =>
    (hf z hz).sub ((hg z hz).const_smul (c := ε))
  obtain ⟨b,hb⟩ := exists_gt (max (g x) ((M-F x)/ε))
  rw [max_lt_iff,div_lt_iff₀ hε] at hb
  obtain ⟨K,ck,sk,rk⟩ := hr b (hx.1.trans hb.1.le)
  have sx : x ∈ slab g U a b := ⟨hx.2,hx.1,hb.1.le⟩
  have nk : K.Nonempty := (rk x sx).imp (fun _ j => j.1)
  obtain ⟨q,hq,m⟩ := ck.exists_isMaxOn nk (fun _ h =>
    (hF.ct (sk h).1).continuousWithinAt)
  have H z (hz : z ∈ slab g U a b) : F z ≤ F q := by
    obtain ⟨_,h,e,d⟩ := rk z hz
    unfold F
    rw [e,d]
    exact m h
  obtain ⟨uq,lo,_⟩ := sk hq
  have hi : g q < b := by
    have : ε * g q < ε * b := by
      have := H x sx
      change F x ≤ f q - ε * g q at this
      linarith [hb.2,hm q uq lo]
    exact lt_of_mul_lt_mul_left this hε.le

  apply (H x sx).trans
  rcases lo.eq_or_lt with h|h
  · apply le_max_of_le_right
    obtain ⟨y,hy,e,_⟩ := re q ⟨uq,h.le,h.ge⟩
    unfold F
    rw [← h,e]
    gcongr
    exact wp y ⟨hy,(se hy).1⟩
  · apply le_max_of_le_left
    have hm' : IsLocalMax F q := by
      filter_upwards [ho.mem_nhds uq,(hg.ct uq).eventually (Icc_mem_nhds h hi)]
        with z hz hz'
      exact H z ⟨hz,hz'⟩
    exact (hF.const hc uq hm' hp).ge

/-- A puncture where our function is bounded above. -/
theorem puncture (ho : IsOpen U) (hc : IsConnected U)
    (hf : Ringing f U) (hx : x ∉ U) {M : ℝ}
    (hp : ∀ᶠ y in 𝓝[≠] x, y ∈ U ∧ f y ≤ M) :
    ∃ W ∈ 𝓝 x, Tether f U W := by
  let r y := ‖(y : ℍ) - (x : ℂ)‖
  have cr : Continuous r := (continuous_coe.sub continuous_const).norm
  have p {y} (hy : y ∈ U) : (y : ℂ) - x ≠ 0 :=
    sub_ne_zero.mpr (fun e => hx (isEmbedding_coe.injective e ▸ hy))
  let g y := -Real.log (r y)
  have hg : Ringing g U := by
    intro y hy
    have h : AnalyticAt ℂ (fun z => (ofComplex z : ℂ)) y := by
      apply analyticAt_id.congr
      filter_upwards [isOpenEmbedding_coe.isOpen_range.mem_nhds (mem_range_self y)]
        with z hz
      obtain ⟨v,rfl⟩ := hz
      simp
    exact ((h.sub (analyticAt_const (v := (x : ℂ)))).harmonicAt_log_norm (by
      simpa using p hy)).neg

  obtain ⟨K,ck,nk⟩ := exists_compact_mem_nhds x
  obtain ⟨V,nv,sv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpenEmbedding_coe.isOpenMap.image_mem_nhds (inter_mem nk nv))
  have o {y} (hy : r y ≤ R) : y ∈ K ∩ V := by
    obtain ⟨_,h,e⟩ := s (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy))
    exact isEmbedding_coe.injective e ▸ h
  let a := -Real.log R
  have lo {y} (hy : y ∈ U) : a ≤ g y ↔ r y ≤ R :=
    neg_le_neg_iff.trans (Real.log_le_log_iff (norm_pos_iff.mpr (p hy)) hR)
  refine ⟨{y | r y ≤ R}, cr.continuousAt.eventually
    (ge_mem_nhds (show r x < R by simpa [r] using hR)), ?_⟩
  suffices h : Tether f U {y | a ≤ g y} from
    h.imp (fun _ j => ⟨j.1,fun y hy => j.2 y ⟨(lo hy.2).mpr hy.1,hy.2⟩⟩)
  refine barrier ho hc hf hg (M := M) (fun y hy h =>
    (sv ⟨(o ((lo hy).mp h)).2,fun e => hx ((show y=x from e) ▸ hy)⟩).2) ?_

  intro b _
  have hi {y} (hy : y ∈ U) : g y ≤ b ↔ Real.exp (-b) ≤ r y :=
    neg_le.trans (Real.le_log_iff_exp_le (norm_pos_iff.mpr (p hy)))
  refine ⟨K ∩ r ⁻¹' Icc (Real.exp (-b)) R,
    ck.inter_right (isClosed_Icc.preimage cr), ?_, ?_⟩
  · rintro y ⟨-,l,h⟩
    have ne : y ≠ x := by
      have := (Real.exp_pos _).trans_le l
      rintro rfl
      simp [r] at this
    have hy := (sv ⟨(o h).2,ne⟩).1
    exact ⟨hy,(lo hy).mpr h,(hi hy).mpr l⟩
  · rintro y ⟨hy,l,h⟩
    exact ⟨y,⟨(o ((lo hy).mp l)).1,(hi hy).mp h,(lo hy).mp l⟩,rfl,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
