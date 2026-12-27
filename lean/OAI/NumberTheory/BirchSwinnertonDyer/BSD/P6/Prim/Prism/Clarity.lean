module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Glass
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Constancy from local profiles

Canceling all logarithmic and quadratic parts on a complex torus
leaves a constant. And constancy of the modulus of a holomorphic
function off a finite number of points means constancy there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
open Complex Filter Set
open scoped ComplexConjugate Topology

lemma doubleLog_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    doubleLog (x*y) = doubleLog x + doubleLog y := by
  simp [doubleLog,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),mul_add]

lemma doubleLog_div {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    doubleLog (x/y) = doubleLog x - doubleLog y := by
  simp [doubleLog,Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),mul_sub]

lemma doubleLog_zpow (x : ℂ) (n : ℤ) : doubleLog (x ^ n) = n * doubleLog x := by
  rw [doubleLog,doubleLog,norm_zpow,Real.log_zpow]
  push_cast
  ring

lemma continuousAt_doubleLog {x : ℂ} (hx : x ≠ 0) : ContinuousAt doubleLog x := by
  have := norm_ne_zero_iff.mpr hx
  unfold doubleLog
  fun_prop

lemma doubleLog_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (doubleLog x).re ≤ (doubleLog y).re) : ‖x‖ ≤ ‖y‖ := by
  rw [← Real.log_le_log_iff (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)]
  simpa [doubleLog] using h

lemma profile_of_order {F : ℂ → ℂ} {n : ℤ}
    (h : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), F z = z ^ n * u z) :
    Profile n 0 (fun z => doubleLog (F z)) := by
  obtain ⟨u,a,ne,e⟩ := h
  refine ⟨u,a,ne,0,?_⟩
  filter_upwards [e,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (a.continuousAt.eventually_ne ne)] with z ez nz nu
  rw [ez,doubleLog_mul (zpow_ne_zero _ nz) nu,doubleLog_zpow]
  ring

lemma Profile.sub {F H : ℂ → ℂ} {m k n l : ℂ} (a : Profile m k F) (b : Profile n l H) :
    Profile (m-n) (k-l) (fun z => F z - H z) := by
  obtain ⟨u,p,ne,c,e⟩ := a
  obtain ⟨v,q,nv,d,t⟩ := b
  refine ⟨_, p.div q nv, div_ne_zero ne nv, c-d, ?_⟩
  filter_upwards [e,t,mem_nhdsWithin_of_mem_nhds (p.continuousAt.eventually_ne ne),
    mem_nhdsWithin_of_mem_nhds (q.continuousAt.eventually_ne nv)] with z ez tz nu nz
  rw [ez,tz,Pi.div_apply,doubleLog_div nu nz]
  ring

namespace Glass
variable [Weft] {A : Type} [AddCommGroup A] (G : Glass A)

abbrev view (F : A → ℂ) (Q : A) (z : ℂ) := F (G.p z + Q)

private def fill (F : A → ℂ) (Q : A) := limUnder (𝓝[≠] (0:ℂ)) (G.view F Q)

private lemma fill_view {F : A → ℂ} {Q : A} (h : Profile 0 0 (G.view F Q)) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∃ c : ℂ,
      ∀ᶠ z in 𝓝 (0:ℂ), G.view (G.fill F) Q z = doubleLog (u z) + c := by
  obtain ⟨u,a,n,c,e⟩ := h
  simp only [zero_mul,add_zero] at e
  refine ⟨u,a,n,c,?_⟩
  obtain ⟨S,hs,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
  filter_upwards [a.eventually_analyticAt,a.continuousAt.eventually_ne n,
    eventually_eventually_nhds.mpr hs] with z az nz sz
  have t : Tendsto (fun w => w+z) (𝓝[≠] (0:ℂ)) (𝓝 z) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).add_const z |>.mono_left nhdsWithin_le_nhds
  have tn : ∀ᶠ w in 𝓝[≠] (0:ℂ), w + z ≠ 0 := by
    rcases eq_or_ne z 0 with rfl|h
    · simp only [add_zero]
      exact self_mem_nhdsWithin
    · exact t.eventually (eventually_ne_nhds h)
  refine Tendsto.limUnder_eq ((((continuousAt_doubleLog nz).comp az.continuousAt).tendsto.comp t
    |>.add_const c).congr' ?_)
  filter_upwards [tn,t.eventually sz] with w nw sw
  change doubleLog (u (w+z)) + c = F (G.p w + (G.p z + Q))
  rw [← add_assoc, ← map_add]
  exact (b ⟨sw,nw⟩).symm

lemma deriv_view {F : A → ℂ} {z d : ℂ} (h : HasDerivAt (G.view F (G.p z)) d 0) :
    HasDerivAt (F ∘ G.p) d z := by
  simpa [Function.comp_def,view] using h.comp_of_eq z ((hasDerivAt_id' z).sub_const z)
    (sub_self z).symm

private lemma compact {F : A → ℂ} (c : Continuous (F ∘ G.p)) :
    IsCompact (range F) := by
  let U (u : ℝ × ℝ) := F (G.p (u.1 + u.2 * Weft.period))
  have cont : Continuous U := c.comp (show Continuous (fun u : ℝ × ℝ =>
    (u.1:ℂ) + u.2 * Weft.period) by fun_prop)
  have cp : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  convert! cp.image cont using 1
  apply Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    obtain ⟨z,rfl⟩ := G.onto q
    let y := z.im / Weft.period.im
    let x := z.re - y * Weft.period.re
    refine ⟨(Int.fract x, Int.fract y),
      ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
       ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩,?_⟩
    change F (G.p _) = F (G.p z)
    congr 1
    symm
    rw [← sub_eq_zero,← map_sub,G.ker]
    refine ⟨(⌊x⌋,⌊y⌋),?_⟩
    have e : y * Weft.period.im = z.im := div_mul_cancel₀ _ Weft.up.ne'
    apply Complex.ext <;> simp [pt,Int.fract,-Int.self_sub_floor]
    · unfold x
      ring
    · linear_combination e
  · rintro _ ⟨_,_,rfl⟩
    exact ⟨_,rfl⟩

lemma clarity {F : A → ℂ} (h : ∀ Q, Profile 0 0 (G.view F Q)) :
    ∃ b, ∀ Q, ContinuousAt (G.view F Q) 0 → F Q = b := by
  let f := G.fill F
  have slide (z w) : G.view f (G.p z) (w-z) = f (G.p w) := by simp [view]
  have ct : Continuous (f ∘ G.p) := by
    rw [continuous_iff_continuousAt]
    intro z
    have c : ContinuousAt (G.view f (G.p z)) (z-z) := by
      obtain ⟨_,a,n,_,e⟩ := G.fill_view (h (G.p z))
      rw [sub_self]
      exact (((continuousAt_doubleLog n).comp a.continuousAt).add continuousAt_const).congr
        (e.mono fun _ h => h.symm)
    simpa [Function.comp_def,slide] using c.comp (f := fun w => w-z) (continuousAt_id.sub continuousAt_const)
  obtain ⟨_,⟨R,rfl⟩,max⟩ := (G.compact ct).exists_isMaxOn (range_nonempty _) continuous_re.continuousOn
  have cl : IsClopen {z | f (G.p z) = f R} := by
    refine ⟨isClosed_eq ct continuous_const, ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨u,a,n,c,e⟩ := G.fill_view (h (G.p z))
    change ∀ᶠ w in 𝓝 (0:ℂ), G.view f (G.p z) w = _ at e
    have h0 : doubleLog (u 0) + c = f R := by rw [← e.self_of_nhds]; simpa [view] using hz
    have lm : IsLocalMax (norm ∘ u) 0 := by
      filter_upwards [e,a.continuousAt.eventually_ne n] with w ew nw
      refine doubleLog_le nw n ?_
      rw [← add_le_add_iff_left c.re]
      simpa [← h0] using max (show doubleLog (u w) + c ∈ range f from ⟨_,ew⟩)
    have same := Complex.eventually_eq_of_isLocalMax_norm
      (a.eventually_analyticAt.mono fun _ a => a.differentiableAt) lm
    have t : Tendsto (fun w => w-z) (𝓝 z) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 z)).sub_const z
    filter_upwards [t.eventually same,t.eventually e] with w eq ew
    rw [← slide z w,ew,eq,h0]
  have always := cl.eq_univ ⟨G.lift R,by simp [G.down]⟩
  refine ⟨f R,fun Q c => ?_⟩
  have eq : f Q = F Q := by
    simpa [f,fill,view] using (c.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).limUnder_eq
  rw [← eq]
  simpa [G.down] using (Set.ext_iff.mp always (G.lift Q)).mpr trivial

lemma open_of_cofinite {good : A → Prop} (b : {Q | ¬good Q}.Finite) :
    IsOpen {z | good (G.p z)} := by
  rw [show {z | good (G.p z)} = ⋂ Q ∈ {Q | ¬good Q}, {z | G.p z ≠ Q} by
    ext z; simp; grind]
  exact b.isOpen_biInter fun _ _ => G.open_ne _

lemma phase {F : A → ℂ} {good : A → Prop} {c : ℂ}
    (b : {Q | ¬good Q}.Finite)
    (d : ∀ Q, good Q →
      F Q ≠ 0 ∧ DifferentiableAt ℂ (G.view F Q) 0 ∧ doubleLog (F Q) = c)
    {P Q : A} (h : good P) (k : good Q) :
    F P = F Q := by
  have pre : IsPreconnected {z | good (G.p z)} := by
    have ct : {z | good (G.p z)}ᶜ.Countable := by
      apply (b.countable.biUnion (t := fun Q _ => {z | G.p z = Q}) (fun Q _ => ?_)).mono
      · exact fun z hz => mem_iUnion₂.mpr ⟨_,hz,rfl⟩
      · rw [← G.down Q,G.preimage]
        exact countable_range _
    simpa using (ct.isConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
      norm_num)).isPreconnected
  obtain ⟨z,rfl⟩ := G.onto P
  obtain ⟨w,rfl⟩ := G.onto Q
  refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm pre (G.open_of_cofinite b)
    (f := F ∘ G.p) ?_ k ?_ h
  · exact fun _ t => (G.deriv_view
      (d _ t).2.1.hasDerivAt).differentiableAt.differentiableWithinAt
  · intro y hy
    refine doubleLog_le (d _ hy).1 (d _ k).1 ?_
    rw [Function.comp_apply,Function.comp_apply,(d _ hy).2.2,(d _ k).2.2]

end Glass

/-- First Wirtinger derivative at 0. -/
def First (F : ℂ → ℂ) (a : ℂ) : Prop := ∃ b, Jet F 0 a b

namespace First
variable {F H : ℂ → ℂ} {a b : ℂ}

lemma continuousAt (h : First F a) : ContinuousAt F 0 := by
  obtain ⟨_,_,d,-⟩ := h; exact d.continuousAt

lemma agree (h : First F a) (k : First H b)
    (e : F =ᶠ[𝓝 0] H) : a = b := by
  obtain ⟨_,_,d,q⟩ := h
  obtain ⟨_,_,t,r⟩ := k
  have u := d.unique (t.congr_of_eventuallyEq e)
  rw [u] at q
  have p v := (q v).symm.trans (r v)
  have v := p 1
  have w := p I
  simp at v w
  apply mul_right_cancel₀ I_ne_zero
  linear_combination I/2 * v + w/2

lemma sub (h : First F a) (k : First H b) : First (fun z => F z - H z) (a-b) := by
  obtain ⟨_,d⟩ := h
  obtain ⟨_,e⟩ := k
  exact ⟨_,d.sub e⟩

lemma scale (h : First F a) (r : ℂ) : First (fun z => r * F z) (r*a) := by
  obtain ⟨_,d⟩ := h
  exact ⟨_,d.scale _⟩

lemma comp (h : First F a) (r : ℂ) : First (fun z => F (r*z)) (r*a) := by
  obtain ⟨c,l,d,q⟩ := h
  rw [← mul_zero r] at d
  refine ⟨conj r * c, _, d.comp (f := fun z => r*z) 0 ((hasFDerivAt_id (𝕜 := ℝ) 0).const_mul r),
    fun v => ?_⟩
  change l (r*v) = _
  rw [q,map_mul]; ring

lemma add_const (h : First F a) (c : ℂ) : First (fun z => F z + c) a := by
  obtain ⟨_,_,d,q⟩ := h
  exact ⟨_,_,d.add_const _,q⟩

lemma log (h : HasDerivAt F a 0) (n : F 0 ≠ 0) :
    First (fun z => doubleLog (F z)) (a / F 0) := ⟨_,Jet.log h n⟩

end First

lemma Glass.g_first [Weft] {A : Type} [AddCommGroup A] (G : Glass A)
    {Q : A} (h : Q ≠ 0) : First (G.view G.g Q) (-G.S Q 1) :=
  ⟨_,G.S_jet h⟩

lemma profile_of_principal {F : ℂ → ℂ}
    (d : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z) {n : ℤ} {c : ℂ} (hc : c ≠ 0)
    (t : Tendsto (fun z => F z / z ^ n) (𝓝[≠] (0:ℂ)) (𝓝 c)) :
    Profile n 0 (fun z => doubleLog (F z)) := by
  classical
  let u (z : ℂ) := if z = 0 then c else F z / z ^ n
  refine profile_of_order ⟨u,analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ ?_, by simpa [u], ?_⟩
  · filter_upwards [d,self_mem_nhdsWithin] with z dz nz
    change z ≠ 0 at nz
    refine (dz.div (show DifferentiableAt ℂ (fun w => w ^ n) z by fun_prop (disch := aesop))
      (zpow_ne_zero _ nz)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds nz] with w nw using _root_.ite_eq_right nw
  · rw [← continuousWithinAt_compl_self,ContinuousWithinAt,show u 0 = c by simp [u]]
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z nz using (_root_.ite_eq_right nz).symm
  · filter_upwards [self_mem_nhdsWithin] with z nz
    rw [show u z = _ from _root_.ite_eq_right nz,mul_div_cancel₀ _ (zpow_ne_zero _ nz)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
