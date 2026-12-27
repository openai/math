module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Epstein
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Green's function on a complex torus

Descend the two Epstein zetas; distribution; logarithmic singularity of `g`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Real Topology

variable [Weft]

structure Glass (A : Type) [AddCommGroup A] where
  p : ℂ →+ A
  onto : Function.Surjective p
  ker : ∀ z, p z = 0 ↔ z ∈ range pt

namespace Glass
variable {A : Type} [AddCommGroup A] (G : Glass A)

def lift (Q : A) := (G.onto Q).choose
lemma down (Q) : G.p (G.lift Q) = Q := (G.onto Q).choose_spec

variable {z : ℂ} {Q : A}

lemma preimage (z : ℂ) : {w | G.p w = G.p z} = range (fun l => z + pt l) := by
  ext w
  rw [_root_.Set.mem_ofPred, ← sub_eq_zero, ← map_sub, G.ker]
  exact exists_congr fun l => by abel_nf; constructor <;> intro <;> grind

private lemma allowed_iff : allowed z ↔ G.p z ≠ 0 := by
  have q := Set.ext_iff.mp (G.preimage z) 0
  rw [_root_.Set.mem_ofPred,map_zero,eq_comm] at q
  simpa [mem_range,allowed] using (not_congr q.symm)

lemma allow (h : Q ≠ 0) : allowed (G.lift Q) := G.allowed_iff.mpr (by rwa [G.down])

lemma open_ne (Q : A) : IsOpen {z | G.p z ≠ Q} := by
  have m (z) : allowed (z-G.lift Q) ↔ G.p z ≠ Q := by
    rw [G.allowed_iff,map_sub,G.down,sub_ne_zero]
  exact isOpen_iff_mem_nhds.mpr fun z h =>
    ((tendsto_id.sub_const _).eventually ((m z).mpr h).eventually).mono fun z e => (m z).mp e

def Z (Q : A) := ep (G.lift Q)
def S (Q : A) := spun (G.lift Q)
def g (Q : A) := green (G.lift Q)
private def f (Q : A) := force (G.lift Q)

private lemma descent (h : G.p z ≠ 0) :
    G.Z (G.p z) = ep z ∧ G.S (G.p z) = spun z ∧
      G.g (G.p z) = green z ∧ G.f (G.p z) = force z := by
  have a := G.allowed_iff.mpr h
  obtain ⟨l,e⟩ := (Set.ext_iff.mp (G.preimage z) _).mp (G.down (G.p z))
  change z + pt l = _ at e
  unfold Z S g f
  rw [← e]
  obtain ⟨b,c,d⟩ := period a l
  refine ⟨c,d,(deriv_ep b).unique (by rw [c]; exact deriv_ep a),?_⟩
  exact neg_inj.mp (by rw [← spun_one, ← spun_one,d])

lemma Z_neg (h : Q ≠ 0) : G.Z (-Q) = G.Z Q := by
  obtain ⟨z,rfl⟩ := G.onto Q
  rw [← map_neg,(G.descent (by simpa)).1,(G.descent h).1]
  exact (parity (G.allowed_iff.mpr h)).2.1

lemma S_neg (h : Q ≠ 0) (s : ℂ) : G.S (-Q) s = -G.S Q s := by
  obtain ⟨z,rfl⟩ := G.onto Q
  rw [← map_neg,(G.descent (by simpa)).2.1,(G.descent h).2.1]
  exact (parity (G.allowed_iff.mpr h)).2.2 s

omit [Weft] in
private lemma jet_congr {f g : ℂ → ℂ} {a b : ℂ} (h : Jet f z a b)
    (e : g =ᶠ[𝓝 z] f) : Jet g z a b := by
  obtain ⟨_,d,q⟩ := h
  exact ⟨_,d.congr_of_eventuallyEq e,q⟩

private lemma f_jet {t : A} (h : G.p z + t ≠ 0) :
    ∃ a, Jet (fun w => G.f (G.p w + t)) z a κ := by
  obtain ⟨b,rfl⟩ := G.onto t
  rw [← map_add] at h
  obtain ⟨a,k⟩ := force_jet (G.allowed_iff.mpr h)
  refine ⟨a,jet_congr k.shift ?_⟩
  filter_upwards [(tendsto_id.add_const b).eventually ((G.open_ne 0).mem_nhds h)]
    with w hw
  rw [← map_add]
  exact (G.descent hw).2.2.2

private lemma g_jet {t : A} (h : G.p z + t ≠ 0) :
    Jet (fun w => G.g (G.p w + t)) z (G.f (G.p z + t)) (conj (G.f (G.p z+t))) := by
  obtain ⟨b,rfl⟩ := G.onto t
  rw [← map_add] at h ⊢
  rw [(G.descent h).2.2.2]
  refine jet_congr (green_jet (G.allowed_iff.mpr h)).shift ?_
  filter_upwards [(tendsto_id.add_const b).eventually ((G.open_ne 0).mem_nhds h)]
    with w hw
  rw [← map_add]
  exact (G.descent hw).2.2.1

/-! Sums indexed by actual lifts. -/

private def cover (Q : A) : Index ≃ {z // G.p z = Q} :=
  Equiv.ofBijective (fun l => ⟨G.lift Q + pt l, by
    rw [map_add,G.down,(G.ker _).mpr ⟨_,rfl⟩,add_zero]⟩) (by
      constructor
      · intro l k h
        exact pt_injective (add_left_cancel (congrArg Subtype.val h))
      · rintro ⟨z,hz⟩
        obtain ⟨l,hl⟩ := (Set.ext_iff.mp (G.preimage (G.lift Q)) z).mp
          (hz.trans (G.down Q).symm)
        exact ⟨l,Subtype.ext hl⟩)

def power (z s : ℂ) : ℂ := (↑(‖z‖ ^ 2):ℂ) ^ s

omit [Weft] in
lemma power_mul (z w s : ℂ) : power (z*w) s = power z s * power w s := by
  unfold power
  rw [norm_mul,mul_pow,ofReal_mul,mul_cpow_ofReal_nonneg (sq_nonneg _) (sq_nonneg _)]

lemma sum_Z (h : Q ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : {z // G.p z = Q} => 1 / power z.val s) (G.Z Q s) :=
  (G.cover Q).hasSum_iff.mp (sum_ep (G.allow h) hs)

lemma sum_S (h : Q ≠ 0) {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun z : {z // G.p z = Q} => conj z.val / power z.val s) (G.S Q s) :=
  (G.cover Q).hasSum_iff.mp (sum_spun (G.allow h) hs)

lemma pole_Z (h : Q ≠ 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 1 = κ ∧ ∀ s ≠ 1, (s-1) * G.Z Q s = f s :=
  ep_pole (G.allow h)

lemma difference_Z (h : Q ≠ 0) {R : A} (k : R ≠ 0) :
    Differentiable ℂ (fun s => G.Z Q s - G.Z R s) :=
  ep_difference (G.allow h) (G.allow k)

lemma Z_zero (Q : A) : G.Z Q 0 = 0 := ep_zero
lemma Z_deriv (h : Q ≠ 0) : HasDerivAt (G.Z Q) (G.g Q) 0 := deriv_ep (G.allow h)
lemma S_diff (h : Q ≠ 0) : Differentiable ℂ (G.S Q) := differentiable_spun (G.allow h)

private def fiber (G : Glass A) (σ : A →+ A) (a : ℂ) (nz : a ≠ 0)
    (map : ∀ z, σ (G.p z) = G.p (a*z)) (Q : A) :
    (Σ R : {R // σ R = Q}, {z // G.p z = R.val}) ≃ {z // G.p z = Q} where
  toFun x := ⟨a * x.2.val, by rw [← map,x.2.property,x.1.property]⟩
  invFun y := ⟨⟨G.p (y.val/a), by rw [map,mul_div_cancel₀ _ nz,y.property]⟩, ⟨y.val/a,rfl⟩⟩
  left_inv x := by
    have ext {x y : (Σ R : {R // σ R = Q}, {z // G.p z = R.val})}
        (e : x.2.val = y.2.val) : x = y := by
      rcases x with ⟨⟨_,_⟩,_,hx⟩
      rcases y with ⟨⟨_,_⟩,_,hy⟩
      cases hx; cases hy; cases e; rfl
    exact ext (mul_div_cancel_left₀ _ nz)
  right_inv y := Subtype.ext (mul_div_cancel₀ _ nz)

omit [Weft] in
lemma power_ne {a : ℂ} (nz : a ≠ 0) (s : ℂ) : power a s ≠ 0 := by
  simp [power,nz]

omit [Weft] in
lemma power_diff {a : ℂ} (nz : a ≠ 0) : Differentiable ℂ (power a) :=
  differentiable_id.const_cpow (.inl (by simp [nz]))

omit [Weft] in
private lemma up {σ : A →+ A} {Q : A} (h : Q ≠ 0) (R : {R // σ R = Q}) :
    R.val ≠ 0 :=
  fun e => h (by rw [← R.property,e,map_zero])

private lemma sum_dist (σ : A →+ A) (a : ℂ) (nz : a ≠ 0)
    (map : ∀ z, σ (G.p z) = G.p (a*z)) {Q : A} (h : Q ≠ 0)
    [Fintype {R // σ R = Q}] {s : ℂ} (hs : 1 < s.re) :
    ∑ R : {R // σ R = Q}, G.Z R.val s = power a s * G.Z Q s := by
  have v := (G.fiber σ a nz map Q).hasSum_iff.mpr (G.sum_Z h hs)
  refine (hasSum_fintype _).unique ((v.mul_left _).sigma fun R => ?_)
  refine (G.sum_Z (up h R) hs).congr_fun fun z => ?_
  change power a s * (1 / power (a*z.val) s) = 1 / power z.val s
  rw [power_mul, ← div_div, ← mul_div_assoc, mul_one_div_cancel (power_ne nz s)]

lemma trace (σ : A →+ A) (a : ℂ) (nz : a ≠ 0)
    (map : ∀ z, σ (G.p z) = G.p (a*z)) {Q : A} (h : Q ≠ 0)
    [Fintype {R // σ R = Q}] :
    (Fintype.card {R // σ R = Q} : ℝ) = ‖a‖ ^ 2 ∧
    ∑ R : {R // σ R = Q}, G.g R.val = G.g Q := by
  obtain ⟨f,d,c,e⟩ := G.pole_Z h
  choose v dv cv ev using fun R : {R // σ R = Q} => G.pole_Z (up h R)
  have iff s (ns : s ≠ 1) : (∑ R, v R s = power a s * f s) ↔
      ∑ R : {R // σ R = Q}, G.Z R.val s = power a s * G.Z Q s := by
    simp_rw [← ev _ s ns, ← e _ ns, ← Finset.mul_sum]
    rw [mul_left_comm (power a s)]
    exact mul_right_inj' (sub_ne_zero.mpr ns)
  have eq (s : ℂ) : ∑ R, v R s = power a s * f s := by
    have D : Differentiable ℂ (fun s => ∑ R, v R s) := by fun_prop
    refine (D.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (((power_diff nz).mul d).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (z₀ := 2) trivial ?_ (x := s) trivial
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with t ht
    change 1 < t.re at ht
    exact (iff _ (by rintro rfl; simp at ht)).mpr (G.sum_dist σ a nz map h ht)
  constructor
  · have cc := eq 1
    simp [cv,c,power,κ_ne_zero] at cc
    exact_mod_cast cc
  · have d1 : HasDerivAt (fun s => ∑ R : {R // σ R = Q}, G.Z R.val s)
        (∑ R : {R // σ R = Q}, G.g R.val) 0 :=
      HasDerivAt.fun_sum (fun R _ => G.Z_deriv (up h R))
    have d2 : HasDerivAt (fun s => power a s * G.Z Q s) (G.g Q) 0 := by
      simpa [Z_zero,show power a 0 = 1 by simp [power]] using! (power_diff nz 0).hasDerivAt.mul (G.Z_deriv h)
    exact d1.unique (d2.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds zero_ne_one)
        fun _ hs => (iff _ hs).mp (eq _)))

lemma S_jet (h : Q ≠ 0) :
    Jet (fun z => G.g (G.p z + Q)) 0 (-G.S Q 1) (conj (-G.S Q 1)) := by
  simpa [f,S,spun_one] using G.g_jet (z := 0) (t := Q) (by simpa)

lemma near_zero (Q : A) : ∀ᶠ z in 𝓝[≠] (0:ℂ), G.p z + Q ≠ 0 := by
  rcases eq_or_ne Q 0 with rfl | ne
  · exact allowed_near.mono fun z h => by simpa using G.allowed_iff.mp h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((G.open_ne (-Q)).mem_nhds (x := 0) (by simpa [eq_comm]))] with z hz
    exact mt eq_neg_of_add_eq_zero_left hz

end Glass
def doubleLog (z : ℂ) : ℂ := 2 * Real.log ‖z‖

/-- Harmonic modulo a prescribed log and quadratic, on a punctured germ. -/
def Profile (m k : ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∃ c : ℂ,
    ∀ᶠ z in 𝓝[≠] (0:ℂ), F z =
      doubleLog (u z) + m * doubleLog z + k * (z * conj z) + c

section
omit [Weft]

private lemma pconn {r : ℝ} (rp : 0 < r) :
    IsPreconnected (Metric.ball (0:ℂ) r \ {0}) := by
  rw [show Metric.ball (0:ℂ) r \ {0} = exp '' {z | z.re < Real.log r} from ?_]
  · exact (convex_halfSpace_re_lt _).isPreconnected.image _ continuous_exp.continuousOn
  · ext z
    rw [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨a,n⟩
      refine ⟨log z,?_,exp_log n⟩
      rw [_root_.Set.mem_ofPred,log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr n) a
    · rintro ⟨w,h,rfl⟩
      rw [norm_exp]
      exact ⟨(Real.lt_log_iff_exp_lt rp).mp h,exp_ne_zero w⟩

private lemma quad_jet (z : ℂ) : Jet (fun w => w * conj w) z (conj z) z :=
  ⟨_,(hasFDerivAt_id z).mul conjCLE.hasFDerivAt,fun v => by simp; ring⟩

private lemma of_force {m k : ℂ} (cm : conj m = m) (ck : conj k = k) {F H : ℂ → ℂ}
    (j : ∀ᶠ z in 𝓝[≠] (0:ℂ), Jet F z (H z) (conj (H z)) ∧ ∃ a, Jet H z a k)
    (s : Tendsto (fun z => z * H z) (𝓝[≠] (0:ℂ)) (𝓝 m)) :
    Profile m k F := by
  obtain ⟨r,rp,b⟩ := Metric.mem_nhdsWithin_iff.mp j
  let B := Metric.ball (0:ℂ) r
  let A (z : ℂ) := H z - k * conj z - m / z
  let A' := Function.update A 0 (limUnder (𝓝[≠] 0) A)
  have holo : DifferentiableOn ℂ A' B := by
    refine differentiableOn_update_limUnder_of_isLittleO (Metric.ball_mem_nhds _ rp) ?_ ?_
    · intro z hz
      obtain ⟨_,d⟩ := (b hz).2
      have c : Jet (fun w => conj w) z 0 1 :=
        ⟨_,conjCLE.hasFDerivAt,fun v => by simp⟩
      have e := d.sub (c.scale k)
      rw [mul_one,sub_self] at e
      exact (e.holomorphic.differentiableAt.sub
        ((differentiableAt_const m).div differentiableAt_id hz.2)).differentiableWithinAt
    · rw [Asymptotics.isLittleO_iff_tendsto']
      · have c : ContinuousAt (fun z => z * (k * conj z + A 0)) (0:ℂ) := by fun_prop
        have t := (s.sub (c.tendsto.mono_left nhdsWithin_le_nhds)).sub_const m
        rw [zero_mul,sub_zero,sub_self] at t
        refine t.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        change z ≠ 0 at hz
        unfold A
        field_simp
        ring
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simp [show z ≠ 0 from hz]
  obtain ⟨v,dv⟩ := holo.isExactOn_ball
  have av : AnalyticAt ℂ v 0 :=
    (show DifferentiableOn ℂ v B from fun _ hz =>
      (dv _ hz).differentiableAt.differentiableWithinAt).analyticAt (Metric.ball_mem_nhds _ rp)
  let gap z := F z - k * (z * conj z) - m * doubleLog z - doubleLog (exp (v z))
  have dg z (hz : z ∈ B \ {0}) : HasDerivAt gap 0 z := by
    have de := dv z hz.1
    rw [show A' z = A z from Function.update_of_ne hz.2 ..] at de
    have jl := Jet.log de.cexp (exp_ne_zero _)
    rw [mul_div_cancel_left₀ _ (exp_ne_zero _)] at jl
    have j := (((b hz).1.sub ((quad_jet z).scale k)).sub
      ((Jet.log (hasDerivAt_id' z) hz.2).scale m)).sub jl
    refine (show Jet gap z 0 0 from ?_).holomorphic
    convert! j using 1 <;> simp [A,cm,ck,div_eq_mul_inv]
  have near : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ B \ {0} :=
    (eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ rp))).mono fun _ h => ⟨h.2,h.1⟩
  obtain ⟨w,hw⟩ := near.exists
  refine ⟨_, av.cexp, exp_ne_zero _, gap w, near.mono fun z hz => ?_⟩
  have e := (Metric.isOpen_ball.sdiff isClosed_singleton).is_const_of_deriv_eq_zero
    (pconn rp) (fun _ hz => (dg _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (dg _ hz).deriv) hz hw
  rw [← e,Function.comp_apply]
  unfold gap
  ring

end

namespace Glass
variable {A : Type} [AddCommGroup A] (G : Glass A)

lemma profile [DecidableEq A] (Q : A) :
    Profile (if Q = 0 then -1 else 0) κ (fun z => G.g (G.p z + Q)) := by
  refine of_force (by split <;> simp) (by simp [κ])
    ((G.near_zero Q).mono fun _ h => ⟨G.g_jet h, G.f_jet h⟩) ?_
  rcases eq_or_ne Q 0 with rfl|n
  · simp only [add_zero,↓reduceIte]
    refine jet_pole.congr' (allowed_near.mono fun z h => ?_)
    dsimp only
    rw [(G.descent (G.allowed_iff.mp h)).2.2.2]
    rfl
  · rw [_root_.ite_eq_right n]
    obtain ⟨_,_,d,-⟩ := G.f_jet (z := 0) (t := Q) (by simpa)
    simpa using (tendsto_id.mul d.continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))

end Glass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
