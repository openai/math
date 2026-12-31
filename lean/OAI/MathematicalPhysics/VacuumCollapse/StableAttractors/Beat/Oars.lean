module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action

/-!
# Carry an order along a probe (weak estimates)

`Sweep.carry`: a first-order transport system in the beat algebra.
For a vector unknown pure weak, assume residual and data at one
point are of order n. Then we have order n at all points.

* `Oars.System`: global smooth coefficients. To propagate a bound
  from s to t, start with the test near the t end and solve adjoint
  transport. The resulting pairing can be estimated at s, and its
  derivative is estimated everywhere by residual bounds because the
  derivative just inserts the residual into the pairing. This gives
  local propagation (`carry`). Continue by connectedness (`carries`).
* `Sweep`: the set S in our algebra is a compact segment of flow of
  the given field. The equation is interpreted over S, i.e. near
  every point of S. Cut off coefficients and use the above.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Set Filter Topology Weak
open scoped ContDiff Accelerate FastAdditive

local notation "ST" => (Fin 4 → ℝ)

variable {K : Scale} {S : Set ST} {x : ST}

/-! ## Global coefficients -/

namespace Oars

variable {ι : Type} {U : Set ST} {s t : ℝ}

/-- Smooth transport system; we will write the residual
as `a f + div (v f)` (matrix of coefficients, vector unknown). -/
structure System (ι : Type) where
  v : ST → ST
  reg : ContDiff ℝ ∞ v
  cpt : HasCompactSupport v
  a : ι → ι → ST → ℝ
  reg_a i j : ContDiff ℝ ∞ (a i j)

namespace System

variable (g : System ι)

abbrev F := Ode.flow (fun _ => g.v)

lemma regular (s) (x) : Ode.Regular (fun _ => g.v) s x :=
  Ode.regular_of_contDiffAt (g.reg.comp contDiff_snd).contDiffAt (by simp)

lemma flows (s t) (x) : Ode.Flows (fun _ => g.v) s t x := by
  obtain ⟨b, h⟩ := g.cpt.exists_bound_of_continuous g.reg.continuous
  exact (Ode.flows_continue isClosed_univ (fun _ _ => g.regular _ _) trivial
    (fun _ _ _ _ => ⟨h _, Eventually.of_forall fun _ => trivial⟩)).1

lemma F_reg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ST => g.F p.1 p.2.1 p.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => (g.flows _ _ _).contDiffAt fun _ _ =>
    (g.reg.comp contDiff_snd).contDiffAt

variable [Fintype ι]

/-! ### The rider: test transported adjointly

We will move its support from the anchor point (at time t) by the
flow F, changing the weight by a fundamental solution for the linear
coupling term along this flow. -/

def kick (t : ℝ) (y : ST) (r : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun w i := ∑ j, g.a j i (g.F t r y) * w j
      map_add' := by intros; funext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.mul_sum, mul_left_comm] }

lemma kick_reg (t) : ContDiff ℝ ∞
    (fun p : ST × ℝ × (ι → ℝ) => g.kick t p.1 p.2.1 p.2.2) :=
  contDiff_pi.mpr fun i =>
    ContDiff.sum fun j _ => ((g.reg_a j i).comp (g.F_reg.comp
      (contDiff_const.prodMk (contDiff_snd.fst.prodMk contDiff_fst)))).mul
        (contDiff_pi.mp contDiff_snd.snd j)

lemma kick_flows (t y s r w) : Ode.Flows (fun b q => g.kick t y b q) s r w := by
  have c : Continuous (g.kick t y) := continuous_clm_apply.mpr fun u => by
    have f : ContDiff ℝ ∞ (fun b : ℝ => (y, b, u)) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    exact ((g.kick_reg t).comp f).continuous
  exact Ode.Coeff.flows (fun _ _ => (contDiff_zero.mpr c).contDiffAt) _

lemma kick_flow_reg (t) : ContDiff ℝ ∞ (fun p : ST × ℝ × ℝ × (ι → ℝ) =>
    Ode.flow (fun b q => g.kick t p.1 b q) p.2.1 p.2.2.1 p.2.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (Ode.joint_flow_param (p := ()) (v := fun _ y b q => g.kick t y b q)
      le_top (g.kick_flows _ _ _ _ _)
      (fun _ _ => joint_const_param (g.kick_reg t).contDiffAt)).1.contDiffAt

def M (t : ℝ) (w : ι → ℝ) (i : ι) (p : ℝ × ST) : ℝ :=
  Ode.flow (fun b q => g.kick t (g.F p.1 t p.2) b q) t p.1 w i

lemma M_reg (t w i) : ContDiff ℝ ∞ (g.M t w i) :=
  contDiff_pi.mp ((g.kick_flow_reg t).comp
    ((g.F_reg.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).prodMk
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)))) i

def rider (t : ℝ) (w : ι → ℝ) (a : ST → ℝ) (i : ι) (p : ℝ × ST) : ℝ :=
  a (g.F p.1 t p.2) * g.M t w i p

variable {a : ST → ℝ}

lemma rider_reg (t w) (ha : ContDiff ℝ ∞ a) (i) :
    ContDiff ℝ ∞ (g.rider t w a i) :=
  (ha.comp (g.F_reg.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))).mul
    (g.M_reg _ _ _)

lemma ride (t w a i r x) :
    HasDerivAt (fun b => g.rider t w a i (b, g.F r b x))
      (∑ j, g.a j i x * g.rider t w a j (r, x)) r := by
  have e b : g.F b t (g.F r b x) = g.F r t x :=
    (g.flows r b x).flow_change (g.flows ..)
  unfold rider M
  simp_rw [e]
  have h := hasDerivAt_pi.mp (g.kick_flows t (g.F r t x) t r w).hasDerivAt i
  refine (h.const_mul _).congr_deriv ?_
  change _ * (∑ j, g.a j i (g.F t r (g.F r t x)) * _) = _
  rw [show g.F t r (g.F r t x) = x from (g.flows ..).flow_symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma rider_pd (t w) (ha : ContDiff ℝ ∞ a) (i r) :
    let f j := g.rider t w a j
    (fun x => pd () (fun b => f i (b, x)) r) =
      (∑ j, fun x => g.a j i x * f j (r, x)) -
        (∑ k, fun x => g.v x k * pd k (fun y => f i (r, y)) x) := by
  intro f
  funext x
  have hf := (g.rider_reg t w ha i).differentiable (by simp) (r, x)
  have he := (g.flows r r x).hasDerivAt
  rw [Ode.flow_self] at he
  have eq := (hf.hasFDerivAt.comp_hasDerivAt_of_eq r
    ((hasDerivAt_id' r).prodMk he) (by rw [Ode.flow_self])).unique (g.ride t w a i r x)
  simp only [Pi.sub_apply, Finset.sum_apply, eq_sub_iff_add_eq]
  refine Eq.trans ?_ eq
  rw [fderiv_eq_sum, Fintype.sum_sum_type]
  simp only [pd_inl _ hf, pd_inr _ hf, Fintype.sum_unique]
  change _ = 1 * _ + _
  rw [one_mul]
  rfl

/-! ### Pair with the rider

In the pairing `pay`, tests evolve by the adjoint equation. Thus
the derivative picks up exactly the residual. Divergence form on
the original side avoids differentiating coefficients when moving
onto the test. -/

structure Paired (U : Set ST) (a : ST → ℝ) (f : 𝒲 (ST → ℂ)) (z : ℂ) : Prop where
  valid : Valid U f
  eq : pair f a = z

lemma Paired.add (ha : Test U a) {f h : 𝒲 (ST → ℂ)} {z w : ℂ}
    (hf : Paired U a f z) (hh : Paired U a h w) :
    Paired U a (f + h) (z + w) :=
  ⟨hf.valid.add hh.valid, by rw [hf.valid.pair_add hh.valid ha, hf.eq, hh.eq]⟩

lemma Paired.sum {τ : Type} (ha : Test U a) {f : τ → 𝒲 (ST → ℂ)} {z : τ → ℂ}
    (s : Finset τ) (hf : ∀ i, Paired U a (f i) (z i)) :
    Paired U a (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, z i) := by
  rw [← sum_fn₂]
  exact sum_induction₂ _ (Paired.add ha) ⟨.zero, pair_zero a⟩ fun i _ => hf i

def residual (f : ι → ST → ℂ) (i : ι) (x : ST) : ℂ :=
  (∑ j, g.a i j x • f j x) + ∑ k, pd k (fun y => g.v y k • f i y) x

lemma residual_pair (ha : Test U a) {f : ι → 𝒲 (ST → ℂ)}
    (hf : ∀ i, Valid U (f i)) (i) :
    pair (g.residual (fun j => f j) i) a =
      (∑ j, pair (f j) fun x => g.a i j x * a x) +
      ∑ k, -pair (f i) (fun x => g.v x k * pd k a x) := by
  refine (Paired.add ha (Paired.sum ha Finset.univ ?_) (Paired.sum ha Finset.univ ?_)).eq
  · intro j
    have t : COn ⊤ (g.a i j) U := fun _ _ => (g.reg_a i j).contDiffAt
    exact ⟨(hf j).smul t, (hf j).pair_smul t ha⟩
  · intro k
    have t : COn ⊤ (fun x => g.v x k) U := fun _ _ => (contDiff_pi.mp g.reg k).contDiffAt
    have h := (hf i).smul t
    exact ⟨h.pd k, (h.pair_pd k ha).trans (congrArg Neg.neg ((hf i).pair_smul t (ha.pd k)))⟩

def pay (f : ι → 𝒲 (ST → ℂ)) (t : ℝ) (w : ι → ℝ) (a : ST → ℝ) (r : ℝ) : ℂ :=
  ∑ i, pair (f i) fun x => g.rider t w a i (r, x)

lemma pay_deriv {f : ι → 𝒲 (ST → ℂ)} {w : ι → ℝ} {J : Set ℝ}
    (ho : IsOpen J) (ha : ContDiff ℝ ∞ a)
    (h : ∀ i, TestFamily J U (g.rider t w a i))
    (hf : ∀ i, Valid U (f i)) {r} (hr : r ∈ J) :
    HasDerivAt (g.pay f t w a)
      (g.pay (fun i => g.residual (fun j => f j) i) t w a r) r := by
  unfold pay
  simp_rw [fun i => g.residual_pair ((h i).test hr) hf i, Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hf := hf i
  refine ((hf.action.smooth_test ho (h i) r hr).diff le_top).hasDerivAt.congr_deriv ?_
  rw [← pd_real, hf.action.pd_test ho (h i) hr, g.rider_pd t w ha]
  have a j (_ : j ∈ Finset.univ) :=
    ((h j).test hr).mul_left (fun _ _ => (g.reg_a j i).contDiffAt)
  have b k (_ : k ∈ Finset.univ) :=
    (((h i).test hr).pd k).mul_left (fun _ _ => (contDiff_pi.mp g.reg k).contDiffAt)
  rw [hf.pair_linear.sub (Test.sum a) (Test.sum b), hf.pair_linear.sum a,
    hf.pair_linear.sum b]
  rfl

lemma rider_test {O : Set ST} {J : Set ℝ} (ha : Test O a)
    (hc : IsCompact U) (h : ∀ r ∈ J, MapsTo (g.F t r) O U)
    (w i) : TestFamily J U (g.rider t w a i) where
  smooth _ _ := (g.rider_reg t w ha.smooth i).contDiffAt
  supp := ⟨U, hc, .rfl, fun r hr x hx => by
    rw [← (g.flows r t x).flow_symm]
    exact h r hr (ha.mem (left_ne_zero_of_mul hx))⟩

/-! ### Propagate -/

lemma pay_bound {w : ι → ℝ} {a : ℋ (ST → ℝ)} {f : ι → ℋ (𝒲 (ST → ℂ))}
    {b d : ℝ} {r : ℋ ℝ}
    (hc : IsCompact U) (hr : Ev (r ∈ uIcc s t)) (ha : Bound K univ 0 b a)
    (hf : ∀ i, WBound K U 0 d (f i))
    (ht : Ev (∀ i, Test U (fun x => g.rider t w a i (r, x)))) :
    K.Bd (d + b) (g.pay (fun i => f i) t w a r) := by
  apply Scale.Bd.sum
  intro i _
  have c := hc.prod (isCompact_uIcc (a := s) (b := t))
  have cf : ContDiff ℝ ∞ (fun p : ST × ℝ => g.F p.2 t p.1) :=
    g.F_reg.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  have b₁ := (Bound.compact K (fun _ _ => cf.contDiffAt) c).slice hr
  have b₂ := (Bound.compact K (fun _ _ =>
    ((g.M_reg t w i).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt) c).slice hr
  refine (hf i).test (ht.mono fun h => h i) (Bound.extend ?_ (ht.mono fun h => (h i).supp))
  simpa only [add_zero] using! (ha.comp b₁ (.of_forall fun _ => mapsTo_univ ..) le_rfl).mul b₂

/-- From control at the point `F t s x`, propagate to x.

The pointwise hypotheses on the segment and compactness let us
shrink near x so tests transported from there stay in U, and at s
are inside V. Thus we can use the mean value estimate `mvt_end`. -/
theorem carry {f : ι → ℋ (𝒲 (ST → ℂ))} {d : ℝ} {V : Set ST}
    (hc : IsCompact U) (hal : ∀ r ∈ uIcc s t, g.F t r x ∈ interior U)
    (hv : IsCompact V) (h₀ : g.F t s x ∈ interior V)
    (hf : Ev (∀ i, Valid U (f i)))
    (hs : ∀ i, WBound K V 0 d (f i))
    (h : ∀ i, WBound K U 0 d (g.residual (fun j => f j) i)) :
    ∃ O ∈ 𝓝 x, ∀ i, WBound K O 0 d (f i) := by
  classical
  have c := g.F_reg.continuous
  obtain ⟨J, A, oj, oa, hj, ha, m⟩ := generalized_tube_lemma
    (isCompact_uIcc (a := s) (b := t)) (isCompact_singleton (x := x))
    (isOpen_interior.preimage (c.comp (continuous_const (y := t) |>.prodMk continuous_id)))
    (by rintro ⟨r, y⟩ ⟨hr, hy⟩; change y = x at hy; subst y; exact hal r hr)
  let O := A ∩ g.F t s ⁻¹' interior V
  have c' : Continuous (g.F t s) :=
    c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have mu : ∀ r ∈ J, MapsTo (g.F t r) O U :=
    fun r hr y hy => interior_subset (m (a := (r, y)) ⟨hr, hy.1⟩)
  have mv : ∀ r ∈ ({s} : Set ℝ), MapsTo (g.F t r) O V := by
    rintro _ rfl _ hy; exact interior_subset hy.2
  have sub : O ⊆ U := by
    intro y hy
    simpa only [F, Ode.flow_self] using mu t (hj right_mem_uIcc) hy
  refine ⟨O, (oa.inter (isOpen_interior.preimage c')).mem_nhds ⟨ha rfl, h₀⟩, fun i =>
    ⟨hf.mono fun v => (v i).mono sub, ?_⟩⟩
  intro b a ht ha
  let w (j : ι) : ℝ := if j = i then 1 else 0
  have h₁ : K.Bd (d + b) (g.pay (fun j => f j) t w a t) := by
    have ini := g.pay_bound hv (.all left_mem_uIcc) ha hs
      (ht.mono fun p j => (g.rider_test p hv mv w j).test rfl)
    refine .of_dom (ini.dom.mvt_end (.const _) fun r hr => ?_)
    have err := g.pay_bound hc hr ha (f := fun i => g.residual (fun j => f j) i) h
      ((ht.and hr).mono fun ⟨p, q⟩ j => (g.rider_test p hc mu w j).test (hj q))
    exact ⟨_, (hf.and (ht.and hr)).mono (fun ⟨v, p, q⟩ =>
      g.pay_deriv oj p.smooth (g.rider_test p hc mu w) v (hj q)), err.dom⟩
  refine h₁.congr (hf.mono ?_)
  intro _ h
  unfold pay rider M F
  simp_rw [Ode.flow_self]
  rw [Finset.sum_eq_single i]
  · simp [w]
  · intro j _ n
    simpa [w, n] using! (h j).pair_linear.zero
  · simp

variable {I : Set ℝ}

theorem carries {f : ι → ℋ (𝒲 (ST → ℂ))} {d : ℝ}
    (hI : IsPreconnected I) (hs : s ∈ I) (he : S = (fun t => g.F s t x) '' I)
    (hf : ∀ᶠ U in along S, Ev (∀ i, Valid U (f i)))
    (h₀ : ∀ᶠ U in patches x, ∀ i, WBound K U 0 d (f i))
    (h : ∀ᶠ U in along S, ∀ i, WBound K U 0 d (g.residual (fun j => f j) i)) :
    ∀ᶠ U in along S, ∀ i, WBound K U 0 d (f i) := by
  subst S
  let G r := ∀ᶠ U in patches (g.F s r x), ∀ i, WBound K U 0 d (f i)
  have step (r : ℝ) (hr : r ∈ I) : ∀ᶠ y in 𝓝[I] r, (G r → G y) ∧ (G y → G r) := by
    obtain ⟨_, o, n, b₁, b₂⟩ := get_patch (along_iff.mp (hf.and h) _ ⟨r, hr, rfl⟩)
    obtain ⟨U, c, m, sub⟩ := exists_compact_subset o n
    have cont := (g.flows s r x).hasDerivAt.continuousAt
    obtain ⟨a, l, mr, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (cont (isOpen_interior.mem_nhds m))
    have prop {y z} (hy : y ∈ Ioo a l) (hz : z ∈ Ioo a l) (p : G y) : G z := by
      obtain ⟨_, o, n, b⟩ := get_patch p
      obtain ⟨V, v, k, sub'⟩ := exists_compact_subset o n
      have eq t : g.F z t (g.F s z x) = g.F s t x :=
        (g.flows ..).flow_change (g.flows ..)
      obtain ⟨O, o, d⟩ := g.carry (s := y) (t := z) (x := g.F s z x) c
        (fun t ht => (eq t).symm ▸ show g.F s t x ∈ interior U from
          e (ordConnected_Ioo.uIcc_subset hy hz ht)) v (by rw [eq]; exact k)
        (b₁.mono fun a i => (a i).mono sub)
        (fun i => (b i).mono sub')
        (fun i => (b₂ i).mono sub)
      exact patches_iff.mpr ⟨_, o, fun _ s _ i => (d i).mono s⟩
    exact nhdsWithin_le_nhds (eventually_of_mem (isOpen_Ioo.mem_nhds mr)
      fun _ hy => ⟨prop mr hy, prop hy mr⟩)
  have gs : G s := by simpa only [G, F, Ode.flow_self] using h₀
  refine along_iff.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hI.induction₂' (fun a b => G a → G b) step
    (fun _ _ _ _ _ _ h k p => k (h p)) hs hy gs

theorem propagate (hI : IsPreconnected I) (hs : s ∈ I) (he : S = (fun t => g.F s t x) '' I)
    {a : ι → ι → A K S} {v : Fin 4 → A K S}
    (ha : ∀ i j, Tells (g.a i j) (a i j))
    (hv : ∀ k, Tells (fun y => g.v y k) (v k))
    {b : ι → A K S} (hb : ∀ i, pr (b i) = 0) {n : ℝ}
    (hr : ∀ i, Low n ((∑ j, a i j * b j) + ∑ k, d k (v k * b i)))
    (hx : x ∈ S) (h₀ : ∀ i, Low n (here hx (b i))) :
    ∀ i, Low n (b i) := by
  let f (i : ι) : ℋ (𝒲 (ST → ℂ)) := (b i).rep.w
  have hf i : WShows (f i) (b i) := by simpa [wk, hb] using (b i).rel.wshows
  have hg i : WShows (g.residual (fun j => f j) i)
      ((∑ j, a i j * b j) + ∑ k, d k (v k * b i)) := by
    unfold residual
    simp_rw [Complex.real_smul]
    exact (WShows.sum fun j => (hf j).mul_left (ha i j)).add
      (WShows.sum fun k => ((hf i).mul_left (hv k)).d k)
  intro i
  apply (hf i).low.mpr
  refine eventually_all.mp (g.carries hI hs he (f := f) ?_ ?_
    (eventually_all.mpr fun j => (hg j).low.mp (hr j))) i
  · exact (eventually_all.mpr fun j => (hf j).poly).mono
      (fun _ h => eventually_all.mpr fun j => (h j).valid)
  · rw [← along_singleton]
    exact eventually_all.mpr fun j => ((hf j).res _).low.mp (h₀ j)

end System
end Oars

/-! ## Standard coefficients in the algebra -/

@[expose] public section

/-- From an ordinary real smooth function. -/
def Standard (a : A K S) : Prop := ∃ f, Tells f a

namespace Standard

variable {a b : A K S}

lemma slow (ha : Standard a) : Slow a := ha.choose_spec.slow

lemma fixed (ha : Standard a) : pr a = a := ha.choose_spec.fixed

lemma zero : Standard (0 : A K S) := ⟨_, Tells.zero⟩

lemma rat (q) : Standard (algebraMap ℚ (A K S) q) := ⟨_, Tells.rat q⟩

lemma add (ha : Standard a) (hb : Standard b) : Standard (a + b) :=
  ⟨_, ha.choose_spec.add hb.choose_spec⟩

lemma neg (ha : Standard a) : Standard (-a) := ⟨_, ha.choose_spec.neg⟩

lemma sub (ha : Standard a) (hb : Standard b) : Standard (a - b) :=
  ⟨_, ha.choose_spec.sub hb.choose_spec⟩

lemma mul (ha : Standard a) (hb : Standard b) : Standard (a * b) :=
  ⟨_, ha.choose_spec.mul hb.choose_spec⟩

lemma d (ha : Standard a) (k) : Standard (d k a) := ⟨_, ha.choose_spec.d k⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → A K S} (hf : ∀ i, Standard (f i)) :
    Standard (∑ i, f i) := ⟨_, Tells.sum fun i => (hf i).choose_spec⟩

end Standard

def Runs (S : Set ST) (v : ST → ST) : Prop :=
  ∃ I : Set ℝ, I.OrdConnected ∧ ∃ γ : ℝ → ST, S = γ '' I ∧
    ∀ r ∈ I, HasDerivAt γ (v (γ r)) r

/-- The flow sweeps out the whole domain. -/
def Sweep (v : Fin 4 → A K S) : Prop :=
  IsCompact S ∧ ∃ f : ST → ST, (∀ k, Tells (fun y => f y k) (v k)) ∧ Runs S f

private lemma compact_replace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hc : IsCompact S) {f : ST → V} (hf : ∀ᶠ x in 𝓝ˢ S, CAt ⊤ f x) :
    ∃ g, f =ᶠ[𝓝ˢ S] g ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g := by
  obtain ⟨_, h, e⟩ := exists_test_one hc (subset_interior_iff_mem_nhdsSet.mpr hf)
  have k := h.smul_right (φ := f) (fun _ h => h)
  exact ⟨_, eventually_nhdsSet_iff_forall.mpr (fun x hx =>
    (e x hx).mono fun _ p => by rw [p, one_smul]), k.smooth, k.compact⟩

private lemma Standard.cpt {a : A K S} (ha : Standard a) (hc : IsCompact S) :
    ∃ g, Tells g a ∧ ContDiff ℝ ∞ g := by
  obtain ⟨_, h⟩ := ha
  obtain ⟨_, e, k, -⟩ := compact_replace hc h.reg
  exact ⟨_, h.congr e, k⟩

variable {ι : Type} [Fintype ι] {v : Fin 4 → A K S}

/-- A weak estimate of order n at one point propagates through
the domain provided the transport equation holds modulo this order. -/
theorem Sweep.carry (s : Sweep v) {a : ι → ι → A K S}
    (ha : ∀ i j, Standard (a i j))
    {b : ι → A K S} (hb : ∀ i, pr (b i) = 0) {n : ℝ}
    (hr : ∀ i, Low n ((∑ k, v k * d k (b i)) - ∑ j, a i j * b j))
    (hx : x ∈ S) (h₀ : ∀ i, Low n (here hx (b i))) :
    ∀ i, Low n (b i) := by
  classical
  obtain ⟨hc, f, hv, I, hI, γ, e, h⟩ := s
  -- change to divergence form
  let c i j := -a i j - if i = j then ∑ k, d k (v k) else 0
  have hc' i j : Standard (c i j) := by
    apply (ha i j).neg.sub
    split
    · exact Standard.sum fun k => ⟨_, (hv k).d k⟩
    · exact .zero
  choose a' ha' hreg using fun i j => (hc' i j).cpt hc
  obtain ⟨v', ev, r, q⟩ := compact_replace hc (f := f)
    ((eventually_all.mpr fun k => (hv k).reg).mono fun _ h => contDiffAt_pi.mpr h)
  let g : Oars.System ι := ⟨v', r, q, a', hreg⟩
  obtain ⟨s, hs, rfl⟩ := e.subset hx
  -- identify the curve with the resulting flow
  have hf : Ode.Sol (fun _ => g.v) γ I := by
    intro t ht
    have p : f (γ t) = g.v (γ t) := (subset_of_mem_nhdsSet ev) (e.symm.subset ⟨_, ht, rfl⟩)
    exact ⟨g.regular .., ((h t ht).congr_deriv p).hasDerivWithinAt⟩
  have E := hf.unique (Ode.sol_flow.mono fun t _ => g.flows s t (γ s)) hI hs Ode.flow_self.symm
  refine g.propagate hI.isPreconnected hs (e.trans E.image_eq) ha'
    (fun k => (hv k).congr (ev.mono fun _ p => congrFun p k)) hb ?_ hx h₀
  intro i
  convert hr i using 1
  simp only [c, Diff.mul, sub_mul, neg_mul, ite_mul, Finset.sum_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  ring

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
