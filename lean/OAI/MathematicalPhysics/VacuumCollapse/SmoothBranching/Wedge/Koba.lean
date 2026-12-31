module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed

/-!
# Hamiltonian estimate from the rolled wave operator

On a zoom tail, the rescaled principal coefficient has a mixed
limit matrix with nonvanishing longitudinal propagation factor.
The comoving sliced Hamiltonian is then small through all available
jets: use the rationalized root (cf. V, cusp estimates). This is
pointwise, including for linearized families.

`Wedge.Koba`. See `ham` below; `tail` is a pointwise version
of the Frame boost to all jet orders. This is especially useful when
the red curve itself only has a low regularity neighborhood but the
zoomed coefficients are controlled along the rays of interest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Koba

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra _root_.Filter SmoothBranching.Frame Ultra.Frame WJ
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- The principal coefficient matches the inverse metric up to a
positive multiple. -/
def Coherent (A G : Mat 4 4) : Prop :=
  Sliced G ∧ ∃ c : ℝ, 0 < c ∧ A = c • G⁻¹

def mixed (u : ℝ) : Mat 4 4 := Matrix.single 0 1 u + Matrix.single 1 0 u

/-- Smaller root selected and rationalized. -/
def root (a b c : ℝ) : ℝ := c / (b - √(b^2 - a*c))

private lemma root_scale (a b c : ℝ) {r : ℝ} (hr : 0 < r) :
    root (r*a) (r*b) (r*c) = root a b c := by
  rw [root, show (r*b)^2 - r*a*(r*c) = r^2*(b^2 - a*c) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, ← mul_sub,
    mul_div_mul_left _ _ hr.ne']
  rfl

private lemma root_eq {a b c : ℝ} (ha : a < 0) (hb : b < 0)
    (hd : 0 ≤ b^2 - a*c) :
    (b + √(b^2 - a*c)) / a = root a b c := by
  have h := sub_neg.mpr (lt_of_lt_of_le hb (Real.sqrt_nonneg (b^2 - a*c)))
  rw [root, div_eq_div_iff ha.ne h.ne, ← sq_sub_sq, Real.sq_sqrt hd]
  ring

local notation "T" => (Pi.single 0 1 : V 4)

def drift (A : Mat 4 4) (p : V 3) : ℝ := bil A (tx 0 p) T
def space (A : Mat 4 4) (p : V 3) : ℝ := bil A (tx 0 p) (tx 0 p)

def speed (A : Mat 4 4) (p : V 3) : ℝ :=
  root (bil A T T) (drift A p) (space A p)

private theorem speed_eq {G A J : Mat 4 4} {c : ℝ} (hG : Sliced G)
    (hc : 0 < c) (hA : A = c • pull (G⁻¹) J) (hJ : J *ᵥ T = T)
    {p : V 3} (hp : drift A p < 0) :
    minSpeed G T (J *ᵥ tx 0 p) = speed A p := by
  have E (v w) : bil A v w = c * bil (G⁻¹) (J *ᵥ v) (J *ᵥ w) := by
    rw [hA, ← bil_pull, bil, Matrix.smul_mulVec, dotProduct_smul]
    rfl
  rw [drift, E, hJ] at hp
  have hn : bil (G⁻¹) (J *ᵥ tx 0 p) T < 0 := neg_of_mul_neg_right hp hc.le
  rw [speed, drift, space, E, E, E, hJ, root_scale _ _ _ hc, minSpeed_eq]
  exact root_eq hG.bil_neg_single hn (hG.speedMetric.disc_nonneg _)

lemma unroll_covector (r : Rates) (b t : ℝ) (y : V 3) (v : ℝ) (p : V 3) :
    (jacmat (r.unroll b) (r.roll b (tx t y)))ᵀ *ᵥ tx v p =
      tx (v - p ⬝ᵥ (r.speed * y)) ((r.dil (t-b))⁻¹ * p) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, jacmat_apply, Rates.pd_unroll, Rates.unroll_roll,
    Rates.roll_time, tx_zero, tx_succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib, mul_comm (p _)]
  · have e (k : Fin 3) : (-r).dil4 (t-b) k.succ = (r.dil (t-b) k)⁻¹ := by
      rw [Rates.dil4, Rates.drift4_neg, Pi.neg_apply, Rates.drift4_succ, mul_neg,
        Real.exp_neg]; rfl
    simp [e, (Fin.succ_ne_zero j).symm]

open Bichar

variable {a : ℕ} {I : Type*} [DecidableEq I]

/-- Pointwise: for the given metric in aligned coordinates at the
rolled point, the rolled principal coefficient determines the
Hamiltonian. -/
theorem ham_roll {r : Rates} {l : V 4 → LC I ℝ} {G : Mat 4 4} {b t : ℝ} {y p : V 3}
    (h : Coherent (l (r.roll b (tx t y))).a G)
    (hn : drift (r.zLC b l (tx t y)).a p < 0) :
    ham G ((r.dil (t-b))⁻¹ * p) - p ⬝ᵥ (r.speed * y) =
      speed (r.zLC b l (tx t y)).a p := by
  obtain ⟨hG,c,hc,e⟩ := h
  let D := jacmat (r.unroll b) (r.roll b (tx t y))
  have hA : (r.zLC b l (tx t y)).a = (r.d b t * c) • pull (G⁻¹) Dᵀ := by
    change r.d b t • (D * _ * Dᵀ) = _
    rw [e, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pull, Matrix.transpose_transpose]
  have hT : Dᵀ *ᵥ T = T := by
    simpa only [tx_single_zero, zero_dotProduct, mul_zero, sub_zero]
      using unroll_covector r b t y 1 0
  rw [← speed_eq hG (mul_pos (r.d_pos ..) hc) hA hT hn]
  unfold D
  rw [unroll_covector, hG.minSpeed_tx, ham, zero_sub, add_comm, sub_eq_add_neg]

theorem Coherent.align {s : ℝ → Slot a} {t : ℝ} {x : V 3} {g : Met} {l : LC I ℝ} {u : Slot a}
    (h : Coherent l.a (g (chart s (tx t x))))
    (ds : HasDerivAt s u t) (ok : (s t).OK) :
    Coherent (l.push (j2 (unchart s) (chart s (tx t x)))).a ((s t).metric u g t x) := by
  obtain ⟨hG,c,hc,e⟩ := h
  rw [Slot.metric, ← chart_tx]
  refine ⟨hG.pull_of_zero (ok.det_Xjet_pos u x).ne' ?_, c, hc, ?_⟩
  · intro v hv
    rw [Slot.Xjet_mulVec, tx_zero, hv]
  change jacmat (unchart s) _ * l.a * (jacmat (unchart s) _)ᵀ = _
  rw [e, jac_unchart (z := tx t x) ds ok, tx_zero, sp_tx, inv_pull, Matrix.mul_smul,
    Matrix.smul_mul]

theorem comovingHam_eq {g : Met} {r : Rates} {l : V 4 → LC I ℝ} {t : ℝ}
    {b u : Slot a} {k : Phase}
    (h : Coherent (l (r.roll 0 (tx t k.1))).a (b.metric u g t (r.dil t * k.1)))
    (hn : drift (r.zLC 0 l (tx t k.1)).a k.2 < 0) :
    comovingHam g r t b u k = speed (r.zLC 0 l (tx t k.1)).a k.2 := by
  simpa only [comovingHam, Rates.dilPhase, sub_zero] using ham_roll h hn

lemma bil_mixed (u : ℝ) (v w : V 4) :
    bil (mixed u) v w = u * w 1 * v 0 + u * w 0 * v 1 := by
  rw [bil, mixed, Matrix.add_mulVec, Matrix.single_mulVec_eq, Matrix.single_mulVec_eq]
  simp

lemma cd_mixed : ContDiff ℝ ∞ mixed := by
  have : mixed = fun u => u • mixed 1 := by
    ext
    simp [mixed, mul_add, mul_ite, Matrix.single]
  rw [this]
  exact contDiff_id.smul contDiff_const

lemma space_mixed (u : ℝ) (p : V 3) : space (mixed u) p = 0 := by
  simp [space, bil_mixed]

lemma drift_mixed (u : ℝ) (p : V 3) : drift (mixed u) p = u * p 0 := by
  have e : tx 0 p 1 = p 0 := rfl
  simp [drift, bil_mixed, e]

lemma speed_mixed (u : ℝ) (p : V 3) : speed (mixed u) p = 0 := by
  rw [speed, space_mixed, root, zero_div]

open Function

lemma cd_drift {z : Mat 4 4 × V 3} : ContDiffAt ℝ ∞ (uncurry drift) z :=
  contDiffAt_fst.bil (contDiffAt_const.tx contDiffAt_snd) contDiffAt_const

lemma speed_near {u : ℝ} {p : V 3} (h : u * p 0 < 0) :
    ∀ᶠ z in 𝓝 (mixed u, p), drift z.1 z.2 < 0 ∧ ContDiffAt ℝ ∞ (uncurry speed) z := by
  let d (z : Mat 4 4 × V 3) := drift z.1 z.2 ^ 2 - bil z.1 T T * space z.1 z.2
  have sc {z} : ContDiffAt ℝ ∞ (uncurry space) z :=
    contDiffAt_fst.bil (contDiffAt_const.tx contDiffAt_snd) (contDiffAt_const.tx contDiffAt_snd)
  have sd {z} : ContDiffAt ℝ ∞ d z :=
    (cd_drift.pow 2).sub ((contDiffAt_fst.bil contDiffAt_const contDiffAt_const).mul sc)
  have hn : uncurry drift (mixed u, p) < 0 := by simpa [drift_mixed] using h
  have hd : d (mixed u, p) ≠ 0 := by simpa [d, space_mixed, drift_mixed] using h.ne
  filter_upwards [cd_drift.continuousAt.eventually (gt_mem_nhds hn),
    sd.continuousAt.eventually_ne hd] with z hn hd
  exact ⟨hn, sc.div (cd_drift.sub (sd.sqrt hd))
    (sub_ne_zero.mpr (lt_of_lt_of_le hn (Real.sqrt_nonneg _)).ne)⟩

section Ham

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Budget} {w η : Hy ℝ} {x : Hy X}
  {A : Hy (ℝ → X → Mat 4 4)} {p : Hy (ℝ → X → V 3)} {u : Hy (ℝ → X → ℝ)}

/-- The Hamiltonian estimate.

* `A`: rolled principal coefficient.
* `u`: leading mixed coefficient.
* `p`: comoving spatial momentum.
* `f`: comoving Hamiltonian. See `comovingHam_eq` for the pointwise identity
  giving hypothesis `hf`. Only the value of the principal coefficient
  at the corresponding point is used there.
* `X`: variables (e.g. comoving time-position-momentum);
  first-order variation in the `ℝ` argument (can take `stationary`).

Use compactness or `TJetAt.exists_near` to obtain the ordinary limits. -/
theorem ham {f : Hy (ℝ → X → ℝ)} {u₀ : ℝ} {p₀ : V 3}
    (hu : TJetAt B w 1 u x)
    (hp : TJetAt B w 1 p x)
    (hd : TJetAt B w η (fun t y => A t y - mixed (u t y)) x)
    (hη : η ≺[B] 1)
    (nu : Near (𝓝 u₀) (u 0 x))
    (np : Near (𝓝 p₀) (p 0 x))
    (hn : u₀ * p₀ 0 < 0)
    (hf : Ev (∀ᶠ z in 𝓝 (0,x), drift (uncurry A z) (uncurry p z) < 0 →
      uncurry f z = speed (uncurry A z) (uncurry p z))) :
    TJetAt B w η f x := by
  have hm := hu.smooth cd_mixed.contDiffAt nu
  have nm := nu.map_nhds cd_mixed.continuous.continuousAt
  have hA : TJetAt B w 1 A x := by
    simpa only [sub_add_cancel] using (hd.mono (by ugrow [hη])).add hm
  have nA : Near (𝓝 (mixed u₀)) (A 0 x) := by
    simpa only [sub_add_cancel, zero_add] using (hd.near_zero hη).add nm
  have he := speed_near hn
  refine ((hA.prodMk hp).smooth_sub (hm.prodMk hp) ?_ (nA.prodMk np) (nm.prodMk np)
    (he.mono fun _ h => h.2)).congr ?_
  · simp only [Prod.mk_sub_mk, sub_self]
    exact hd.prodMk .zero
  filter_upwards [hf, (hA.prodMk hp).ev (nA.prodMk np) he] with i hi hj
  filter_upwards [hi, hj] with z hz hz'
  simpa only [uncurry_apply_pair, speed_mixed, sub_zero, uncurry] using hz hz'.1

end Ham

section helper

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniformize_jets {l : Filter X} [l.IsCountablyGenerated]
    {f : Hy (X → E)} {a : Hy (X → ℝ)} {k : Hy ℕ}
    (h : ∀ x : Hy X, Near l x → JetAt .base k (a x) f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in uf ×ˢ l,
      ContDiffAt ℝ (@k y.1) (@f y.1) y.2 ∧
      jnorm (@k y.1) (@f y.1) y.2 ≤ C * |@a y.1 y.2| := by
  obtain ⟨C,hC,s,hs,hb⟩ := uniformizeBound_near (l := l) (fun _ => True)
    (fun x => jnorm k f x) a (fun x hx _ => Budget.bound_base.mp (h x hx).bound)
  refine ⟨C, hC, (eventually_prod_near
    (fun x => ContDiffAt ℝ k f x ∧ jnorm k f x ≤ C * |a x|)).mpr ?_⟩
  intro x hx
  filter_upwards [(h x hx).cd, hx.mem hs, hb] with i hi hj hk
  exact ⟨hi, (le_abs_self _).trans (hk _ hj trivial)⟩

theorem jet_of_tends {k : ℕ} {f : Hy (X → E)} {g : X → E} {x : X} {y : Hy X}
    (h : TendsCAt k uf @f g x) (hy : Near (𝓝 x) y) :
    JetAt .base k 1 f y := by
  refine ⟨h.ev_contDiffAt hy (by simp), Budget.bound_base.mpr (bound_one_iff.mpr ?_)⟩
  have ha : Near (𝓝 (jnorm k g x)) (jnorm k f y) :=
    hy.index_pair.map (h.tendsto_jnorm le_rfl)
  obtain ⟨C,_,hC⟩ := ha.bounded
  exact ⟨C, hC.mono fun hz => hz.le⟩

end helper

private theorem unweight {f : Hy (ℝ × Phase → Phase)} {t : Hy ℝ} {l : Hy Phase}
    {b : ℝ} {l₀ : Phase} (hl : Near (𝓝 l₀) l)
    (h : ∀ k : ℕ, TendsCAt k uf (fun _ z => Real.exp (-(t+z.1) * b) • f (t+z.1,z.2))
      (fun _ => 0) (0,l₀)) :
    AllJetAt .base (Real.exp (t*b)) f (t,l) := by
  have nh := (Near.const (0:ℝ)).prodMk hl
  have ha : AllJetAt .base 1
      (fun z => Real.exp (-(t+z.1) * b) • f (t+z.1,z.2)) (0,l) :=
    fun k => jet_of_tends (f := _) (h k) nh
  have he : AllJetAt .base 1 (fun z : ℝ × Phase => Real.exp (z.1*b)) (0,l) :=
    .of_near (contDiffAt_fst.mul contDiffAt_const).exp nh
  have hs : AllJetAt .base (Real.exp (t*b)) (fun z => f (t+z.1,z.2)) (0,l) := by
    have hc : AllJetAt .base (Real.exp (t*b)) (fun _ : ℝ × Phase => Real.exp (t*b)) (0,l) :=
      .const (by ugrow [])
    refine (((hc.mul he).smul ha).mono (by ugrow [])).congr ?_
    refine .of_forall (.of_forall fun z => ?_)
    dsimp
    rw [smul_smul, ← Real.exp_add, ← add_mul, ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_smul]
  simpa using AllJetAt.comp_add_left (-t,0) (x := (t,l)) (f := fun z => f (t+z.1,z.2))
    (by simpa using hs)

/-- The label error bounds near one limiting phase, at one tail point. -/
structure TailJet (g : Hy Met) (r : Hy Rates) (s : Hy (ℝ → Slot a))
    (b : ℝ) (t : Hy ℝ) (l : Hy Phase) : Prop where
  reaches : Ev (Reaches g r s t l)
  hasLabel : Ev (HasLabel g r s t (ofComoving r s t l))
  label_est : AllJetAt .base (Real.exp (t*b))
    (fun z => label g r s z.1 (ofComoving r s z.1 z.2) - z.2) (t,l)
  back_est : AllJetAt .base (Real.exp (t*b))
    (fun z => comoving r s z.1 (ofLabel g r s z.1 z.2) - z.2) (t,l)

/-- Frame's `tail_of_bounds`, specialized to hyperfamilies and all jets. -/
theorem tail [ZoomAPI] {P : Hy ℝ} {g : Hy Met} {r : Hy Rates} {s : Hy (ℝ → Slot a)}
    {l₀ : Phase} (hl₀ : 0 < l₀.2 0) {b b' : ℝ} (hb : 0 < b) (hb' : b < b')
    (ready : Ev (Ready P g r s))
    (hh : ∀ t : Hy ℝ, Near atBot t → ∀ l : Hy Phase, Near (𝓝 l₀) l →
      Ev (Regular g (tx t (ofComoving r s t l).1)) ∧
      AllJetAt .base (Real.exp (t*b')) (uncurry (movingH g r s)) (t,l))
    {t : Hy ℝ} {l : Hy Phase} (ht : Near atBot t) (hl : Near (𝓝 l₀) l) :
    TailJet g r s b t l := by
  have h (k : ℕ) : Frame.Tail (k+1) uf @g @r @s @t (fun _ => b) l₀ := by
    refine tail_of_bounds (by omega) (Pi := @P) hl₀ hb hb' ⟨ready, ?_, ?_⟩ ht
    · exact (eventually_prod_near (l := atBot ×ˢ 𝓝 l₀)
        (fun z => Regular g (tx z.1 (ofComoving r s z.1 z.2).1))).mpr
          fun z hz => (hh z.1 hz.tendsto.fst z.2 hz.tendsto.snd).1
    · obtain ⟨C,-,hC⟩ := uniformize_jets (l := atBot ×ˢ 𝓝 l₀)
        (f := uncurry (movingH g r s)) (a := fun z => Real.exp (z.1*b')) (k := k+1+1)
        (fun z hz => (hh z.1 hz.tendsto.fst z.2 hz.tendsto.snd).2 _)
      refine ⟨C, ?_⟩
      filter_upwards [hC] with z hz
      refine ⟨hz.1, fun j hj => (iteratedFDeriv_le_jnorm hj).trans ?_⟩
      simpa only [Real.abs_exp] using hz.2
  have hz := ((Near.const (0:ℝ)).prodMk hl).index_pair
  constructor
  · simpa using hz.ev (h 0).reaches
  · simpa using hz.ev (h 0).hasLabel
  · exact unweight hl fun k => (h k).label_est.of_le (Nat.cast_le.mpr (Nat.le_succ _))
  · exact unweight hl fun k => (h k).back_est.of_le (Nat.cast_le.mpr (Nat.le_succ _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Koba
