module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
import OAI.Analysis.AsymptoticField.Stress.Bounds
import OAI.Analysis.AsymptoticField.Vacuum

/-!
# Time rates in the suffix

See Paper II A19. Even with very narrow suffix time width,
we save that loss on one derivative:

* Use the equation and its variation to estimate snapshot rates.
* Apply Biot–Savart for the induced velocities.

`Evolving.rates` upgrades the bills for all four fields at once.
-/

open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Vortex

open Analysis.AsymptoticField Set Metric Filter Topology Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]
variable {A D : ℝ} {s : 𝓡}

namespace Proof

open Raw.Proof

/-! ### Pricing rules for a rate -/

abbrev cap (A : ℝ) : Set AsymptoticVector3 := closedBall 0 A⁻¹

section

variable {K M N : ℝ} {x : AsymptoticVector3}

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {f : AsymptoticVector3 → Y}

lemma narrow (h : JetBound (cap A) f x M)
    (ha : 0 < A) (hk : A ≤ K) (hn : M ≤ N) : JetBound (cap K) f x N :=
  (h.mono hn).mono_set <| closedBall_subset_closedBall <| inv_anti₀ ha hk

lemma cjVoid (h : f =ᶠ[𝓝 x] fun _ => 0) (hn : 0 ≤ N) : JetBound (cap K) f x N :=
  ((JetBound.const 0).mono ((norm_zero).trans_le hn)).congr h

end

lemma actVoid {f : Raw} {x : AsymptoticVector3} (h : f =ᶠ[𝓝 x] fun _ => 0)
    (u : AsymptoticVector3 → AsymptoticVector3) :
    act u f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [act, dirDerivWithin_congr_near hy, dirDerivWithin_const, hy.eq_of_nhds]
  simp [stretch]

lemma actJet {f : Raw} {u : AsymptoticVector3 → AsymptoticVector3} {x} (ha : 0 < A)
    (hf : JetBound (cap A) f x A) (hu : JetBound (cap A) u x A) :
    JetBound (cap A) (act u f) x (A ^ 3) := by
  have hj := hu.cjac (inv_pos.mpr ha) Subset.rfl
  rw [div_inv_eq_mul] at hj
  have hs : JetBound (cap A) (fun y => stretch (jacobianWithin univ u y) (f y)) x (A ^ 3) := by
    refine (((hj.mulVec hf.fst).sub (hj.trace.smul hf.fst)).prod
      ((hj.mulVec hf.snd.fst).prod (.const 0))).mono ?_
    have h : A * A * A ≤ A ^ 3 := le_of_eq (by ring)
    exact max_le (max_le h h) (max_le h (by rw [norm_zero]; exact pow_nonneg ha.le _))
  have hd : JetBound (cap A) (fun y => dirDerivWithin univ (u y) f y) x (A ^ 3) := by
    simp_rw [show (fun y => dirDerivWithin univ (u y) f y) = _ from
      funext (fun y => dirDerivWithin_eq_sum_asymptoticUnitVec univ (u y) f y)]
    refine JetBound.sum (pow_nonneg ha.le _) fun i _ =>
      ((hu.apply i).smul (hf.dirDerivWithin_ball (inv_pos.mpr ha) (asymptoticUnitVec i))).mono ?_
    simp [asymptoticUnitVec, Pi.norm_single, pow_succ, mul_assoc]
  exact (hs.sub hd).mono (max_le le_rfl le_rfl)

def dt {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (f : 𝓡 × AsymptoticVector3 → Y) (s : 𝓡) (x : AsymptoticVector3) :=
  dirDerivWithin univ (1, 0) f (s, x)

/-- If we paid the time rate on vorticity,
charge the support radius to get it on velocity. -/
lemma bsRate [NearlyInternal.ColKernelTheory] {I : Set 𝓡}
    {f g : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    (ho : IsOpen I) (hs : s ∈ I) (rf : RegularOn f (I ×ˢ univ))
    (he : ∀ t ∈ I, ∀ y, g (t, y) = NearlyInternal.cSpatial NearlyInternal.cBs f (t, y))
    (ha : 0 < A)
    (w : ∀ t ∈ I, support (fun y => f (t, y)) ⊆ closedBall 0 A)
    {M K} (j : ∀ x, JetBound (cap K) (dt f s) x M)
    (x) : JetBound (cap K) (dt g s) x (A * M) := by
  have o := ho.prod (isOpen_univ (X := AsymptoticVector3))
  have e : dt g s = NearlyInternal.cBs (dt f s) := by
    funext y
    have a : g =ᶠ[𝓝 (s, y)] NearlyInternal.cSpatial NearlyInternal.cBs f :=
      (eventually_mem_set.mpr (o.mem_nhds ⟨hs, trivial⟩)).mono fun _ h => he _ h.1 _
    exact (dirDerivWithin_congr_near a _).trans (NearlyInternal.cBs_op.cds_param_open ho rf
      ⟨A, fun t ht _ => off (w t ht)⟩ [(1, 0)] (p := (s, y)) hs)
  rw [e]
  have b : CSymbol K⁻¹ (dt f s) M :=
    ⟨(rf.cds_univ o [(1, 0)]).holdLeft hs, fun x => (j x).of_closedBall⟩
  exact ((CSymbol.biotSavart b ha (NearlyInternal.support_cds_slice isClosed_closedBall
    ((eventually_mem_set.mpr (ho.mem_nhds hs)).mono w) [(1, 0)])).jetNorm x).to_closedBall

/-! ### Estimates at a good slice -/

abbrev K (A : ℝ) := A ^ 3

variable {B : Set (𝓡 × 𝓡)} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {γ : 𝓡 → 𝓡} {L : Vortex}

structure AtTime (B : Set (𝓡 × 𝓡))
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (γ : 𝓡 → 𝓡) (L : Vortex)
    (A D : ℝ) (s : 𝓡) : Prop where
  ev : Evolves B v γ L
  hs : (s, 0) ∈ B
  hD : 0 ≤ D
  price : L.Price A D (s, 0)
  supp : ∀ q ∈ B, support (L q) ⊆ closedBall 0 A
  size : ‖γ s‖ ≤ A
  inc : ∀ x, L.Seed s x → JetBound (cap A) (v s) x A

namespace AtTime

variable (h : AtTime B v γ L A D s)
include h

lemma voidBase {x} (hx : ¬ L.Seed s x) :
    ∀ᶠ y in 𝓝 x, L.base s y = 0 ∧ L.omega1 s y = 0 := by
  have n := (not_frequently.mp hx).eventually_nhds
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually n] with y hy
  by_contra hv
  rw [not_and_or] at hv
  exact frequent h.ev h.hs hv
    (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hy).mono fun _ hi he => hi he.2)

lemma fluxVoid {x} (hx : ¬ L.Seed s x) :
    fluxVar L v γ s =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.voidBase hx] with y hy
  simp [fluxVar, Raw.ω, hy, Raw.force, Raw.a]

lemma large : 1 ≤ A := h.price.large
lemma pos : 0 < A := h.price.pos
lemma ha : A ≤ K A := le_self_pow₀ h.large (by decide)
lemma hp : 0 < K A := h.pos.trans_le h.ha
lemma hk : 1 ≤ K A := h.large.trans h.ha
lemma hsquare : A ^ 2 ≤ K A := pow_le_pow_right₀ h.large (by decide)

lemma ws : ∀ᶠ q in 𝓝 (s, 0), support (L q) ⊆ closedBall 0 A :=
  (eventually_mem_set.mpr (h.ev.isOpen.mem_nhds h.hs)).mono h.supp

lemma window : Raw.Window A (L.base s) :=
  h.ev.window h.hs h.hD h.price

/-! The price initially includes all derivatives at ordinary
spatial width, with time measured at the D width. -/

abbrev JointJet {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (A D : ℝ) (s : 𝓡) (u : 𝓡 × AsymptoticVector3 → Y) :=
  ∀ x, JetBound (priceBaseDirs A D) u (s, x) (K A)

lemma raw : JointJet A D s (uncurry L.base) :=
  fun x => (fix_temperature (h.price.jet x) h.pos h.hD).mono h.ha

lemma vort : JointJet A D s (uncurry L.omega1) :=
  fun x => (h.price.jet_omega1 h.hD x).mono h.hsquare

lemma slice {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : 𝓡 × AsymptoticVector3 → Y} (j : JointJet A D s f) (x) :
    JetBound (cap (K A)) (fun y => f (s, y)) x (K A) :=
  narrow (fix_date (j x) h.pos h.hD) h.pos h.ha le_rfl

variable [NearlyInternal.ColKernelTheory]

lemma vel : JointJet A D s (fun p => (L.base p.1).b p.2) :=
  fun x => (fix_temperature (h.ev.jet_b h.hs h.price h.ws x) h.pos h.hD).mono h.hsquare

lemma vel1 : JointJet A D s (uncurry L.b1) :=
  h.ev.jet_b1 h.hs h.hD h.price h.ws

lemma current {x} (hx : L.Seed s x) :
    JetBound (cap (K A)) (L.current v s) x (K A) :=
  ((narrow (h.inc x hx) h.pos h.ha h.ha).add
    ((JetBound.const 1).smul (h.slice h.vel x))).mono (by rw [norm_one, one_mul, max_self])

/-! Now improve rates. In the void we don't need
an estimate on the incident velocity itself. -/

lemma dtBase (x) :
    JetBound (cap (K A)) (dt (uncurry L.base) s) x ((K A) ^ 4) := by
  have e : dt (uncurry L.base) s = act (L.current v s) (L.base s) := by
    funext y
    have r := (h.raw y).reg
    refine (r.dirDerivWithin_left 1).symm.trans ((evolution h.window r.holdRight
      ((h.ev.ambient.holdLeft h.hs).regAt univ_mem) (shaderBase h.ev h.hs)).trans ?_)
    rw [rhs, ccurl_smul_post, mul_zero, zero_smul]
    exact add_zero _
  rw [e]
  by_cases hx : L.Seed s x
  · exact (actJet h.hp (h.slice h.raw x) (h.current hx)).mono
      (pow_le_pow_right₀ h.hk (by decide))
  · exact cjVoid (actVoid ((h.voidBase hx).mono fun _ => And.left) _) (pow_nonneg h.hp.le _)

lemma fluxJet (x) : JetBound (cap (K A)) (fluxVar L v γ s) x ((K A) ^ 3) := by
  by_cases hx : L.Seed s x
  · have hg : JetBound (cap (K A)) (fun _ => γ s) x (K A) :=
      (JetBound.const _).mono (h.size.trans h.ha)
    refine ((((h.current hx).cross (h.slice h.vort x)).add
      ((h.slice h.vel1 x).cross (h.slice h.raw x).fst)).add
      (hg.smul ((forceBand h.window).jetNorm x).to_closedBall)).mono ?_
    have le : K A * K A ≤ (K A) ^ 3 := by
      rw [← pow_two]; exact pow_le_pow_right₀ h.hk (by decide)
    exact max_le (max_le le le) (le_of_eq (by unfold K; ring))
  · exact cjVoid (h.fluxVoid hx) (pow_nonneg h.hp.le _)

lemma dtVariation (x) :
    JetBound (cap (K A)) (dt (uncurry L.omega1) s) x ((K A) ^ 4) := by
  have e : dt (uncurry L.omega1) s = ccurl univ (fluxVar L v γ s) :=
    funext fun y => ((h.vort y).reg.dirDerivWithin_left 1).symm.trans (variation h.ev h.hs y)
  rw [e]
  exact ((h.fluxJet x).cjac (inv_pos.mpr h.hp) Subset.rfl).axial.mono
    (by rw [div_inv_eq_mul, pow_succ _ 3])

/-! Package all estimates at the final cost. -/

omit [NearlyInternal.ColKernelTheory] in
lemma finish {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : 𝓡 × AsymptoticVector3 → Y} {M} (j : JointJet A D s f)
    (rate : ∀ x, JetBound (cap (K A)) (dt f s) x M)
    (m : M ≤ A ^ 30) (x) : Material.Bill (A ^ 30) D f s x :=
  have l : K A ≤ A ^ 30 := pow_le_pow_right₀ h.large (by decide)
  ⟨((j x).mono l).mono_set (priceBaseDirs_subset h.pos h.hD (h.ha.trans l)),
    narrow (rate x) h.hp l m⟩

lemma rates : Material.Statements (A ^ 30) D L.base L.omega1 L.b1 s := by
  have m : (K A) ^ 4 ≤ A ^ 30 := by
    rw [K, ← pow_mul]; exact pow_le_pow_right₀ h.large (by decide)
  have n : A * (K A) ^ 4 ≤ A ^ 30 := by
    rw [K, ← pow_mul, ← pow_succ']; exact pow_le_pow_right₀ h.large (by decide)
  have o : IsOpen {t | (t, 0) ∈ B} :=
    h.ev.isOpen.preimage (continuous_id.prodMk continuous_const)
  refine ⟨h.finish h.raw h.dtBase m, h.finish h.vel ?_ n,
    h.finish h.vort h.dtVariation m, h.finish h.vel1 ?_ n⟩
  · refine bsRate o h.hs (restrictBase h.ev.reg.fst) (fun _ _ _ => rfl)
      h.pos (fun _ ht => wsupport (h.supp _ ht)) ?_
    intro x
    exact (h.dtBase x).fst.congr
      (Eventually.of_forall fun y => (h.raw y).reg.cdr.dirDerivWithin_fst _)
  · refine bsRate o h.hs h.ev.reg_omega1
      (fun _ ht => congrFun (h.ev.induced ht)) h.pos ?_ h.dtVariation
    intro t ht x hx
    obtain ⟨_, hp, hn⟩ := (frequent h.ev ht (.inr hx)).exists
    exact h.supp _ hp hn

end AtTime
end Proof

/-- Time rates even at fine suffix timing. -/
public theorem Evolving.rates [NearlyInternal.ColKernelTheory]
    {B} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {γ : 𝓡 → 𝓡} {L : Vortex}
    (h : L.Evolving B (fun p => v p.1) (fun p => p.2 * γ p.1))
    (hs : (s, 0) ∈ B) (hD : 0 ≤ D)
    (hp : L.Price A D (s, 0))
    (hr : ∀ᶠ q in 𝓝 (s, 0), support (L q) ⊆ closedBall 0 A)
    (hg : ‖γ s‖ ≤ A)
    (hv : ∀ x, L.Seed s x → JetBound (closedBall 0 A⁻¹) (v s) x A) :
    Material.Statements (A ^ 30) D L.base L.omega1 L.b1 s := by
  obtain ⟨U, hu, ho, hs'⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.isOpen.mem_nhds hs) hr)
  have i : Proof.AtTime U v γ L A D s :=
    ⟨h.mono ho fun _ hq => (hu hq).1, hs', hD, hp, fun _ hq => (hu hq).2, hg, hv⟩
  exact i.rates

end HarmonicTransfer.Vortex

end

end OAI.MathematicalPhysics.NavierStokes
