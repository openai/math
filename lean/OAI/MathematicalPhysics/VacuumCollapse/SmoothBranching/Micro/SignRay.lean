module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignPolarity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Hamiltonian flows on nonzero phase space

For `Hamilton T k p`, the Hamiltonian flow lives throughout T. Add an
order-zero homogeneous amplitude generator l. We prove basic flow and
symmetry properties of rays and amplitudes, as well as smooth dependence
(in `TendsCAt` form, for stability under coefficient variation).

Pullback of an order-m homogeneous symbol (`rayPull`, `rayCong`,
`raySim`) gives an `HPath` solving the corresponding transport PDE.

Also: Sobolev shifts multiply amplitude by the frequency ratio to the
power of the shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter Function _root_.Set
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastC
sb_fix_matrix

variable {n k : ℕ}

variable {T : Set ℝ} {s t u c m : ℝ}
variable {p q : ℝ → PS n → ℝ} {z : PS n}
variable {α : Type*} {L : Filter α}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma post
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} {x : E} {f : E → F} {g : F → G}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g (f x)) :
    ContDiffAt ℝ r (g ∘ f) x := hg.comp x hf

/-! ## Compact reduction -/

@[expose] public section

/-- A fundamental compact for the deck and dilation actions. -/
def phaseCell (n : ℕ) : Set (PS n) :=
  Icc 0 1 ×ˢ Metric.sphere 0 1

lemma isCompact_phaseCell : IsCompact (phaseCell n) :=
  isCompact_Icc.prod (isCompact_sphere ..)

lemma norm_phaseCell (hz : z ∈ phaseCell n) : ‖z.2‖ = 1 :=
  mem_sphere_zero_iff_norm.mp hz.2

lemma nonzero_phaseCell (hz : z ∈ phaseCell n) : z.2 ≠ 0 :=
  norm_pos_iff.mp ((norm_phaseCell hz).symm ▸ zero_lt_one)

lemma exists_phaseCell (hz : z.2 ≠ 0) :
    ∃ y ∈ phaseCell n, ∃ i, deckPhase i (dilPhase ‖z.2‖ y) = z := by
  let i : Λ n := fun j => ⌊z.1 j⌋
  have hn := norm_pos_iff.mpr hz
  refine ⟨(z.1 - grid i, ‖z.2‖⁻¹ • z.2), ⟨⟨fun _ => Int.fract_nonneg _,
    fun _ => (Int.fract_lt_one _).le⟩, mem_sphere_zero_iff_norm.mpr ?_⟩, i,
    Prod.ext (sub_add_cancel ..) (smul_inv_smul₀ hn.ne' _)⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

/-! ## Vector field -/

variable {P : α → ℝ → PS n → ℝ}

lemma tendsCAt_hamVF
    (h : TendsCAt (↑(k+1 : ℕ)) L (fun i => uncurry (P i)) (uncurry p) (t,z)) :
    TendsCAt k L (fun i x => hamVF (P i x.1) x.2) (fun x => hamVF (p x.1) x.2) (t,z) := by
  have d := h.fderiv2 (m := k) (by simp)
  exact (TendsCAt.pi fun _ => d.clm_apply tendsCAt_fixed).prodMk
    (TendsCAt.pi fun _ => (d.clm_apply tendsCAt_fixed).neg)

lemma HPath.hamVF_deck (hp : HPath T (k+1) m p) (ht : t ∈ T) (hz : z.2 ≠ 0) (i : Λ n) :
    hamVF (p t) (deckPhase i z) = hamVF (p t) z :=
  Prod.ext
    (funext fun j => (hp.pξ j).deck ht hz i)
    (funext fun j => congrArg Neg.neg ((hp.px j).deck ht hz i))

lemma HPath.hamVF_dil (hp : HPath T (k+1) 1 p) (ht : t ∈ T) (hz : z.2 ≠ 0) (hc : 0 < c) :
    hamVF (p t) (dilPhase c z) = dilPhase c (hamVF (p t) z) := by
  refine hamVF_scale hc.ne' ((continuousAt_snd.eventually_ne hz).mono fun y hy => ?_)
  rw [comp_apply, hp.dil ht hy hc, Real.rpow_one, Pi.smul_apply]

lemma Hamilton.one' (hp : Hamilton T k p) : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hp.one

lemma Hamilton.domain (hp : Hamilton T k p) (ht : t ∈ T) (hz : z.2 ≠ 0) :
    (t,z) ∈ (rayODE p).domain :=
  (tendsCAt_hamVF (L := pure ()) (hp.path.cd ht hz).tendsCAt).contDiffAt.of_le hp.one'

lemma ray_good (p : ℝ → PS n → ℝ) : (rayODE p).Good := odeC_good _

end

/-! ## Completeness -/

/-! ### Auxiliary uniqueness -/

public lemma ode_unique_along
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ × E → E} {γ δ : ℝ → E}
    (hT : IsPreconnected T)
    (hv : ∀ t ∈ T, ContDiffAt ℝ 1 v (t, γ t))
    (hγ : ∀ t ∈ T, HasDerivWithinAt γ (v (t, γ t)) T t)
    (hδ : ∀ t ∈ T, HasDerivWithinAt δ (v (t, δ t)) T t)
    (hs : s ∈ T) (h : γ s = δ s) :
    EqOn γ δ T := by
  have hγ' : (ode univ v).Sol γ T := fun t ht => ⟨trivial, hγ t ht⟩
  have hδ' : (ode univ v).Sol δ T := fun t ht => ⟨trivial, hδ t ht⟩
  exact fun _ => Evolution.induction_clopen hT hs (fun u => γ u = δ u) h
    (fun u hu => (OdeAt.of_contDiffAt (hv u hu)).unique_local hT hγ' hδ' hu)
    (fun u hu hf => isClosed_diagonal.mem_of_frequently_of_tendsto hf
      ((ode_continuousOn hγ' u hu).prodMk_nhds (ode_continuousOn hδ' u hu))) _

public lemma HPath.congr {a b : ℝ → PS n → E} (ha : HPath T k m a)
    (hT : IsOpen T) (h : ∀ t ∈ T, ∀ z : PS n, z.2 ≠ 0 → a t z = b t z) :
    HPath T k m b where
  cd ht _ hz := (ha.cd ht hz).congr_of_eventuallyEq
    (((continuousAt_fst.eventually (hT.eventually_mem ht)).and
      (continuousAt_snd.snd.eventually_ne hz)).mono fun _ hy => (h _ hy.1 _ hy.2).symm)
  dil ht _ hz _ hr := by
    rw [← h _ ht _ hz, ← h _ ht _ (dilPhase_nonzero hr.ne' hz), ha.dil ht hz hr]
  deck ht z hz i := by
    rw [← h _ ht _ hz, ← h _ ht (deckPhase i z) hz, ha.deck ht hz]

namespace Hamilton

variable {γ : ℝ → PS n} {S : Set ℝ}

/-- Hamiltonian equation restricted to T and nonzero frequency. -/
private def eqn (T : Set ℝ) (p : ℝ → PS n → ℝ) : Evolution (PS n) :=
  ode (T ×ˢ {z | z.2 ≠ 0}) (fun x => hamVF (p x.1) x.2)

private lemma scale_sol (hγ : (eqn T q).Sol γ S) (hc : c ≠ 0)
    (hv : ∀ t ∈ T, ∀ z : PS n, z.2 ≠ 0 →
      hamVF (p t) (dilPhase c z) = dilPhase c (hamVF (q t) z)) :
    (eqn T p).Sol (dilPhase c ∘ γ) S := by
  intro t ht
  obtain ⟨⟨ht, hz⟩, hd⟩ := hγ t ht
  refine ⟨⟨ht, dilPhase_nonzero hc hz⟩, ?_⟩
  dsimp only [comp_apply]
  rw [hv t ht _ hz]
  exact (dilPhaseL c).hasFDerivAt.comp_hasDerivWithinAt t hd

variable (hp : Hamilton T k p)
include hp

private lemma deck_sol (hγ : (eqn T p).Sol γ S) (i : Λ n) :
    (eqn T p).Sol (deckPhase i ∘ γ) S := by
  intro t ht
  obtain ⟨⟨ht, hz⟩, hd⟩ := hγ t ht
  refine ⟨⟨ht, hz⟩, ?_⟩
  dsimp only [comp_apply]
  rw [hp.path.hamVF_deck ht hz]
  exact (hd.fst.add_const _).prodMk hd.snd

private lemma uniform (hl : ∀ z ∈ phaseCell n, (eqn T p).Lives s z t)
    (hz : z.2 ≠ 0) :
    (eqn T p).Lives s z t := by
  obtain ⟨y, hy, i, h⟩ := exists_phaseCell hz
  obtain ⟨γ, hγ, rfl⟩ := hl y hy
  have hn := norm_pos_iff.mpr hz
  exact ⟨_, hp.deck_sol (scale_sol hγ hn.ne' fun _ ht _ hy => hp.path.hamVF_dil ht hy hn) i, h⟩

private lemma eqn_good : (eqn T p).Good :=
  ode_good (hp.isOpen.prod (isOpen_ne_fun continuous_snd continuous_const))
    (fun _ h => OdeAt.of_contDiffAt (hp.domain h.1 h.2))

private lemma complete (hs : s ∈ T) (hz : z.2 ≠ 0) :
    T ⊆ (eqn T p).life s z := by
  have h := hp.eqn_good
  refine h.subset_life hp.conn hs ⟨hs,hz⟩ fun t ht hne => ?_
  have he : ∀ᶠ u in 𝓝 t, ∀ y ∈ phaseCell n, (eqn T p).Lives u y t :=
    isCompact_phaseCell.eventually_all fun _ hy =>
      (tendsto_fst.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds))
        (h.isOpen_flowSet.mem_nhds (h.lives_refl ⟨ht, nonzero_phaseCell hy⟩))
  obtain ⟨u, ⟨_, hu⟩, he⟩ :=
    ((eventually_mem_nhdsWithin (s := T ∩ (eqn T p).life s z)).and
      (he.filter_mono nhdsWithin_le_nhds)).exists
  exact h.lives_trans hu (hp.uniform he (h.finish hu).2)

private lemma to_sol (hγ : (eqn T p).Sol γ S) : (rayODE p).Sol γ S :=
  fun t ht => ⟨hp.domain (hγ t ht).1.1 (hγ t ht).1.2, (hγ t ht).2⟩

private lemma ray_eq_aux (hS : IsPreconnected S) (hγ : (eqn T p).Sol γ S)
    (hs : s ∈ S) (h₀ : γ s = z) (ht : t ∈ S) :
    ray p s z t = γ t := by
  rw [ray, ← h₀]
  exact (ray_good p).eq_of_sol hS (hp.to_sol hγ) hs ht

private lemma sol (hs : s ∈ T) (hz : z.2 ≠ 0) :
    (eqn T p).Sol (ray p s z) T := by
  have h := hp.eqn_good.mono (hp.eqn_good.sol_flow s z) (hp.complete hs hz)
  exact hp.eqn_good.congr h (fun _ => hp.ray_eq_aux hp.conn h hs (Evolution.flow_self ..))

public section
open Micro.Extensions

lemma lives (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) : (rayODE p).Lives s z t := by
  have hl := (ray_good p).lives_of_sol hp.conn (hp.to_sol (hp.sol hs hz)) hs ht
  rwa [ray_self] at hl

lemma ray_ne (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) : (ray p s z t).2 ≠ 0 :=
  (hp.sol hs hz _ ht).1.2

lemma ray_deriv (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    HasDerivAt (ray p s z) (hamVF (p t) (ray p s z t)) t :=
  (hp.sol hs hz _ ht).2.hasDerivAt (hp.isOpen.mem_nhds ht)

lemma ray_eq (hS : IsPreconnected S) (hST : S ⊆ T)
    (hγ : ∀ u ∈ S, HasDerivWithinAt γ (hamVF (p u) (γ u)) S u)
    (hs : s ∈ S) (hz : z.2 ≠ 0) (h₀ : γ s = z) (ht : t ∈ S) :
    ray p s z t = γ t :=
  ode_unique_along hS
    (fun _ hu => hp.domain (hST hu) (hp.ray_ne (hST hs) hz (hST hu)))
    (fun _ hu => (hp.ray_deriv (hST hs) hz (hST hu)).hasDerivWithinAt) hγ
    hs ((ray_self ..).trans h₀.symm) ht

lemma ray_ray (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (hu : u ∈ T) :
    ray p t (ray p s z t) u = ray p s z u :=
  hp.ray_eq_aux hp.conn (hp.sol hs hz) ht rfl hu

lemma ray_back (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    ray p t (ray p s z t) s = z := by
  rw [hp.ray_ray hs hz ht hs, ray_self]

lemma ray_deck (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (i : Λ n) :
    ray p s (deckPhase i z) t = deckPhase i (ray p s z t) :=
  hp.ray_eq_aux hp.conn (hp.deck_sol (hp.sol hs hz) i) hs
    (congrArg (deckPhase i) (ray_self ..)) ht

section

variable (hc : c ≠ 0) (hq : ∀ t ∈ T, ∀ z : PS n, z.2 ≠ 0 → p t (dilPhase c z) = c * q t z)
include hc hq

lemma of_scale : Hamilton T k q :=
  ⟨hp.isOpen, hp.conn, hp.one, (hp.scale hc c⁻¹).path.congr hp.isOpen fun t ht z hz => by
    rw [hq t ht z hz, inv_mul_cancel_left₀ hc]⟩

lemma ray_scale (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    ray p s (dilPhase c z) t = dilPhase c (ray q s z t) := by
  refine hp.ray_eq_aux hp.conn (scale_sol ((hp.of_scale hc hq).sol hs hz) hc ?_) hs
    (congrArg (dilPhase c) (ray_self ..)) ht
  exact fun u hu _ hy => hamVF_scale hc
    ((continuousAt_snd.eventually_ne hy).mono fun x hx => hq u hu x hx)

end

lemma ray_dil (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (hc : 0 < c) :
    ray p s (dilPhase c z) t = dilPhase c (ray p s z t) :=
  hp.ray_eq_aux hp.conn
    (scale_sol (hp.sol hs hz) hc.ne' fun _ hu _ hy => hp.path.hamVF_dil hu hy hc) hs
    (congrArg (dilPhase c) (ray_self ..)) ht

/-! ## Ray regularity -/

lemma tendsCAt_ray
    {P : α → ℝ → PS n → ℝ}
    (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T)
    (hP : ∀ u ∈ uIcc s t, TendsCAt (↑(k+1 : ℕ)) L
      (fun i => uncurry (P i)) (uncurry p) (u, ray p s z u)) :
    TendsCAt k L (fun i (x : ℝ × PS n × ℝ) => ray (P i) x.1 x.2.1 x.2.2)
      (fun x => ray p x.1 x.2.1 x.2.2) (s,z,t) := by
  unfold ray at *
  exact tendsCAt_odeC_flow hp.one' (by simp) (hp.lives hs hz ht)
    (fun u hu => tendsCAt_hamVF (hP u hu))

lemma uIcc_subset (hs : s ∈ T) (ht : t ∈ T) : uIcc s t ⊆ T :=
  hp.conn.ordConnected.uIcc_subset hs ht

lemma cd_ray (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    ContDiffAt ℝ k (fun x : ℝ × PS n × ℝ => ray p x.1 x.2.1 x.2.2) (s,z,t) :=
  (hp.tendsCAt_ray hs hz ht (L := pure ()) fun _ hu =>
    have hu := hp.uIcc_subset hs ht hu
    (hp.path.cd hu (hp.ray_ne hs hz hu)).tendsCAt).contDiffAt

lemma ray_advect {a : ℝ → PS n → E} (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T)
    (ha : DifferentiableAt ℝ (uncurry a) (t, ray p s z t)) :
    HasDerivAt (fun u => a u (ray p s z u))
      (hTime a t (ray p s z t) + hamApply (p t) (a t) (ray p s z t)) t :=
  advect ha (hp.ray_deriv hs hz ht)

lemma ray_advect_self {a : ℝ → PS n → E} (hs : s ∈ T) (hz : z.2 ≠ 0)
    (ha : DifferentiableAt ℝ (uncurry a) (s,z)) :
    HasDerivAt (fun u => a u (ray p s z u))
      (hTime a s z + hamApply (p s) (a s) z) s := by
  simpa only [ray_self] using hp.ray_advect hs hz hs (a := a) (by rwa [ray_self])

section

variable {a : PS n → E}

lemma path_pull (ht : t ∈ T) (ha : HClass k m a) :
    HPath T k m (rayPull p t a) where
  cd hs _ hz := post
    (post (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)) (hp.cd_ray hs hz ht))
    (ha.cd (hp.ray_ne hs hz ht))
  dil hs _ hz _ hr := by
    unfold rayPull
    rw [hp.ray_dil hs hz ht hr, ha.dil (hp.ray_ne hs hz ht) hr]
  deck hs _ hz i := by
    unfold rayPull
    rw [hp.ray_deck hs hz ht, ha.deck (hp.ray_ne hs hz ht)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma pull_ray (hs : s ∈ T) (hz : z.2 ≠ 0) (hu : u ∈ T) (ht : t ∈ T) :
    rayPull p t a u (ray p s z u) = rayPull p t a s z :=
  congrArg a (hp.ray_ray hs hz hu ht)

lemma pull_eqn (ht : t ∈ T) (ha : HClass k m a) (hs : s ∈ T) (hz : z.2 ≠ 0) :
    hTime (rayPull p t a) s z + hamApply (p s) (rayPull p t a s) z = 0 :=
  (hp.ray_advect_self hs hz ((hp.path_pull ht ha).diff hp.one hs hz)).unique
    ((hasDerivAt_const ..).congr_of_eventuallyEq ((hp.isOpen.eventually_mem hs).mono
      fun _ hu => hp.pull_ray hs hz hu ht))

end

/-! ## Amplitudes -/

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℝ → MSym n I I}

lemma tendsCAt_amp
    {P : α → ℝ → PS n → ℝ} {B : α → ℝ → MSym n I I}
    (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T)
    (hP : ∀ u ∈ uIcc s t, TendsCAt (↑(k+1 : ℕ)) L
      (fun i => uncurry (P i)) (uncurry p) (u, ray p s z u))
    (hB : ∀ u ∈ uIcc s t, TendsCAt k L
      (fun i => uncurry (B i)) (uncurry l) (u, ray p s z u)) :
    TendsCAt k L (fun i (x : ℝ × PS n × ℝ) => rayAmp (P i) (B i) x.1 x.2.1 x.2.2)
      (fun x => rayAmp p l x.1 x.2.1 x.2.2) (s,z,t) := by
  refine tendsCAt_ampAlong hp.one' (by simp) tendsCAt_id.fst tendsCAt_id.snd.snd fun u hu => ?_
  have h := tendsCAt_id (x := ((s,z,t),u)) (n := k) (l := L)
  have hr := (h.fst.fst.prodMk (h.fst.snd.fst.prodMk h.snd)).andThen
    (hp.tendsCAt_ray hs hz (hp.uIcc_subset hs ht hu)
      (fun v hv => hP v (uIcc_subset_uIcc_left hu hv)))
  exact (h.snd.prodMk hr).andThen (hB u hu)

variable (hl : HPath T k 0 l)
include hl

lemma cd_amp (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    ContDiffAt ℝ k (fun x : ℝ × PS n × ℝ => rayAmp p l x.1 x.2.1 x.2.2) (s,z,t) :=
  (hp.tendsCAt_amp hs hz ht (L := pure ())
    (fun _ hu =>
      have hu := hp.uIcc_subset hs ht hu
      (hp.path.cd hu (hp.ray_ne hs hz hu)).tendsCAt)
    (fun _ hu =>
      have hu := hp.uIcc_subset hs ht hu
      (hl.cd hu (hp.ray_ne hs hz hu)).tendsCAt)).contDiffAt

omit [DecidableEq I] in
lemma cont_along (hs : s ∈ T) (hz : z.2 ≠ 0) :
    ContinuousOn (fun u => l u (ray p s z u)) T :=
  fun _ hu => ((hl.cd hu (hp.ray_ne hs hz hu)).continuousAt.comp (f := fun u => (u, ray p s z u))
    (continuousAt_id.prodMk (hp.ray_deriv hs hz hu).continuousAt)).continuousWithinAt

lemma amp_deriv (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    HasDerivAt (rayAmp p l s z) (l t (ray p s z t) * rayAmp p l s z t) t :=
  (ampAlong_hasDerivWithinAt hp.conn (hp.cont_along hl hs hz) hs ht).hasDerivAt
    (hp.isOpen.mem_nhds ht)

lemma amp_deriv_self (hs : s ∈ T) (hz : z.2 ≠ 0) :
    HasDerivAt (rayAmp p l s z) (l s z) s := by
  simpa only [ray_self, rayAmp_self, mul_one] using hp.amp_deriv hl hs hz hs

lemma amp_eq (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) {g : ℝ → Matrix I I ℂ}
    (hg : ∀ u ∈ T, HasDerivWithinAt g (l u (ray p s z u) * g u) T u) (h₀ : g s = 1) :
    rayAmp p l s z t = g t :=
  ampAlong_eq hp.conn (hp.cont_along hl hs hz) hg hs h₀ ht

lemma amp_amp (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (hu : u ∈ T) :
    rayAmp p l t (ray p s z t) u * rayAmp p l s z t = rayAmp p l s z u := by
  have he : ampAlong (fun v => l v (ray p s z v)) t u = rayAmp p l t (ray p s z t) u :=
    ampAlong_congr hp.conn (hp.cont_along hl hs hz)
      (fun _ hv => congrArg _ (hp.ray_ray hs hz ht hv).symm) ht hu
  rw [← he]
  exact ampAlong_cocycle hp.conn (hp.cont_along hl hs hz) hs ht hu

lemma amp_left (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    rayAmp p l t (ray p s z t) s * rayAmp p l s z t = 1 := by
  rw [hp.amp_amp hl hs hz ht hs, rayAmp_self]

lemma amp_right (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    rayAmp p l s z t * rayAmp p l t (ray p s z t) s = 1 := by
  simpa only [hp.ray_back hs hz ht] using hp.amp_left hl ht (hp.ray_ne hs hz ht) hs

lemma amp_inv (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    (rayAmp p l s z t)⁻¹ = rayAmp p l t (ray p s z t) s :=
  Matrix.inv_eq_left_inv (hp.amp_left hl hs hz ht)

lemma amp_det (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    (rayAmp p l s z t).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (hp.amp_left hl hs hz ht)

lemma amp_scale {b : ℝ → MSym n I I} (hc : c ≠ 0)
    (hq : ∀ t ∈ T, ∀ z : PS n, z.2 ≠ 0 → p t (dilPhase c z) = c * q t z)
    (hb : ∀ t ∈ T, ∀ z : PS n, z.2 ≠ 0 → l t (dilPhase c z) = b t z)
    (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    rayAmp p l s (dilPhase c z) t = rayAmp q b s z t := by
  refine ampAlong_congr hp.conn (hp.cont_along hl hs (dilPhase_nonzero hc hz)) ?_ hs ht
  intro u hu
  dsimp only
  rw [hp.ray_scale hc hq hs hz hu, hb u hu _ ((hp.of_scale hc hq).ray_ne hs hz hu)]

lemma amp_dil (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (hc : 0 < c) :
    rayAmp p l s (dilPhase c z) t = rayAmp p l s z t :=
  hp.amp_scale hl hc.ne'
    (fun _ hu _ hy => by rw [hp.path.dil hu hy hc, Real.rpow_one, smul_eq_mul])
    (fun _ hu _ hy => by rw [hl.dil hu hy hc, Real.rpow_zero, one_smul])
    hs hz ht

lemma amp_deck (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (i : Λ n) :
    rayAmp p l s (deckPhase i z) t = rayAmp p l s z t := by
  refine (ampAlong_congr hp.conn (hp.cont_along hl hs hz) ?_ hs ht).symm
  intro u hu
  dsimp only
  rw [hp.ray_deck hs hz hu, hl.deck hu (hp.ray_ne hs hz hu)]

lemma path_amp (ht : t ∈ T) :
    HPath T k 0 (fun s z => rayAmp p l s z t) where
  cd hs _ hz := post (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
    (hp.cd_amp hl hs hz ht)
  dil hs _ hz _ hr := by rw [hp.amp_dil hl hs hz ht hr, Real.rpow_zero, one_smul]
  deck hs _ hz := hp.amp_deck hl hs hz ht

lemma path_amp_back (ht : t ∈ T) :
    HPath T k 0 (fun s z => rayAmp p l t (ray p s z t) s) where
  cd hs _ hz := post (contDiffAt_const.prodMk ((post (contDiffAt_fst.prodMk
      (contDiffAt_snd.prodMk contDiffAt_const)) (hp.cd_ray hs hz ht)).prodMk contDiffAt_fst))
    (hp.cd_amp hl ht (hp.ray_ne hs hz ht) hs)
  dil hs _ hz _ hr := by
    rw [hp.ray_dil hs hz ht hr, hp.amp_dil hl ht (hp.ray_ne hs hz ht) hs hr,
      Real.rpow_zero, one_smul]
  deck hs _ hz i := by
    rw [hp.ray_deck hs hz ht, hp.amp_deck hl ht (hp.ray_ne hs hz ht) hs]

lemma path_amp_end (hs : s ∈ T) :
    HPath T k 0 (fun t z => rayAmp p l s z t) where
  cd ht _ hz := post (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
    (hp.cd_amp hl hs hz ht)
  dil ht _ hz _ hr := by rw [hp.amp_dil hl hs hz ht hr, Real.rpow_zero, one_smul]
  deck ht _ hz := hp.amp_deck hl hs hz ht

lemma amp_advect (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (hu : u ∈ T) :
    HasDerivAt (fun v => rayAmp p l v (ray p s z v) t)
      (-(rayAmp p l u (ray p s z u) t * l u (ray p s z u))) u := by
  have d := hp.ray_advect hs hz hu
    ((hp.path_amp hl ht).diff hp.one hu (hp.ray_ne hs hz hu))
  have h := (d.cmat_mul (hp.amp_deriv hl hs hz hu)).unique
    ((hasDerivAt_const ..).congr_of_eventuallyEq
      ((hp.isOpen.eventually_mem hu).mono fun _ hv => hp.amp_amp hl hs hz hv ht))
  rw [← mul_assoc, ← add_mul] at h
  have h' := congrArg (· * rayAmp p l u (ray p s z u) s) h
  rw [zero_mul, mul_assoc, hp.amp_right hl hs hz hu, mul_one] at h'
  exact d.congr_deriv (eq_neg_of_add_eq_zero_left h')

lemma amp_dual (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    rayAmp p (fun t z => -(l t z)ᴴ) s z t = (rayAmp p l t (ray p s z t) s)ᴴ := by
  refine hp.amp_eq (hl.conjTranspose.map (-ContinuousLinearMap.id ..)) hs hz ht
    (g := fun u => (rayAmp p l u (ray p s z u) s)ᴴ) (fun u hu => ?_)
    (by rw [rayAmp_self, Matrix.conjTranspose_one])
  have d := (hp.amp_advect hl hs hz hs hu).cmat_star
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, ← neg_mul] at d
  exact d.hasDerivWithinAt

/-! ## Transport -/

section

variable {J : Type} [Fintype J] {b : ℝ → MSym n J J} {a : ℝ → MSym n I J}

omit hp hl [DecidableEq I] in
private lemma deriv_alg (U P : Matrix I I ℂ) (V Q : Matrix J J ℂ)
    (A D E : Matrix J I ℂ) :
    (V * Q * A + V * (D + E)) * U + V * A * (P * U)
      = V * (D + (E + A * P + Q * A)) * U := by
  rw [← Matrix.mul_assoc _ P, Matrix.mul_assoc V Q, Matrix.mul_assoc V A,
    ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
    add_assoc, add_comm (Q * A), add_assoc D, add_assoc D]

variable [DecidableEq J]

lemma deriv_flux (hb : HPath T k 0 b)
    (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T)
    (ha : DifferentiableAt ℝ (uncurry a) (t, ray p s z t)) :
    HasDerivAt (fun u => (rayAmp p b s z u)ᴴ * a u (ray p s z u) * rayAmp p l s z u)
      (let y := ray p s z t
       (rayAmp p b s z t)ᴴ *
         (hTime a t y + (hamApply (p t) (a t) y + a t y * l t y + (b t y)ᴴ * a t y)) *
         rayAmp p l s z t) t := by
  have d := (hp.amp_deriv hb hs hz ht).cmat_star
  rw [Matrix.conjTranspose_mul] at d
  exact ((d.cmat_mul (hp.ray_advect hs hz ht ha)).cmat_mul
    (hp.amp_deriv hl hs hz ht)).congr_deriv (deriv_alg ..)

lemma deriv_inter (hb : HPath T k 0 b)
    (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T)
    (ha : DifferentiableAt ℝ (uncurry a) (t, ray p s z t)) :
    HasDerivAt (fun u => rayAmp p b u (ray p s z u) s * a u (ray p s z u) * rayAmp p l s z u)
      (let y := ray p s z t
       rayAmp p b t y s *
         (hTime a t y + (hamApply (p t) (a t) y + a t y * l t y - b t y * a t y)) *
         rayAmp p l s z t) t := by
  have d := hp.amp_advect hb hs hz hs ht
  rw [← mul_neg] at d
  dsimp only
  rw [sub_eq_add_neg, ← Matrix.neg_mul]
  exact ((d.cmat_mul (hp.ray_advect hs hz ht ha)).cmat_mul
    (hp.amp_deriv hl hs hz ht)).congr_deriv (deriv_alg ..)

end

section

variable {a : MSym n I I}

lemma path_cong (ht : t ∈ T) (ha : HClass k m a) :
    HPath T k m (rayCong p l t a) :=
  have h := hp.path_amp hl ht
  ((h.conjTranspose.mmul (hp.path_pull ht ha)).mmul h).order (by simp)

lemma path_sim (ht : t ∈ T) (ha : HClass k m a) :
    HPath T k m (raySim p l t a) :=
  (((hp.path_amp_back hl ht).mmul (hp.path_pull ht ha)).mmul (hp.path_amp hl ht)).order (by simp)

omit hp hl in
private lemma regroup {R : Type} [Semigroup R] (V W X Y Z : R) :
    V * (W * X * Y) * Z = (V * W * X) * (Y * Z) := by
  simp only [mul_assoc]

lemma cong_ray (hs : s ∈ T) (hz : z.2 ≠ 0) (hu : u ∈ T) (ht : t ∈ T) :
    (rayAmp p l s z u)ᴴ * rayCong p l t a u (ray p s z u) * rayAmp p l s z u
      = rayCong p l t a s z := by
  dsimp only [rayCong]
  rw [regroup, ← Matrix.conjTranspose_mul, hp.amp_amp hl hs hz hu ht,
    hp.ray_ray hs hz hu ht]

lemma sim_ray (hs : s ∈ T) (hz : z.2 ≠ 0) (hu : u ∈ T) (ht : t ∈ T) :
    rayAmp p l u (ray p s z u) s * raySim p l t a u (ray p s z u) * rayAmp p l s z u
      = raySim p l t a s z := by
  have h := hp.amp_amp hl ht (hp.ray_ne hs hz ht) hu hs
  rw [hp.ray_ray hs hz ht hu] at h
  dsimp only [raySim]
  rw [regroup, hp.amp_amp hl hs hz hu ht, hp.ray_ray hs hz hu ht, h]

lemma cong_eqn (ht : t ∈ T) (ha : HClass k m a) (hs : s ∈ T) (hz : z.2 ≠ 0) :
    let v := rayCong p l t a
    hTime v s z + (hamApply (p s) (v s) z + v s z * l s z + (l s z)ᴴ * v s z) = 0 := by
  have d := hp.deriv_flux hl hl hs hz hs
    ((hp.path_cong hl ht ha).diff hp.one hs (hp.ray_ne hs hz hs))
  dsimp only at d
  rw [ray_self, rayAmp_self, Matrix.conjTranspose_one, one_mul, mul_one] at d
  exact d.unique ((hasDerivAt_const ..).congr_of_eventuallyEq
    ((hp.isOpen.eventually_mem hs).mono fun _ hu => hp.cong_ray hl hs hz hu ht))

lemma sim_eqn (ht : t ∈ T) (ha : HClass k m a) (hs : s ∈ T) (hz : z.2 ≠ 0) :
    let v := raySim p l t a
    hTime v s z + (hamApply (p s) (v s) z + v s z * l s z - l s z * v s z) = 0 := by
  have d := hp.deriv_inter hl hl hs hz hs
    ((hp.path_sim hl ht ha).diff hp.one hs (hp.ray_ne hs hz hs))
  dsimp only at d
  rw [ray_self, rayAmp_self, one_mul, mul_one] at d
  exact d.unique ((hasDerivAt_const ..).congr_of_eventuallyEq
    ((hp.isOpen.eventually_mem hs).mono fun _ hu => hp.sim_ray hl hs hz hu ht))

end

/-! ## Sobolev shifts -/

omit hp hl in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ampAlong_shift (hT : IsPreconnected T)
    {b : ℝ → Matrix I I ℂ} (hb : ContinuousOn b T)
    {f r : ℝ → ℝ} (hr : ContinuousOn r T)
    (hf : ∀ u ∈ T, HasDerivWithinAt f (r u * f u) T u)
    (hs : s ∈ T) (hn : f s ≠ 0) (ht : t ∈ T) :
    ampAlong (fun u => b u + r u • 1) s t = (f t / f s) • ampAlong b s t := by
  refine ampAlong_eq hT (hb.add (hr.smul continuousOn_const))
    (g := fun u => (f u / f s) • ampAlong b s u) ?_ hs ?_ ht
  · intro u hu
    change HasDerivWithinAt _ ((b u + r u • 1) * _) T u
    rw [add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul,
      smul_smul, ← mul_div_assoc]
    exact ((hf u hu).div_const _).smul (ampAlong_hasDerivWithinAt hT hb hs hu)
  · rw [div_self hn, ampAlong_self, one_smul]

omit hl in
lemma ray_freqRad (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (j : ℝ) :
    HasDerivAt (fun u => freqRad j (ray p s z u))
      (j * radialRate (p t) (ray p s z t) * freqRad j (ray p s z t)) t := by
  have hy := hp.ray_ne hs hz ht
  rw [← freqRad_rate, div_mul_cancel₀ _ (freqRad_pos hy j).ne']
  exact ((contDiffAt_freqRad hy j).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    t (hp.ray_deriv hs hz ht)

omit hl in
lemma amp_shift_on (hS : IsPreconnected S) (hST : S ⊆ T)
    (hc : ContinuousOn (fun u => l u (ray p s z u)) S)
    (hs : s ∈ S) (hz : z.2 ≠ 0) (ht : t ∈ S) (j : ℝ) :
    rayAmp p (fun u => sobShift j (p u) (l u)) s z t =
      (freqRad j (ray p s z t) / freqRad j z) • rayAmp p l s z t := by
  have hs' := hST hs
  have hr : ContinuousOn (fun u => j * radialRate (p u) (ray p s z u)) S := by
    refine continuousOn_const.mul fun u hu => ?_
    have hd := hp.path.radialRate.cd (hST hu) (hp.ray_ne hs' hz (hST hu))
    exact (hd.continuousAt.comp (f := fun v => (v, ray p s z v)) (continuousAt_id.prodMk
      (hp.ray_deriv hs' hz (hST hu)).continuousAt)).continuousWithinAt
  simp only [rayAmp, sobShift_eq]
  rw [ampAlong_shift hS hc hr
    (fun _ hu => (hp.ray_freqRad hs' hz (hST hu) j).hasDerivWithinAt) hs
    (freqRad_pos (hp.ray_ne hs' hz hs') j).ne' ht, ray_self]

lemma amp_shift (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) (j : ℝ) :
    rayAmp p (fun u => sobShift j (p u) (l u)) s z t =
      (freqRad j (ray p s z t) / freqRad j z) • rayAmp p l s z t :=
  hp.amp_shift_on hp.conn Subset.rfl (hp.cont_along hl hs hz) hs hz ht j

end

end Hamilton

public section

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma rayPull_self (a : PS n → E) :
    rayPull p t a t = a :=
  funext fun _ => congrArg a (ray_self ..)

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℝ → MSym n I I}

@[simp] lemma rayCong_self (a : MSym n I I) :
    rayCong p l t a t = a := by
  funext y
  simp [rayCong]

@[simp] lemma raySim_self (a : MSym n I I) :
    raySim p l t a t = a := by
  funext y
  simp [raySim]

lemma Hamilton.ray_pol (hp : Hamilton T k p)
    (σ : Bool) (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    ray (fun u y => pol σ * p u (dilPhase (pol σ) y)) s z t =
      dilPhase (pol σ) (ray p s (dilPhase (pol σ) z) t) := by
  rw [hp.ray_scale (pol_ne σ) (fun u _ y _ => congrFun (pol_comp_eq σ (p u)) y) hs hz ht,
    dilPhase_pol_pol]

lemma Hamilton.amp_pol (hp : Hamilton T k p) (hl : HPath T k 0 l)
    (σ : Bool) (hs : s ∈ T) (hz : z.2 ≠ 0) (ht : t ∈ T) :
    rayAmp (fun u y => pol σ * p u (dilPhase (pol σ) y))
      (fun u y => l u (dilPhase (pol σ) y)) s z t =
      rayAmp p l s (dilPhase (pol σ) z) t :=
  (hp.amp_scale hl (pol_ne σ) (fun u _ y _ => congrFun (pol_comp_eq σ (p u)) y)
    (fun _ _ _ _ => rfl) hs hz ht).symm

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
