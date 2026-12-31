module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SmoothPropagation.PropagateSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Proofs for the Einstein evolution API

We use general wave results and the identities of the Einstein reduction, following
the arguments of Ha2.1, Al2.1, etc.; see `Ein.API`. For application of the open-state
wave solver we allow nonsymmetric matrices (with metric given by the symmetric part),
then use homogeneous propagation of zero skew part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions
open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "Y" => V 4
local notation "M" => Mat 4 4

-- Reuse the API field statements without duplication.

abbrev FieldType {A B : Prop} (_ : A → B) : Prop := B

local notation "Par" => ℝ × Settings × (Fin 4 → Settings)

@[expose] public section

lemma c2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {I : Set ℝ} {u : Y → E} {r : ℝ}
    (h : HFull m I u r) (hm : 8 ≤ m) (hI : IsOpen I) :
    ContDiffOn ℝ 2 u (slab I) := by
  have ho := isOpen_slab hI
  refine contDiffOn_succ_of_pd (n := 1) ho (by decide)
    (fun _ hx => (h.diffAt (by omega) hx).differentiableWithinAt) (fun i => ?_)
  have h' := h.pd hI (by omega) i
  refine contDiffOn_succ_of_pd (n := 0) ho (by decide)
    (fun _ hx => (h'.diffAt (by omega) hx).differentiableWithinAt) (fun j => ?_)
  exact contDiffOn_zero.mpr (h'.pd hI (by omega) j).continuousOn

/-! ## Propagating symmetry -/

def sk : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - symmMat

lemma sk_zero {m : M} : sk m = 0 ↔ m.IsSymm := by
  refine sub_eq_zero.trans ⟨fun h => ?_, fun h => (symmMat_of_isSymm h).symm⟩
  rw [show m = symmMat m from h]
  exact isSymm_symmMat _

lemma symmetry [FinitePropagation]
    {u : Y → M} {K : Set Y} {τ : ℝ}
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x)
    (hs : ∀ x ∈ K, Sliced (symmMat (u x)))
    (hbox : ∀ x ∈ K, (wavePrincipal (symmMat (u x))⁻¹ u x).IsSymm)
    (hdep : Depends (fun x => symmMat (u x)) K {x | x 0 = τ})
    (hb : ∀ x ∈ K, x 0 = τ →
      sk (u x) = 0 ∧ grad (fun y => sk (u y)) x = 0) :
    ∀ x ∈ K, Sliced (u x) := by
  have hv : ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => sk (u y)) x :=
    fun x hx => sk.contDiff.contDiffAt.fun_comp x (hu x hx)
  intro x hx
  have : sk (u x) = 0 := by
    refine (hdep.zero (fun y hy => symmMat.contDiff.contDiffAt.fun_comp y
      ((hu y hy).of_le (by decide))) hs hv (c := fun _ => 0) continuousOn_const ?_ ?_ x hx).1
    · intro y hy
      rw [wavePrincipal_clm _ sk (hu y hy), sk_zero.mpr (hbox y hy), norm_zero, zero_mul]
    · exact fun y hy => hb y hy.1 hy.2
  rw [← symmMat_of_isSymm (sk_zero.mp this)]
  exact hs x hx

/-! ## The open-state Einstein wave system

The parameters are the value and gradient of the settings, and Λ.
-/

def par (Λ : ℝ) (S : Y → Settings) (x : Y) : Par := (Λ, S x, grad S x)

lemma cdPar (Λ : ℝ) {S : Y → Settings} {x : Y} {n : ℕ∞ω} (h : ContDiffAt ℝ (n + 1) S x) :
    ContDiffAt ℝ n (par Λ S) x :=
  contDiffAt_const.prodMk ((h.of_le le_self_add).prodMk (h.grad le_rfl))

lemma tendsPar {ι : Type} {l : Filter ι} {S : ι → Y → Settings} {S₀ : Y → Settings}
    {x : Y} {n : ℕ∞ω} {Λ : ι → ℝ} {Λ₀ : ℝ} (hΛ : Tendsto Λ l (𝓝 Λ₀))
    (h : TendsCAt (n + 1) l S S₀ x) :
    TendsCAt n l (fun i => par (Λ i) (S i)) (par Λ₀ S₀) x :=
  (tendsCAt_const hΛ).prodMk <| (h.of_le le_self_add).prodMk
    (TendsCAt.pi fun _ => (h.fderiv_right le_rfl).clm_apply
      (tendsCAt_const tendsto_const_nhds))

lemma perPar {Λ : ℝ} {I : Set ℝ} (hI : IsOpen I) {S : Y → Settings} (h : PerOn I S) :
    PerOn I (par Λ S) :=
  (PerOn.const Λ).prodMk <| h.prodMk (PerOn.pi fun j => h.pd hI j)

lemma fullPar {Λ : ℝ} {m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {S : Y → Settings} {r : ℝ} (h : HFull (m + 1) I S r) (hm : 6 ≤ m) :
    HFull m I (par Λ S) (max ‖Λ‖ r) :=
  (HMixed.const ..).prodMk <| (h.lower (Nat.le_succ m)).prodMk_same (h.grad hI (by omega))

def W : Wave Par M where
  dom := {z | Sliced (symmMat z.2)}
  g z := symmMat z.2
  F z := PΛ z.1.1.1 z.1.1.2.1 z.1.1.2.2 (symmMat z.1.2) z.2
  open_dom := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have h : Continuous (fun z : Par × M => symmMat z.2) :=
      symmMat.continuous.comp continuous_snd
    filter_upwards [(isOpen_sliced.preimage h).mem_nhds (fun _ => hz)] using
      fun y hy => hy (isSymm_symmMat y.2)
  smooth_g := by
    intro z _
    apply ContDiffAt.contDiffWithinAt
    exact symmMat.contDiff.contDiffAt.fun_comp z contDiffAt_id.snd
  smooth_F := by
    intro z hz
    have hs : Sliced _ := hz.1
    apply ContDiffAt.contDiffWithinAt
    apply PΛ_cd_var
    · exact contDiffAt_id.fst.fst.fst
    · exact contDiffAt_id.fst.fst.snd.fst
    · exact contDiffAt_id.fst.fst.snd.snd
    · exact symmMat.contDiff.contDiffAt.fun_comp z contDiffAt_id.fst.snd
    · exact contDiffAt_id.snd
    · exact hs.det_ne
  sliced _ hz := hz

section
variable {Λ : ℝ} {S : Y → Settings} {g u : Y → M} {x : Y}

lemma dom {p : Par} {m : M} (hs : Sliced m) : (p, m) ∈ W.dom := by
  change Sliced (symmMat m)
  rwa [symmMat_of_isSymm hs.isSymm]

lemma metric (hs : Sliced (g x)) : g x = W.metric (par Λ S) g x :=
  (symmMat_of_isSymm hs.isSymm).symm

lemma resid (hs : (g x).IsSymm) : W.resid (par Λ S) g x = FΛ Λ S g x := by
  rw [FΛ_wave]
  unfold Wave.resid Wave.metric W par
  dsimp only
  rw [symmMat_of_isSymm hs]

lemma box_symm (h : (W.resid (par Λ S) g x).IsSymm) :
    (wavePrincipal (symmMat (g x))⁻¹ g x).IsSymm := by
  unfold Wave.resid at h
  have hh : (W.F ((par Λ S x, g x), grad g x)).IsSymm := PΛ_symm ..
  have hs := h.add hh
  rw [sub_add_cancel] at hs
  exact hs

lemma slab_symmetry [FinitePropagation] {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hu : ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 2 u x)
    (hdom : ∀ x ∈ slab (Ioo a b), (par Λ S x, u x) ∈ W.dom)
    (hp : PerOn (Ioo a b) u)
    (hr : ∀ x ∈ slab (Ioo a b), (W.resid (par Λ S) u x).IsSymm)
    (hd : ∀ z, (slice u τ z).IsSymm)
    (he : ∀ z, (slice (pd 0 u) τ z).IsSymm) :
    ∀ x ∈ slab (Ioo a b), Sliced (u x) := by
  refine symmetry hu hdom (fun x hx => box_symm (hr x hx))
    (Depends.slab ordConnected_Ioo hτ ?_ hdom (hp.comp symmMat)) ?_
  · exact fun x hx =>
      (symmMat.continuous.continuousAt.comp (hu x hx).continuousAt).continuousWithinAt
  · rintro x hx rfl
    have hd' := (hu x hx).differentiableAt (by decide)
    have hg := congrFun (grad_clm sk hd') 0
    have hz : sk (pd 0 u x) = 0 :=
      sk_zero.mpr (by simpa only [slice_sp] using he (sp x))
    have H := eq_jet_of_slice (sk.differentiableAt.comp x hd')
      (differentiableAt_const (0 : M)) (Eventually.of_forall (fun z => sk_zero.mpr (hd z)))
      (hg.trans (hz.trans (congrFun (grad_const (0 : M) x) 0).symm))
    rw [grad_const] at H
    exact H

end

end

/-! ## Uniqueness -/

section
variable [FinitePropagation]

lemma unique : FieldType @Evolution.unique := by
  intro Λ S g g' K B hS hg hg' hs hs' hF hdep hb
  refine W.unique (p := par Λ S)
    (hdep.congr (fun _ hx => metric (hs _ hx)))
    (fun x hx => cdPar Λ (hS x hx)) hg hg'
    (fun x hx => dom (hs x hx)) (fun x hx => dom (hs' x hx)) ?_ hb
  intro x hx
  rw [resid (hs x hx).isSymm, resid (hs' x hx).isSymm, hF hx]

lemma unique_slab : FieldType @Evolution.unique_slab := by
  intro Λ S g g' I τ hI hτ hS hg hg' hs hs' hF hper hd he
  have hc : ContinuousOn g (slab I) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  intro x hx
  refine (unique Λ hS hg hg' hs hs' hF (Depends.slab hI hτ hc hs hper) ?_ x hx).1
  rintro y ⟨hy, (rfl : y 0 = τ)⟩
  refine eq_jet_of_slice ((hg y hy).differentiableAt (by decide))
    ((hg' y hy).differentiableAt (by decide)) (EventuallyEq.of_eq hd) ?_
  simpa only [slice_sp] using congrFun he (sp y)

lemma unique_germ : FieldType @Evolution.unique_germ := by
  intro Λ S g g' τ x hS hg hg' hs hs' hF hd he
  refine W.local_unique (cdPar Λ hS) hg hg'
    (dom hs.self_of_nhds) (dom hs'.self_of_nhds) ?_ ?_ ?_
  · filter_upwards [hs, hs', hF] with y hy hy' heq
    rw [resid hy.isSymm, resid hy'.isSymm, heq]
  · simpa using hd
  · simpa using he

end

/-! ## Gauge constraint propagation -/

section
variable [FinitePropagation] [Reduction]

lemma vanish : FieldType @Evolution.vanish := by
  intro Λ S g K B hS hg hs hF hdep hb
  have hm (x : Y) (hx : x ∈ K) : Coord.IsMetricAt 3 g x :=
    ⟨hg x hx, (hs x hx).mono (fun _ h => h.isSymm), (hs x hx).self_of_nhds.det_ne⟩
  have hz : ∀ x ∈ K, C S g x = 0 ∧ grad (C S g) x = 0 := by
    have hc : ContinuousOn (fun x => ‖Q (S x) (grad S x) (g x) (grad g x)‖) K := by
      intro x hx
      exact (Q_cd (k := 1) ((hS x hx).of_le (by decide)) ((hS x hx).grad le_rfl)
        ((hg x hx).of_le (by decide)) ((hg x hx).grad (by decide))
        (hm x hx).det_ne).continuousAt.norm.continuousWithinAt
    refine hdep.zero (fun x hx => (hg x hx).of_le (by decide))
      (fun x hx => (hs x hx).self_of_nhds)
      (fun x hx => C_regular (hS x hx) (hg x hx) (hm x hx).det_ne) hc ?_ hb
    intro x hx
    rw [box_CΛ Λ (hS x hx) (hm x hx), grad_congr (v := fun _ => 0) (hF x hx),
      grad_const, (hF x hx).eq_of_nhds]
    refine (ContinuousLinearMap.le_opNorm ..).trans ?_
    change _ * ‖(_, (0 : M × (Fin 4 → M)))‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  intro x hx
  obtain ⟨hz₀, hz₁⟩ := hz x hx
  refine ⟨hz₀, hz₁, sub_eq_zero.mp ?_⟩
  rw [ricci_sub_eq Λ ((hS x hx).of_le (by decide)) ((hm x hx).of_le (by decide)),
    hz₀, hz₁, (hF x hx).eq_of_nhds, Pi.zero_apply, ricExpr, symGrad_linear.map_zero,
    feed_zero, sub_zero, smul_zero, sub_zero]

lemma vanish_nhds : FieldType @Evolution.vanish_nhds := by
  intro Λ S g K B hK hB hS hg hs hF hpast hb
  let U := {x | ContDiffAt ℝ 2 S x ∧ ContDiffAt ℝ 3 g x ∧
    (∀ᶠ y in 𝓝 x, Sliced (g y)) ∧ FΛ Λ S g =ᶠ[𝓝 x] 0}
  have hU (x : Y) (hx : x ∈ K) : U ∈ 𝓝 x :=
    ((hS x hx).eventually (by decide)).and
      (((hg x hx).eventually (by decide)).and
        ((hs x hx).eventually_nhds.and (hF x hx).eventually_nhds))
  have hd : Depends g K B := Depends.forward hK (fun x hx => or_iff_not_imp_right.mpr (hpast x hx))
  obtain ⟨L, hn, hL, hd'⟩ := hd.nhds hB (fun x hx => (hg x hx).of_le (by decide))
    (fun x hx => (hs x hx).self_of_nhds) hU (V' := {x | C S g =ᶠ[𝓝 x] 0})
    (fun x hx => (hb x hx).eventually_nhds)
  intro x hx
  filter_upwards [hn x hx] with y hy
  obtain ⟨hz, -, hr⟩ := vanish Λ (fun _ h => (hL h).1) (fun _ h => (hL h).2.1)
    (fun _ h => (hL h).2.2.1) (fun _ h => (hL h).2.2.2) hd' (by
      rintro z ⟨-, h : C S g =ᶠ[𝓝 z] 0⟩
      exact ⟨h.eq_of_nhds, (grad_congr h).trans (grad_const _ _)⟩) y hy
  exact ⟨hz, hr⟩

end

/-! ## Smooth persistence -/

lemma smooth_upgrade [SmoothPropagation] : FieldType @Evolution.smooth_upgrade := by
  intro Λ S g K B hK hB hS hg hs hF hpast hb
  refine SmoothPropagation.smooth W K B hK hB (par Λ S) g hg
    (fun x hx => (hS x hx).mono fun _ h => cdPar Λ h)
    (fun x hx => dom (hs x hx).self_of_nhds) ?_ ?_ hb
  · intro x hx
    have he : W.resid (par Λ S) g =ᶠ[𝓝 x] 0 := by
      filter_upwards [hs x hx, hF x hx] with y hy he
      exact (resid hy.isSymm).trans he
    exact he.eventually_nhds.mono fun _ he => contDiffAt_const.congr_of_eventuallyEq he
  · exact fun x hx h => (hpast x hx h).congr (metric (hs x hx).self_of_nhds)

/-! ## Germ existence -/

section
variable [FinitePropagation] [WaveSmoothAPI]

lemma solve_local : FieldType @Evolution.solve_local := by
  intro Λ n hn hn' S g x hS hg hsym hs
  obtain ⟨v, hv⟩ := W.solve_local hn hn' (hS.mono fun _ h => cdPar Λ h) hg
    (dom hs) univ_mem
  let u := v (x 0)
  refine ⟨u, ?_⟩
  have h₂ : 2 ≤ n := le_trans (by decide) hn
  let U := {y | ContDiffAt ℝ n u y ∧ Sliced (symmMat (u y)) ∧
    W.resid (par Λ S) u y = 0 ∧
    (y 0 = x 0 → u y = g y ∧ grad u y = grad g y)}
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := by
    filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually hv] with y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.2⟩
  have hb : ∀ᶠ y in 𝓝 x, y 0 = x 0 →
      sk (u y) = 0 ∧ grad (fun z => sk (u z)) y = 0 := by
    filter_upwards [hU, hg, hsym.eventually_nhds] with y hy hg' hs'
    intro h
    obtain ⟨h₀, h₁⟩ := hy.2.2.2 h
    have hd : ContDiffAt ℝ 2 g y := hg'.of_le (h₂.trans le_self_add)
    have hz : (fun z => sk (g z)) =ᶠ[𝓝 y] 0 := hs'.mono fun _ => sk_zero.mpr
    rw [h₀, grad_clm sk ((hy.1.of_le h₂).differentiableAt (by decide)), h₁,
      ← grad_clm sk (hd.differentiableAt (by decide))]
    exact ⟨hz.eq_of_nhds, (grad_congr hz).trans (grad_const _ _)⟩
  have hc : ContinuousAt (fun z => symmMat (u z)) x :=
    symmMat.continuous.continuousAt.comp hU.self_of_nhds.1.continuousAt
  obtain ⟨K, hnK, hK, hd⟩ := Depends.germ hc hU.self_of_nhds.2.1 (hU.and hb)
  have hs := symmetry (fun y hy => (hK hy).1.1.of_le h₂) (fun _ h => (hK h).1.2.1)
    (fun _ h => box_symm (Λ := Λ) (S := S) (by rw [(hK h).1.2.2.1]; exact Matrix.isSymm_zero)) hd
    (fun _ h => (hK h).2)
  filter_upwards [hnK, hU] with y hy hu
  exact ⟨hu.1, hs y hy, (resid (hs y hy).isSymm).symm.trans hu.2.2.1, hu.2.2.2⟩

/-! ## Smooth tracking -/

/-- Also allowing variation of the cosmological constant. -/
public theorem solve_tends {ι : Type} {l : Filter ι}
    {Λ : ι → ℝ} {Λ₀ : ℝ} (hΛ : Tendsto Λ l (𝓝 Λ₀))
    {n m : ℕ∞ω} (hn : 10 ≤ n) (hn' : n ≤ ∞) (hm : m = ∞ ∨ m = n)
    {I : Set ℝ} (hI : IsOpen I)
    {a b τ : ℝ} (hsub : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
    {S : ι → V 4 → Settings} {g r : ι → V 4 → Mat 4 4}
    {S₀ : V 4 → Settings} {g₀ : V 4 → Mat 4 4}
    (hS : TendsCOn (n + 10 + 1) l S S₀ (slab I))
    (hg : TendsCOn (n + 10) l g g₀ (slab I))
    (hs : ∀ x ∈ slab I, Sliced (g₀ x))
    {d e : ι → V 3 → Mat 4 4} {t : ι → ℝ} {bt : ℝ}
    (ht : ∀ᶠ i in l, t i ≠ 0 ∧ |t i| ≤ bt)
    (hd : TendsCOn (n + 10) l (fun i => (t i)⁻¹ • (d i - slice (g i) τ)) 0 univ)
    (he : TendsCOn (n + 10) l (fun i => (t i)⁻¹ • (e i - slice (pd 0 (g i)) τ)) 0 univ)
    (hr : TendsCOn (n + 10) l (fun i => (t i)⁻¹ • (r i - FΛ (Λ i) (S i) (g i))) 0 (slab I))
    (hS' : ∀ᶠ i in l, PerOn I (S i) ∧ ContDiffOn ℝ (m + 1) (S i) (slab I))
    (hg' : ∀ᶠ i in l, PerOn I (g i) ∧ ∀ x ∈ slab I, (g i x).IsSymm)
    (hd' : ∀ᶠ i in l, IsPeriodic (d i) ∧ ContDiff ℝ m (d i) ∧ ∀ x, (d i x).IsSymm)
    (he' : ∀ᶠ i in l, IsPeriodic (e i) ∧ ContDiff ℝ m (e i) ∧ ∀ x, (e i x).IsSymm)
    (hr' : ∀ᶠ i in l, PerOn I (r i) ∧ ContDiffOn ℝ m (r i) (slab I) ∧
      ∀ x ∈ slab I, (r i x).IsSymm) :
    ∃ u : ι → V 4 → Mat 4 4,
      TendsCOn n l (fun i => (t i)⁻¹ • (u i - g i)) 0 (slab (Ioo a b)) ∧
      ∀ᶠ i in l, PerOn (Ioo a b) (u i) ∧ ContDiffOn ℝ m (u i) (slab (Ioo a b)) ∧
        (∀ x ∈ slab (Ioo a b), Sliced (u i x)) ∧
        EqOn (FΛ (Λ i) (S i) (u i)) (r i) (slab (Ioo a b)) ∧
        slice (u i) τ = d i ∧ slice (pd 0 (u i)) τ = e i := by
  have hp : TendsCOn (n + 10) l (fun i => par (Λ i) (S i)) (par Λ₀ S₀) (slab I) :=
    fun _ hx => tendsPar hΛ (hS _ hx)
  have hres : TendsCOn (n + 10) l
      (fun i => (t i)⁻¹ • (r i - W.resid (par (Λ i) (S i)) (g i))) 0 (slab I) := by
    intro x hx
    refine (hr x hx).congr ?_ (EventuallyEq.refl _ _)
    filter_upwards [tendsto_fst.eventually hg',
      tendsto_snd.eventually ((isOpen_slab hI).eventually_mem hx)] with z hz hz'
    rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, resid (hz.2 _ hz')]
  obtain ⟨u, hu, hu'⟩ := WaveSmoothAPI.solve W hn hn' hm hI hsub hτ hp hg
    (fun x hx => dom (hs x hx)) ht hd he hres (by
      filter_upwards [hS', hg', hd', he', hr'] with i hi hg'' hd'' he'' hr''
      refine ⟨perPar hI hi.1, hg''.1, hr''.1, hd''.1, he''.1, ?_, hr''.2.1, hd''.2.1, he''.2.1⟩
      exact fun x hx =>
        (cdPar (Λ i) (hi.2.contDiffAt ((isOpen_slab hI).mem_nhds hx))).contDiffWithinAt)
  refine ⟨u, hu, ?_⟩
  have hm₂ : 2 ≤ m := hm.elim (fun h => h.symm ▸ (by decide : (2 : ℕ∞ω) ≤ ∞))
    (fun h => h.symm ▸ le_trans (by decide) hn)
  filter_upwards [hu', hd', he', hr'] with i hi hd'' he'' hr''
  rcases hi with ⟨hp', hc, hdom, heq₀, heq₁, heqr⟩
  have hsu := slab_symmetry hτ
    (fun _ hx => (hc.of_le hm₂).contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx))
    hdom hp' (fun x hx => by
      rw [heqr hx]
      exact hr''.2.2 x (hsub (Ioo_subset_Icc_self hx)))
    (heq₀.symm ▸ hd''.2.2) (heq₁.symm ▸ he''.2.2)
  refine ⟨hp', hc, hsu, fun x hx => ?_, heq₀, heq₁⟩
  exact (resid (hsu x hx).isSymm).symm.trans (heqr hx)

lemma solve_smooth : FieldType @Evolution.solve_smooth := by
  intro Λ n m hn hn' hm ι l I hI
  exact solve_tends tendsto_const_nhds hn hn' hm hI

end

/-! ## Sobolev tracking -/

-- Bundle data and error radius in the convergence argument.

lemma uniform {E : Type} {P R : E → ℝ → Prop} {S : E → Prop} {Q : ℝ → ℝ → E → E → Prop}
    (hp : ∀ d r, P d r → 0 ≤ r)
    (h : ∀ {ι : Type} {l : Filter ι} {r : ι → ℝ} {d e : ι → E},
      Tendsto r l (𝓝 0) → (∀ᶠ i in l, P (d i) (r i)) → (∀ᶠ i in l, R (e i) (r i)) →
      (∀ᶠ i in l, S (d i)) → (∀ᶠ i in l, S (e i)) →
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in l, Q L (r i) (d i) (e i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ {r}, r ≤ δ → ∀ {d e}, P d r → R e r → S d → S e → Q L r d e := by
  obtain ⟨δ, hδ, L, hL, h'⟩ := from_tendsto (fun i : ℝ × E × E => i.1)
    (fun (r, d, e) => P d r ∧ R e r ∧ S d ∧ S e)
    (fun L : ℝ => 0 < L) (fun (r, d, e) L => Q L r d e)
    (fun _ ht he => h ht (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2.1)
      (he.mono fun _ hi => hi.2.2.1) (he.mono fun _ hi => hi.2.2.2))
  refine ⟨δ, hδ, L, hL, fun {r} hr {d e} hd he hsd hse =>
    h' (r, d, e) ⟨hd, he, hsd, hse⟩ ?_⟩
  exact (abs_of_nonneg (hp d r hd)).trans_le hr

section
variable [FinitePropagation] [WaveAPI]

lemma solve_data : FieldType @Evolution.solve_data := by
  intro Λ m hm a b τ hτ S g bS bg K hS hg hK hs hrange
  apply uniform
  · exact fun _ _ hd => hd.nonneg
  intro ι l r d e ht hd he hsd hse
  have hp : Good (HFull (m + 1) (Ioo a b)) l (fun _ => par Λ S) :=
    OK.of_bound (Eventually.of_forall fun _ => fullPar isOpen_Ioo hS (by omega))
  obtain ⟨J, hJ, hj⟩ := OK.m_compact hp (by omega)
  obtain ⟨u, ⟨L, hL, hfull⟩, hu⟩ := WaveAPI.solve W hm hτ
    (d := d) (e := e) (v := fun _ => g) (r := fun _ => W.resid (par Λ S) g)
    (hJ.prod hK) (fun _ hz => dom (hs _ hz.2)) hp
    (OK.of_bound (Eventually.of_forall (fun _ => hg)))
    (hj.mono fun _ hj' _ hx => ⟨hj' hx, hrange hx⟩) ht
    (OK.of_eventually hd) (OK.of_eventually he) (by
      simp only [sub_self]
      exact OK.zero (hd.mono fun _ hi => hi.nonneg))
  refine ⟨L, hL, ?_⟩
  filter_upwards [hfull, hu, hsd, hse] with i hfull' hu' hsd' hse'
  rcases hu' with ⟨hdom, heq₀, heq₁, heqr⟩
  have hf := hfull'.add (hg.lower (Nat.le_succ _))
  rw [sub_add_cancel] at hf
  have ho : IsOpen (slab (Ioo a b)) := isOpen_slab isOpen_Ioo
  have hg' : ∀ x ∈ slab (Ioo a b), (g x).IsSymm :=
    fun _ hx => (hs _ (hrange hx)).isSymm
  have hs' := slab_symmetry hτ
    (fun _ hx => (c2 hf (by omega) isOpen_Ioo).contDiffAt (ho.mem_nhds hx)) hdom hf.perOn
    (fun x hx => by
      rw [heqr hx, resid (hg' x hx)]
      exact FΛ_symm Λ S ((ho.eventually_mem hx).mono hg'))
    (heq₀.symm ▸ hsd') (heq₁.symm ▸ hse')
  refine ⟨u i, hfull', hs', fun x hx => ?_, heq₀, heq₁⟩
  rw [← resid (hs' x hx).isSymm, ← resid (hg' x hx), heqr hx]

end

public theorem mkEvolution
    [FinitePropagation] [Reduction] [SmoothPropagation] [WaveAPI] [WaveSmoothAPI] :
    Evolution :=
  ⟨unique, unique_slab, unique_germ, vanish, vanish_nhds, smooth_upgrade,
    solve_data, solve_smooth, solve_local⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Ein.mkEvolution

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
