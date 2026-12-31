module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan

/-!
# Smooth dependence on manifolds

Just as in the Banach theory, convergence of RHSs tested along one limiting
trajectory gives convergence of flows (and in particular smoothness of a
single flow). For these tests, use fixed charts and `modeField`. Only local
higher atlas regularity along this trajectory is needed.

We prove this for a trajectory lying in one chart and then patch it,
using that flow convergence propagates transitively.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution

set_option autoImplicit false

noncomputable section

open Extensions

open Set _root_.Filter Topology
open scoped ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {n : ℕ} {M : Mfd n} {k : ℕ∞ω} {ι : Type*} {l : Filter ι}
  {s t r : ℝ} {x : M} {I : Set ℝ}

/-! ## Gluing flow convergence -/

/-- Local convergence of flows (including domains), also assuming atlas
regularity at the initial point. -/
structure TendsFlowAt (M : Mfd n) (k : ℕ∞ω) (l : Filter ι)
    (Q : ι → Evolution M) (P : Evolution M) (s : ℝ) (x : M) (t : ℝ) : Prop where
  regular : CdAt M M k id x
  lives : P.Lives s x t
  eventually_lives : ∀ᶠ z in l ×ˢ 𝓝 (s, x, t), z.2 ∈ (Q z.1).flowSet
  tendsMCAt : TendsMCAt (line ×ᵐ M ×ᵐ line) M k l
    (fun i => (Q i).flowMap) P.flowMap (s, x, t)

variable {Q : ι → Evolution M} {P : Evolution M}

local notation "S" => line ×ᵐ M ×ᵐ line

private lemma proj₁ :
    TendsMCAt S line k l (fun _ => Prod.fst) Prod.fst (s, x, t) :=
  (tendsMCAt_id (reg_linear line)).fst'

private lemma proj₂ {m : ℕ} {N : Mfd m} {f : M → N} (h : CdAt M N k f x) :
    TendsMCAt S N k l (fun _ p => f p.2.1) (fun p => f p.2.1) (s, x, t) :=
  h.tendsMCAt.fst'.snd'

private lemma proj₃ :
    TendsMCAt S line k l (fun _ p => p.2.2) (fun p => p.2.2) (s, x, t) :=
  (tendsMCAt_id (reg_linear line)).snd'.snd'

private lemma Good.glue_flow (h : P.Good)
    (ha : P.Lives s x t) (hb : P.Lives t (P.flow s x t) r) :
    P.Lives s x r ∧ P.flow t (P.flow s x t) r = P.flow s x r :=
  ⟨h.lives_trans ha hb, h.flow_flow ha (h.lives_trans ha hb)⟩

lemma TendsFlowAt.trans (h : P.Good) (hi : ∀ᶠ i in l, (Q i).Good)
    (ha : TendsFlowAt M k l Q P s x t)
    (hb : TendsFlowAt M k l Q P t (P.flow s x t) r) :
    TendsFlowAt M k l Q P s x r := by
  let f (p : ℝ × M × ℝ) := (p.1, p.2.1, t)
  let g (P : Evolution M) (p : ℝ × M × ℝ) := (t, P.flowMap (f p), p.2.2)
  have hf : TendsMCAt S S k l (fun _ => f) f (s, x, r) :=
    proj₁.prodMk ((proj₂ ha.regular).prodMk tendsMCAt_fixed)
  have hg : TendsMCAt S S k l (fun i => g (Q i)) (g P) (s, x, r) :=
    tendsMCAt_fixed.prodMk ((hf.andThen ha.tendsMCAt).prodMk proj₃)
  have hm : ∀ᶠ z in l ×ˢ 𝓝 (s, x, r), z.2 ∈ (Q z.1).flowSet ∧
      (Q z.1).flowMap (g (Q z.1) z.2) = (Q z.1).flowMap z.2 := by
    filter_upwards [tendsto_fst.eventually hi,
      (tendsto_fst.prodMk hf.tendsto).eventually ha.eventually_lives,
      (tendsto_fst.prodMk hg.tendsto).eventually hb.eventually_lives]
      with z hi ha hb using hi.glue_flow ha hb
  refine ⟨ha.regular, h.lives_trans ha.lives hb.lives,
    hm.mono (fun _ => And.left),
    (hg.andThen hb.tendsMCAt).congr (hm.mono fun _ => And.right) ?_⟩
  filter_upwards [hf.continuousAt (h.isOpen_flowSet.mem_nhds ha.lives),
    hg.continuousAt (h.isOpen_flowSet.mem_nhds hb.lives)]
    with p ha hb using (h.glue_flow ha hb).2

lemma Good.tendsFlowAt_of_local (h : P.Good) (hi : ∀ᶠ i in l, (Q i).Good)
    {γ : ℝ → M} (hI : IsPreconnected I) (hγ : P.Sol γ I)
    (hloc : ∀ u ∈ I, ∃ J ∈ 𝓝[I] u, ∀ s ∈ I, ∀ t ∈ I, uIcc s t ⊆ J →
      TendsFlowAt M k l Q P s (γ s) t)
    (hs : s ∈ I) (ht : t ∈ I) :
    TendsFlowAt M k l Q P s (γ s) t := by
  refine hI.induction₂' (fun s t => TendsFlowAt M k l Q P s (γ s) t) ?_ ?_ hs ht
  · intro s hs
    obtain ⟨J, hJ, hloc⟩ := hloc s hs
    have hJ' : ∀ᶠ u in 𝓝 s, u ∈ I → u ∈ J := eventually_nhdsWithin_iff.mp hJ
    filter_upwards [self_mem_nhdsWithin, tendsto_smallSets_iff.mp
      (tendsto_const_nhds.uIcc continuousWithinAt_id) _ hJ'] with t ht hm
    have hsub : uIcc s t ⊆ J :=
      fun _ hu => hm hu (hI.ordConnected.uIcc_subset hs ht hu)
    exact ⟨hloc s hs t ht hsub, hloc t ht s hs (by rwa [uIcc_comm])⟩
  · intro s t _ hs ht _ ha hb
    rw [← h.eq_of_sol hI hγ hs ht] at hb
    exact TendsFlowAt.trans h hi ha hb

/-! ## Convergence on one chart -/

local notation "S₀" => line ×ᵐ flat n ×ᵐ line

private lemma toMan {f : ι → ℝ × V n × ℝ → V n} {g : ℝ × V n × ℝ → V n}
    {p : ℝ × V n × ℝ} (h : TendsCAt k l f g p) :
    TendsMCAt S₀ (flat n) k l f g p := by
  refine ⟨h.contDiffAt.continuousAt, h.tendsto, fun {a _} ha _ => ?_⟩
  rw [linChart_eq S₀, linChart_symm_eq S₀]
  let e := linChart S₀
  have he : TendsCAt k l (fun _ => ⇑e.symm) e.symm (e p) :=
    e.symm.contDiff.contDiffAt.tendsCAt
  have h' : TendsCAt k l f g (e.symm (e p)) := by rwa [e.symm_apply_apply]
  exact he.andThen h'

variable {D : Set (ℝ × M)} {D' : ι → Set (ℝ × M)}
  {v : ℝ × M → V n} {w : ι → ℝ × M → V n}
  {e : OpenPartialHomeomorph M (V n)}

private lemma domain_chart (hx : x ∈ e.source)
    (hd : ∀ᶠ z in l ×ˢ 𝓝 (t, x), z.2 ∈ D' z.1) :
    ∀ᶠ z in l ×ˢ 𝓝 (t, e x), z.2 ∈ modeDomain M (D' z.1) e := by
  have hy := e.map_source hx
  have he : Tendsto (fun p => (p.1, e.symm p.2)) (𝓝 (t, e x)) (𝓝 (t, x)) :=
    continuousAt_fst.tendsto.prodMk_nhds ((e.tendsto_symm hx).comp continuousAt_snd)
  exact (tendsto_snd.eventually (continuousAt_snd.eventually
    (e.open_target.mem_nhds hy))).and ((tendsto_id.prodMap he).eventually hd)

/-- Pointwise test in one (fixed) chart. Used along short segments. -/
structure ModeTest (M : Mfd n) (k : ℕ∞ω) (l : Filter ι)
    (w : ι → ℝ × M → V n) (v : ℝ × M → V n)
    (e : OpenPartialHomeomorph M (V n)) (t : ℝ) (x : M) : Prop where
  mem : x ∈ e.source
  cdAt : CdAt M (flat n) k e x
  symm_cdAt : CdAt (flat n) M k e.symm (e x)
  tendsCAt : TendsCAt k l (fun i => modeField M (w i) e) (modeField M v e) (t, e x)

lemma ModeTest.regular (h : ModeTest M k l w v e t x) :
    CdAt M M k id x :=
  (h.symm_cdAt.comp x h.cdAt).congr_of_eventuallyEq
    ((e.eventually_left_inverse h.mem).mono fun _ => Eq.symm)

namespace Good

variable (h : (mode M D v).Good)
include h

local notation "Pₘ" => mode M D v
local notation "Qₘ" => (fun i => mode M (D' i) (w i))

lemma tendsFlowAt_one_chart (hi : ∀ᶠ i in l, (Qₘ i).Good)
    {γ : ℝ → M} (hγ : (Pₘ).Sol γ (uIcc s t)) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (u, γ u), z.2 ∈ D' z.1)
    (he : IsChart M 1 e)
    (hv : ∀ u ∈ uIcc s t, ModeTest M k l w v e u (γ u)) :
    TendsFlowAt M k l Qₘ Pₘ s (γ s) t := by
  let P := modeChart M D v e
  let Q i := modeChart M (D' i) (w i) e
  have hp : P.Good := h.modeChart_good he
  have hq : ∀ᶠ i in l, (Q i).Good := hi.mono fun _ hi => hi.modeChart_good he
  have hγ' := mode_chart he hγ (fun _ hu => (hv _ hu).mem)
  have hl : P.Lives s (e (γ s)) t := ⟨_, hγ', rfl⟩
  have heq (u) (hu : u ∈ uIcc s t) : P.flow s (e (γ s)) u = e (γ u) :=
    hp.eq_of_sol isPreconnected_uIcc hγ' left_mem_uIcc hu
  let p := (s, γ s, t)
  let f (p : ℝ × M × ℝ) := (p.1, e p.2.1, p.2.2)
  obtain ⟨ht, hex⟩ : TendsCAt k l (fun i => (Q i).flowMap) P.flowMap (f p) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (f p), z.2 ∈ (Q z.1).flowSet) := by
    refine hp.tendsCAt_flowMap hl hq hk hk' ?_ ?_
    · intro u hu
      erw [heq u hu]
      exact domain_chart (hv _ hu).mem (hd _ hu)
    · intro u hu
      erw [heq u hu]
      exact (hv _ hu).tendsCAt
  have hs := hv s left_mem_uIcc
  have hf : TendsMCAt S S₀ k l (fun _ => f) f p :=
    proj₁.prodMk ((proj₂ hs.cdAt).prodMk proj₃)
  have hg : CdAt (flat n) M k e.symm (P.flowMap (f p)) := by
    rw [show P.flowMap (f p) = _ from heq t right_mem_uIcc]
    exact (hv _ right_mem_uIcc).symm_cdAt
  have he' : ∀ᶠ q in 𝓝 p, q.2.1 ∈ e.source :=
    continuousAt_snd.fst (e.open_source.mem_nhds hs.mem)
  have hm : ∀ᶠ z in l ×ˢ 𝓝 p, z.2 ∈ (Qₘ z.1).flowSet ∧
      (Qₘ z.1).flowMap z.2 = e.symm ((Q z.1).flowMap (f z.2)) := by
    filter_upwards [tendsto_fst.eventually hi, tendsto_snd.eventually he',
      (tendsto_fst.prodMk hf.tendsto).eventually hex]
      with z hi hx hl using hi.unchart_flow_of_mem he hx hl
  refine ⟨hs.regular, ⟨γ, hγ, rfl⟩, hm.mono (fun _ => And.left),
    ((hf.andThen (toMan ht)).post hg).congr (hm.mono fun _ hz => hz.2.symm) ?_⟩
  filter_upwards [he', hf.continuousAt (hp.isOpen_flowSet.mem_nhds hl)] with q hx hl
    using (h.unchart_flow_of_mem he hx hl).2.symm

/-! ## Many charts -/

local notation "γ" => flow Pₘ s x

theorem tendsFlowAt (hl : (Pₘ).Lives s x t)
    (hi : ∀ᶠ i in l, (Qₘ i).Good) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (u, γ u), z.2 ∈ D' z.1)
    (hv : ∀ u ∈ uIcc s t, ∃ e, IsChart M 1 e ∧
      ∀ᶠ y in 𝓝[uIcc s t] u, ModeTest M k l w v e y (γ y)) :
    TendsFlowAt M k l Qₘ Pₘ s x t := by
  rw [← (Pₘ).flow_self s x]
  refine h.tendsFlowAt_of_local hi isPreconnected_uIcc (h.sol_segment hl) ?_
    left_mem_uIcc right_mem_uIcc
  intro u hu
  obtain ⟨e, he, hv⟩ := hv u hu
  refine ⟨_, hv, ?_⟩
  intro a ha b hb hsub
  have hs := isPreconnected_uIcc.ordConnected.uIcc_subset ha hb
  exact h.tendsFlowAt_one_chart hi (h.mono (h.sol_segment hl) hs) hk hk'
    (fun y hy => hd y (hs hy)) he (fun _ hy => hsub hy)

/-- Local convergence of flows, tested on the RHS in preferred charts
along one trajectory. A preferred chart is fixed for each test; the
possibly discontinuous preferred *frames* need not vary continuously. -/
theorem tendsMCAt_flowMap (hl : (Pₘ).Lives s x t)
    (hi : ∀ᶠ i in l, (Qₘ i).Good) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (u, γ u), z.2 ∈ D' z.1)
    (hv : ∀ u ∈ uIcc s t, ∀ y : M, γ u ∈ (M.chart y).source →
      TendsCAt k l (fun i => modeField M (w i) (M.chart y))
        (modeField M v (M.chart y)) (u, M.chart y (γ u)))
    (hr : ∀ u ∈ uIcc s t, CdAt M M k id (γ u)) :
    TendsMCAt S M k l (fun i => (Qₘ i).flowMap) (Pₘ).flowMap (s, x, t) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (s, x, t), z.2 ∈ (Qₘ z.1).flowSet) := by
  suffices h : TendsFlowAt M k l Qₘ Pₘ s x t from ⟨h.tendsMCAt, h.eventually_lives⟩
  refine h.tendsFlowAt hl hi hk hk' hd ?_
  intro u hu
  exact ⟨_, M.isChart (γ u), by
    filter_upwards [self_mem_nhdsWithin, h.continuousOn (h.sol_segment hl) u hu
      ((M.chart _).open_source.mem_nhds (M.mem (γ u)))] with y hy hm
    exact ⟨hm, cdAt_chart (hr _ hy) hm, cdAt_chart_symm (hr _ hy) hm, hv _ hy _ hm⟩⟩

theorem cdAt_flowMap (hl : (Pₘ).Lives s x t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hv : ∀ u ∈ uIcc s t, ∀ y : M, γ u ∈ (M.chart y).source →
      ContDiffAt ℝ k (modeField M v (M.chart y)) (u, M.chart y (γ u)))
    (hr : ∀ u ∈ uIcc s t, CdAt M M k id (γ u)) :
    CdAt S M k (Pₘ).flowMap (s, x, t) :=
  (h.tendsMCAt_flowMap (l := (⊥ : Filter Unit)) (D' := fun _ => D) (w := fun _ => v)
    hl (by simp) hk hk' (by simp) (fun u hu y hy => (hv u hu y hy).tendsCAt)
    hr).1.cdAt

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution
