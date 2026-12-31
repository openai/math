module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs

/-!
# Evolutions: local to global

* `Evolution.Local.good` builds Good from local conditions including unique
  solutions with continuous dependence near triples `(s, x, s)`.
* Continuation criteria for a Good evolution.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution

set_option autoImplicit false

noncomputable section

open Topology Filter Set

variable {X : Type*}
variable {P : Evolution X} {s t u : ℝ} {x : X} {γ δ : ℝ → X} {I : Set ℝ}

/-! ## Auxiliary topology -/

lemma induction_clopen [TopologicalSpace X] {A : Set X} (hA : IsPreconnected A) (hx : x ∈ A)
    (p : X → Prop) (hp : p x)
    (ho : ∀ y ∈ A, p y → ∀ᶠ z in 𝓝[A] y, p z)
    (hc : ∀ y ∈ A, (∃ᶠ z in 𝓝[A] y, p z) → p y) :
    ∀ y ∈ A, p y := by
  intro y hy
  refine (hA.induction₂ (fun x y => p x ↔ p y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp hp
  intro y hy
  by_cases e : p y
  · exact (ho y hy e).mono fun _ => iff_of_true e
  · exact (not_frequently.mp (mt (hc y hy) e)).mono fun _ => iff_of_false e

/-- A general bootstrap principle for use *on* the life interval (before applying
a continuation criterion). For example, take `p t` to say that a continuous quantity
is nonnegative. If this holds initially and you can prove strict positivity at the
end of any interval on which this holds, `ho` follows by continuity; `hc` says
`p` is preserved in a limit of endpoints, again by continuity. -/
lemma bootstrap (hI : IsPreconnected I) (hs : s ∈ I) (p : ℝ → Prop) (hp : p s)
    (ho : ∀ t ∈ I, (∀ u ∈ uIcc s t, p u) → ∀ᶠ v in 𝓝[I] t, p v)
    (hc : ∀ t ∈ I, (∃ᶠ v in 𝓝[I] t, ∀ u ∈ uIcc s v, p u) → p t) :
    ∀ t ∈ I, p t := by
  let q (t : ℝ) := ∀ u ∈ uIcc s t, p u
  have qs : q s := by simpa [q] using hp
  refine fun t ht => induction_clopen hI hs q qs ?_ ?_ t ht t right_mem_uIcc
  · intro t ht qt
    have H : ∀ᶠ v in 𝓝[I] t, uIcc t v ⊆ {u | u ∈ I → p u} :=
      tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc continuousWithinAt_id) _
        (eventually_nhdsWithin_iff.mp (ho t ht qt))
    filter_upwards [self_mem_nhdsWithin, H] with v hv hv'
    intro u hu
    rcases uIcc_subset_uIcc_union_uIcc (b := t) hu with hu' | hu'
    · exact qt u hu'
    · exact hv' hu' (hI.ordConnected.uIcc_subset hs hv hu)
  · let A := {v | q v ∧ v ∈ I}
    have hA : IsPreconnected A := by
      refine (ordConnected_of_uIcc_subset_left (x := s) ?_).isPreconnected
      intro v hv u hu
      exact ⟨fun w hw => hv.1 w (uIcc_subset_uIcc_left hu hw),
        hI.ordConnected.uIcc_subset hs hv.2 hu⟩
    intro t ht hf u hu
    have hs' : s ∈ closure A := subset_closure ⟨qs, hs⟩
    have ht' : t ∈ closure A :=
      mem_closure_iff_frequently.mpr (frequently_nhdsWithin_iff.mp hf)
    have hu' := hA.closure.ordConnected.uIcc_subset hs' ht' hu
    exact hc u (hI.ordConnected.uIcc_subset hs ht hu)
      (frequently_nhdsWithin_iff.mpr (mem_closure_iff_frequently.mp hu'))

/-- Convenience tube lemma for the moving interval. -/
lemma eventually_uIcc {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {p : ι → ℝ → Prop}
    (hf : Tendsto f l (𝓝 s)) (hg : Tendsto g l (𝓝 t))
    (hp : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 u, p z.1 z.2) :
    ∀ᶠ i in l, ∀ u ∈ uIcc (f i) (g i), p i u := by
  obtain ⟨U, hU, A, hA, he⟩ :=
    mem_prod_iff.mp (isCompact_uIcc.mem_prod_nhdsSet_of_forall hp)
  filter_upwards [hU,
    tendsto_smallSets_iff.mp (hf.uIcc tendsto_const_nhds) _
      (nhds_le_nhdsSet left_mem_uIcc hA),
    tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc hg) _
      (nhds_le_nhdsSet right_mem_uIcc hA)] with i hi h₁ h₂
  intro u hu
  have h : uIcc (f i) (g i) ⊆ A :=
    uIcc_subset_uIcc_union_uIcc.trans (union_subset h₁
      (uIcc_subset_uIcc_union_uIcc.trans (union_subset (subset_of_mem_nhdsSet hA) h₂)))
  exact @he (i, u) ⟨hi, h hu⟩

/-! ## Gluing -/

structure Sheaf (P : Evolution X) : Prop where
  mono {γ : ℝ → X} {I J : Set ℝ} : P.Sol γ I → J ⊆ I → P.Sol γ J
  congr {γ δ : ℝ → X} {I : Set ℝ} : P.Sol γ I → EqOn δ γ I → P.Sol δ I
  union {γ : ℝ → X} {I J : Set ℝ} :
    IsClosed I → IsClosed J → P.Sol γ I → P.Sol γ J → P.Sol γ (I ∪ J)
  locality {γ : ℝ → X} {I : Set ℝ} : (∀ s ∈ I, ∃ J ∈ 𝓝[I] s, P.Sol γ J) → P.Sol γ I

/-- Sheaf-like solution predicate with uniqueness; gives gluing. -/
structure Gluing (P : Evolution X) : Prop extends Sheaf P where
  unique {γ δ : ℝ → X} {I : Set ℝ} {s : ℝ} :
    IsPreconnected I → P.Sol γ I → P.Sol δ I → s ∈ I → γ s = δ s → EqOn γ δ I

namespace Gluing

variable (h : P.Gluing)
include h

lemma follows (hγ : P.Sol γ (uIcc s t)) (he : γ s = x) :
    P.Lives s x t ∧ P.flow s x t = γ t := by
  have hl : P.Lives s x t := ⟨γ, hγ, he⟩
  obtain ⟨δ, hδ, he', rfl'⟩ := hl.exists_sol
  exact ⟨hl, rfl'.symm.trans (h.unique isPreconnected_uIcc hδ hγ
    left_mem_uIcc (he'.trans he.symm) right_mem_uIcc)⟩

lemma glue (hlt : P.Lives s x t) (hlu : P.Lives t (P.flow s x t) u) :
    P.Lives s x u ∧ P.flow s x u = P.flow t (P.flow s x t) u := by
  obtain ⟨γ, hγ, hs, he⟩ := hlt.exists_sol
  obtain ⟨δ, hδ, he', hu⟩ := hlu.exists_sol
  have hboth : EqOn γ δ (uIcc s t ∩ uIcc t u) :=
    h.unique (ordConnected_uIcc.inter ordConnected_uIcc).isPreconnected
      (h.mono hγ inter_subset_left) (h.mono hδ inter_subset_right)
      ⟨right_mem_uIcc, left_mem_uIcc⟩ (he.trans he'.symm)
  classical
  let f := (uIcc s t).piecewise γ δ
  have e₁ : EqOn f γ (uIcc s t) := piecewise_eqOn ..
  have e₂ : EqOn f δ (uIcc t u) := by
    intro v hv
    by_cases hv' : v ∈ uIcc s t
    · exact (e₁ hv').trans (hboth ⟨hv', hv⟩)
    · exact piecewise_eqOn_compl _ _ _ hv'
  rw [← hu, ← e₂ right_mem_uIcc]
  refine h.follows ?_ ((e₁ left_mem_uIcc).trans hs)
  exact h.mono (h.union isClosed_Icc isClosed_Icc (h.congr hγ e₁) (h.congr hδ e₂))
    uIcc_subset_uIcc_union_uIcc

private lemma segment (hl : P.Lives s x t) : P.Sol (P.flow s x) (uIcc s t) := by
  obtain ⟨γ, hγ, he⟩ := hl
  exact h.congr hγ fun _ hu => (h.follows (h.mono hγ (uIcc_subset_uIcc_left hu)) he).2

lemma sol_flow (s : ℝ) (x : X) : P.Sol (P.flow s x) (P.life s x) := by
  let I := P.life s x
  refine h.locality fun t ht => ?_
  obtain ⟨a, hla, ha⟩ : ∃ a ∈ I, Ici a ∈ 𝓝[I] t := by
    by_cases hlo : I ⊆ Ici t
    · exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin hlo⟩
    obtain ⟨a, hla, ha⟩ := not_subset.mp hlo
    exact ⟨a, hla, nhdsWithin_le_nhds (Ici_mem_nhds (lt_of_not_ge ha))⟩
  obtain ⟨b, hlb, hb⟩ : ∃ b ∈ I, Iic b ∈ 𝓝[I] t := by
    by_cases hhi : I ⊆ Iic t
    · exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin hhi⟩
    obtain ⟨b, hlb, hb⟩ := not_subset.mp hhi
    exact ⟨b, hlb, nhdsWithin_le_nhds (Iic_mem_nhds (lt_of_not_ge hb))⟩
  refine ⟨uIcc s a ∪ uIcc s b, ?_,
    h.union isClosed_Icc isClosed_Icc (h.segment hla) (h.segment hlb)⟩
  rw [uIcc_comm s a]
  exact mem_of_superset (inter_mem ha hb)
    (Icc_subset_uIcc.trans uIcc_subset_uIcc_union_uIcc)

/-- If between nearby times in an interval, in both directions, solutions exist
from every state, then they exist on the whole interval. Useful for transport
equations along a curve. No topology or domain assumptions. -/
lemma solvable (hI : IsPreconnected I)
    (hlocal : ∀ s ∈ I, ∀ᶠ t in 𝓝[I] s, (∀ x, P.Lives s x t) ∧ (∀ x, P.Lives t x s))
    (hs : s ∈ I) (x : X) :
    ∃ γ, P.Sol γ I ∧ γ s = x := by
  refine ⟨_, h.mono (h.sol_flow s x) (fun t ht => ?_), P.flow_self ..⟩
  exact hI.induction₂' (fun s t => ∀ x, P.Lives s x t) hlocal
    (fun _ _ _ _ _ _ h₁ h₂ y => (h.glue (h₁ y) (h₂ _)).1) hs ht x

end Gluing

/-! ## Local to global -/

variable [TopologicalSpace X]

/-- A sheaf-like solution predicate with a local existence and uniqueness theorem. -/
structure Local (P : Evolution X) : Prop extends Sheaf P where
  maps {γ : ℝ → X} {I : Set ℝ} {s : ℝ} : P.Sol γ I → s ∈ I → (s, γ s) ∈ P.domain
  continuousOn {γ : ℝ → X} {I : Set ℝ} : P.Sol γ I → ContinuousOn γ I
  unique_local {γ δ : ℝ → X} {I : Set ℝ} {s : ℝ} :
    IsPreconnected I → P.Sol γ I → P.Sol δ I → s ∈ I → γ s = δ s → γ =ᶠ[𝓝[I] s] δ
  exists_local {s : ℝ} {x : X} :
    (s, x) ∈ P.domain → ∃ F : ℝ × X × ℝ → X,
      ∀ᶠ p in 𝓝 (s, x, s), ContinuousAt F p ∧
        ∃ γ, P.Sol γ (uIcc p.1 p.2.2) ∧ γ p.1 = p.2.1 ∧ γ p.2.2 = F p

namespace Local

variable [T2Space X] (h : P.Local)
include h

lemma unique (hI : IsPreconnected I) (hγ : P.Sol γ I) (hδ : P.Sol δ I)
    (hs : s ∈ I) (he : γ s = δ s) : EqOn γ δ I := by
  exact fun _ => induction_clopen hI hs (fun t => γ t = δ t) he
    (fun _ => h.unique_local hI hγ hδ)
    (fun t ht hf => isClosed_diagonal.mem_of_frequently_of_tendsto hf
      ((h.continuousOn hγ t ht).prodMk_nhds (h.continuousOn hδ t ht))) _

lemma gluing : P.Gluing where
  toSheaf := h.toSheaf
  unique := h.unique

private lemma near (hs : (s, x) ∈ P.domain) :
    ∀ᶠ p in 𝓝 (s, x, s), P.flowSet ∈ 𝓝 p ∧ ContinuousAt P.flowMap p := by
  obtain ⟨F, hF⟩ := h.exists_local hs
  have e : ∀ᶠ p in 𝓝 (s, x, s), p ∈ P.flowSet ∧ P.flowMap p = F p := by
    filter_upwards [hF] with p hp
    obtain ⟨γ, hγ, h₁, h₂⟩ := hp.2
    exact h₂ ▸ h.gluing.follows hγ h₁
  filter_upwards [hF, e.eventually_nhds] with p hp ep
  exact ⟨ep.mono fun _ => And.left, hp.1.congr_of_eventuallyEq (ep.mono fun _ => And.right)⟩

-- Along an existing solution, continuability with continuous dependence from
-- one time to another is transitive and holds near the diagonal.

private lemma reg (hl : P.Lives s x t) :
    P.flowSet ∈ 𝓝 (s, x, t) ∧ ContinuousAt P.flowMap (s, x, t) := by
  obtain ⟨γ, hγ, rfl⟩ := hl
  let I := uIcc s t
  have hI : IsPreconnected I := isPreconnected_uIcc
  refine hI.induction₂'
    (fun s t => P.flowSet ∈ 𝓝 (s, γ s, t) ∧ ContinuousAt P.flowMap (s, γ s, t))
    ?_ ?_ left_mem_uIcc right_mem_uIcc
  · intro s hs
    have hi : Tendsto id (𝓝[I] s) (𝓝 s) := continuousWithinAt_id
    have H := h.near (h.maps hγ hs)
    exact ((tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hi)).eventually H).and
      ((hi.prodMk_nhds ((h.continuousOn hγ s hs).prodMk_nhds tendsto_const_nhds)).eventually H)
  · intro s t u hs ht _ hst htu
    rw [← (h.gluing.follows (h.mono hγ (hI.ordConnected.uIcc_subset hs ht)) rfl).2] at htu
    let f (p : ℝ × X × ℝ) := (p.1, p.2.1, t)
    let g (p : ℝ × X × ℝ) := (t, P.flowMap (f p), p.2.2)
    have hf : ContinuousAt f (s, γ s, u) :=
      continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_const)
    have hg : ContinuousAt g (s, γ s, u) :=
      continuousAt_const.prodMk ((hst.2.comp_of_eq hf rfl).prodMk continuousAt_snd.snd)
    have e : ∀ᶠ p in 𝓝 (s, γ s, u), p ∈ P.flowSet ∧ P.flowMap p = P.flowMap (g p) := by
      filter_upwards [hf hst.1, hg htu.1] with p hp hp' using
        h.gluing.glue hp hp'
    exact ⟨e.mono fun _ => And.left,
      (htu.2.comp_of_eq hg rfl).congr_of_eventuallyEq (e.mono fun _ => And.right)⟩

theorem good : P.Good where
  mono := h.mono
  congr := h.congr
  maps := h.maps
  continuousOn := h.continuousOn
  unique := h.unique
  lives_refl {s x} hs := show (s, x, s) ∈ P.flowSet from
    mem_of_mem_nhds (h.near hs).self_of_nhds.1
  lives_trans hl hl' := (h.gluing.glue hl hl').1
  sol_flow := h.gluing.sol_flow
  isOpen_flowSet := isOpen_iff_mem_nhds.mpr fun _ hp => (h.reg hp).1
  continuousOn_flowMap _ hp := (h.reg hp).2.continuousWithinAt

end Local

/-! ## More facts about the flow -/

namespace Good

variable (h : P.Good)
include h

lemma continuousAt_flowMap {p : ℝ × X × ℝ} (hp : p ∈ P.flowSet) :
    ContinuousAt P.flowMap p :=
  h.continuousOn_flowMap.continuousAt (h.isOpen_flowSet.mem_nhds hp)

lemma continuousAt_flow (ht : P.Lives s x t) : ContinuousAt (P.flow s x) t :=
  (h.continuousOn (h.sol_flow s x)).continuousAt ((h.isOpen_life s x).mem_nhds ht)

lemma sol_segment (ht : P.Lives s x t) : P.Sol (P.flow s x) (uIcc s t) :=
  h.mono (h.sol_flow s x) (h.uIcc_life ht)

lemma inj_flow {y : X} (hx : P.Lives s x t) (hy : P.Lives s y t)
    (e : P.flow s x t = P.flow s y t) : x = y := by
  rw [← h.flow_back hx, ← h.flow_back hy, e]

lemma isOpen_states (s t : ℝ) : IsOpen {x | P.Lives s x t} :=
  h.isOpen_flowSet.preimage
    ((continuous_const (y := s)).prodMk (continuous_id.prodMk (continuous_const (y := t))))

lemma continuousOn_states (s t : ℝ) :
    ContinuousOn (fun x => P.flow s x t) {x | P.Lives s x t} :=
  h.continuousOn_flowMap.comp
    ((continuous_const (y := s)).prodMk
      (continuous_id.prodMk (continuous_const (y := t)))).continuousOn
    (fun _ hx => hx)

/-- Flow from one given time to another is a homeomorphism between open sets. -/
def flowHomeo (s t : ℝ) : OpenPartialHomeomorph X X where
  toFun x := P.flow s x t
  invFun x := P.flow t x s
  source := {x | P.Lives s x t}
  target := {x | P.Lives t x s}
  map_source' _ := Lives.symm
  map_target' _ := Lives.symm
  left_inv' _ := h.flow_back
  right_inv' _ := h.flow_back
  open_source := h.isOpen_states _ _
  open_target := h.isOpen_states _ _
  continuousOn_toFun := h.continuousOn_states _ _
  continuousOn_invFun := h.continuousOn_states _ _

lemma eventually_segment (hl : P.Lives s x t) {A : Set (ℝ × X)}
    (hA : ∀ u ∈ uIcc s t, A ∈ 𝓝 (u, P.flow s x u)) :
    ∀ᶠ p in 𝓝 (s, x, t), ∀ u ∈ uIcc p.1 p.2.2, (u, P.flow p.1 p.2.1 u) ∈ A := by
  refine eventually_uIcc continuousAt_fst (continuousAt_snd.snd) ?_
  intro u hu
  rw [← nhds_prod_eq]
  have hf : ContinuousAt P.flowMap (s, x, u) :=
    h.continuousAt_flowMap (h.uIcc_life hl hu)
  exact (continuousAt_snd.prodMk (hf.comp_of_eq
    (continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.prodMk continuousAt_snd)) rfl))
      (hA u hu)

/-! ## Continuation criteria -/

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}

/-- A trajectory reaching arbitrarily near a point in the domain lives through there. -/
lemma lives_of_mapClusterPt {y : X}
    (hl : ∀ᶠ i in l, P.Lives s x (a i)) (ha : Tendsto a l (𝓝 t))
    (hy : MapClusterPt y l (P.flow s x ∘ a)) (ht : (t, y) ∈ P.domain) :
    P.Lives s x t := by
  have hw : {p : ℝ × X | P.Lives p.1 p.2 t} ∈ 𝓝 (t, y) :=
    (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const))
      (h.isOpen_flowSet.mem_nhds (h.lives_refl ht))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hw
  have hb : ∃ᶠ i in l, P.flow s x (a i) ∈ B := hy.frequently hB
  obtain ⟨i, hb, hi, ha⟩ := (hb.and_eventually (hl.and (ha.eventually hA))).exists
  exact h.lives_trans hi (@hAB (a i, _) ⟨ha, hb⟩)

lemma lives_of_frequently_isCompact {K : Set X}
    (hl : ∀ᶠ i in l, P.Lives s x (a i)) (ha : Tendsto a l (𝓝 t))
    (hK : IsCompact K) (ht : ∀ y ∈ K, (t, y) ∈ P.domain)
    (hf : ∃ᶠ i in l, P.flow s x (a i) ∈ K) :
    P.Lives s x t := by
  obtain ⟨y, hy, hc⟩ := hK.exists_mapClusterPt_of_frequently (f := P.flow s x ∘ a) hf
  exact h.lives_of_mapClusterPt hl ha hc (ht y hy)

lemma lives_of_frequently_isCompact_graph {K : Set (ℝ × X)}
    (hl : ∀ᶠ i in l, P.Lives s x (a i)) (ha : Tendsto a l (𝓝 t))
    (hK : IsCompact K) (ht : K ⊆ P.domain)
    (hf : ∃ᶠ i in l, (a i, P.flow s x (a i)) ∈ K) :
    P.Lives s x t := by
  obtain ⟨⟨u, y⟩, hy, hc⟩ :=
    hK.exists_mapClusterPt_of_frequently (f := fun i => (a i, P.flow s x (a i))) hf
  have he : ClusterPt u (𝓝 t) :=
    ClusterPt.mono (hc.tendsto_comp (continuous_fst.tendsto (u, y))) ha
  rw [clusterPt_iff_not_disjoint, disjoint_nhds_nhds, not_ne_iff] at he
  subst u
  have hc := hc.tendsto_comp (continuous_snd.tendsto (t, y))
  exact h.lives_of_mapClusterPt hl ha hc (ht hy)

/-- To prove existence up to every time in an interval it suffices to show
continuation at any candidate exit time. For example, use
`lives_of_frequently_isCompact` or `lives_of_mapClusterPt` with the
neighborhood filter within `I ∩ P.life s x`. -/
lemma subset_life (hI : IsPreconnected I) (hs : s ∈ I) (hx : (s, x) ∈ P.domain)
    (hc : ∀ t ∈ I, (𝓝[I ∩ P.life s x] t).NeBot → P.Lives s x t) :
    I ⊆ P.life s x := by
  refine fun _ => induction_clopen hI hs (P.Lives s x) (h.lives_refl hx)
    (fun _ _ hl => nhdsWithin_le_nhds ((h.isOpen_life s x).mem_nhds hl))
    (fun t ht hf => hc t ht ?_) _
  apply mem_closure_iff_nhdsWithin_neBot.mp
  exact mem_closure_iff_frequently.mpr
    ((frequently_nhdsWithin_iff.mp hf).mono fun _ => And.symm)

lemma subset_life_of_isCompact {K : Set X}
    (hI : IsPreconnected I) (hs : s ∈ I) (hx : (s, x) ∈ P.domain)
    (hK : IsCompact K) (hd : I ×ˢ K ⊆ P.domain)
    (hb : ∀ t ∈ I, P.Lives s x t → P.flow s x t ∈ K) :
    I ⊆ P.life s x := by
  refine h.subset_life hI hs hx fun t ht hne => ?_
  have H : ∀ᶠ u in 𝓝[I ∩ P.life s x] t, u ∈ I ∧ P.Lives s x (id u) := self_mem_nhdsWithin
  exact h.lives_of_frequently_isCompact (H.mono fun _ => And.right)
    continuousWithinAt_id hK (fun _ hy => hd ⟨ht, hy⟩)
    (H.frequently.mono fun u hu => hb u hu.1 hu.2)

lemma subset_life_of_isCompact_graph {K : Set (ℝ × X)}
    (hI : IsPreconnected I) (hs : s ∈ I) (hx : (s, x) ∈ P.domain)
    (hK : IsCompact K) (hd : K ⊆ P.domain)
    (hb : ∀ t ∈ I, P.Lives s x t → (t, P.flow s x t) ∈ K) :
    I ⊆ P.life s x := by
  refine h.subset_life hI hs hx fun t _ hne => ?_
  have H : ∀ᶠ u in 𝓝[I ∩ P.life s x] t, u ∈ I ∧ P.Lives s x (id u) := self_mem_nhdsWithin
  exact h.lives_of_frequently_isCompact_graph (H.mono fun _ => And.right)
    continuousWithinAt_id hK hd
    (H.frequently.mono fun u hu => hb u hu.1 hu.2)

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution
