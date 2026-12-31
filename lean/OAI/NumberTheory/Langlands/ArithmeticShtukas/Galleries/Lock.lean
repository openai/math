module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw

/-!
# Displaying locked products as rank completions

For statement fidelity: given any directed family of Lie levels whose
kernel intersection is the lock, take the P2 product systems at these Lie
levels. Their rank completion is exactly the P5 system in use at that lock
(`L.prod`, i.e. precisely the cuts admitted by `L.prodSub`). See `ladder`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac Topology
open FundamentalCurve WireSys Filter

variable {K : Type} [Group K] [TopologicalSpace K] {α : Type} {H : Subgroup K}
  {q : α → LieQuotient K}

/-- Ladder of Lie quotients. -/
structure Rungs (H : Subgroup K) (q : α → LieQuotient K) : Prop where
  nonempty : Nonempty α
  directed : Directed (· ≤ ·) q
  meet (k) : k ∈ H ↔ ∀ i, k ∈ (q i).kernel

lemma Rungs.bounds (h : Rungs H q) (i : α) : H ≤ (q i).kernel :=
  fun k hk => (h.meet k).mp hk i

lemma Rungs.cofinal [CompactSpace K] (h : Rungs H q) (p : LieQuotient K)
    (hp : H ≤ p.kernel) : ∃ i, p ≤ q i := by
  have := h.nonempty
  obtain ⟨U,hU,nss⟩ := IsLie.nss_zpow p.G
  obtain ⟨V,hVU,hV,h1⟩ := mem_nhds_iff.mp hU
  let s (i : α) := ((q i).kernel : Set K)ᶜ
  have ds : Directed (· ⊆ ·) s := by
    intro i j
    obtain ⟨k,hi,hj⟩ := h.directed i j
    exact ⟨k, Set.compl_subset_compl.mpr hi, Set.compl_subset_compl.mpr hj⟩
  have cov : (p.proj ⁻¹' V)ᶜ ⊆ ⋃ i, s i := by
    intro x hx
    rw [Set.mem_iUnion]
    by_contra hn
    have hx' := (h.meet x).mpr fun i => not_not.mp fun hn' => hn ⟨i, hn'⟩
    apply hx
    rw [Set.mem_preimage, (p.proj_eq_one x).mpr (hp hx')]
    exact h1
  have o (i) : IsOpen (s i) := (q i).isClosed_kernel.isOpen_compl
  obtain ⟨i, hi⟩ := (hV.preimage p.proj.continuous).isClosed_compl.isCompact.elim_directed_cover
    s o cov ds
  refine ⟨i, fun x hx => (p.proj_eq_one x).mp (nss _ fun n => hVU ?_)⟩
  rw [← map_zpow]
  exact Set.compl_subset_compl.mp hi ((q i).kernel.zpow_mem hx n)

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {L : T.Lock} {q : α → LieQuotient T.K}

-- A Lie stage at the same level for every axis.
abbrev point (J : Type) [Finite J] (p : LieQuotient T.K) :=
  T.stages fun _ : J => .lie p

/-- The lock product is the rank completion of the union of the Lie stages.
All systems are presented in the same ambient product. Membership exactly
metric closure there; plus intrinsic completeness. -/
structure Ladder (L : T.Lock) (q : α → LieQuotient T.K) : Prop where
  rungs : Rungs L.H q
  directed (J : Type) [Finite J] : Directed (· ≤ ·) (fun i => point J (q i))
  complete (J : Type) [Finite J] : (L.prod J).Complete
  cuts (J : Type) [Finite J] {X} (x : (T.prod J).pred X) :
    (L.prodSub J).mem x ↔ x ∈ closure {y | ∃ i, (point J (q i)).mem y}

variable {J : Type} [Finite J]

lemma stages_le_point (p : J → LieQuotient T.K) (r : LieQuotient T.K)
    (h : ∀ j, p j ≤ r) : T.stages (fun j => .lie (p j)) ≤ point J r := by
  intro _ _ hx
  exact T.mem_stages.mpr fun j => T.mem_stage.mpr fun k hk =>
    T.mem_stage.mp (T.mem_stages.mp hx j) k (h j hk)

lemma point_mono (p r : LieQuotient T.K) (h : p ≤ r) : point J p ≤ point J r :=
  stages_le_point _ _ fun _ => h

variable [T.ProductLaws]

lemma point_le (p : LieQuotient T.K) (h : L.H ≤ p.kernel) : point J p ≤ L.prodSub J := by
  -- As in Lock.prodSub_eq
  rw [point, Tower.ProductLaws.stages_generated, L.prodSub_eq]
  apply T.product.sub_mono
  intro j _ x hx
  refine L.mem_unarySub.mpr fun k hk => (T.axis j).injective ?_
  rw [← T.actAt_axis]
  exact T.mem_stage.mp ((T.axis_stage j (.lie p) x).mpr hx) k (h hk)

theorem ladder (h : Rungs L.H q) : Ladder L q where
  rungs := h
  directed J _ i j := by
    obtain ⟨k,hi,hj⟩ := h.directed i j
    exact ⟨k, point_mono _ _ hi, point_mono _ _ hj⟩
  complete _ _ := inferInstance
  cuts J _ X x := by
    constructor
    · intro hx
      apply Metric.mem_closure_iff.mpr
      intro r hr
      obtain ⟨p,hp,y,hy,d⟩ := L.approx_stage ⟨x,hx⟩ hr
      have := h.nonempty
      choose i hi using fun j => h.cofinal (p j) (hp j)
      obtain ⟨k,hk⟩ := h.directed.finite_le i
      exact ⟨y, ⟨k, stages_le_point _ _ (fun j => (hi j).trans (hk j)) hy⟩, d⟩
    · apply closure_minimal _ ((L.attainClosed J).metricClosed X)
      rintro y ⟨i, hy⟩
      exact point_le _ (h.bounds i) hy

theorem point_eq (p : LieQuotient T.K) (h : L.H = p.kernel) : point J p = L.prodSub J := by
  apply le_antisymm (point_le _ h.le)
  intro X x hx
  apply T.mem_stages.mpr
  classical
  intro j
  apply T.mem_stage.mpr
  intro k hk
  have h' := L.mem_prodSub.mp hx (fun i => if i = j then k else 1) (fun i => by
    split
    · exact h.ge hk
    · exact one_mem _)
  have : T.here j (1,k) = (fun i => (1, if i = j then k else 1)) := by
    funext i
    by_cases e : i = j
    · simp [e]
    · rw [T.here_ne e, ite_eq_right e]
      rfl
  rwa [T.actAt_eq, this]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
