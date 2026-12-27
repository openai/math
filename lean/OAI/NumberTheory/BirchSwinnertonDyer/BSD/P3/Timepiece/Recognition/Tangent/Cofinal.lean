module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Matching the kernel via invariant mod-p characters

Elementary profinite-group argument. H open subgroup in compact
topological G, α an action on H. If a chain of finite continuous
abelian quotients (α-invariant) has p-torsionfree limit and
accounts for *all* α-invariant continuous additive mod p characters,
and if the prime-to-p side is also covered (see `wild`),
it accounts for the full α-invariant profinite abelianization.
Thus any two such chains are mutually cofinal.
At the key step look at the joint image and detect any discrepancy
modulo p-th powers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open Filter Topology

private lemma dual_exists {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    {x : A} (hx : x ≠ 0) : ∃ f : A → k, f x ≠ 0 ∧ ∀ a b, f (a+b) = f a + f b := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hx
  exact ⟨f,hf,map_add f⟩

private lemma modp_root {A : Type*} [CommGroup A] (p : Nat.Primes) (x : A)
    (h : ∀ ψ : A → ZMod p, (∀ a b, ψ (a*b) = ψ a + ψ b) → ψ x = 0) :
    ∃ a : A, a ^ (p : ℕ) = x := by
  let P : Subgroup A := (powMonoidHom (p : ℕ)).range
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let : Module (ZMod p) (Additive (A ⧸ P)) := AddCommGroup.zmodModule (by
    rintro q
    obtain ⟨a, ha⟩ := (QuotientGroup.mk'_surjective P) q.toMul
    change q.toMul ^ (p : ℕ) = 1
    rw [← ha, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩)
  change x ∈ P
  rw [← QuotientGroup.eq_one_iff]
  by_contra hx
  obtain ⟨f, hf, add⟩ := dual_exists (k := ZMod p)
    (show Additive.ofMul (x : A ⧸ P) ≠ 0 from hx)
  refine hf (h (fun a => f (Additive.ofMul (a : A ⧸ P))) ?_)
  intro a b
  rw [QuotientGroup.mk_mul]
  exact add _ _

variable {G : Type*} [Group G]

lemma norm_rel {H N : Subgroup G} (hc : ∀ a ∈ H, ∀ b ∈ H, (a*b)/(b*a) ∈ N) :
    (N.subgroupOf H).Normal := ⟨by
    intro b hb a
    change a.val * b.val * a.val⁻¹ ∈ N
    have ha := hc _ a.property _ b.property
    simp only [div_eq_mul_inv, mul_inv_rev, ← mul_assoc] at ha
    have him : _ := N.mul_mem ha (show b.val ∈ N from hb)
    rwa [inv_mul_cancel_right] at him⟩

private lemma relative_root (p : Nat.Primes) {H N : Subgroup G} {x : G}
    (hNH : N ≤ H)
    (hc : ∀ a ∈ H, ∀ b ∈ H, (a*b)/(b*a) ∈ N)
    (hx : x ∈ H)
    (h : ∀ ψ : G → ZMod p,
      (∀ a ∈ H, ∀ b ∈ H, ψ (a*b) = ψ a + ψ b) →
      (∀ a ∈ N, ψ a = 0) → ψ x = 0) :
    ∃ a ∈ H, a ^ (p : ℕ) / x ∈ N := by
  classical
  let K := N.subgroupOf H
  have : K.Normal := norm_rel hc
  let : CommGroup (H ⧸ K) := { (inferInstance : Group (H ⧸ K)) with
    mul_comm := fun a b => by
      induction a using QuotientGroup.induction_on with | _ a =>
      induction b using QuotientGroup.induction_on with | _ b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
      exact hc _ a.property _ b.property
  }
  have root : ∃ a : H ⧸ K, a ^ (p : ℕ) = (⟨x,hx⟩ : H) := by
    refine modp_root p _ ?_
    intro ψ hp
    have h1 : ψ 1 = 0 := by simpa using (hp 1 1).symm
    let π (a : G) : ZMod p := if ha : a ∈ H then ψ (⟨a,ha⟩ : H) else 0
    suffices π x = 0 by simpa [π, hx]
    refine h π ?_ ?_
    · intro a ha b hb
      simp only [π, _root_.dite_eq_left ha, _root_.dite_eq_left hb, _root_.dite_eq_left (H.mul_mem ha hb)]
      rw [← hp, ← QuotientGroup.mk_mul]
      rfl
    · intro a ha
      simp only [π, _root_.dite_eq_left (hNH ha)]
      rw [(QuotientGroup.eq_one_iff (⟨a,hNH ha⟩ : H) (N := K)).mpr ha]
      exact h1
  obtain ⟨a,ha⟩ := root
  induction a using QuotientGroup.induction_on with | _ a =>
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_iff_div_mem] at ha
  exact ⟨a,a.property,ha⟩

variable [TopologicalSpace G]


/-- Indexing the finite abelian α-invariant quotients of H. -/
structure Shutter (H : OpenSubgroup G) (α : G → G)
    (U : OpenSubgroup G) : Prop where
  le : U ≤ H
  abel : ∀ a ∈ H, ∀ b ∈ H, (a*b)/(b*a) ∈ U
  stable : ∀ a ∈ H, α a / a ∈ U

/-- Descending chain for a subgroup H and action α, with the
“universal mod-p” property required here. -/
structure Iris (p : Nat.Primes) (H : OpenSubgroup G) (α : G → G)
    (K : ℕ → OpenSubgroup G) : Prop where
  anti : Antitone K
  shutter (n) : Shutter H α (K n)
  /-- p-powering does not lose information in the limit. -/
  tight (a) : a ∈ H → (∀ n, a ^ (p : ℕ) ∈ K n) → ∀ n, a ∈ K n
  universal (ψ : G → ZMod p) :
    (∀ a ∈ H, ∀ b ∈ H, ψ (a*b) = ψ a + ψ b) →
    (∀ᶠ a in 𝓝 1, ψ a = 0) →
    (∀ a ∈ H, ψ (α a) = ψ a) →
    ∀ a, (∀ n, a ∈ K n) → ψ a = 0
  /-- Prime-to-p control: enough to rule out any further tame quotient. -/
  wild {U} : Shutter H α U → U ≤ K 0 →
    ∀ {s : Set G}, IsCompact s → s ⊆ K 0 →
      (∀ x ∈ s, ∃ y ∈ s, y ^ (p : ℕ) / x ∈ U) → s ⊆ U

namespace Iris

variable {p : Nat.Primes} {H : OpenSubgroup G} {α : G → G} {K L : ℕ → OpenSubgroup G}
variable [IsTopologicalGroup G] [CompactSpace G]

private lemma of_kernel (h : Iris p H α K) (U : OpenSubgroup G)
    (hu : ∀ x, (∀ n, x ∈ K n) → x ∈ U) :
    ∃ n, K n ≤ U := by
  by_contra! hn
  let s (n) := (K n : Set G) \ U
  have hs (n) : IsClosed (s n) := (K n).isClosed.sdiff U.isOpen
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun n _ ha => ⟨h.anti (Nat.le_succ n) ha.1, ha.2⟩)
    (fun n => Set.not_subset.mp (hn n)) (hs _).isCompact hs
  rw [Set.mem_iInter] at hx
  exact (hx 0).2 (hu x fun n => (hx n).1)

private lemma lift (h : Iris p H α K) {U : OpenSubgroup G} (u : Shutter H α U)
    {x : G} (hx : ∀ n, x ∈ K n) :
    ∃ a, (∀ n, a ∈ K n) ∧ a ^ (p : ℕ) / x ∈ U := by
  -- An element in the K-kernel is a p-th power in the joint image:
  -- all mod-p characters of the joint quotient vanish on it.
  let N n := K n ⊓ U
  let s n := (H : Set G) ∩ (fun a => a ^ (p : ℕ) / x) ⁻¹' (N n)
  have hs (n) : IsClosed (s n) := H.isClosed.inter
    ((N n).isClosed.preimage ((continuous_id'.pow _).div' continuous_const))
  have hex (n) : (s n).Nonempty := by
    have le : N n ≤ H := inf_le_right.trans u.le
    refine relative_root p (H := H.toSubgroup) (N := (N n).toSubgroup) le
      (fun a ha b hb => ⟨(h.shutter n).abel _ ha _ hb, u.abel _ ha _ hb⟩)
      ((h.shutter n).le (hx n)) ?_
    intro ψ hp hn
    refine h.universal ψ hp (mem_of_superset (N n).mem_nhds_one hn) ?_ x hx
    intro a ha
    have hh : α a / a ∈ N n := ⟨(h.shutter n).stable _ ha, u.stable _ ha⟩
    simpa [hn _ hh] using hp _ (le hh) _ ha
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun n _ ha => ⟨ha.1,h.anti (Nat.le_succ n) ha.2.1,ha.2.2⟩) hex (hs _).isCompact hs
  rw [Set.mem_iInter] at ha
  have hk (n) : a ^ (p : ℕ) / x ∈ K n := (ha n).2.1
  refine ⟨a, h.tight _ (ha 0).1 ?_, (ha 0).2.2⟩
  exact fun n => by simpa using (K n).mul_mem (hk n) (hx n)

theorem maximal (h : Iris p H α K) {U : OpenSubgroup G} (u : Shutter H α U) :
    ∃ n, K n ≤ U := by
  -- The K-kernel is p-divisible in this finite abelian quotient.
  have h0 := h.shutter 0
  let V := K 0 ⊓ U
  have v : Shutter H α V := ⟨inf_le_right.trans u.le,
    fun _ ha _ hb => ⟨h0.abel _ ha _ hb, u.abel _ ha _ hb⟩,
    fun _ ha => ⟨h0.stable _ ha, u.stable _ ha⟩⟩
  let s := {x : G | ∀ n, x ∈ K n}
  have hs : IsClosed s := by
    rw [show s = ⋂ n, (K n : Set G) from Set.ext fun _ => Set.mem_iInter.symm]
    exact isClosed_iInter fun n => (K n).isClosed
  have hsub : s ⊆ V := h.wild v inf_le_left hs.isCompact (fun _ ha => ha 0)
    (fun _ hx => h.lift v hx)
  exact h.of_kernel U fun _ hx => (hsub hx).2

theorem cofinal (h : Iris p H α K) (h' : Iris p H α L)
    (n : ℕ) : ∃ m, K m ≤ L n :=
  h.maximal (h'.shutter n)

end Iris

/-- Auxiliary: display cosets for counting and transfer. Indexing by
`Fin` avoids group non-normality issues in applications. -/
lemma tiles (H K : OpenSubgroup G)
    (n : ℕ) (hn : 0 < n)
    (he : K.toSubgroup.relIndex H.toSubgroup = n)
    {σ : G} (hσ : σ ∈ H) :
    ∃ (r v : Fin n → G) (e : Equiv.Perm (Fin n)),
      (∀ i, r i ∈ H) ∧ (∀ i, v i ∈ K) ∧
      (∀ i j, (r i)⁻¹ * r j ∈ K → i = j) ∧
      ∀ i, σ * r i = r (e i) * v i := by
  let H₀ := H.toSubgroup
  let K₀ := K.toSubgroup.subgroupOf H₀
  let Q := H₀ ⧸ K₀
  change Nat.card Q = n at he
  have : Finite Q := (Nat.card_pos_iff.mp (he.symm ▸ hn)).2
  let f : Fin n ≃ Q := ((Finite.equivFin Q).trans (finCongr he)).symm
  let r (i) : H₀ := (f i).out
  have hr (i) : (↑(r i) : H₀ ⧸ K₀) = f i := Quotient.out_eq _
  let a : H₀ := ⟨σ,hσ⟩
  let e : Equiv.Perm (Fin n) := f.trans ((MulAction.toPerm a).trans f.symm)
  let v (i) : H₀ := (r (e i))⁻¹ * (a * r i)
  refine ⟨fun i => r i, fun i => v i, e, fun i => (r i).2, ?_, ?_, ?_⟩
  · intro i
    change v i ∈ K₀
    apply QuotientGroup.eq.mp
    rw [hr]
    change f (f.symm (a • f i)) = a • (↑(r i) : H₀ ⧸ K₀)
    rw [hr, Equiv.apply_symm_apply]
  · intro i j hij
    apply f.injective
    rw [← hr, ← hr]
    exact QuotientGroup.eq.mpr hij
  · intro i
    exact (congrArg Subtype.val (mul_inv_cancel_left (r (e i)) (a * r i))).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
