module

public import OAI.NumberTheory.Langlands.BZ.IndRule
public import OAI.NumberTheory.Langlands.SmRep.Constructions
import OAI.NumberTheory.Langlands.SmRep.Contraction

/-!
# Product of induction rules

For cocompact induction rules, induction of the external tensor
product is the external tensor product of inductions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

namespace IndRule

open Topology
open Filter hiding map map_comm
open TensorProduct

variable {G H M N : Type} [Group G] [Group H] [Group M] [Group N]

def prod (r : IndRule G M) (s : IndRule H N) : IndRule (G × H) (M × N) where
  rel x y a := ∃ b c, r.rel x.1 y.1 b ∧ s.rel x.2 y.2 c ∧ b * c = a
  one := ⟨1, 1, r.one, s.one, one_mul 1⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨_, _, h, h', rfl⟩ ⟨_, _, k, k', rfl⟩
    exact ⟨_, _, r.mul h k, s.mul h' k', mul_mul_mul_comm ..⟩
  inv := by
    rintro _ _ _ ⟨_, _, h, h', rfl⟩
    exact ⟨_, _, r.inv h, s.inv h', (mul_inv ..).symm⟩

variable [TopologicalSpace G] [TopologicalSpace H]

/-- Left projection has cocompact image. -/
def Cocompact (r : IndRule G M) : Prop :=
  ∃ S : Set G, IsCompact S ∧ ∀ x, ∃ y ∈ S, ∃ g m a, r.rel g m a ∧ g * y = x

lemma cocompact_id (G : Type) [Group G] [TopologicalSpace G] : (id G).Cocompact :=
  ⟨{1}, isCompact_singleton, fun x => ⟨1, rfl, x, x, 1, ⟨rfl, rfl⟩, mul_one _⟩⟩

variable [TopologicalSpace M] [TopologicalSpace N]
variable {r : IndRule G M} {π : SmRep G} {σ : SmRep M} {E : G → π →ₗ[ℂ] σ}

section Tensor

open SmRep

variable {W : Type} [AddCommGroup W] [Module ℂ W]

private lemma contract_map {V V' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V']
    (φ : W →ₗ[ℂ] ℂ) (e : V →ₗ[ℂ] V') (t : V ⊗[ℂ] W) :
    contractRight V' φ (map e LinearMap.id t) = e (contractRight V φ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

private lemma Induces.ext_right (hr : r.Induces π σ E) {v w : π.V ⊗[ℂ] W}
    (h : ∀ x, map (E x) LinearMap.id v = map (E x) LinearMap.id w) : v = w :=
  contractRight_ext fun _ => hr.ext fun x => by rw [← contract_map, h, contract_map]

private lemma Induces.ext_left (hr : r.Induces π σ E) {v w : W ⊗[ℂ] π.V}
    (h : ∀ x, map LinearMap.id (E x) v = map LinearMap.id (E x) w) : v = w := by
  apply (TensorProduct.comm ℂ _ _).injective
  exact hr.ext_right fun x => by rw [map_comm, map_comm, h]

variable [IsTopologicalGroup G]

private lemma Induces.full_right (hr : r.Induces π σ E) (hc : r.Cocompact)
    (f : G → σ.V ⊗[ℂ] W)
    (hf : ∀ ⦃g m a⦄, r.rel g m a →
      ∀ x, f (g * x) = (a : ℂ) • map (σ.ρ m) LinearMap.id (f x))
    (hsm : ∀ᶠ k in 𝓝 1, ∀ x, f (x * k) = f x) :
    ∃ v, ∀ x, map (E x) LinearMap.id v = f x := by
  classical
  let b := Module.Free.chooseBasis ℂ W
  have ex (φ : W →ₗ[ℂ] ℂ) : ∃ v, ∀ x, E x v = contractRight σ.V φ (f x) :=
    hr.full _
      (fun _ _ _ h x => by rw [hf h, map_smul, contract_map])
      (hsm.mono fun _ hk x => by rw [hk])
  choose v hv using fun i => ex (b.coord i)
  obtain ⟨S, hS, hS'⟩ := hc
  have hfin : (f '' S).Finite := by
    let : TopologicalSpace (σ.V ⊗[ℂ] W) := ⊥
    have : DiscreteTopology (σ.V ⊗[ℂ] W) := ⟨rfl⟩
    have hf' : Continuous f := by
      refine continuous_iff_continuousAt.mpr fun x => tendsto_nhds_of_eventually_eq ?_
      have ht : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
        simpa using (show Continuous (fun y => x⁻¹ * y) from by fun_prop).tendsto x
      exact (ht.eventually hsm).mono fun y hy => by simpa using hy x
    exact (hS.image hf').finite_of_discrete
  have hvfin : (Function.support v).Finite := by
    refine (hfin.biUnion (fun z _ =>
      (equivFinsuppOfBasisRight b z).support.finite_toSet)).subset ?_
    intro i hi
    by_contra hh
    apply hi
    apply hr.ext
    intro x
    obtain ⟨y, hy, g, m, a, hg, rfl⟩ := hS' x
    have h0 : equivFinsuppOfBasisRight b (f y) i = 0 := by
      by_contra hne
      exact hh (Set.mem_biUnion (Set.mem_image_of_mem f hy)
        (show i ∈ (equivFinsuppOfBasisRight b (f y)).support from Finsupp.mem_support_iff.mpr hne))
    rw [equivFinsuppOfBasisRight_apply] at h0
    change contractRight _ (b.coord i) (f y) = 0 at h0
    rw [map_zero, hr.left hg, hv, h0, map_zero, smul_zero]
  obtain ⟨w, hw⟩ := (equivFinsuppOfBasisRight b).surjective (Finsupp.ofSupportFinite v hvfin)
  refine ⟨w, fun x => (equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)⟩
  have e : equivFinsuppOfBasisRight b w i = v i := by rw [hw]; rfl
  rw [equivFinsuppOfBasisRight_apply] at e
  change contractRight _ (b.coord i) w = v i at e
  rw [equivFinsuppOfBasisRight_apply, equivFinsuppOfBasisRight_apply]
  change contractRight _ (b.coord i) (map _ _ _) = _
  rw [contract_map, e]
  exact hv i x

private lemma Induces.full_left (hr : r.Induces π σ E) (hc : r.Cocompact)
    (f : G → W ⊗[ℂ] σ.V)
    (hf : ∀ ⦃g m a⦄, r.rel g m a →
      ∀ x, f (g * x) = (a : ℂ) • map LinearMap.id (σ.ρ m) (f x))
    (hsm : ∀ᶠ k in 𝓝 1, ∀ x, f (x * k) = f x) :
    ∃ v, ∀ x, map LinearMap.id (E x) v = f x := by
  obtain ⟨v, hv⟩ := hr.full_right hc (fun x => TensorProduct.comm ℂ _ _ (f x))
    (fun _ _ _ h x => by rw [hf h, map_smul, map_comm])
    (hsm.mono fun _ hk x => by rw [hk])
  exact ⟨TensorProduct.comm ℂ _ _ v, fun x => by rw [map_comm, hv, comm_comm]⟩

end Tensor

variable {s : IndRule H N} {τ : SmRep H} {η : SmRep N} {F : H → τ →ₗ[ℂ] η}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]

private lemma full_prod (hr : r.Induces π σ E) (hs : s.Induces τ η F)
    (hc : r.Cocompact) (hd : s.Cocompact) (f : G × H → σ.V ⊗[ℂ] η.V)
    (hf : ∀ ⦃p q c⦄, (r.prod s).rel p q c →
      ∀ z, f (p * z) = (c : ℂ) • map (σ.ρ q.1) (η.ρ q.2) (f z))
    (hsm : ∀ᶠ k in 𝓝 1, ∀ z, f (z * k) = f z) :
    ∃ v, ∀ z : G × H, map (E z.1) (F z.2) v = f z := by
  have ex (x : G) : ∃ u, ∀ y, map LinearMap.id (F y) u = f (x, y) := by
    apply hs.full_left hd
    · intro h n b hh y
      have h0 : (r.prod s).rel (1, h) (1, n) b := ⟨1, b, r.one, hh, one_mul _⟩
      simpa only [Prod.mk_mul_mk, one_mul, map_one, Module.End.one_eq_id] using hf h0 (x, y)
    · have ht : Tendsto (fun l => ((1, l) : G × H)) (𝓝 1) (𝓝 1) :=
        (continuous_const.prodMk continuous_id).tendsto _
      exact (ht.eventually hsm).mono fun l hl y => by simpa using hl (x, y)
  choose u hu using ex
  refine Exists.imp ?_ (hr.full_right hc u ?_ ?_)
  · rintro v hv ⟨x, y⟩
    rw [← hu, ← hv, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  · intro g m a hg x
    apply hs.ext_left
    intro y
    have h0 : (r.prod s).rel (g, 1) (m, 1) a := ⟨a, 1, hg, s.one, mul_one _⟩
    have h1 : f (g * x, y) = (a : ℂ) • map (σ.ρ m) LinearMap.id (f (x, y)) := by
      simpa only [Prod.mk_mul_mk, one_mul, map_one, Module.End.one_eq_id] using hf h0 (x, y)
    rw [hu, h1, ← hu, map_smul]
    simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  · have ht : Tendsto (fun k => ((k, 1) : G × H)) (𝓝 1) (𝓝 1) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [ht.eventually hsm] with k hk x
    exact hs.ext_left fun y => by rw [hu, hu]; simpa using hk (x, y)

lemma Induces.prod (hr : r.Induces π σ E) (hs : s.Induces τ η F)
    (hc : r.Cocompact) (hd : s.Cocompact) :
    (r.prod s).Induces (π.outer τ) (σ.outer η) (fun z => map (E z.1) (F z.2)) where
  left := by
    rintro ⟨g, h⟩ ⟨m, n⟩ c ⟨a, b, hg, hh, rfl⟩ ⟨x, y⟩ v
    change r.rel g m a at hg
    change s.rel h n b at hh
    change π.V ⊗[ℂ] τ.V at v
    change map (E (g*x)) (F (h*y)) v =
      ((a*b : ℂˣ) : ℂ) • map (σ.ρ m) (η.ρ n) (map (E x) (F y) v)
    induction v using TensorProduct.inductionOn with
    | tmul v w =>
      rw [map_tmul, map_tmul, map_tmul, hr.left hg, hs.left hh,
        ← smul_tmul', tmul_smul, Units.val_mul, mul_smul]
    | add v w hv hw => simp [hv, hw, smul_add]
  right z k v := by
    change π.V ⊗[ℂ] τ.V at v
    change map _ _ (map (π.ρ k.1) (τ.ρ k.2) v) = map (E (z.1*k.1)) (F (z.2*k.2)) v
    induction v using TensorProduct.inductionOn with
    | tmul v w => rw [map_tmul, map_tmul, map_tmul, hr.right, hs.right]
    | add v w hv hw => simp [hv, hw]
  ext h := hr.ext_right fun x => hs.ext_left fun y => by
    simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    exact h (x, y)
  full f hf hsm := full_prod hr hs hc hd f hf hsm

end IndRule

end OAI.NumberTheory.Langlands.BZ
