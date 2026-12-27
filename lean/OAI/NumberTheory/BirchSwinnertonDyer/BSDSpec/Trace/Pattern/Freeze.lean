module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Coind
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Generated

/-!
# Fixing the table

For the induced twisted trace, record the twist factors and permutation of
blocks by a monomial action. Thus the trace and cyclotomic character can be
read off from a fixed compact image and this auxiliary finite group. In fact
there are only *finitely* many joint images. So one can assume the table
fixed when proving eventual estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Abelian Function BSD.Common Filter
open scoped Classical

variable {H G : Type} [Group H] [Group G]

namespace Mono

variable {φ : H →* G} [φ.range.FiniteIndex]
  {I : Type} {t : I → G} (ht : IsTransversal φ t)
  (hi : Injective φ)

private def model (W : Rho H) : G →* Module.End ℂ (I → W) :=
  ((ht.equiv W.ρ hi).conjAlgEquiv ℂ).toMonoidHom.comp (W.coind φ).ρ

private lemma model_eq (W : Rho H) {g : G} {h : H} {i j : I}
    (e : t i * g = φ h * t j) (x : I → W) :
    model ht hi W g x i = W.ρ h (x j) := by
  change ((ht.equiv W.ρ hi).symm x).1 (t i * g) = _
  rw [e, ht.equiv_symm_apply]

private def cube (I : Type) (m : ℕ) : Set (I → ℂ) :=
  {x | ∀ i, x i = 0 ∨ x i ^ m = 1}

variable {m : ℕ}

private lemma cube_fin [Finite I] (hm : 0 < m) : (cube I m).Finite := by
  refine (Set.Finite.pi (fun _ : I =>
    (Polynomial.nthRootsFinset m (1:ℂ)).finite_toSet.insert 0)).subset ?_
  intro x hx i _
  exact (hx i).imp_right (Polynomial.mem_nthRootsFinset hm _).mpr

private abbrev J (I : Type) (m : ℕ) := Equiv.Perm (cube I m)

private def top (I : Type) (m : ℕ) : cube I m :=
  ⟨1, fun _ => .inr (one_pow _)⟩

variable {θ θ' : H →* ℂ} (hp : ∀ h, θ h ^ m = 1) (hp' : ∀ h, θ' h ^ m = 1)

include hp

private lemma act_mem (g : G) (x : cube I m) :
    model ht hi (Rho.line θ) g x.1 ∈ cube I m := by
  intro i
  obtain ⟨h, j, e⟩ := ht.cover (t i * g)
  rw [model_eq ht hi _ e]
  change θ h * x.1 j = 0 ∨ (θ h * x.1 j)^m = 1
  rcases x.2 j with h0 | h1
  · exact .inl (by rw [h0, mul_zero])
  · exact .inr (by rw [mul_pow, hp, h1, one_mul])

private def B : G →* J I m :=
  letI : MulAction G (cube I m) :=
    { smul := fun g x => ⟨_, act_mem ht hi hp g x⟩
      one_smul := fun _ => Subtype.ext (DFunLike.congr_fun (map_one (model ht hi _)) _)
      mul_smul := fun _ _ _ => Subtype.ext (DFunLike.congr_fun (map_mul (model ht hi _) _ _) _) }
  MulAction.toPermHom G (cube I m)

private lemma block (V : Rho H) (g : G) (x : I → V) (i : I) :
    model ht hi (V.twist θ) g x i =
      (B ht hi hp g (top I m)).1 i • model ht hi V g x i := by
  obtain ⟨h, j, e⟩ := ht.cover (t i * g)
  have hb : (B ht hi hp g (top I m)).1 i = θ h :=
    (model_eq ht hi (Rho.line θ) e _).trans (mul_one _)
  rw [model_eq ht hi _ e, hb, model_eq ht hi _ e]
  rfl

private lemma same (V : Rho H) (g g' : G)
    (hA : (V.coind φ).ρ g = (V.coind φ).ρ g')
    (hB : B ht hi hp g = B ht hi hp' g') :
    ((V.twist θ).coind φ).char g = ((V.twist θ').coind φ).char g' := by
  have ha : model ht hi V g = model ht hi V g' :=
    congrArg ((ht.equiv V.ρ hi).conjAlgEquiv ℂ) hA
  have ee : model ht hi (V.twist θ) g = model ht hi (V.twist θ') g' := by
    refine LinearMap.ext fun x => funext fun i => ?_
    rw [block ht hi hp, block ht hi hp', ha, hB]
  have tr (W : Rho H) (a : G) :
      LinearMap.trace ℂ _ (model ht hi W a) = (W.coind φ).char a :=
    LinearMap.trace_conj' ((W.coind φ).ρ a) (ht.equiv _ hi)
  rw [← tr, ← tr, ee]

variable [TopologicalSpace G] [ContinuousMul G]

omit hp in
lemma locally_ker {M : Type} [Monoid M] (f : G →* M) (h : IsOpen (f.ker : Set G)) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun g =>
    ⟨_, h.preimage (continuous_const_mul g⁻¹), ?_, fun x hx => ?_⟩
  · change g⁻¹ * g ∈ f.ker
    rw [inv_mul_cancel]
    exact f.ker.one_mem
  · rw [← mul_inv_cancel_left g x, map_mul, MonoidHom.mem_ker.mp hx, mul_one]

private lemma B_lc {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] [Finite (J I m)]
    (hs : Soft ℓ ((Rho.line θ).coind φ)) : IsLocallyConstant (B ht hi hp) := by
  refine locally_ker _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_)
  let e := ht.equiv (Rho.line θ).ρ hi
  convert isClosed_iInter fun x : cube I m => hs.isClosed_fixed (e.symm x.1) using 1
  ext g
  simp only [Set.mem_iInter, _root_.Set.mem_ofPred_eq]
  change B ht hi hp g = 1 ↔ _
  have he (x : cube I m) :
      B ht hi hp g x = x ↔
      ((Rho.line θ).coind φ).ρ g (e.symm x.1) = e.symm x.1 :=
    Subtype.ext_iff.trans e.eq_symm_apply.symm
  exact ⟨fun h x => (he x).mp (by rw [h]; rfl),
    fun h => Equiv.ext fun x => (he x).mpr (h x)⟩

end Mono

variable [TopologicalSpace G] {I Z : Type}
  {p : I → Z → Prop} {l : Filter Z}

/-- Pull back the trace and distinguished character from a table. -/
def Pull (f ξ : G → ℂ) {D : Type} [Group D] [TopologicalSpace D] (c χ : D → ℂ) : Prop :=
  ∃ π : G →* D, Surjective π ∧ Continuous π ∧
    (∀ g, c (π g) = f g) ∧ (∀ g, χ (π g) = ξ g)

/-- Uniform estimate when pulling from any fixed table. -/
def Fixed (f : I → G → ℂ) (ξ : G → ℂ) (p : I → Z → Prop) (l : Filter Z) : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    [T2Space D] (c χ : D → ℂ) (i : I), Pull (f i) ξ c χ →
      ∀ᶠ z in l, ∀ j, Pull (f j) ξ c χ → p j z

variable [CompactSpace G] {f : I → G → ℂ} {ξ : G → ℂ}

private lemma Fixed.via_range (h : Fixed f ξ p l)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (M : I → G →* E) (hc : ∀ i, Continuous (M i))
    (hr : ∀ i j g g', M i g = M j g' → f i g = f j g' ∧ ξ g = ξ g')
    (i : I) : ∀ᶠ z in l, ∀ j, (M j).range = (M i).range → p j z := by
  have : CompactSpace (M i).range :=
    isCompact_iff_compactSpace.mp (isCompact_range (hc i))
  choose s hs using fun x : (M i).range => x.2
  have hp (j) (hj : (M j).range = (M i).range) : Pull (f j) ξ (f i ∘ s) (ξ ∘ s) := by
    let π := (M j).codRestrict (M i).range (fun g => hj.le ⟨g, rfl⟩)
    refine ⟨π, fun x => ?_, (hc j).subtype_mk _, fun g => (hr i j _ g (hs (π g))).1,
      fun g => (hr i j _ g (hs (π g))).2⟩
    obtain ⟨g, hg⟩ := hj.ge x.2
    exact ⟨g, Subtype.ext hg⟩
  exact (h _ _ _ i (hp i rfl)).mono fun _ hz j hj => hz j (hp j hj)

private lemma Fixed.via_fg (h : Fixed f ξ p l)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (a : G →* E) (ha : Continuous a) (hfg : FGMod a.ker)
    {J : Type} [Group J] [Finite J]
    (B : I → G →* J) (hb : ∀ i, IsLocallyConstant (B i))
    (hr : ∀ i j g g', a g = a g' → B i g = B j g' →
      f i g = f j g' ∧ ξ g = ξ g') :
    ∀ᶠ z in l, ∀ i, p i z := by
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  obtain ⟨S, hS⟩ := hfg
  let color (i : I) : (S → J) × Set J :=
    (fun g => B i g, B i '' a.ker)
  let M i := a.prod (B i)
  have hm (i) : Continuous (M i) := ha.prodMk (hb i).continuous
  have le {i j} (e : color i = color j) : (M i).range ≤ (M j).range := by
    have he : (M j).range.comap (M i) = ⊤ := by
      refine hS _ ((isCompact_range (hm j)).isClosed.preimage (hm i)) ?_ ?_
      · intro g hg
        obtain ⟨g', hg', hgg⟩ := (congrArg Prod.snd e).le (show B i g ∈ _ from ⟨g, hg, rfl⟩)
        exact ⟨g', Prod.ext ((MonoidHom.mem_ker.mp hg').trans
          (MonoidHom.mem_ker.mp hg).symm) hgg⟩
      · intro g hg
        exact ⟨g, Prod.ext rfl (congrFun (congrArg Prod.fst e.symm) ⟨g, hg⟩)⟩
    rintro _ ⟨g, rfl⟩
    exact he.ge (Subgroup.mem_top g)
  choose representative hrep using fun x : Set.range color => x.2
  filter_upwards [eventually_all.mpr fun x => h.via_range M hm
    (fun _ _ _ _ e => hr _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
    (representative x)] with z hz i
  have hi := hrep ⟨color i, i, rfl⟩
  exact hz _ i (le_antisymm (le hi.symm) (le hi))

open Mono

variable [IsTopologicalGroup G] [T2Space G]
  [TopologicalSpace H] [CompactSpace H]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

/-- Fixed-table estimates imply unrestricted ones for the bounded-order twists. -/
lemma freeze (φ : H →* G) [φ.range.FiniteIndex] (hi : Injective φ)
    (hc : Continuous φ)
    {V : Rho H} (hs : Soft ℓ V) (ξ : G →* ℂ) (hw : Weak ℓ ξ)
    {m : ℕ} (hm : 0 < m)
    (θ : I → H →* ℂ) (hp : ∀ i g, θ i g ^ m = 1) (ht : ∀ i, Weak ℓ (θ i))
    (h : Fixed (fun i => ((V.twist (θ i)).coind φ).char) ξ p l) :
    ∀ᶠ z in l, ∀ i, p i z := by
  let A := (V.coind φ).prod (Rho.line ξ)
  have ha : Soft ℓ A := (hs.coind φ hc).prod (soft_line _ _ hw)
  obtain ⟨hfg, hcl⟩ := fg_ker ha
  have := (cube_fin (I := G ⧸ φ.range) hm).to_subtype
  refine h.via_fg (QuotientGroup.mk' A.ρ.ker) QuotientGroup.continuous_mk
    (by rwa [QuotientGroup.ker_mk'])
    (fun i => B (.standard φ) hi (hp i))
    (fun i => B_lc _ _ _ ((soft_line _ _ (ht i)).coind φ hc)) ?_
  intro i j g g' hA hB
  have he : A.ρ g = A.ρ g' := A.ρ.eq_iff.mpr (QuotientGroup.eq.mp hA.symm)
  constructor
  · exact same _ _ _ _ _ _ _
      (LinearMap.ext fun x => congrArg Prod.fst (DFunLike.congr_fun he (x, 0))) hB
  · have he' : ξ g * 1 = ξ g' * 1 :=
      congrArg Prod.snd (DFunLike.congr_fun he (0, (1 : ℂ)))
    simpa using he'

/-! ## Descending the table -/

variable {D : Type} [Group D] [TopologicalSpace D]
  {c χ : D → ℂ}

structure Table (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (c χ : D → ℂ) : Prop where
  central (g h) : c (g * h) = c (h * g)
  weak : Weak ℓ c
  rank_finite : Module.Finite ℂ (translates c)
  excludes (n : ℕ) : χ ^ n ∉ translates c

def Table.template (h : Table ℓ c χ)
    (E : IntermediateField ℚ ℂ) [NumberField E]
    {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) : Template ℓ D E where
  c := c
  χ := χ
  ι := E.val.toRingHom
  ιℓ := E.val.toRingHom
  α _ := α
  bound := C
  central := h.central
  weak := h.weak
  rank_finite := h.rank_finite
  excludes := h.excludes
  nonneg _ := hα
  bound_nonneg := hC

omit [IsTopologicalGroup G] [T2Space G] in
lemma Table.desc [T2Space D] {u : G → ℂ} (h : Table ℓ u ξ)
    (hp : Pull u ξ c χ) : Table ℓ c χ := by
  obtain ⟨π, hπ, hc, hu, hχ⟩ := hp
  let L : (D → ℂ) →ₗ[ℂ] G → ℂ :=
    ⟨⟨fun x => x ∘ π, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hL : translates c ≤ (translates u).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨g, rfl⟩ := hπ d
    change (fun k => c (π g * π k)) ∈ translates u
    simp_rw [← map_mul, hu]
    exact Submodule.subset_span (s := Set.range _) ⟨g, rfl⟩
  constructor
  · intro a b
    obtain ⟨g, rfl⟩ := hπ a
    obtain ⟨g', rfl⟩ := hπ b
    rw [← map_mul, ← map_mul, hu, hu, h.central]
  · exact Weak.of_comp (hc.isClosedMap.isQuotientMap hc hπ)
      (h.weak.congr (fun g => (hu g).symm))
  · let L' : translates c →ₗ[ℂ] translates u := L.restrict (fun _ hx => hL hx)
    have := h.rank_finite
    exact Module.Finite.of_injective L' fun _ _ e =>
      Subtype.ext (hπ.injective_comp_right (congrArg Subtype.val e))
  · intro n hn
    apply h.excludes n
    rw [show ξ ^ n = L (χ ^ n) from funext fun g => congrArg (· ^ n) (hχ g).symm]
    exact hL hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
