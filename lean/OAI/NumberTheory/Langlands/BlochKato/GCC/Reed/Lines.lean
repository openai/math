module

public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.PontryaginDual

/-! Character lattices. A separating subgroup contains every character. -/

open MeasureTheory

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open MeasureTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K]

public abbrev Lines (K : Type) [Group K] [TopologicalSpace K] := Additive (K →ₜ* Circle)

private def cn : (K →ₜ* Circle) →* C(K,ℂ) where
  toFun c := ⟨_, continuous_subtype_val.comp c.continuous⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma cn_star (c : K →ₜ* Circle) : star (cn c) = cn (c⁻¹) := by
  ext x : 1
  change star ((c x : Circle) : ℂ) = ((c x)⁻¹ : Circle)
  rw [Circle.coe_inv_eq_conj, Complex.star_def]

section
variable [CompactSpace K]

open scoped Pointwise in
private lemma cn_dense (E : Subgroup (K →ₜ* Circle))
    (sep : ∀ x : K, (∀ c ∈ E, c x = 1) → x = 1) :
    Dense (Submodule.span ℂ ((cn (K := K)) '' (E : Set _)) : Set C(K,ℂ)) := by
  let M := E.toSubmonoid.map cn
  have eq : (M : Set C(K,ℂ)) ∪ star (M : Set C(K,ℂ)) = (M : Set C(K,ℂ)) := by
    apply Set.union_eq_left.mpr
    rintro f (h : star f ∈ M)
    obtain ⟨c,hc,e⟩ := h
    exact ⟨_, E.inv_mem hc, by rw [← cn_star, e, star_star]⟩
  intro f
  change f ∈ closure (Submodule.span ℂ (M : Set C(K,ℂ)) : Set C(K,ℂ))
  have h := StarAlgebra.adjoin_eq_span (R := ℂ) (M : Set C(K,ℂ))
  rw [eq, Submonoid.closure_eq] at h
  rw [← h]
  change f ∈ (StarAlgebra.adjoin ℂ (M : Set C(K,ℂ))).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y ne
  obtain ⟨c,hc,e⟩ : ∃ c ∈ E, c x ≠ c y := by
    by_contra! h
    exact ne (div_eq_one.mp (sep (x/y) fun c hc => by rw [map_div, h c hc, div_self']))
  exact ⟨_, ⟨cn c, StarAlgebra.subset_adjoin _ (M : Set C(K,ℂ)) ⟨_,hc,rfl⟩, rfl⟩,
    fun h => e (Subtype.ext h)⟩

variable [IsTopologicalGroup K]
section
variable [MeasurableSpace K] [BorelSpace K]

private def mean : C(K,ℂ) →L[ℂ] ℂ :=
  let int (f : C(K,ℂ)) : Integrable f (haarProb K) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : C(K,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂haarProb K
      map_add' := fun f g => integral_add (int f) (int g)
      map_smul' := fun c f => integral_const_mul c f }
  L.mkContinuous 1 fun f => by
    rw [one_mul]; simpa using!
      norm_integral_le_of_norm_le_const (μ := haarProb K) (.of_forall f.norm_coe_le_norm)

private lemma mean_zero (c : K →ₜ* Circle) (ne : c ≠ 1) : mean (cn c) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, c g ≠ 1 := by
    by_contra! h
    exact ne (ContinuousMonoidHom.ext h)
  have h := integral_mul_left_eq_self (μ := haarProb K) (fun x => (c x : ℂ)) g
  simp_rw [map_mul, Circle.coe_mul, integral_const_mul] at h
  by_contra H
  apply hg
  apply Subtype.ext
  change (c g : ℂ) = 1
  apply mul_right_cancel₀ H
  rw [one_mul]; exact h

end

public theorem character_mem (E : Subgroup (K →ₜ* Circle))
    (sep : ∀ x : K, (∀ c ∈ E, c x = 1) → x = 1) (c : K →ₜ* Circle) : c ∈ E := by
  borelize K
  by_contra hc
  let F := mean.comp (ContinuousLinearMap.mul ℂ C(K,ℂ) (cn c⁻¹))
  have le : Submodule.span ℂ ((cn (K := K)) '' (E : Set _)) ≤ F.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨d,hd,rfl⟩
    change mean (cn c⁻¹ * cn d) = 0
    rw [← map_mul]
    exact mean_zero _ fun h => hc (inv_mul_eq_one.mp h ▸ hd)
  have h := closure_minimal (SetLike.coe_subset_coe.mpr le) F.isClosed_ker
    (cn_dense E sep (cn c))
  change mean (cn c⁻¹ * cn c) = 0 at h
  rw [← map_mul, inv_mul_cancel, map_one] at h
  change ∫ _x : K, (1 : ℂ) ∂haarProb K = 0 at h
  simp at h

public theorem circle_lie : IsLie Circle := by
  apply IsLie.of_zpow ((Circle.isOpen_centeredArc (Real.pi/2)).mem_nhds ?_)
  · intro x hx
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    exact fun n _ => by simpa using hx n
  · rw [Circle.mem_centeredArc (half_le_self Real.pi_pos.le)]
    simp [Real.pi_pos]

omit [IsTopologicalGroup K] in
public theorem finite_range_lines {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : X → K →ₜ* Circle) (h : Continuous (fun p : X × K => f p.1 p.2)) :
    (Set.range f).Finite := by
  have : DiscreteTopology (K →ₜ* Circle) :=
    inferInstanceAs (DiscreteTopology (PontryaginDual K))
  exact (isCompact_range
    (ContinuousMonoidHom.continuous_of_continuous_uncurry f h)).finite_of_discrete

end

@[expose] public section

variable {H L : Type} [Group H] [TopologicalSpace H]
  [Group L] [TopologicalSpace L]

def linePull (p : K →ₜ* H) : Lines H →ₗ[ℤ] Lines K :=
  (AddMonoidHom.mk'
    (fun c => Additive.ofMul (c.toMul.comp p)) (fun _ _ => rfl)).toIntLinearMap

theorem injective_linePull (p : K →ₜ* H) (hp : Function.Surjective p) :
    Function.Injective (linePull p) := by
  intro c d e
  apply Additive.toMul.injective
  ext y : 1
  obtain ⟨x,rfl⟩ := hp y
  exact congrArg (fun a => a.toMul x) e

theorem descend [CompactSpace K] [T2Space H]
    (p : K →ₜ* H) (hp : Function.Surjective p) (f : K →ₜ* L)
    (h : p.ker ≤ f.ker) : ∃ g : H →ₜ* L, ∀ x, g (p x) = f x := by
  obtain ⟨g,hg⟩ := (p.toMonoidHom.liftOfSurjective hp).symm.surjective ⟨f.toMonoidHom,h⟩
  have e : g ∘ p = f := congrArg DFunLike.coe (congrArg Subtype.val hg)
  have gc : Continuous g := by
    have q : Topology.IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hp
    rw [q.continuous_iff, e]
    exact f.continuous
  exact ⟨⟨g,gc⟩, congrFun e⟩

theorem range_linePull [CompactSpace K] [T2Space H]
    (p : K →ₜ* H) (hp : Function.Surjective p) (c : Lines K) :
    c ∈ (linePull p).range ↔ p.ker ≤ c.toMul.ker := by
  constructor
  · rintro ⟨d,rfl⟩ x (e : p x = 1)
    change d.toMul (p x) = 1
    rw [e, map_one]
  · intro h
    obtain ⟨d,e⟩ := descend p hp c.toMul h
    exact ⟨Additive.ofMul d, Additive.toMul.injective (ContinuousMonoidHom.ext e)⟩

theorem full_lines [CompactSpace K] [T2Space H] [IsTopologicalGroup K]
    (p : K →ₜ* H) (hp : Function.Surjective p) (E : Submodule ℤ (Lines K))
    (old : (linePull p).range ≤ E)
    (sep : ∀ x, p x = 1 → (∀ c ∈ E, c.toMul x = 1) → x = 1) (c : Lines K) :
    c ∈ E := by
  have : CompactSpace p.ker := isCompact_iff_compactSpace.mp
    ((isClosed_eq p.continuous continuous_const).isCompact)
  let i : p.ker →ₜ* K := ⟨p.ker.subtype, continuous_subtype_val⟩
  have res : linePull i c ∈ E.map (linePull i) := by
    refine character_mem ((E.map (linePull i)).toAddSubgroup.toSubgroup') ?_
      (linePull i c).toMul
    exact fun x h => Subtype.ext (sep x x.property fun d hd =>
      h (linePull i d).toMul ⟨d, hd, rfl⟩)
  obtain ⟨d,hd,de⟩ := res
  have e : linePull i (c-d) = 0 := by rw [map_sub, de, sub_self]
  have diff : c-d ∈ E := by
    apply old
    rw [range_linePull p hp]
    intro x hx
    exact congrArg (fun a : Lines p.ker => a.toMul ⟨x,hx⟩) e
  simpa using E.add_mem diff hd

/-! ## Line cuts

Cut within a kernel by a finite batch of characters.
The resulting quotient stays Lie. -/

theorem nss_of_ker (f : K →ₜ* H) [IsLie H] [IsLie f.ker] : IsLie K := by
  obtain ⟨U,u,h⟩ := IsLie.nss_zpow H
  obtain ⟨V,v,k⟩ := IsLie.nss_zpow f.ker
  rw [nhds_subtype] at v
  obtain ⟨S,s,sub⟩ := v
  rw [← map_one f] at u
  apply IsLie.of_zpow (Filter.inter_mem (f.continuous.continuousAt.preimage_mem_nhds u) s)
  intro x hx
  have e : f x = 1 := h _ fun n => by rw [← map_zpow]; exact (hx n).1
  exact congrArg Subtype.val (k ⟨x,e⟩ fun n => sub (hx n).2)

section
variable (f : L →ₜ* H) (s : Set (f.ker →ₜ* Circle))

def cut : Subgroup L :=
  (⨅ c : s, c.val.ker).map f.ker.subtype

theorem cut_le : cut f s ≤ f.ker := by rintro _ ⟨x,-,rfl⟩; exact x.2

theorem mem_cut (x : f.ker) : x.val ∈ cut f s ↔ ∀ c ∈ s, c x = 1 := by
  change f.ker.subtype x ∈ _ ↔ _
  rw [cut, Subgroup.mem_map_iff_mem f.ker.subtype_injective, Subgroup.mem_iInf]
  exact Subtype.forall

theorem cut_closed [T2Space H] : IsClosed (cut f s : Set L) := by
  have hf : IsClosed (f.ker : Set L) := isClosed_eq f.continuous continuous_const
  apply hf.isClosedEmbedding_subtypeVal.isClosedMap
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun c => isClosed_eq c.val.continuous continuous_const

theorem cut_lie [CompactSpace L] [T2Space H] [IsLie H] [T2Space K]
    (hs : s.Finite) (q : L →ₜ* K) (hq : Function.Surjective q)
    (eq : q.ker = cut f s) : IsLie K := by
  obtain ⟨p,e⟩ := descend q hq f (eq ▸ cut_le f s)
  let g : f.ker →ₜ* p.ker := {
    toFun x := ⟨q x.val,(e _).trans x.property⟩
    map_one' := Subtype.ext (map_one q)
    map_mul' x y := Subtype.ext (map_mul q _ _)
    continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hg : Function.Surjective g := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨⟨x,(e x).symm.trans hy⟩, rfl⟩
  let χ : f.ker →ₜ* (s → Circle) := {
    toFun x c := c.val x
    map_one' := funext fun _ => map_one _
    map_mul' _ _ := funext fun _ => map_mul _ _ _
    continuous_toFun := continuous_pi fun c => c.val.continuous }
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp
    ((isClosed_eq f.continuous continuous_const).isCompact)
  have same (x : f.ker) : g x = 1 ↔ χ x = 1 := by
    rw [Subtype.ext_iff, funext_iff]
    change x.val ∈ q.ker ↔ _
    rw [eq, mem_cut, Subtype.forall]
    rfl
  obtain ⟨d,ed⟩ := descend g hg χ (fun x => (same x).mp)
  have := hs.fintype
  have := circle_lie
  have : IsLie p.ker := IsLie.of_injective d.toMonoidHom d.continuous (by
    rw [injective_iff_map_eq_one d.toMonoidHom]
    intro y
    obtain ⟨x,rfl⟩ := hg y
    intro h
    exact (same x).mpr ((ed x).symm.trans h))
  exact nss_of_ker p

/-- The kernel modulo a cut by invariant characters commutes with the connected group. -/
theorem cut_central
    (hs : ∀ c ∈ s, ∀ (g : L) (x y : f.ker), y.val = g * x.val * g⁻¹ → c y = c x)
    (q : L →ₜ* K) (le : cut f s ≤ q.ker) (x : L) (hx : x ∈ f.ker) (g : L) :
    Commute (q g) (q x) := by
  let y : f.ker := ⟨g*x*g⁻¹, by simp [MonoidHom.mem_ker, show f x = 1 from hx]⟩
  have eq : q (g*x*g⁻¹ / x) = 1 := le ((mem_cut f s (y/⟨x,hx⟩)).mpr fun c hc => by
    rw [map_div, hs c hc g ⟨x,hx⟩ y rfl, div_self'])
  rwa [map_div, div_eq_one, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at eq

end
end
end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
