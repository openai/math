module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupComponents
import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Compact-mod-commutator implies finite modulo subgroup

Adapts (modified code) `OAI.NumberTheory.Transcendence.MixedTate.Jets.Tensor` from this project;
there the subgroup is derived in a connected reductive group.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

lemma finite_range_factors {X Y Z : Type*} (f : X → Y) (h : (range f).Finite)
    (g : X → Z) (e : Function.FactorsThrough g f) : (range g).Finite := by
  have := h.to_subtype
  apply (finite_range fun y : range f => g y.property.choose).subset
  rintro _ ⟨x,rfl⟩
  let y : range f := ⟨_,x,rfl⟩
  exact ⟨y,e y.property.choose_spec⟩

namespace QGrp
open scoped commutatorElement Matrix.Norms.Elementwise

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma finite_coord {X : Type} (x : X → GL n ℂ)
    (hx : ∀ t, x t ∈ (GeneralLinearGroup.map (algebraMap ℤ ℂ)).range)
    {f : GL n ℂ → ℂ} (hf : Regular f) (hr : EquivariantOver ℚ f)
    {K : Set ℂ} (hc : IsCompact K) (hk : ∀ t, f (x t) ∈ K) :
    (Set.range (f ∘ x)).Finite := by
  let U : Subgroup (GL n ℂ) := ⊤
  obtain ⟨d,hd⟩ := exists_denom_of_rcoords (G := U) definedOver_subgroup_top
    ⟨_, (hf.comp regular_subtype_val).mem_rcoords (hr.restrict U)⟩
  let M := ((d.val : ℂ) * ·) '' K
  have hm : ((Int.cast : ℤ → ℂ) ⁻¹' M).Finite :=
    (Complex.isClosedEmbedding_intCast.isCompact_preimage
      (hc.image (continuous_const.mul continuous_id))).finite_of_discrete
  refine (hm.image (fun z : ℤ => (z : ℂ) / d.val)).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (a : ℂ) = d.val * f (x t) :=
    Subring.mem_bot.mp (hd ⟨x t,trivial⟩ (hx t))
  have dne : (d.val : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.prop)
  exact ⟨a, ⟨_,hk t,ha.symm⟩, by beta_reduce; rw [ha,mul_div_cancel_left₀ _ dne]; rfl⟩

private lemma fixes_tensor {H : Subgroup (GL n ℂ)} (e : TensorExpr) (v : e.idx n → ℂ)
    (he : ∀ g, g ∈ H ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v) :
    ⁅H,H⁆ ≤ (MulAction.stabilizer _ v).comap e.eval := by
  refine Subgroup.commutator_le.mpr (fun a ha b hb => ?_)
  have hsym : (e.eval (a⁻¹ * b⁻¹)).val *ᵥ v = (e.eval (b⁻¹ * a⁻¹)).val *ᵥ v := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((he _).mp (inv_mem ha))
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp ((he _).mp (inv_mem hb))
    simp only [map_mul, Units.val_mul, ← mulVec_mulVec, ← hc, ← hd, mulVec_smul]
    rw [smul_comm]
  change (e.eval ⁅a,b⁆).val *ᵥ v = v
  rw [commutatorElement_def, mul_assoc (a*b), map_mul, Units.val_mul, ← mulVec_mulVec, hsym,
    mulVec_mulVec, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev, mul_inv_cancel,
    map_one, Units.val_one, one_mulVec]

theorem QSub.finite_mod {G : QGrp} (S : G.QSub) {X : Type} (a : X → G)
    (ha : ∀ x, a x ∈ G.pts ℤ) {K} (hc : IsCompact K)
    (hk : ∀ x, ∃ b ∈ ⁅S.inside,S.inside⁆, a x * b ∈ K)
    {Y : Type*} (p : X → Y) (hp : ∀ x y, (a x)⁻¹ * a y ∈ S.inside → p x = p y) :
    (Set.range p).Finite := by
  obtain ⟨e,v,-,hv,-,he⟩ := chevalley_line _ _ S.closed S.rational
  let f (x : GL G.n ℂ) := e.eval x • v
  have hf : Regular f := e.regular_eval.smul regular_const
  have hr : EquivariantOver ℚ f := by
    intro σ h x
    unfold f
    rw [twist_gl_smul, hv σ h, e.equivariant_eval ℚ σ h]
  have hk' (x : X) : f (a x).val ∈ (fun g : G => f g.val) '' K := by
    obtain ⟨b,hb,hx⟩ := hk x
    have hb' : e.eval b.val • v = v := by
      apply fixes_tensor e v he
      have h : b.val ∈ ⁅S.inside,S.inside⁆.map G.sub.subtype := ⟨b,hb,rfl⟩
      rw [Subgroup.map_commutator] at h
      exact Subgroup.commutator_mono ((Subgroup.map_le_iff_le_comap).mpr le_rfl)
        ((Subgroup.map_le_iff_le_comap).mpr le_rfl) h
    exact ⟨_, hx, by beta_reduce; unfold f; rw [Subgroup.coe_mul,map_mul,mul_smul,hb']⟩
  have hi (i) : (Set.range fun x => f (a x).val i).Finite := by
    refine finite_coord _ ha (hf.apply i) ?_
      ((hc.image (hf.continuous_euclidean.comp continuous_subtype_val)).image (continuous_apply i))
      (fun x => ⟨_,hk' x,rfl⟩)
    exact fun σ h x => congrFun (hr σ h x) i
  refine finite_range_factors (fun x => f (a x).val) ?_ _ ?_
  · exact (Set.Finite.pi' hi).subset (by rintro _ ⟨x,rfl⟩ i; exact ⟨x,rfl⟩)
  · intro x y h
    apply hp
    apply (he ((a x).val⁻¹ * (a y).val)).mpr
    change e.eval ((a x).val⁻¹ * (a y).val) • v ∈ ℂ ∙ v
    dsimp only [f] at h
    rw [map_mul,map_inv,mul_smul,← h,inv_smul_smul]
    exact Submodule.mem_span_singleton_self _

theorem finite_compact {G : QGrp} {X : Type} (a : X → G)
    (ha : ∀ x, a x ∈ G.pts ℤ) {K} (hc : IsCompact K) (hk : ∀ x, a x ∈ K) :
    (Set.range a).Finite :=
  QSub.finite_mod ⊥ a ha hc (fun x => ⟨1,one_mem _,by simpa using hk x⟩) _ fun x y h =>
    inv_mul_eq_one.mp ((QSub.mem_bot _).mp h)
