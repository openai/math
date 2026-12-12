module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.GaloisParameters
import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricFlags
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Galois packet of a torus cocharacter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Operand

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Operand

private lemma finite_tag (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Algebra E ℂ] [IsScalarTower ℚ E ℂ] :
    ∃ b : ℂ, Finite (Index b) ∧ ∀ σ : GalC, σ b = b → Fixes σ E := by
  let p := Field.powerBasisOfFiniteOfSeparable ℚ E
  let g := IsScalarTower.toAlgHom ℚ E ℂ
  let r (σ : GalC) := (Fixes.rat σ).algEquiv.toAlgHom.comp g
  refine ⟨g p.gen,?_,fun σ h => DFunLike.congr_fun
    (show r σ = g from p.algHom_ext h)⟩
  exact (finite_range (fun h : E →ₐ[ℚ] ℂ => h p.gen)).subset
    (range_subset_iff.mpr fun σ => ⟨r σ,rfl⟩)

variable {G : QGrp} (m : ℂˣ →* G)

private lemma field (ht : IsTorus G.sub) (hm : Regular m) :
    ∃ b, Finite (Index b) ∧ ∀ σ : GalC, σ b = b →
      ∀ t, G.gal σ (m t) = m (twist σ t) := by
  let s := {p : ℂˣ × GL G.n ℂ | (m p.1).val = p.2}
  have d : DefinedOver qbar s := by
    rintro σ hs ⟨t,x⟩ (e : (m t).val = x)
    subst x
    exact congrArg Subtype.val (QGrp.tor_cochar ht m hm σ hs t).symm
  obtain ⟨E,f,h⟩ := ((hm.subtype_val.comp regular_fst).zClosed_eq
    regular_snd).definedOver_finite ℚ d
  obtain ⟨b,fin,a⟩ := finite_tag E
  refine ⟨b,fin,fun σ e t => Subtype.ext ?_⟩
  exact Eq.symm (h σ (a σ e) (x := (t,(m t).val)) rfl)

private lemma gal_trans (σ τ) (g : G) :
    G.gal (RingEquiv.trans σ τ) g = G.gal τ (G.gal σ g) :=
  Subtype.ext (twist_trans ..)

lemma family (ht : IsTorus G.sub) (hm : Regular m) :
    ∃ b, Finite (Index b) ∧ ∃ F : Index b → ℂˣ →* G,
      F (main b) = m ∧ (∀ i, Regular (F i)) ∧
      ∀ σ i t, G.gal σ (F i t) = F (perm σ i) (twist σ t) := by
  obtain ⟨b,fin,h⟩ := field m ht hm
  choose a e using fun i : Index b => i.property
  let F (i) : ℂˣ →* G :=
    { toFun := fun t => G.gal (a i) (m (twist (a i).symm t))
      map_one' := by rw [twist_one,map_one,G.gal_one]
      map_mul' := by intros; rw [twist_mul,map_mul,G.gal_mul] }
  have key (i : Index b) (σ : GalC) (hs : σ b = i.val) (t) :
      F i (twist σ t) = G.gal σ (m t) := by
    change G.gal _ (m _) = _
    rw [← twist_trans,← h]
    · rw [gal_trans]
      exact Subtype.ext (twist_twist_symm ..)
    exact ((a i).symm_apply_eq.mpr (hs.trans (e i).symm))
  refine ⟨b,fin,F,MonoidHom.ext fun t => ?_,?_,?_⟩
  · have k := key (main b) (.refl ℂ) rfl t
    rw [twist_refl] at k
    exact k.trans (Subtype.ext (twist_refl _))
  · intro i; exact (hm.subtype_val.conjugate (a i)).subtype_mk _
  intro σ i t
  rw [← twist_twist_symm (a i) t,key _ _ (e i), ← twist_trans,key,gal_trans]
  exact congrArg σ (e i)
