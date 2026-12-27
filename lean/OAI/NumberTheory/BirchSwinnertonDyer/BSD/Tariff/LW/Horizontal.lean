module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.TateTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Strim
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Height

/-!
# Lang–Weil: horizontal case
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

section
variable (K)
variable {L k : Type} [Field L] [NumberField L] [Field k] [Algebra K k] [Algebra L k]

private theorem through (h : algebraicClosure L k = ⊥) :
    ∃ _ : Algebra K L, IsScalarTower K L k := by
  have : CharZero k := charZero_of_injective_ringHom (algebraMap K k).injective
  obtain ⟨i, hi⟩ := Moon.through_ring (algebraMap K k) (algebraMap L k)
    (algebraMap L k).injective fun a => by
      apply IntermediateField.mem_bot.mp
      rw [← h, mem_algebraicClosure_iff']
      have : IsIntegral ℚ (algebraMap K k a) :=
        (Algebra.IsIntegral.isIntegral a).map (IsScalarTower.toAlgHom ℚ K k)
      exact this.tower_top
  let := i.toAlgebra
  exact ⟨_, IsScalarTower.of_algebraMap_eq' hi.symm⟩

private theorem constants [Algebra K L] [IsScalarTower K L k]
    (h : algebraicClosure L k = ⊥) :
    Nonempty (algebraicClosure K k ≃ₐ[K] L) := by
  rw [algebraicClosure.eq_restrictScalars_of_isAlgebraic K L k, h]
  exact ⟨(IntermediateField.botEquiv L k).restrictScalars K⟩

omit [NumberField K] [NumberField L] [Algebra L k] in
private theorem fixed_equiv [Algebra K L] (i : k ≃ₐ[K] L) (σ : Galois K) :
    Nonempty (fixedEmb k σ ≃ fixedEmb L σ) := by
  refine ⟨(i.arrowCongr .refl).subtypeEquiv fun ι => ?_⟩
  exact i.symm.surjective.forall

end

private theorem height [FiniteTypeZ X] {Y : Scheme.{0}} [FiniteTypeZ Y]
    (i : Y ⟶ X) [IsImmersion i] (y : Y) :
    Order.height (i y) = Order.height y := by
  refine le_antisymm (Geo.height_map _ _) ?_
  refine Order.height_le_height_apply_of_strictMono _ (fun a b lt => ?_) _
  have le {a b : Y} : i a ≤ i b ↔ a ≤ b := i.isEmbedding.isInducing.specializes_iff
  exact lt_of_le_not_ge (le.mpr lt.le) (mt le.mp lt.not_ge)

omit [NumberField K] in
private theorem forget_generic {L k : Type} [Field L] [Field k]
    [Algebra K k] [Algebra L k] [Algebra K L] [IsScalarTower K L k] :
    Spec.map (CommRingCat.ofHom (algebraMap L k)) ≫ generic L ≫ forget K L =
      Spec.map (CommRingCat.ofHom (algebraMap K k)) ≫ generic K := by
  simp only [generic, forget, ← Spec.map_comp]
  congr 1
  ext a
  exact (IsScalarTower.algebraMap_apply K L k a).symm

open Moon Moon.Land Moon.Tate

private theorem dim_base (K : Type) [Field K] [NumberField K] :
    dim (base K) = 1 := Geo.dim_spec_integer _

variable [FiniteTypeZ X]

theorem dense (F : Frame K) (d : ℕ) (f : X ⟶ base K) :
    Dense F d f := by
  intro x h high U op hx
  let k : Type := X.residueField x
  let : Field k := inferInstanceAs (Field (X.residueField x))
  let : Algebra K k := h.choose.toAlgebra
  have hex : X.fromSpecResidueField x ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap K k)) ≫ generic K := h.choose_spec
  have : CharZero k := charZero_of_injective_ringHom (algebraMap K k).injective
  obtain ⟨W, n, z, _, wn, zn, model⟩ := stratum x ⟨U, op⟩ hx
  change Model (k := k) z at model
  have := model.ft
  have : Countable k := model.countable
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := Common.padicComplex ℓ
  have ne : ringChar k ≠ ℓ := by rw [ringChar.eq_zero]; exact ℓ.prop.ne_zero.symm
  obtain ⟨L, _, _, _, Y, B, _, _, η, θ, g, m, e, M, _, Hm, s, packet⟩ :=
    packet_theorem.packet (k := k) model ne (input (k := k) z)
  have : CharZero L := CharZero.of_module k
  rcases s.base with ⟨_, _⟩ | ⟨_, j, _, θj⟩
  · exact (not_finite L).elim
  change θ.scm ≫ j = generic L at θj
  obtain ⟨_, tower⟩ := through K s.closed
  have := s.model.integral
  have := s.model.dominant
  let i := m ≫ n
  have ηi : η.scm ≫ i = X.fromSpecResidueField x := by
    rw [← zn, ← Hm, Category.assoc]
  have hc : i ≫ f = g.scm ≫ j ≫ forget K L := by
    apply ext_of_isDominant η.scm
    rw [← Category.assoc, ηi, hex, ← Category.assoc, ← comp_scm, s.comm, comp_scm,
      Category.assoc, specMap_scm, ← Category.assoc θ.scm, θj, forget_generic]
  let y : Y.scm := η.scm (default : Spec (.of k))
  have hy (z : Y.scm) : y ⤳ z :=
    specializes_iff_mem_closure.mpr ((s.model.generic default).symm ▸ trivial)
  have ey : i y = x := by
    dsimp only [y]
    rw [← Scheme.Hom.comp_apply, ηi]
    exact Scheme.fromSpecResidueField_apply x default
  have hj : zero L ∈ Set.range j :=
    ⟨θ.scm (default : Spec (.of L)), by
      rw [← Scheme.Hom.comp_apply, θj]
      apply generic_apply⟩
  have mem : x ∈ Set.range i := ⟨y, ey⟩
  have cl : Set.range i ⊆ closure {x} := by
    rintro _ ⟨z, rfl⟩
    rw [← ey]
    exact specializes_iff_mem_closure.mp ((hy z).map i.continuous)
  have := s.base.model.integral
  have := s.affB
  have : FiniteTypeZ (base L) := (Base.integers L).model.ft
  have ht : Order.height x = (e+1 : ℕ) := by
    rw [← ey, height, Geo.height_dense y hy, s.chart.dim_eq, Geo.dim_flat_qf j, dim_base]
  obtain ⟨c, pos, error⟩ := estimate s packet
  have prof : Profile L F h e (Set.range i) :=
    ⟨ht, mem, cl, fixed_equiv K (constants K s.closed).some,
      profile_error i _ _ hj hc pos error⟩
  refine ⟨_, i.isLocallyClosed_range, mem, Set.subset_inter cl ?_, prof.good high⟩
  rintro _ ⟨z, rfl⟩
  exact wn ⟨_, rfl⟩

/-! ## Point estimate -/

variable {U : Scheme.{0}}

/-- Counting the complement of an open. -/
theorem complement (F : Frame K) {d : ℕ} {f : X ⟶ base K}
    (j : U ⟶ X) [IsOpenImmersion j] (h : Thin d f (Set.range j)ᶜ) :
    Ready d f (Set.range j)ᶜ ∧ ∀ C, Charge d f (Set.range j)ᶜ C →
      (fun v => (density d f (F.index v) : ℂ) - density d (j ≫ f) (F.index v) -
        C.char (F.frob v)⁻¹ / F.q v) =O[cofinite] scale F := by
  have l := closed (dense F d f) j.isOpenEmbedding.isOpen_range.isClosed_compl h
  refine ⟨⟨finite_samples f, l.finite, l.charge⟩, fun C hc => ?_⟩
  refine (Asymptotics.isBigO_of_le _ ?_).trans l.bound
  intro v
  rw [err, main, hc.2, ← Complex.ofReal_sub, density_diff, ← Complex.norm_real]
  push_cast
  exact le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW
