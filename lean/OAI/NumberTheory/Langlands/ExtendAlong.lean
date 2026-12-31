module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Analysis.Complex.Circle
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Lift
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Operators
import OAI.NumberTheory.Langlands.DualBridge
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Extending compact-group types after pullback

For P8 (`lem:g-blocks`). Square strategy. D may itself be a stabilizer in a fiber product.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open BlochKato.GCC.Sameness Operators

variable {K A B D : Type}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Group A] [TopologicalSpace A] [DiscreteTopology A]
  [Group B] [TopologicalSpace B] [DiscreteTopology B]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]

private theorem interfer {G : Type} [Group G] [TopologicalSpace G]
    (X Y : URep G) (h : ∀ g, X.char g = Y.char g) :
    ∃ e : X.Space ≃ₗᵢ[ℂ] Y.Space, ∀ g v, e (X.act g v) = Y.act g (e v) := by
  rw [← URep.cl_eq_iff_isometric, URep.cl_eq_iff,
    X.rep_UNITARY.semisimple.iso_iff_char_eq Y.rep_UNITARY.semisimple,
    X.char_rep, Y.char_rep]
  exact funext h

/-- Extending a simple type after a square of homomorphisms.

* `K` compact, `A B` discrete.
* `D` compact, e.g. a subgroup of the fiber product; `j` includes the kernel there.
* `X` kernel type. Require `d` lands in its stabilizer.
* `split` all circle 2-cocycles on subgroups of `A` split after pullback to `B`.

Apply the lift criterion *on D itself*. There is a first equivariant extension to
`N := ker (π d)` just by restricting `X`. Now its extension obstruction lives
on a subgroup of `A`. Lifting gives the extension we want.
-/
public theorem FRep.extendAlong (π : K →* A) (cp : Continuous π) (i : B →* A)
    (split : ∀ (R : Subgroup A) (c : R → R → Circle),
      (∀ x y z, c x y * c (x*y) z = c y z * c x (y*z)) →
      ∃ b : R.comap i → Circle, ∀ x y, b x * b y = c ⟨i x,x.2⟩ ⟨i y,y.2⟩ * b (x*y))
    (d : D →* K) (f : D →* B) (cd : Continuous d) (cf : Continuous f)
    (comm : ∀ z, π (d z) = i (f z))
    (j : π.ker →* D) (dj : ∀ x, d (j x) = x) (fj : ∀ x, f (j x) = 1)
    (X : FRep ℂ π.ker) (hc : X.IsContinuous) (hs : X.Simple)
    (inv : ∀ (z : D) (x y : π.ker), d z * x * (d z)⁻¹ = y → X.char x = X.char y) :
    ∃ Y : FRep ℂ D, Y.IsContinuous ∧ X.Iso (Y.comp j) := by
  let p := π.comp d
  let R := p.range
  let N := p.ker
  have pc : Continuous p := cp.comp cd
  let q : D →* R := p.rangeRestrict
  let l : N →* π.ker := (d.comp N.subtype).codRestrict π.ker (fun x => x.property)
  have cl : Continuous l := (cd.comp continuous_subtype_val).subtype_mk _
  have jmem x : j x ∈ N := show π (d (j x)) = 1 from by rw [dj]; exact x.property
  have lj x : l ⟨_, jmem x⟩ = x := Subtype.ext (dj x)
  let i' : R.comap i →* R :=
    (i.comp (R.comap i).subtype).codRestrict R (fun x => x.property)
  let f' := f.codRestrict (R.comap i) fun x => show i (f x) ∈ R from ⟨x,comm x⟩
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (show IsClosed (π.ker : Set K)
      from isClosed_singleton.preimage cp).isCompact
  obtain ⟨U,hU⟩ := hc.unitary
  have us := hU.simple.mp hs
  have : Nontrivial U.Space := us.nontrivial
  let m := U.isom.comp l
  have cm : Continuous m :=
    (show Continuous U.isom from Operators.continuous_iff.mpr U.continuous_act).comp cl

  have compat (z : D) : ∃ a, Lift.Compat m z a := by
    let b : π.ker →* π.ker :=
      ((MulAut.conj (d z)).toMonoidHom.comp π.ker.subtype).codRestrict π.ker
        (fun x => Subgroup.Normal.conj_mem inferInstance _ x.property _)
    have cb : Continuous b :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    let V : URep π.ker :=
      ⟨U.dim,U.ρ.comp b,U.continuous_ρ.comp cb,fun _ => U.unitary _⟩
    obtain ⟨e,h⟩ := interfer U V (fun x => by
      change U.char x = U.char (b x)
      rw [← U.char_rep, ← hU.char]
      exact inv z _ _ rfl)
    refine ⟨e,fun x y eq => LinearIsometryEquiv.ext fun v => ?_⟩
    change e (U.act (l x) v) = U.act (l y) (e v)
    rw [h]
    have : b (l x) = l y := Subtype.ext (by
      change d z * d x * (d z)⁻¹ = d y
      rw [← map_mul,eq,map_mul,mul_inv_cancel_right])
    rw [← this]
    rfl

  have cz (a : U.Space ≃ₗᵢ[ℂ] U.Space) (ha : ∀ x, a * m x = m x * a) :
      a ∈ Set.range (scalar U.Space) := by
    have ak x : a * U.isom x = U.isom x * a := by
      rw [← lj x]; exact ha _
    obtain ⟨r,h⟩ := us.exists_smul_of_commutes a.toLinearEquiv.toLinearMap
      (fun x => LinearMap.ext (by have := DFunLike.congr_fun (ak x); exact this))
    exact in_scalar a r (DFunLike.congr_fun h)
  obtain ⟨M,cM,hM⟩ := Lift.extendOver q (pc.subtype_mk _) p.rangeRestrict_surjective
    N ((isOpen_discrete {1}).preimage pc)
    (fun x hx => congrArg Subtype.val (show q x = 1 from hx))
    m cm compat _ scalar_cont scalar_inj scalar_central cz i'
    (fun c _ h => (split R c h).imp fun _ e => ⟨continuous_of_discreteTopology,e⟩)
    (.id D) continuous_id f' (cf.subtype_mk _) (fun z => Subtype.ext (comm z))

  let act : D →* Module.End ℂ U.Space := {
    toFun := fun z => (M z).toLinearEquiv.toLinearMap
    map_one' := LinearMap.ext fun v => by rw [map_one]; rfl
    map_mul' := fun _ _ => LinearMap.ext fun v => by rw [map_mul]; rfl
  }
  refine ⟨.of act,fun v a =>
    (LinearMap.continuous_of_finiteDimensional (a : U.Space →ₗ[ℂ] ℂ)).comp
      (Operators.continuous_iff.mp cM v),
    hU.trans ?_⟩
  have he x : M (j x) = U.isom x := by
    rw [hM _ (Subtype.ext (fj _)) ⟨_, jmem x⟩ rfl]
    exact congrArg U.isom (lj _)
  have hm : act.comp j = U.act :=
    MonoidHom.ext fun x => LinearMap.ext (by have := DFunLike.congr_fun (he x); exact this)
  change U.rep.Iso (.of (act.comp j))
  rw [hm]
  exact .refl _

end OAI.NumberTheory.Langlands
