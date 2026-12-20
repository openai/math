module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Module

/-!
 # Section estimates on cuts
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Module Function ModSh

variable {X Y Z : Scheme.{0}} {L M : X.Mod} {i : Y ⟶ X} {N : Y.Mod}
  {u : Map i.map𝒪 M N}

variable {k : Type} [Field k] {π : X ⟶ Sp k} {ρ : Y ⟶ Sp k}

/-- Linear connecting map, when using the adjunction to present the third term. -/
private lemma connecting {a : L.Hom M} (s : ShortExact a u.transpose)
    (w : i ≫ π = ρ) :
    letI := M.globModule π
    letI := N.globModule ρ
    letI := L.scalar π.spSections
    ∃ d : N.Sections →ₗ[k] L.H 1,
      Exact (u.sectionsOver w) d ∧ Exact d (a.H 1) := by
  let := N.globModule ρ
  let := (N.fwd i).globModule π
  let e := LinearEquiv.ofBijective ((N.counit i).sectionsOver w)
    (N.isPush_counit i).bijective_sections
  let D := e.symm.trans ((N.fwd i).hZeroLinear π.spSections)
  let := (N.fwd i).scalar π.spSections
  let := L.scalar π.spSections
  refine ⟨s.connLinear π.spSections (show (0:ℤ)+1 = 1 from rfl) ∘ₗ D.toLinearMap, fun v => ?_, fun z => ?_⟩
  · refine (s.les.right rfl (D v)).trans ?_
    change (∃ z, u.transpose.H 0 z = (N.fwd i).hZero (e.symm v)) ↔ _
    rw [M.hZero.surjective.exists]
    refine exists_congr fun t => ?_
    rw [u.transpose.H_hZero]
    refine (N.fwd i).hZero.injective.eq_iff.trans ?_
    refine e.eq_symm_apply.trans ?_
    rw [show e (u.transpose.sections t) = u.sections t from ?_]
    · rfl
    · ext p _; exact u.counitMod_transpose ..
  · exact (s.les.left (show (0:ℤ)+1 = 1 from rfl) z).trans D.surjective.exists

/-- Bound the codimension for one cut (or sequence of the same shape) via a
second, usually shorter, cut and H¹ vanishing. -/
lemma section_deficit {a : L.Hom M} (s : ShortExact a u.transpose) (w : i ≫ π = ρ)
    {M' : X.Mod} {a' : L.Hom M'} {N' : Z.Mod} {j : Z ⟶ X} {v : Map j.map𝒪 M' N'}
    (s' : ShortExact a' v.transpose) {ρ' : Z ⟶ Sp k} (w' : j ≫ π = ρ') (h : M'.Acyclic) :
    letI := M.globModule π
    letI := N.globModule ρ
    letI := N'.globModule ρ'
    Module.Finite k N.Sections → Module.Finite k N'.Sections →
      finrank k N.Sections ≤ finrank k (LinearMap.range (u.sectionsOver w)) +
        finrank k N'.Sections := by
  let := M.globModule π
  let := N.globModule ρ
  let := N'.globModule ρ'
  let := L.scalar π.spSections
  intro hf hf'
  obtain ⟨d, hd, -⟩ := connecting s w
  obtain ⟨d', -, hd'⟩ := connecting s' w'
  have surj : Surjective d' := Cx.surj_of_exact_zero (f := d'.toAddMonoidHom) hd' (h _ (by decide))
  have := Module.Finite.of_surjective d' surj
  rw [← d.finrank_range_add_finrank_ker, add_comm, hd.linearMap_ker_eq]
  exact Nat.add_le_add_left ((Submodule.finrank_le _).trans
    (LinearMap.finrank_le_finrank_of_surjective surj)) _

/-- Vanishing by Artin cut: a section divisible at every stalk must come
from the smaller twist. -/
lemma section_zero {A : X.Line} {t : X.Raw} (ht : A.Reg t)
    (hr : ∀ x : X, IsSMulRegular (M x) (t x)) (hn : Subsingleton (M.twist A⁻¹).Sections)
    (s : M.Sections) (h : ∀ x : X, ∃ y, s x () = t x • y) :
    s = 0 := by
  let i := X.cutι t
  have := ht.cut.closed
  have hi := (ht.cut.shortExact_cut ht hr (M.isBC_unit i)).injective_closed_sections
    ((M.twist A⁻¹).hZero.symm.injective.subsingleton)
  refine hi ?_
  rw [map_zero]
  ext x _
  obtain ⟨y,hy⟩ := h (i x)
  change M.unit i x (s (i x) ()) = 0
  rw [hy, LinearMap.map_smulₛₗ, show i.map𝒪 _ (t _) = 0 from congrFun ht.cut.eq_zero x, zero_smul]

lemma cut_sequence {A B C : X.Line} {t : X.Raw} {u : Map i.map𝒪 (M.twist B) N}
    (ht : A.Reg t) (hi : i.IsHypersurface t) (hu : u.IsBC)
    (hr : ∀ x : X, IsSMulRegular (M x) (t x)) (e : A⁻¹ * B = C) :
    ∃ a : (M.twist C).Hom (M.twist B), ShortExact a u.transpose :=
  ⟨_, (hi.shortExact_cut (M := M.twist B) ht hr hu).equiv_left
    (((M.twistTwist ..).trans (M.twistCongr e)).symm)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
