module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.FieldData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops

import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv

/-!
# Independence of the chart models on Tate modules

The specification of the field and rotation is unique. Two models
of the opening fourfold in the sense of the chart conditions have
isomorphic Galois modules of geometric points; hence the same
Tate representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open Common P8.Quintic
open BirchSwinnertonDyer.BSDSpec.Quintic (FieldData Model Kernel)
open scoped RepNotation

lemma field_eq {H' : IntermediateField ℚ ℂ} (d : FieldData H') : H' = H :=
  d.gen.trans (by rw [d.root, ← fieldData.root]; exact fieldData.gen.symm)

lemma rot_eq (d : FieldData H) : d.rot = fieldData.rot := by
  have b : d.b = fieldData.b := Subtype.ext (d.root.trans fieldData.root.symm)
  have one : d.rot 1 = fieldData.rot 1 := by
    have h : (d.rot 1).toAlgHom = (fieldData.rot 1).toAlgHom :=
      ext_on_B ℚ (by
        change d.rot 1 fieldData.b = fieldData.rot 1 fieldData.b
        rw [fieldData.step, ← b, d.step])
    have e := DFunLike.congr_fun h
    exact AlgEquiv.ext e
  refine Equiv.ext fun a => ?_
  induction a using five_ind with
  | z =>
    apply mul_right_cancel (b := d.rot 1)
    rw [← d.add, one, ← fieldData.add, zero_add, one]
  | s a ih => rw [d.add, fieldData.add, ih, one]

local notation "Ω" => AlgebraicClosure ℚ

lemma charts {F F' A A' : GS ℚ} {d d' : FieldData H}
    (m : Model F.spec) (m' : Model F'.spec)
    (n : Kernel d F.spec A.spec) (n' : Kernel d' F'.spec A'.spec) :
    ∃ e : A.pts Ω ≃+ A'.pts Ω, ∀ (g : GalAbs ℚ) x, e (g • x) = g • e x := by
  classical
  let i : H →ₐ[ℚ] Ω := IsAlgClosed.lift
  let c : F.pts Ω ≃+ F'.pts Ω := (m.chart Ω).trans (m'.chart Ω).symm
  have cm (x) : m'.chart Ω (c x) = m.chart Ω x := AddEquiv.apply_symm_apply _ _
  have c_gal (g : GalAbs ℚ) (x) : c (g • x) = g • c x := by
    apply (m'.chart Ω).injective
    rw [cm]
    exact (m.natural g.toAlgHom x).trans (by rw [← cm]; exact (m'.natural _ _).symm)
  let a : A.pts Ω →+ (Five → F.pts Ω) := n.chart i
  let b : A'.pts Ω →+ (Five → F'.pts Ω) := n'.chart i
  have ex (x) : ∃ y, b y = fun j => c (a x j) := by
    have sum : ∑ j, a x j = 0 := (n.image i _).mp ⟨_,rfl⟩
    exact (n'.image i _).mpr (by rw [← map_sum c (a x), sum, map_zero])
  choose e he using ex
  have bi : Function.Injective b := n'.injective i
  have bij : Function.Bijective e := by
    constructor
    · intro x y h
      have t := congrArg b h
      rw [he, he] at t
      exact n.injective i (funext fun j => c.injective (congrFun t j))
    · intro y
      have sum : ∑ j, b y j = 0 := (n'.image i _).mp ⟨_,rfl⟩
      obtain ⟨x,hx⟩ : ∃ x, a x = fun j => c.symm (b y j) :=
        (n.image i _).mpr (by rw [← map_sum c.symm (b y), sum, map_zero])
      exact ⟨x, bi (by rw [he, hx]; funext j; rw [AddEquiv.apply_symm_apply])⟩
  have add (x y) : e (x+y) = e x + e y := bi (by
    rw [map_add, he, he, he, map_add]; funext j; exact map_add _ _ _)
  refine ⟨⟨Equiv.ofBijective e bij, add⟩, fun g x => bi ?_⟩
  obtain ⟨s,hs⟩ := fieldData.rot.surjective (GalAbs.quotient i g)
  have side (D : FieldData H) (z) : g.toAlgHom (i z) = i (D.rot s z) := by
    rw [rot_eq, hs, GalAbs.quotient_apply]; rfl
  funext j
  have ga : a (g • x) j = g • a x (j - s) := n.natural _ _ _ _ (side d) _ _
  have gb : b (g • e x) j = g • b (e x) (j - s) := n'.natural _ _ _ _ (side d') _ _
  change b (e _) j = b (g • e x) j
  rw [gb, he, he]
  exact (congrArg c ga).trans (c_gal _ _)

lemma geometric_tate {A A' : GS ℚ} (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (h : ∃ e : A.pts Ω ≃+ A'.pts Ω, ∀ (g : GalAbs ℚ) x, e (g • x) = g • e x) :
    Nonempty (A.ρVC ℓ ≃ᵣ A'.ρVC ℓ) := by
  obtain ⟨e,he⟩ := h
  let u : A.ρT ℓ ≃ᵣ A'.ρT ℓ := .ofLinearEquiv
    (.ofLinearMap (Tate.map e.toAddMonoidHom) (Tate.map e.symm.toAddMonoidHom)
      (LinearMap.ext fun _ => Tate.ext fun _ => e.apply_symm_apply _)
      (LinearMap.ext fun _ => Tate.ext fun _ => e.symm_apply_apply _))
    (fun g _ => Tate.ext fun _ => he g _)
  exact ⟨(u.baseChangeEquiv ℚ_[ℓ]).baseChangeEquiv ℂ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
