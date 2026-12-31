module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Polar
public import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Peeling a simple layer off a symmetric self-duality
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Function

variable {k G : Type} [Field k] [Group G] {χ : G →* k} {X Y : FRep k G}

namespace Polar
variable (p : Polar X χ 1)

lemma symm (x y) : p.b x y = p.b y x := by simpa using p.swap x y

/-- Descend to quotient by radical. -/
private lemma desc {q : X.Hom Y} (hq : Surjective q)
    (ker : ∀ x, q x = 0 ↔ ∀ y, p.b x y = 0) : Polarizable Y χ 1 := by
  obtain ⟨i,hi⟩ := LinearMap.exists_rightInverse_of_surjective q.toLinearMap
    (LinearMap.range_eq_top.mpr hq)
  have qi (y) : q (i y) = y := LinearMap.congr_fun hi y
  let b := p.b.compl₁₂ i i
  have eq (x y) : p.b (i (q x)) y = p.b x y := by
    rw [← sub_eq_zero,← LinearMap.sub_apply,← map_sub]
    apply (ker _).mp
    rw [map_sub,qi,sub_self]
  have pull (x y) : b (q x) (q y) = p.b x y := by
    change p.b _ _ = _
    rw [eq,p.symm,eq,p.symm]
  have move (g x y) : b (Y.ρ g x) (Y.ρ g y) = χ g * b x y := by
    obtain ⟨x,rfl⟩ := hq x
    obtain ⟨y,rfl⟩ := hq y
    rw [← q.comm,← q.comm,pull,pull,p.move]
  let p' : Polar Y χ 1 := ⟨b,fun x y => p.swap ..,move⟩
  refine ⟨p',p'.nd_iff.mpr fun x hx => ?_⟩
  obtain ⟨x,rfl⟩ := hq x
  exact (ker _).mpr fun y => (pull x y).symm.trans (hx _)


variable (S : X.Subrep)

private def ontoDual : X.Hom ((X.sub S).dual.twist χ) :=
  FRep.Hom.mk' _ _ (p.b.compl₂ (X.subtype S).toLinearMap) fun g x =>
    LinearMap.ext fun y => by
      change p.b _ _ = χ g * p.b x (X.subtype S ((X.sub S).ρ g⁻¹ y))
      rw [← p.move, ← (X.subtype S).comm,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl

private lemma surj (nd : p.ND) : Surjective (p.ontoDual S) := by
  intro y
  obtain ⟨e,eq⟩ := LinearMap.exists_extend (p := S.toSubmodule) y
  obtain ⟨x,rfl⟩ := nd.surjective e
  exact ⟨x,eq⟩

private lemma perp_perp (nd : p.ND) (x) :
    x ∈ S ↔ ∀ y : X.sub (p.ontoDual S).ker, p.b x y.val = 0 := by
  let B : LinearMap.BilinForm k X := p.b
  have h1 : B.Nondegenerate :=
    ⟨p.nd_iff.mp nd,fun x g => p.nd_iff.mp nd x (fun y => (p.symm ..).trans (g y))⟩
  have h2 : B.IsRefl := fun x y h => (p.symm ..).trans h
  have ker (y) : y ∈ B.orthogonal S.toSubmodule ↔ (p.ontoDual S) y = 0 := by
    constructor
    · exact fun h => LinearMap.ext fun z => (p.symm ..).trans (h _ z.property)
    · exact fun h z hz => (p.symm ..).trans (LinearMap.congr_fun h ⟨z,hz⟩)
  change x ∈ S.toSubmodule ↔ _
  rw [← B.orthogonal_orthogonal h1 h2 S.toSubmodule]
  exact ⟨fun h y => (p.symm ..).trans (h _ ((ker _).mpr y.property)),
    fun h y hy => (p.symm ..).trans (h ⟨_,(ker _).mp hy⟩)⟩

end Polar

lemma Polarizable.peel (h : Polarizable X χ 1) (pos : 0 < X.dim) :
    ∃ (U W : FRep k G), U.Simple ∧ U.Embeds X ∧ W.SES X (U.dual.twist χ) ∧
      ((Polarizable U χ 1 ∧ Polarizable W χ 1) ∨
        ∃ Z, U.SES W Z ∧ Polarizable Z χ 1) := by
  obtain ⟨p,nd⟩ := h
  obtain ⟨S,s⟩ := X.exists_simple_sub pos
  let U := X.sub S
  let f := p.ontoDual S
  let W := X.sub f.ker
  let u := p.pull (X.subtype S)
  let w := p.pull (X.subtype f.ker)
  have r (x : W) : x.val ∈ S ↔ ∀ y, w.b x y = 0 :=
    p.perp_perp S nd _
  refine ⟨U,W,s,(X.ses_sub_quot S).embeds,(f.shortExact_ker (p.surj S nd)).ses,?_⟩
  by_cases zero : u.hom = 0
  · right
    have inc (x : U) : x.val ∈ f.ker := by
      change u.hom x = 0
      rw [zero]
      rfl
    let i : U.Hom W := (X.subtype S).codRestrict _ inc
    have hi : Injective i := fun x y e => Subtype.ext (congrArg (fun z : W => z.val) e)
    refine ⟨_,(i.shortExact_range hi).ses,w.desc (W.mkQ_surjective _) (fun x => ?_)⟩
    rw [← r,W.mkQ_eq_zero]
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,
      fun g => ⟨⟨_,g⟩,Subtype.ext rfl⟩⟩
  · left
    have inj := s.injective zero
    refine ⟨⟨u,inj⟩,w,w.nd_iff.mpr fun x g => ?_⟩
    have e : (⟨x.val,(r x).mpr g⟩ : U) = 0 :=
      inj (by rw [map_zero]; exact x.property)
    exact Subtype.ext (congrArg (fun y : U => y.val) e)

end OAI.NumberTheory.Langlands.BlochKato.Poly
