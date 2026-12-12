module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Spread
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
import OAI.NumberTheory.Transcendence.Groups.Affine.Independence

/-!
# OAI.NumberTheory.Transcendence degree from relations

If y lies in the fiber at x of a qbar-defined relation, then y has
transcendence degree over x at most the dimension of this fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]
variable {ι : Type} [Finite ι]

lemma orbitOver_dense {x : X} {a : ι → ℂ} (h : AlgebraicIndependent (fld x) a) :
    zcl (orbitOver x a) = univ := by
  rw [zcl_eq_zClosure]
  refine eq_univ_of_univ_subset ?_
  rw [← Groups.ai_iff_zClosureOver.mp h]
  refine Groups.zClosure_mono (iUnion₂_subset fun σ hσ => ?_)
  rw [image_singleton,singleton_subset_iff]
  let τ := hσ.algEquiv.restrictScalars qbar
  exact ⟨τ,(qconj_eq_self_iff ..).mpr (fun _ hz => hσ ⟨_,hz⟩),
    funext fun i => by rw [qconj_pi_apply,qconj_complex]; rfl⟩

lemma dimZ_orbitOver_le {x : X} {y : Y} {a : ι → ℂ}
    (ha : ∀ i, IsAlgebraic (fld (x,y)) (a i)) :
    dimZ (orbitOver x a) ≤ dimZ (orbitOver x y) := by
  obtain ⟨s,z,d,m,k⟩ := spread_finite (orbitOver_vec ha)
  let u := orbitOver x (y,a)
  have hi : Prod.fst '' u ⊆ orbitOver x y := by
    rintro _ ⟨_,⟨σ,hx,rfl⟩,rfl⟩
    exact ⟨σ,hx,by rw [qconj_prodMk]⟩
  have hj : orbitOver x a ⊆ Prod.snd '' u := by
    rintro _ ⟨σ,hx,rfl⟩
    exact ⟨_,⟨σ,hx,rfl⟩,by rw [qconj_prodMk]⟩
  refine (dimZ_mono hj).trans ((dimZ_image_le morph_snd u).trans
    (le_trans ?_ (dimZ_mono hi)))
  refine (morph_fst.dimZ_image_countable
    (z.preimage (((Morph.const x).prodMk morph_fst).prodMk morph_snd)) ?_ ?_).ge
  · rintro _ ⟨σ,hx,rfl⟩
    rw [qconj_prodMk]
    have := d σ m
    rwa [qconj_prodMk,qconj_prodMk,hx] at this
  · intro b _
    apply ((k (x,b)).countable.image (Prod.mk b)).mono
    rintro ⟨b',c⟩ ⟨h,(rfl : b' = b)⟩
    exact ⟨_,h,rfl⟩

lemma fldDep_of_dimZ_orbit {x : X} {y : Y} {d} (h : dimZ (orbitOver x y) ≤ d) :
    FldDep x y d := by
  intro a ha hi
  have := (dimZ_orbitOver_le ha).trans h
  rw [← dimZ_zcl,orbitOver_dense hi, dimZ_univ_pi_complex,Nat.card_fin] at this
  exact (Nat.not_succ_le_self _) this

lemma Defined.fldDep {s : Set (X × Y)} (hs : Defined s) {x y} (hm : (x,y) ∈ s)
    {d} (hd : dimZ {y' | (x,y') ∈ s} ≤ d) : FldDep x y d := by
  refine fldDep_of_dimZ_orbit ((dimZ_mono ?_).trans hd)
  rintro _ ⟨σ,hx,rfl⟩
  have := hs σ hm
  rwa [qconj_prodMk,hx] at this

lemma FldDep.algebraic {x : X} {y : Y} (h : FldDep x y 0)
    {z : ℂ} (hz : IsAlgebraic (fld (x,y)) z) : IsAlgebraic (fld x) z := by
  by_contra he
  exact h (fun _ => z) (fun _ => hz) ((algebraicIndependent_unique_type_iff (ι := Fin 1)).mpr he)

lemma FldDep.algebraic_mem {x : X} {y : Y} (h : FldDep x y 0)
    {z : ℂ} (hz : z ∈ fld y) : IsAlgebraic (fld x) z :=
  h.algebraic (isAlgebraic_algebraMap (A := ℂ) (R := fld (x,y)) ⟨z,qmorph_snd.fld_le (x,y) hz⟩)

lemma algebraic_of_finite_orbit {x : X} {z : ℂ} (h : (orbitOver x z).Finite) :
    IsAlgebraic (fld x) z :=
  (fldDep_of_dimZ_orbit (dimZ_eq_zero.mpr h).le).algebraic_mem (mem_fld_self _)

end OAI.AlgebraicGeometry.ZilberPink.AG
