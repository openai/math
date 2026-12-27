module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Rigid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Principal

/-!
# Augmentation

Build the band on the trace kernel and apply rigidity.
Use differences in pairs of positions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open CategoryTheory Common P8.Quintic Fiber

local notation "Ω'" => Ω ℚ

variable (E : EC ℚ) (i : H →ₐ[ℚ] Ω')

local notation "Y" => Fiber.A E
local notation "W" => Fiber.X E


def turn : Multiplicative Five ≃* Gal(H/ℚ) where
  toEquiv := Multiplicative.toAdd.trans rot
  map_mul' _ _ := rot_add _ _

def wheel : GalAbs ℚ →* Multiplicative Five :=
  turn.symm.toMonoidHom.comp (GalAbs.quotient i).toMonoidHom

lemma onto : Function.Surjective (wheel i) :=
  turn.symm.surjective.comp (GalAbs.quotient_surjective _)

-- Define differences by their coordinates.
lemma edges :
    ∃ e : Five → Five → E.pts Ω' →+ (Y).pts Ω',
      ∀ a b x, kcoords E i (e a b x) = Pi.single a x - Pi.single b x := by
  have ex (a b) (x) := (kcoords_image E i (Pi.single a x - Pi.single b x)).mpr
    (by simp [Pi.single_apply, Finset.sum_sub_distrib])
  choose e he using ex
  exact ⟨fun a b => AddMonoidHom.mk' (e a b) fun x y => kcoords_injective E i (by
    rw [map_add, he, he, he, Pi.single_add, Pi.single_add]
    abel), he⟩

lemma coord_gal (σ : GalAbs ℚ) (x) (j) :
    kcoords E i (σ • x) j = σ • kcoords E i x (j - (wheel i σ).toAdd) := by
  refine kcoords_natural E i i σ.toAlgHom _ (fun z => ?_) x j
  change σ (i z) = i (turn (turn.symm _) z)
  rw [MulEquiv.apply_symm_apply]
  exact (GalAbs.quotient_apply i σ z).symm

lemma band :
    ∃ (R : Type) (_ : CommRing R) (_ : IsPrincipalIdealRing R),
      Nonempty (Band E.toAV Y (wheel i) R) := by
  obtain ⟨t, ht, coord_pow⟩ := shift E i
  obtain ⟨R,_,_,act,ζ,hζ⟩ := coefficient_ring t ht
  obtain ⟨e,he⟩ := edges E i
  have gal (σ : GalAbs ℚ) (x) : σ • e 0 1 x =
      e (wheel i σ).toAdd ((wheel i σ).toAdd + 1) (σ • x) := by
    apply kcoords_injective E i
    funext j
    rw [coord_gal, he, he]
    simp [smul_sub, Pi.single_apply, sub_eq_iff_eq_add', smul_ite]
  refine ⟨R, _, inferInstance, ⟨act, e 0 1, ?_, ?_, ?_⟩⟩
  · intro σ hσ x
    rw [gal, show (wheel i σ).toAdd = 0 from hσ, zero_add]
  · intro σ
    refine ⟨ζ ^ (wheel i σ).toAdd.val, fun x => kcoords_injective E i ?_⟩
    funext j
    rw [gal, map_pow, hζ, coord_pow, he, he, ZMod.natCast_zmod_val]
    simp [Pi.single_apply, sub_eq_iff_eq_add']
  · intro m _ S h x
    -- The adjacent pairs are Galois shifts.
    have adjacent (a) (y : E.Short m) : e a (a+1) y.val ∈ S := by
      obtain ⟨σ,hσ⟩ := onto i (Multiplicative.ofAdd a)
      have := h σ (E.ρₙ m σ⁻¹ y)
      rw [gal, hσ, GS.val_ρₙ, smul_inv_smul] at this
      exact this
    have far (a) (y : E.Short m) : e a 0 y.val ∈ S := by
      induction a using five_ind with
      | z =>
        rw [show e 0 0 y.val = 0 from kcoords_injective E i (by rw [he,sub_self,map_zero])]
        exact S.zero_mem
      | s a ih =>
        rw [show e (a+1) 0 y.val = e a 0 y.val - e a (a+1) y.val from
          kcoords_injective E i (by rw [map_sub, he, he, he]; abel)]
        exact S.sub_mem ih (adjacent a y)
    have dec : x.val = ∑ a, e a 0 (kcoords E i x.val a) := by
      apply kcoords_injective E i
      funext j
      simp [map_sum, he, Pi.single_apply, Finset.sum_sub_distrib, sum_kcoords]
    rw [dec]
    apply S.sum_mem
    intro a _
    exact far a ⟨_, ntors.mem_iff.mpr (by
      rw [← Pi.smul_apply, ← map_nsmul, ntors.smul_val, map_zero, Pi.zero_apply])⟩

def Full : Prop := ∀ p : Nat.Primes, Function.Surjective (E.ρₙ p)

lemma tables (h : Full E) (n : ℕ) [NeZero n] : Nonempty (Table E.toAV (wheel i) n) :=
  table _ _ E.dim_eq_one h fun σ =>
    (show ∀ x : Multiplicative Five, x ^ 5 = 1 by decide) _

lemma rigid (h : Full E) (B : AV ℚ) (hb : (Y).Isogenous B.toGS) : Nonempty ((Y).toGS ≅ B.toGS) := by
  let i : H →ₐ[ℚ] Ω' := IsAlgClosed.lift
  obtain ⟨_,_,_,b⟩ := band E i
  exact b.some.rigid (tables E i h) hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
