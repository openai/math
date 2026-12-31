module

public import OAI.NumberTheory.Langlands.Duality.GlobalEuler.GlobalAPI
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Langlands.Duality.Comparison
import OAI.NumberTheory.Langlands.Duality.Fixed

/-! Global Euler input via S-unit logarithmic lattice -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Langlands

open ModSeq Langlands.FRep

/-- Consequences needed from S-unit theorem. -/
@[expose] def UnitLattice : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] (T : Set (Place L)),
    T.Finite → (∀ v, Place.infinite v ∈ T) →
    Module.Finite ℤ (Additive (sUnits T)) ∧
    Module.finrank ℤ (Additive (sUnits T) × ℤ) = Nat.card T ∧
    ∃ i : Additive (sUnits T) × ℤ →+ (T → ℝ),
      Submodule.span ℝ (Set.range i) = ⊤ ∧
      ∀ (e : L ≃+* L) (x y : Additive (sUnits T)), e ↑x.toMul.val = ↑y.toMul.val →
        ∀ n (w v : T), w.val.restrict e.toRingHom = v.val → i (y,n) w = i (x,n) v

/-- Transitivity and decomposition needed from localization theory. -/
@[expose] def Decomposition : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (f : K →+* L), f.IsGalois →
    ∀ (e : L →+* AlgClosure K), (∀ x, e (f x) = algebraMap _ _ x) →
    ∀ (q : AbsGal K →* f.Gal), (∀ g x, e (q g x) = g (e x)) →
    ∀ v : Place K, ∃ w : Place L, w.restrict f = v ∧
      (∀ u : Place L, u.restrict f = v → ∃ g : f.Gal, w.restrict g.toRingHom = u) ∧
      ∀ g : f.Gal, w.restrict g.toRingHom = w ↔ ∃ a, q (v.loc.galMap a) = g

private theorem local_hom {G I J k : Type} [Field k] [Group G] [Finite I] [Fintype J]
    [MulAction G I]
    {H : J → Type} [∀ j, Group (H j)]
    (P : FRep k G) (r : ∀ j, H j →* G) (t : J → I)
    (cover : ∀ i, ∃ (g : G) (j : J), g • t j = i)
    (sep : ∀ (g : G) j j', g • t j = t j' → j = j')
    (stab : ∀ (g : G) j, g • t j = t j ↔ ∃ a, r j a = g) :
    (perm k G I).homDim P = ∑ j, (P.comp (r j)).h0 := by
  let S (j : J) : Submodule k P := {
    carrier := {x | ∀ g, P.ρ (r j g) x = x}
    zero_mem' _ := map_zero _
    add_mem' hx hy g := by rw [map_add, hx, hy]
    smul_mem' a _ hx g := by rw [map_smul, hx]
  }
  rw [homDim_perm P t S cover sep]
  · exact Finset.sum_congr rfl fun j _ =>
      (Duality.homDim_one (P.comp _) (S j) (fun _ => Iff.rfl)).symm
  · intro j x
    constructor
    · intro hx g hg
      obtain ⟨a,rfl⟩ := (stab g j).mp hg
      exact hx a
    · exact fun h a => h _ ((stab _ _).mpr ⟨a,rfl⟩)


theorem globalEuler_of (units : UnitLattice) (decomp : Decomposition) : GlobalEuler := by
  constructor
  intro p hp K L _ _ _ _ f gal e he q hq S hS T hT σ hσ s P hP
  have : Finite f.Gal := by
    let := f.toAlgebra
    exact RingHom.Finite.gal (inferInstanceAs (FiniteDimensional K L))
  have ft : T.Finite := by
    rw [show T = _ from Set.ext hT]
    exact S.finite_toSet.preimage' (fun v _ => Place.finite_fiber f v)
  have := ft.to_subtype
  obtain ⟨_, rank, i, span, hi⟩ := units T ft (fun v => (hT _).mpr (hS _))
  have rt (w : Place L) (g : f.Gal) :
      (w.restrict g.toRingHom).restrict f = w.restrict f := by
    rw [← Place.restrict_comp, show g.toRingHom.comp f = f from RingHom.ext g.fix]
  let : MulAction f.Gal T := {
    smul g w := ⟨w.val.restrict (g⁻¹).toRingHom, by rw [hT, rt, ← hT]; exact w.property⟩
    one_smul w := Subtype.ext (by
      change w.val.restrict _ = _
      rw [inv_one]
      exact Place.restrict_id _)
    mul_smul g h w := Subtype.ext (by
      change w.val.restrict _ = (w.val.restrict _).restrict _
      rw [← Place.restrict_comp, mul_inv_rev]
      rfl)
  }
  have heq (w : T) (g : f.Gal) : (g⁻¹ • w).val = w.val.restrict g.toRingHom := by
    change w.val.restrict _ = _
    rw [inv_inv]

  have ext (x y : Additive (sUnits T)) (h : (x.toMul.val : L) = y.toMul.val) : x = y :=
    Additive.toMul.injective (Subtype.ext (Units.ext h))
  let r : f.Gal →* AddMonoid.End (Additive (sUnits T) × ℤ) := {
    toFun g := {
      toFun := Prod.map (σ g) id
      map_zero' := Prod.ext (ext _ _ (by simp [hσ])) rfl
      map_add' x y := Prod.ext (ext _ _ (by simp [hσ])) rfl
    }
    map_one' := AddMonoidHom.ext fun _ => Prod.ext (ext _ _ (hσ _ _)) rfl
    map_mul' g h := AddMonoidHom.ext fun x => Prod.ext (ext _ _ (by
      change ((σ (g*h) x.1).toMul.val : L) = ↑(σ g (σ h x.1)).toMul.val
      simp [hσ])) rfl
  }
  have equiv (g : f.Gal) (z) (w : T) : i (r g z) w = i z (g⁻¹ • w) := by
    change i (σ g z.1, z.2) w = i (z.1,z.2) _
    exact hi g.toRingEquiv _ _ (hσ g _).symm _ _ _ (heq ..).symm
  have ha := isAdditive_homDim hP
  have comp := (index_prod ha s (integer f.Gal p)).symm.trans <|
    index_of_permutation_lattice ha r (s.prod (integer f.Gal p)) i equiv span rank
  rw [index_integer ha, hP.homDim_symm, hP.homDim_symm] at comp

  choose w hw wt ws using decomp f gal e he q hq
  let t (v : S) : T := ⟨w v, by rw [hT, hw]; exact v.property⟩
  let loc (v : S) := q.comp v.val.loc.galMap.toMonoidHom
  have h : (perm (ZMod p) f.Gal T).homDim P = ∑ v : S, (P.comp (loc v)).h0 := by
    refine local_hom P loc t ?_ ?_ ?_
    · intro u
      let v : S := ⟨u.val.restrict f, (hT _).mp u.property⟩
      obtain ⟨g,hg⟩ := wt v u rfl
      exact ⟨g⁻¹,v,Subtype.ext ((heq ..).trans hg)⟩
    · intro g v v' he
      apply Subtype.ext
      have he' : (w v).restrict (g⁻¹).toRingHom = w v' := congrArg Subtype.val he
      exact (hw v).symm.trans <| (rt _ g⁻¹).symm.trans <| by rw [he', hw]
    · intro g v
      rw [eq_comm, ← inv_smul_eq_iff, Subtype.ext_iff, heq]
      exact ws v g
  rw [← Finset.sum_attach]
  change _ = _ + ∑ v : S, (P.comp (loc v)).h0
  rw [← h]
  change (P.homDim s.red : ℤ) - P.homDim s.tor + P.h0 = _ at comp
  omega
