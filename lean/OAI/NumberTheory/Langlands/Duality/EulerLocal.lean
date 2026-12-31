module

public import OAI.NumberTheory.Langlands.Duality.LocalEuler.LocalAPI
import OAI.NumberTheory.Langlands.Duality.NormalLattice
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.Duality.Constructors
import OAI.NumberTheory.Langlands.Duality.Fixed
import Mathlib.NumberTheory.Padics.RingHoms

/-! Local Euler input via normal lattice. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Analysis.Langlands Langlands

open Function ModSeq

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {G : Type} [Group G]

private theorem padic_integral :
    Nonempty (RankOneReduction p ℤ_[p]) := by
  refine ⟨⟨PadicInt.toZMod.toAddMonoidHom, ?_, ?_, ZMod.ringHom_surjective _⟩⟩
  · simp [NeZero.ne p]
  intro x
  change PadicInt.toZMod x = 0 ↔ ∃ _, _
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, dvd_def]
  simp [eq_comm]

private theorem padic_other (h : q ≠ p) : IsUnit (p : ℤ_[q]) := by
  by_contra hn
  have : (p : ℤ_[q]) ∈ IsLocalRing.maximalIdeal ℤ_[q] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at this
  exact h ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp this)

private theorem padic_index [Finite G] (d : ℕ)
    {P : FRep (ZMod p) G} (hp : P.Proj) :
    ∃ s : ModSeq p (fun (g : G) (x : G × Fin d → ℤ_[q]) t => x (g⁻¹ * t.1, t.2)),
      s.index (fun X => P.homDim X) =
        (((if q = p then d else 0) * P.dim : ℕ) : ℤ) := by
  have ha := isAdditive_homDim hp
  split_ifs with h
  · subst q
    let : MulAction G (Fin d) := {
      smul _ := id
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
    }
    obtain ⟨r⟩ := padic_integral (p := p)
    refine ⟨permutation G (G × Fin d) r, ?_⟩
    refine (index_permutation (I := G × Fin d) ha r).trans ?_
    rw [hp.homDim_symm, homDim_perm_free (fun _ _ => rfl)]
    simp
  · refine ⟨⟨0,0,0,0, fun _ _ _ => Subsingleton.elim .., ?_, ?_,
        fun _ => ⟨0,Subsingleton.elim ..⟩, fun _ _ => rfl,
        fun _ _ => Subsingleton.elim ..⟩, ?_⟩
    · intro x
      constructor
      · intro hx
        refine ⟨0, funext fun i => ?_⟩
        have : p • x i = 0 := congrFun hx i
        symm
        simpa [NeZero.ne p] using this
      · rintro ⟨_,rfl⟩
        simp
    · intro x
      choose y hy using (fun i => dvd_def.mp (show (p : ℤ_[q]) ∣ x i from (padic_other h).dvd))
      exact iff_of_true (Subsingleton.elim ..) ⟨y, funext fun i => by simp [hy]⟩
    · simp [index]

theorem localEuler : LocalEuler := by
  constructor
  intro p hp K L _ _ _ _ _ _ f hf gal σ hσ s P hP
  have : Finite f.Gal := by
    let := normedAlgebraOfIsometry f hf
    exact RingHom.Finite.gal (LocalFld.finiteDimensional K L)
  let r : f.Gal →* AddMonoid.End (Additive Lˣ) := {
    toFun g := {
      toFun := σ g
      map_zero' := Additive.toMul.injective (Units.ext (by simp [hσ]))
      map_add' x y := Additive.toMul.injective (Units.ext (by simp [hσ]))
    }
    map_one' := AddMonoidHom.ext fun _ => Additive.toMul.injective (Units.ext (hσ _ _))
    map_mul' g h := AddMonoidHom.ext fun x => Additive.toMul.injective (Units.ext (by
      change ((σ (g*h) x).toMul : L) = ↑(σ g (σ h x)).toMul
      simp [hσ]))
  }
  have ha := isAdditive_homDim hP
  obtain ⟨i, hi, fin, he⟩ := normal_lattice f hf gal (resChar K).val rfl
  obtain ⟨t, ht⟩ := padic_index (q := (resChar K).val) (absDegree K) hP
  have e := ((integer f.Gal p).prod t).index_incl ha r s i
    (fun g z => Additive.toMul.injective (Units.ext ((he g z.1 z.2).trans (hσ _ _).symm))) hi
  rw [index_prod ha, ht, index_integer ha, hP.homDim_symm] at e
  change (P.h0 : ℤ) + _ = (P.homDim s.red : ℤ) - P.homDim s.tor at e
  omega
