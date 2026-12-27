module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LocalBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Neron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia

/-!
# Tamagawa numbers through large prime degree
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

section residue

variable {k l : Type} [Field k] [Finite k] [Field l] [Finite l] [Algebra k l]
variable (G : GS k) [G.IsSmooth] [G.FiniteType]

local notation "Ω" => AlgebraicClosure k
private abbrev components := G.pts Ω ⧸ (G.neutralι.app (algebraMap k Ω)).range

private lemma same_neutral (tam : (G.neutralι.app (RingHom.id k)).range.index = 1)
    (p : Nat.Primes) (gt : Nat.card (components G) < p.val)
    (dvd : Module.finrank k l ∣ p.val)
    (x : G.pts l) : G.originComp.contains x := by
  let a := algebraMap k Ω
  let N := (G.neutralι.app a).range
  let π : G.pts Ω →+ components G := QuotientAddGroup.mk' N
  let τ : components G →+ components G :=
    QuotientAddGroup.map N N (G.frob.app a) (by
      rintro _ ⟨y,rfl⟩
      exact ⟨_, GS.neutralMap_app G.frob a y⟩)
  let i : l →ₐ[k] Ω := IsAlgClosed.lift
  let X := G.mapPts i x
  let := Fintype.ofFinite k
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  have fr (y : G.pts l) : G.frob.onPts l y = σ • y := by
    change G.frob.app _ _ = _
    rw [G.frob_app]
    refine G.map_congr (RingHom.ext fun z => ?_) _
    rw [qfrob_apply,Nat.card_eq_fintype_card]
    rfl
  have sq : Semiconj (fun y => π (G.mapPts i y)) (fun y => σ • y) τ := by
    intro y
    dsimp only
    rw [← fr, ← GS.NatHom.onPts_mapPts]
    rfl
  have per : IsPeriodicPt τ (Module.finrank k l) (π X) := by
    have e : σ ^ Module.finrank k l = 1 := by rw [← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
    simpa only [IsPeriodicPt,IsFixedPt,smul_iterate,e,one_smul] using
      (sq.iterate_right (Module.finrank k l) x).symm
  have fix : τ (π X) = π X := by
    have : Finite (components G) := G.neutralι_finite_quotient _
    let := Fintype.ofFinite (components G)
    rw [Nat.card_eq_fintype_card] at gt
    exact minimalPeriod_eq_one_iff_isFixedPt.mp
      ((Nat.dvd_prime p.prop |>.mp (per.minimalPeriod_dvd.trans dvd)).resolve_right
        (minimalPeriod_le_card.trans_lt gt).ne)
  have lang : G.lang.app a X ∈ N := by
    change G.frob.app a X - X ∈ N
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact (map_sub π _ _).trans (sub_eq_zero.mpr fix)
  have hx : X ∈ N := by
    obtain ⟨y,hy⟩ := Components.represent G X lang
    have hxy := N.add_mem hy ((Components.neutral_rat _ y).mpr
      ((AddSubgroup.index_eq_one.mp tam).ge (AddSubgroup.mem_top y)))
    erw [sub_add_cancel] at hxy
    exact hxy
  change _ ∈ (G.neutralι.app _).range at hx
  rw [G.isNeutral.range_app, G.originComp_contains] at hx
  rw [G.originComp_contains]
  exact (Sch.support_map (X := G.space) i.toRingHom i.comp_algebraMap x) ▸ hx

private lemma residue (tam : (G.neutralι.app (RingHom.id k)).range.index = 1)
    (p : Nat.Primes) (gt : Nat.card (components G) < p.val)
    (dvd : Module.finrank k l ∣ p.val) (H : GS l) [H.IsSmooth] [H.FiniteType]
    (e : G.bc (algebraMap k l) ≅ H) :
    (H.neutralι.app (RingHom.id l)).range.index = 1 := by
  refine AddSubgroup.index_eq_one.mpr (top_unique fun y _ => ?_)
  rw [H.isNeutral.range_app]
  have hx := (G.originComp_rat_bc _ _).mp
    (same_neutral G tam p gt dvd (e.inv.app (RingHom.id l) y))
  have hy := GS.originComp_map _ e.hom hx
  change H.originComp.contains ((e.inv ≫ e.hom).app _ y) at hy
  rw [e.inv_hom_id] at hy
  exact hy

end residue

open scoped LocalIntAlgebra LocalNorm

@[expose] def Holds (A : AV ℚ) (p : Nat.Primes) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Places L] [IsGalois ℚ L],
    Module.finrank ℚ L = p.val →
    ∀ w : FPlace L, A.GoodAt (w.below ℚ) ∨ w.ramificationIdx ℚ = 1 →
      (A.bc (algebraMap ℚ L)).tamagawa w = 1

lemma holds (A : AV ℚ) (tam : ∀ v, A.tamagawa v = 1) :
    ∀ᶠ p in cofinite, Holds A p := by
  let count v := Nat.card (components (A.locAV v).special)
  have fin : {v | ¬ A.GoodAt v}.Finite := A.eventually_goodAt
  filter_upwards [((eventually_all_finite fin).mpr fun v _ => huge (count v))]
    with p hp L _ _ _ _ deg w ram
  let v := w.below ℚ
  have lt : count v < p.val := by
    by_cases h : A.GoodAt v
    · have : count v = 1 := by
        have := h.good.isIso_neutralι
        exact AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr
          (GS.isoPt (asIso (A.locAV v).special.neutralι) _).surjective)
      exact this.trans_lt p.prop.one_lt
    exact hp v h
  let : NormedAlgebra v.Completion w.Completion := w.completionAlg rfl
  have ht : v.IsCompletionTower w := w.isCompletionTower rfl
  have sq : (algebraMap v.Completion _).comp (algebraMap ℚ _) =
      (algebraMap L w.Completion).comp (algebraMap ℚ L) := Subsingleton.elim ..
  change (A.bc ((algebraMap L w.Completion).comp (algebraMap ℚ L))).localTamagawa = 1
  rw [← sq]
  change ((A.locAV v).bc (algebraMap v.Completion w.Completion)).localTamagawa = 1
  refine residue (A.locAV v).special (tam v) p lt ?_ _ ((A.locAV v).special_bc w.Completion
    (ram.imp id (ht.localRam_eq.trans ·)))
  change localDeg _ _ ∣ _
  rw [ht.localDeg_eq, ← deg, ← IsGalois.card_aut_eq_finrank]
  have h := (w.decompOver ℚ).card_subgroup_dvd_card
  rw [FPlace.card_decompOver] at h
  exact dvd_of_mul_left_dvd h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
