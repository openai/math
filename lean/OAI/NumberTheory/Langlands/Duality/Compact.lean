module

public import OAI.NumberTheory.Langlands.Duality.System
public import OAI.GroupTheory.Langlands.GC.Compact
public import OAI.NumberTheory.Langlands.FRep.SelmerMap
import OAI.GroupTheory.Langlands.GC.GMod.LowMap
import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# Counting compact cocycles

Our global Euler calculation uses ordinary local cochains everywhere. To count
first compact cohomology of reductions, apply growth of the number of solutions
first to the raw cocycles.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands.GC (Loc GMod)
open Function Module

variable {G : Type} [Group G] [TopologicalSpace G] (S : Loc G)

def cptEq : Equations G (G ⊕ S.I) where
  R := (G × G) ⊕ (Σ v, S.J v)
  diff A := Sum.elim
    (fun r => (cocEq.diff A r).comp (AddMonoidHom.mk' (fun x => x ∘ Sum.inl) fun _ _ => rfl))
    (fun ⟨v,h⟩ => AddMonoidHom.mk'
      (fun x => x (.inl (S.r v h)) - (A.ρ (S.r v h) (x (.inr v)) - x (.inr v)))
      fun _ _ => by simp; abel)
  natural f := by
    rintro (r|⟨v,h⟩) x
    · exact cocEq.natural f r (x ∘ Sum.inl)
    · change _ - (_ - _) = f.f (_ - (_ - _))
      simp [f.comm]

local instance : TopologicalSpace S.I := ⊥
local instance : DiscreteTopology S.I := ⟨rfl⟩

section

variable (A : GMod G)

private theorem mem_cptEq (x) :
    x ∈ (cptEq S).sol A ↔ x ∘ Sum.inl ∈ cocEq.sol A ∧
      ∀ v h, x (.inl (S.r v h)) = A.ρ (S.r v h) (x (.inr v)) - x (.inr v) := by
  rw [Equations.mem_sol, Equations.mem_sol]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨⟨c.comp continuous_inl, fun r => h (.inl r)⟩,
      fun v g => sub_eq_zero.mp (h (.inr ⟨v,g⟩))⟩
  · rintro ⟨⟨c,h⟩,hg⟩
    refine ⟨continuous_sum_dom.2 ⟨c,continuous_of_discreteTopology⟩, ?_⟩
    rintro (r|⟨v,g⟩)
    · exact h r
    · exact sub_eq_zero.mpr (hg v g)


private def cptEval (x : (S.compact A).X 1) : G ⊕ S.I → A :=
  Sum.elim (A.eval1 x.1) fun v => (A.res (S.r v)).eval0 (x.2 v)

private theorem cptEval_iff (x) :
    cptEval S A x ∈ (cptEq S).sol A ↔ x ∈ (S.compact A).cycles 1 := by
  rw [mem_cptEq, mem_cocEq]
  change ((Continuous (A.eval1 x.1) ∧ A.Z1 (A.eval1 x.1)) ∧ _) ↔
    (S.loc A).rel.d 1 x = 0
  rw [and_iff_right (A.continuous_eval1 _), ← A.d1_zero, (S.loc A).rel_cycle]
  refine and_congr Iff.rfl ?_
  change _ ↔ _ = (_ : (v : S.I) → (A.res (S.r v)).cx.X 1)
  rw [funext_iff]
  refine forall_congr' fun v => ?_
  let B := A.res (S.r v)
  change _ ↔ (A.restrict (S.r v)).f 1 x.1 = B.cx.d 0 (x.2 v)
  rw [← B.eval1_inj.eq_iff, funext_iff]
  refine forall_congr' fun h => ?_
  rw [B.eval1_d, GMod.eval1_restrict]
  rfl

private theorem Hc_zero [Nonempty S.I] : Subsingleton (S.Hc A 0) := by
  have hz (x : S.Hc A 0) : x = 0 := by
    obtain ⟨y,hy,rfl⟩ := (S.compact A).exists_cls x
    rw [(S.compact A).cls_eq_zero hy, (S.compact A).mem_boundaries_zero]
    refine Prod.ext (A.eval0_inj ?_) rfl
    let v := Classical.ofNonempty (α := S.I)
    have hv : (A.restrict (S.r v)).f 0 y.1 = 0 :=
      congrFun (((S.loc A).rel_cycle y).mp hy).2 v
    change A.eval0 y.1 = A.eval0 0
    rw [map_zero, ← A.eval0_restrict (S.r v), hv, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable [IsTopologicalGroup G]

private theorem card_cpt_cycle :
    Nat.card ((S.compact A).cycles 1) = Nat.card ((cptEq S).sol A) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨_,(cptEval_iff ..).mpr x.prop⟩) ⟨?_,?_⟩)
  · intro x y h
    have e := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext
      (A.eval1_inj (funext fun g => congrFun e (.inl g)))
      (funext fun v => (A.res (S.r v)).eval0_inj (congrFun e (.inr v))))

  · rintro ⟨x,hx⟩
    have c := ((mem_cocEq ..).mp ((mem_cptEq ..).mp hx).1).1
    let y : (S.compact A).X 1 :=
      (A.mk1 _ c, fun v => (A.res (S.r v)).mk0 (x (.inr v)))
    have e : cptEval S A y = x := by
      funext b
      cases b <;> simp [cptEval, y]
    exact ⟨⟨y,(cptEval_iff ..).mp (e.symm ▸ hx)⟩,Subtype.ext e⟩

private theorem card_cptEq [Nonempty S.I] :
    Nat.card ((cptEq S).sol A) = Nat.card (S.Hc A 1) * Nat.card A := by
  have := Hc_zero S A
  have h : Nat.card ((S.compact A).H 0) = 1 := Nat.card_unique
  have e : Nat.card ((S.compact A).X 0) = Nat.card A := by
    change Nat.card (A.cx.X 0 × Unit) = _
    simp [card_C0]
  rw [← card_cpt_cycle]
  simpa only [h,mul_one,e] using card_cycles (S.compact A)

end

variable {p : ℕ} [Fact p.Prime] (X : FRep ℚ_[p] G)

/-- Local coefficient system. -/
abbrev atSite (v : S.I) := X.comp (S.r v).toMonoidHom

def locOne : X.H1 →ₗ[ℚ_[p]] ((v : S.I) → (atSite S X v).H1) :=
  LinearMap.pi fun v => X.resH1 _ (map_continuous (S.r v))

/-- Compact raw cocycles. -/
def raw : Submodule ℚ_[p] (X.Z1 × (S.I → X)) where
  carrier := {z | ∀ v h, z.1 (S.r v h) = X.ρ (S.r v h) (z.2 v) - z.2 v}
  zero_mem' := by simp
  add_mem' hx hy v h := by simp [hx v h, hy v h]; abel
  smul_mem' c _ hx v h := by simp [hx v h, smul_sub]

def rawEval : raw S X →ₗ[ℚ_[p]] G ⊕ S.I → X where
  toFun x := Sum.elim x.val.1 x.val.2
  map_add' _ _ := funext fun x => by cases x <;> rfl
  map_smul' _ _ := funext fun x => by cases x <;> rfl

variable {X} {I : Type} [Finite I]

/-- Growth of raw compact cocycles. -/
theorem slope_compact [IsTopologicalGroup G] [CompactSpace G]
    [Finite S.I] [Nonempty S.I] (L : Lat X I)
    (fin : ∀ n, Finite (S.Hc (L.red n) 1)) :
    Growth p (fun n => Nat.card (S.Hc (L.red n) 1) * Nat.card (L.red n))
      (finrank ℚ_[p] (raw S X)) := by
  simp_rw [← card_cptEq]
  refine ((cptEq S).slope L ?_ (rawEval S X) ?_ ?_).2
  · intro n
    refine (Nat.card_pos_iff.mp ?_).2
    rw [card_cptEq]
    exact Nat.mul_pos Nat.card_pos Nat.card_pos
  · intro x y h
    exact Subtype.ext (Prod.ext
      (FRep.Z1.ext _ _ fun g => congrFun h (.inl g))
      (funext fun v => congrFun h (.inr v)))
  · intro x
    rw [mem_cptEq, cocEq_QMod]
    constructor
    · rintro ⟨⟨z,hz⟩,h⟩
      refine ⟨⟨(z,x ∘ Sum.inr),fun v g => (congrFun hz _).trans (h v g)⟩,?_⟩
      ext (g|v)
      · exact congrFun hz g
      · rfl
    · rintro ⟨z,rfl⟩
      exact ⟨⟨z.val.1,rfl⟩,z.prop⟩

variable (X)

def rawProj : raw S X →ₗ[ℚ_[p]] X.Z1 :=
  LinearMap.fst _ _ _ ∘ₗ (raw S X).subtype

theorem rawProj_range :
    (rawProj S X).range = LinearMap.ker (locOne S X ∘ₗ X.mkH1) := by
  ext z
  have h : z ∈ LinearMap.ker (locOne S X ∘ₗ X.mkH1) ↔
      ∀ v, ∃ x, ∀ g, z (S.r v g) = X.ρ (S.r v g) x - x := by
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun v =>
      FRep.mkH1_eq_zero (X.resZ1 _ (map_continuous (S.r v)) z)
  rw [h]
  constructor
  · rintro ⟨x,rfl⟩ v
    exact ⟨_,x.prop v⟩
  · intro hh
    choose x hx using hh
    exact ⟨⟨(z,x),hx⟩, rfl⟩

theorem dim_ker_rawProj [Fintype S.I] :
    finrank ℚ_[p] (rawProj S X).ker = ∑ v, (atSite S X v).h0 := by
  let E (v) := (atSite S X v).ρ.invariants
  let e : (rawProj S X).ker ≃ₗ[ℚ_[p]] ((v : S.I) → E v) := {
    toFun x v := ⟨x.val.val.2 v, fun g => by
      have h := x.val.prop v g
      rw [show x.val.val.1 = 0 from x.prop] at h
      exact sub_eq_zero.mp h.symm⟩
    invFun y := ⟨⟨(0,fun v => (y v).val), fun v g =>
      (sub_eq_zero.mpr ((y v).prop g)).symm⟩, rfl⟩
    left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.prop.symm rfl))
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  rw [e.finrank_eq, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun v _ => (atSite S X v).homDim_one.symm

theorem dim_raw [Fintype S.I] [FiniteDimensional ℚ_[p] X.Z1] :
    finrank ℚ_[p] (locOne S X).range + finrank ℚ_[p] (raw S X) =
      finrank ℚ_[p] X.Z1 + ∑ v, (atSite S X v).h0 := by
  rw [← (rawProj S X).finrank_range_add_finrank_ker,
    dim_ker_rawProj, rawProj_range, ← add_assoc,
    ← LinearMap.range_comp_of_range_eq_top (locOne S X)
        (LinearMap.range_eq_top.mpr X.mkH1_surjective),
    LinearMap.finrank_range_add_finrank_ker]

end OAI.NumberTheory.Langlands.Duality
