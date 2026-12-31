module

public import OAI.NumberTheory.Langlands.Duality.RationalLattice
public import OAI.NumberTheory.Langlands.Duality.RationalApprox
public import OAI.GroupTheory.Langlands.GC.GMod.Low
public import OAI.NumberTheory.Langlands.FRep.Cocycles
public import OAI.NumberTheory.Langlands.FRep.H0
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.Z1.Continuous
import OAI.NumberTheory.Langlands.FRep.Extension
import OAI.GroupTheory.Langlands.GC.Size

/-!
# Natural linear systems on G-modules

Applying stabilization and counting to continuous solutions of additive
systems functorial in a G-module. Later: invariants, cocycles, compact
cocycles.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands

open GC (GMod)
open Module Topology Function
open scoped Space

/-- Additive equations in variables indexed by B. -/
structure Equations (G : Type) [Group G] [TopologicalSpace G] (B : Type) where
  R : Type
  diff (A : GMod G) (r : R) : (B → A) →+ A
  natural {A C} (h : GMod.Hom A C) (r : R) (x : B → A) :
    diff C r (h.f ∘ x) = h.f (diff A r x)

namespace Equations

variable {G : Type} [Group G] [TopologicalSpace G]
variable {B : Type} [TopologicalSpace B] (s : Equations G B)

/-- Continuous solutions. -/
def sol (A : GMod G) : AddSubgroup (B → A) where
  carrier := {x | Continuous x ∧ ∀ r, s.diff A r x = 0}
  zero_mem' := ⟨continuous_const, fun _ => map_zero _⟩
  add_mem' hx hy :=
    ⟨hx.1.add hy.1, fun r => by rw [map_add, hx.2, hy.2, add_zero]⟩
  neg_mem' hx := ⟨hx.1.neg, fun r => by rw [map_neg, hx.2, neg_zero]⟩

theorem mem_sol {A : GMod G} {x : B → A} :
    x ∈ s.sol A ↔ Continuous x ∧ ∀ r, s.diff A r x = 0 :=
  Iff.rfl

theorem map_sol {A C : GMod G} (h : GMod.Hom A C) {x} (hx : x ∈ s.sol A) :
    h.f ∘ x ∈ s.sol C :=
  ⟨h.cont.comp hx.1, fun r => by rw [s.natural, hx.2 r, map_zero]⟩

theorem map_sol_iff {A C : GMod G} (h : GMod.Hom A C) (e : IsEmbedding h.f) (x) :
    h.f ∘ x ∈ s.sol C ↔ x ∈ s.sol A := by
  refine ⟨fun hx => ⟨e.isInducing.continuous_iff.mpr hx.1, fun r => e.injective ?_⟩,
    s.map_sol h⟩
  rw [← s.natural, hx.2 r, map_zero]

variable {p : ℕ} [Fact p.Prime] {X : FRep ℚ_[p] G}
variable {I : Type} [Finite I] (L : Lat X I)

/-- Approximation by solutions modulo p^n. -/
def approx : Approx p I B where
  s n := s.sol (L.red n)
  down h _ hx := s.map_sol (L.down h) hx
  up {n} x := s.map_sol_iff L.up (by
    exact (L.up.cont.isClosedEmbedding raise_injective).isEmbedding) x

theorem limit_eq :
    (s.approx L).limit = s.sol L.full := by
  ext x
  rw [Approx.mem_limit]
  change (∀ n, (L.reduction n).f ∘ x ∈ s.sol (L.red n)) ↔ _
  refine ⟨fun h => ⟨continuous_of_reduce fun n => (h n).1,
    fun r => ext_reduce fun n => ?_⟩, fun hx n => s.map_sol _ hx⟩

  change (L.reduction n).f _ = (L.reduction n).f _
  rw [← s.natural, (h n).2 r, map_zero]

theorem lift_after (fin : ∀ n, Finite (s.sol (L.red n))) :
    ∃ k : ℕ, ∀ n x, x ∈ s.sol (L.red n) →
      ∃ y ∈ s.sol L.full, (L.reduction n).f ∘ y = p^k • x := by
  have h := (s.approx L).lift_after fin
  rw [limit_eq] at h
  exact h

theorem slope [CompactSpace B] (fin : ∀ n, Finite (s.sol (L.red n)))
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V] (ev : V →ₗ[ℚ_[p]] B → X)
    (hi : Injective ev) (he : ∀ x, x ∈ s.sol (QMod L.cont) ↔ ∃ v, ev v = x) :
    FiniteDimensional ℚ_[p] V ∧
      Growth p (fun n => Nat.card (s.sol (L.red n))) (finrank ℚ_[p] V) := by
  let ev' : V →ₗ[ℚ_[p]] B → RatVec p I :=
    LinearMap.pi fun b => L.coord.toLinearMap ∘ₗ LinearMap.proj b ∘ₗ ev
  have eq (v) (x : B → Vec p I) :
      ev' v = post (includeVec p I) x ↔ ev v = L.inc ∘ x := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun b => ?_
    change L.coord (ev v b) = includeVec p I (x b) ↔ _
    rw [← L.coord_inc, L.coord.injective.eq_iff]
    rfl

  refine (s.approx L).slope fin ev' ?_ ?_ ?_
  · exact fun _ _ h => hi (funext fun b => L.coord.injective (congrFun h b))
  · intro v
    obtain ⟨n,x,hx⟩ := L.scale_into ((he _).mpr ⟨v,rfl⟩).1
    refine ⟨n,x,(eq ..).mpr ?_⟩
    rw [map_nsmul]
    exact (funext hx).symm
  · rw [limit_eq]
    ext x
    rw [← s.map_sol_iff L.inclusion L.inc_embedding, he]
    exact exists_congr fun v => (eq v x).symm

end Equations

theorem card_cycles (C : GC.Cx) :
    Nat.card (C.cycles 1) * Nat.card (C.H 0) =
    Nat.card (C.H 1) * Nat.card (C.X 0) := by
  have h : GC.SES ((C.boundaries 1).inclusion (C.boundaries_le 1)) (C.π 1) := by
    refine ⟨fun _ _ e => Subtype.ext (congrArg Subtype.val e :), ?_, C.π_surjective _⟩
    intro x
    rw [C.π_eq_zero]
    exact ⟨fun hx => ⟨⟨_,hx⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.prop⟩
  have e : Bijective (C.π 0) :=
    ⟨(injective_iff_map_eq_zero _).mpr (fun _ hx => Subtype.ext ((C.π_eq_zero ..).mp hx)),
      C.π_surjective _⟩
  rw [h.card, ← Nat.card_congr (Equiv.ofBijective _ e), GC.card_fiber (C.d 0)]
  rw [mul_comm, mul_comm (Nat.card (C.boundaries 1)), mul_left_comm]
  rfl

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable (A : GMod G) {X : FRep ℚ_[p] G}
variable {I : Type} [Finite I] (L : Lat X I)

/-- Invariant equations. -/
def invEq : Equations G Unit where
  R := G
  diff A g := AddMonoidHom.mk' (fun x => A.ρ g (x ()) - x ()) fun _ _ => by
    simp; abel
  natural h g x := by
    change _ - _ = h.f (_ - _)
    simp [h.comm]

theorem mem_invEq (x) : x ∈ invEq.sol A ↔ A.Inv (x ()) := by
  rw [Equations.mem_sol]
  change _ ∧ (∀ g, A.ρ g (x ()) - x () = 0) ↔ ∀ g, _
  simp [sub_eq_zero, continuous_of_discreteTopology]

theorem card_invEq [IsTopologicalGroup G] :
    Nat.card (invEq.sol A) = Nat.card (A.H 0) := by
  rw [Nat.card_congr A.h0Equiv.toEquiv]
  exact Nat.card_congr {
    toFun x := ⟨x.val (), (mem_invEq A _).mp x.prop⟩
    invFun y := ⟨fun _ => y.val, (mem_invEq ..).mpr y.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

theorem slope_zero [IsTopologicalGroup G] :
    Growth p (fun n => Nat.card ((L.red n).H 0)) X.h0 := by
  let ev : X.ρ.invariants →ₗ[ℚ_[p]] Unit → X :=
    LinearMap.pi fun _ => X.ρ.invariants.subtype
  simp_rw [FRep.h0, X.homDim_one, ← card_invEq]
  refine (invEq.slope L (fun n => inferInstance) ev
    (fun _ _ h => Subtype.ext (congrFun h ())) ?_).2
  intro x
  rw [mem_invEq]
  exact ⟨fun h => ⟨⟨_,h⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.prop⟩

/-- Cocycles. -/
def cocEq : Equations G G where
  R := G × G
  diff A := fun (g,h) =>
    AddMonoidHom.mk' (fun x => x (g*h) - (x g + A.ρ g (x h))) fun _ _ => by simp; abel
  natural h := by
    rintro ⟨g,g'⟩ x
    change _ - (_ + _) = h.f (_ - (_ + _))
    simp [h.comm]

theorem mem_cocEq (x) :
    x ∈ cocEq.sol A ↔ Continuous x ∧ A.Z1 x := by
  rw [Equations.mem_sol]
  change _ ∧ (∀ t : G × G, x (t.1*t.2) - (x t.1 + A.ρ t.1 (x t.2)) = 0) ↔
    _ ∧ ∀ g h, _
  simp [sub_eq_zero]

theorem cocEq_QMod (hX : X.IsContinuous) (x) :
    x ∈ cocEq.sol (QMod hX) ↔ ∃ z : X.Z1, ⇑z = x := by
  rw [mem_cocEq]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨.mk x h (fun f => (IsModuleTopology.continuous_of_linearMap f).comp c), rfl⟩
  · rintro ⟨z,rfl⟩
    have : Continuous (⇑z : G → X) :=
      z.continuous_additive (AddMonoidHom.id _) fun _ => continuous_id.smul continuous_const
    exact ⟨this,z.map_mul⟩

variable [IsTopologicalGroup G]

def cycleEquiv : A.cx.cycles 1 ≃+ cocEq.sol A where
  toFun x := ⟨A.eval1 x.val, (mem_cocEq ..).mpr
    ⟨A.continuous_eval1 _, (A.d1_zero _).mp x.prop⟩⟩
  invFun y := ⟨A.mk1 y.val ((mem_cocEq ..).mp y.prop).1,
    (A.d_mk1 ..).mpr ((mem_cocEq ..).mp y.prop).2⟩
  left_inv _ := by apply Subtype.ext; apply A.eval1_inj; simp
  right_inv _ := by apply Subtype.ext; simp
  map_add' _ _ := Subtype.ext (map_add A.eval1 ..)

theorem card_C0 : Nat.card (A.cx.X 0) = Nat.card A :=
  Nat.card_congr (Equiv.ofBijective A.eval0 ⟨A.eval0_inj, fun a => ⟨_,A.eval0_mk0 a⟩⟩)

theorem card_cocEq :
    Nat.card (cocEq.sol A) * Nat.card (A.H 0) = Nat.card (A.H 1) * Nat.card A := by
  rw [← Nat.card_congr (cycleEquiv A).toEquiv, card_cycles, card_C0]

theorem finite_cocEq [Finite A] (h : Finite (A.H 1)) : Finite (cocEq.sol A) := by
  have hp := Nat.mul_pos (Nat.card_pos (α := A.H 1)) (Nat.card_pos (α := A))
  rw [← card_cocEq] at hp
  exact (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_right hp)).2

theorem slope_cocEq [CompactSpace G] (fin : ∀ n, Finite ((L.red n).H 1)) :
    FiniteDimensional ℚ_[p] X.Z1 ∧
      Growth p (fun n => Nat.card (cocEq.sol (L.red n))) (finrank ℚ_[p] X.Z1) :=
  cocEq.slope L (fun n => finite_cocEq _ (fin n)) (LinearMap.pi FRep.Z1.eval)
    (fun _ _ h => FRep.Z1.ext _ _ (congrFun h)) (cocEq_QMod _)

omit [Fact p.Prime] in
theorem Growth.div {a b : ℕ} {s t u : ℕ → ℕ}
    (hs : Growth p s (a+b)) (ht : Growth p t b) (eq : ∀ n, s n = u n * t n) :
    Growth p u a := by
  refine ⟨fun n => Nat.pos_of_mul_pos_right ((eq n) ▸ hs.pos n), ?_⟩
  filter_upwards [hs.step, ht.step] with n h₁ h₂
  rw [eq, eq, pow_add] at h₁
  apply mul_right_cancel₀ (ht.pos (n+1)).ne'
  rw [h₁, h₂]
  ac_rfl

omit [IsTopologicalGroup G] in
theorem dim_ker_mkH1 (hX : X.IsContinuous) :
    finrank ℚ_[p] X.mkH1.ker + X.h0 = X.dim := by
  have h : (FRep.coboundary hX).ker = X.ρ.invariants := by
    ext x
    change FRep.coboundary hX x = 0 ↔ ∀ g, _
    rw [FRep.Z1.ext_iff]
    simp [sub_eq_zero]
  rw [FRep.h0, X.homDim_one, ← h, (FRep.exact_coboundary_mkH1 hX).linearMap_ker_eq]
  exact LinearMap.finrank_range_add_finrank_ker _

omit [IsTopologicalGroup G] in
theorem dim_Z1 [FiniteDimensional ℚ_[p] X.Z1] (hX : X.IsContinuous) :
    finrank ℚ_[p] X.Z1 + X.h0 = finrank ℚ_[p] X.H1 + X.dim := by
  rw [← X.mkH1.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr X.mkH1_surjective, finrank_top, add_assoc, dim_ker_mkH1 hX]

omit [IsTopologicalGroup G] in
theorem slope_space :
    Growth p (fun n => Nat.card (L.red n)) X.dim := by
  rw [← L.card_eq]
  exact Growth.red p I

theorem slope_one [CompactSpace G] (fin : ∀ n, Finite ((L.red n).H 1)) :
    FiniteDimensional ℚ_[p] X.H1 ∧
      Growth p (fun n => Nat.card ((L.red n).H 1)) (finrank ℚ_[p] X.H1) := by
  obtain ⟨h,g⟩ := slope_cocEq L fin
  have g' := g.mul (slope_zero L)
  rw [dim_Z1 L.cont] at g'
  exact ⟨FiniteDimensional.of_surjective _ X.mkH1_surjective,
    g'.div (slope_space L) fun _ => card_cocEq _⟩

end OAI.NumberTheory.Langlands.Duality
