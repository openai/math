module

public import OAI.NumberTheory.Langlands.Duality.Vectors
public import OAI.GroupTheory.Langlands.GC.GMod
public import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis

/-!
# Lattice in a continuous p-adic representation

Constructing G-modules for a rational coefficient space, a lattice under a
chosen integral basis, and reductions. Uses module topology.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Function Topology Module GroupTheory.Langlands.GC

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {I : Type} [Finite I]
variable {X : FRep ℚ_[p] G}

namespace Space

/-- Module topology, explicit for local instance activation. -/
@[instance_reducible] scoped instance space (X : FRep ℚ_[p] G) : TopologicalSpace X :=
  moduleTopology ℚ_[p] X

scoped instance spaceIsModule (X : FRep ℚ_[p] G) : IsModuleTopology ℚ_[p] X :=
  ⟨rfl⟩

scoped instance spaceAddGroup (X : FRep ℚ_[p] G) : IsTopologicalAddGroup X :=
  IsModuleTopology.isTopologicalAddGroup ℚ_[p] X

end Space

open scoped Space

/-- Associated continuous module. -/
abbrev QMod (hX : X.IsContinuous) : GMod G where
  carrier := X
  ρ g := (X.ρ g).toAddMonoidHom
  act_one x := by simp
  act_mul g h x := by simp
  continuous_act := hX.action

/-- Chosen stable basis. -/
structure Lat (X : FRep ℚ_[p] G) (I : Type) [Finite I] where
  cont : X.IsContinuous
  b : Basis I ℚ_[p] X
  stable (g : G) (i j : I) : ‖b.repr (X.ρ g (b j)) i‖ ≤ 1

namespace Lat

theorem exists_lat [CompactSpace G] (hX : X.IsContinuous) :
    Nonempty (Lat X (Fin X.dim)) := by
  obtain ⟨b,hb⟩ := hX.exists_stable_basis (finBasis _ _)
  simp only [LinearMap.toMatrix_apply] at hb
  exact ⟨⟨hX,b,hb⟩⟩

variable (L : Lat X I)

abbrev coord : X ≃ₗ[ℚ_[p]] RatVec p I := L.b.equivFun

theorem coord_cont : Continuous L.coord :=
  IsModuleTopology.continuous_of_linearMap L.coord.toLinearMap

include L in
theorem card_eq : Nat.card I = X.dim := by
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact (finrank_eq_card_basis L.b).symm

def inc : Vec p I →+ X :=
  L.coord.symm.toLinearMap.toAddMonoidHom.comp (includeVec p I)

theorem coord_inc (x) : L.coord (L.inc x) = includeVec p I x :=
  L.coord.apply_symm_apply _

theorem inc_embedding : IsEmbedding L.inc := by
  have e : (L.coord ∘ L.inc) = includeVec p I := funext L.coord_inc
  have h : Continuous (includeVec p I) :=
    continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)
  refine .of_comp ?_ L.coord_cont (e.symm ▸ (h.isClosedEmbedding includeVec_injective).isEmbedding)
  exact (IsModuleTopology.continuous_of_linearMap L.coord.symm.toLinearMap).comp h

theorem inc_sum [Fintype I] (x) :
    L.inc x = ∑ i, (x i : ℚ_[p]) • L.b i :=
  L.b.equivFun_symm_apply _

theorem inc_exists (x) (hx : ∀ i, ‖L.coord x i‖ ≤ 1) :
    ∃ y, L.inc y = x :=
  ⟨fun i => ⟨_,hx i⟩, L.coord.injective ((L.coord_inc _).trans rfl)⟩

theorem action_exists (g : G) (x) :
    ∃ y, L.inc y = X.ρ g (L.inc x) := by
  let := Fintype.ofFinite I
  apply L.inc_exists
  intro i
  change ‖L.b.coord i _‖ ≤ _
  rw [L.inc_sum, map_sum, map_sum]
  refine Finset.sum_induction _ (fun x => ‖x‖ ≤ 1) ?_ (by simp) (fun j _ => ?_)
  · exact fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb)
  · rw [map_smul, map_smul, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (x j).property).trans (L.stable g i j)

def act (g : G) : Vec p I →+ Vec p I :=
  AddMonoidHom.mk' (fun x => (L.action_exists g x).choose) fun x y =>
    L.inc_embedding.injective (by rw [(L.action_exists ..).choose_spec,
      map_add, map_add, map_add, (L.action_exists ..).choose_spec, (L.action_exists ..).choose_spec])

theorem inc_act (g x) : L.inc (L.act g x) = X.ρ g (L.inc x) :=
  (L.action_exists g x).choose_spec

@[instance_reducible]
def full : GMod G where
  carrier := Vec p I
  ρ := L.act
  act_one x := L.inc_embedding.injective (by simp [inc_act])
  act_mul g h x := L.inc_embedding.injective (by simp [inc_act])
  continuous_act := by
    rw [L.inc_embedding.isInducing.continuous_iff]
    simp only [Function.comp_def, inc_act]
    exact L.cont.action.comp (continuous_fst.prodMk (L.inc_embedding.continuous.comp continuous_snd))

def inclusion : GMod.Hom L.full (QMod L.cont) where
  f := L.inc
  cont := L.inc_embedding.continuous
  comm := L.inc_act

def actRed (n : ℕ) (g : G) : Red p I n →+ Red p I n :=
  descend n ((reduce p I n).comp (L.act g)) (fun _ => pow_red _)

theorem reduce_act (n g x) :
    reduce p I n (L.full.ρ g x) = L.actRed n g (reduce p I n x) :=
  by rw [actRed, descend_reduce]; rfl

@[instance_reducible]
def red (n : ℕ) : GMod G where
  carrier := Red p I n
  ρ := L.actRed n
  act_one x := by
    obtain ⟨x,rfl⟩ := reduce_surjective x
    rw [← reduce_act, GMod.act_one]
  act_mul g h x := by
    obtain ⟨x,rfl⟩ := reduce_surjective x
    rw [← reduce_act, ← reduce_act, ← reduce_act, GMod.act_mul]
  continuous_act := by
    choose r hr using (reduce_surjective (p := p) (I := I) (n := n))
    have : Continuous r := continuous_of_discreteTopology
    refine (continuous_reduce.comp
      (L.full.continuous_act_comp continuous_fst (this.comp continuous_snd))).congr ?_
    intro x; simp [reduce_act, hr]

instance red_discrete (n) : DiscreteTopology (L.red n) :=
  inferInstanceAs (DiscreteTopology (Red p I n))

instance red_finite (n) : Finite (L.red n) :=
  inferInstanceAs (Finite (Red p I n))

def reduction (n : ℕ) : GMod.Hom L.full (L.red n) where
  f := reduce p I n
  cont := continuous_reduce
  comm := L.reduce_act n

def down {m n : ℕ} (h : m ≤ n) : GMod.Hom (L.red n) (L.red m) where
  f := lower h
  cont := continuous_of_discreteTopology
  comm g x := by
    change lower h (L.actRed n g x) = L.actRed m g _
    obtain ⟨x,rfl⟩ := reduce_surjective x
    rw [← reduce_act, lower_reduce, lower_reduce, reduce_act]

def up {n : ℕ} : GMod.Hom (L.red n) (L.red (n+1)) where
  f := raise
  cont := continuous_of_discreteTopology
  comm g x := by
    change raise (L.actRed n g x) = L.actRed (n+1) g _
    obtain ⟨x,rfl⟩ := reduce_surjective x
    rw [← reduce_act, raise_reduce, raise_reduce, ← reduce_act, map_nsmul (L.full.ρ g)]

abbrev restrict {H : Type} [Group H] [TopologicalSpace H] (r : H →ₜ* G) :
    Lat (X.comp r.toMonoidHom) I where
  cont := L.cont.comp _ (map_continuous r)
  b := L.b
  stable g := L.stable (r g)

theorem restrict_full {H : Type} [Group H] [TopologicalSpace H] (r : H →ₜ* G) :
    (L.restrict r).full = L.full.res r := rfl

theorem restrict_red {H : Type} [Group H] [TopologicalSpace H] (r : H →ₜ* G) (n) :
    (L.restrict r).red n = (L.red n).res r := rfl

theorem scale_into {B : Type} [TopologicalSpace B] [CompactSpace B]
    {f : B → X} (hf : Continuous f) :
    ∃ n : ℕ, ∃ x : B → Vec p I, ∀ b, L.inc (x b) = p^n • f b := by
  have hc : IsCompact (⋃ i, Set.range (fun b => ‖L.coord (f b) i‖)) :=
    isCompact_iUnion fun i => isCompact_range
      (((continuous_apply i).comp (L.coord_cont.comp hf)).norm)
  obtain ⟨M,hM⟩ := hc.bddAbove
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hp
  suffices h : ∀ b, ∃ x, L.inc x = p^n • f b by
    choose x hx using h
    exact ⟨n,x,hx⟩
  intro b
  refine L.inc_exists _ fun i => ?_
  have hb : ‖L.coord (f b) i‖ ≤ M := hM (Set.mem_iUnion.mpr ⟨i,b,rfl⟩)
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow,
    Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans hp) _), mul_one]
  exact hb.trans hn.le

end Lat
end OAI.NumberTheory.Langlands.Duality
