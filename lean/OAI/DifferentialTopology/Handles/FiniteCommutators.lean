module

public import OAI.DifferentialTopology.Handles.RegularChords
public import Mathlib.Order.Filter.Germ.Basic

namespace OAI

@[expose] public section

/-! A limiting argument reduces a family of commutation conditions to finitely many tests. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

structure TransportFamilyMember (X : Type) where
 valueGroup : Type
 [groupInstance : Group valueGroup]
 transport : (timeParameter → X) → valueGroup

attribute [instance] TransportFamilyMember.groupInstance

/-- Expression of a holonomy comparison, loops allowed in either of two declared sets. -/
structure MarkedChord (X : Type) where
 path : timeParameter → X
 sourceRegion : Set X
 targetRegion : Set X

variable {G : Type} [Group G] {H : (timeParameter → X) → G}
def MarkedChord.tests (f : MarkedChord X) (H : (timeParameter → X) → G) :=
 CommutesAfterTransport f.sourceRegion f.targetRegion H (f.path 0) (f.path 1) (H f.path)

variable {I : Type}
open Classical
def productGerm (m : Filter I) {G : I → Type}[∀ i, Group (G i)] (p : (i : I) → G i) :
      Germ m ((i : I) → G i) :=
   (fun i => MonoidHom.mulSingle G i (p i))

def transportGerm (m : Filter I) (w : I → TransportFamilyMember X) (p : timeParameter → X) :
    Germ m ((i : I) → (w i).valueGroup) :=
   productGerm m (fun i => (w i).transport p)

variable {m : Filter I} {w : I → TransportFamilyMember X}

lemma ultraproduct_eq_one_iff {G : I → Type}[∀ i, Group (G i)] {p :∀ i, G i} :
   productGerm m p=1 ↔ ∀ᶠi in m,p i=1:=by
   rw [productGerm,←Germ.coe_one, Germ.coe_eq]
   have t (i : I) : MonoidHom.mulSingle G i (p i) = 1 ↔ p i = 1 := map_eq_one_iff _ (Pi.mulSingle_injective _)
   simp only[EventuallyEq, Pi.one_apply, t]

variable {U : Set X}
def EventuallyTransport (U : Set X) (m : Filter I) (w : I → TransportFamilyMember X) : Prop :=
   ∀L,IsCompact L→ L⊆U→∀ᶠi in m, IsPathTransport L (w i).transport

lemma EventuallyTransport.pathTransport (a : EventuallyTransport U m w) : IsPathTransport U
    (transportGerm m w) := by
 constructor
 · intro x i
   exact ultraproduct_eq_one_iff.mpr ((a _ isCompact_singleton (singleton_subset_iff.mpr i)).mono
       fun _ v => v.const _ rfl)
 intro p v
 unfold transportGerm productGerm
 rw[←Germ.coe_mul,←Germ.coe_mul, Germ.coe_eq]
 filter_upwards [a _ (isCompact_range v.continuous) (range_subset_iff.mpr v.mapsInto)] with i r
 simp only [Pi.mul_apply]
 rw [←map_mul,←map_mul,
      r.squareLaw (show ContinuousInto p (range p) from ⟨v.continuous, mem_range_self⟩)]

lemma tests_ultraproduct {p : MarkedChord X}
 (a:∀ᶠi in m, p.tests (w i).transport):
  p.tests (transportGerm m w) := by
 constructor
 rintro _ _ ⟨x, b, c, s, rfl⟩ ⟨y, d, e, t, rfl⟩
 change Commute (transportGerm m w x) (transportGerm m w p.path * transportGerm m w y * (transportGerm m w p.path)⁻¹)
 unfold transportGerm productGerm Commute SemiconjBy
 simp only [←Germ.coe_inv,←Germ.coe_mul, Germ.coe_eq]
 filter_upwards[a] with i j
 have u := j.commute (a := (w i).transport x) (b := (w i).transport y)
    ⟨_, b, c, s, rfl⟩ ⟨_, d, e, t, rfl⟩
 simpa only[Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, MulAut.conj_apply] using
    (u.map (MonoidHom.mulSingle (fun i => (w i).valueGroup) i)).eq

/-- The chord relations imply trivial transport around the prescribed loops. -/
def ChordImplication (U : Set X) (i : I → MarkedChord X) (T : Set (timeParameter → X))
    (R : Set I) : Prop :=
 ∀ {G : Type} [Group G] (H : (timeParameter → X) → G), IsPathTransport U H →
   (∀ r ∈ R, (i r).tests H) →∀ p ∈ T, H p = 1

lemma exists_nontrivial_transport {T : Set (timeParameter → X)} {i : I → MarkedChord X}
  {R : Set I} (t :¬ChordImplication U i T R) :
   ∃ w : TransportFamilyMember X, IsPathTransport U w.transport ∧ (∀ r ∈ R, (i r).tests w.transport) ∧ ¬∀ p ∈ T, w.transport p = 1 := by
   by_contra! a
   exact t fun {G} u H m v => a ⟨G, H⟩ m v

theorem finite_chords_suffice {i : I → MarkedChord X} {T : Set (timeParameter → X)}
  (s : T.Finite) (k : ChordImplication U i T univ) :
   ∃ R : Finset I, ChordImplication U i T (↑R) := by
  by_contra! a
  choose w j m n using fun r => exists_nontrivial_transport (a r)
  have p : EventuallyTransport U atTop w := fun _ _ u =>.of_forall fun r => (j r).restrict u
  have b := k _ p.pathTransport (fun r _ =>
     tests_ultraproduct ((eventually_ge_atTop ({r} : Finset I)).mono fun d l => m d r (l (Finset.mem_singleton_self _))))
  have q:∀ᶠr in atTop,∀f∈T,(w r).transport f=1:=
    (eventually_all_finite s).mpr fun f i => ultraproduct_eq_one_iff.mp (b f i)
  obtain ⟨d, z⟩ := q.exists
  exact n d z

def AllTransportsTrivialOn (W : Set X) (T : Set (timeParameter → X)) : Prop :=
   ∀ {G : Type}[Group G] (H : (timeParameter → X) → G), IsPathTransport W H →∀ p ∈ T, H p = 1

def AllTransportsCommute (W : Set X) (A : MarkedChord X) : Prop :=
   ∀ {G : Type}[Group G] (H : (timeParameter → X) → G), IsPathTransport W H → A.tests H

instance : Inhabited (TransportFamilyMember X) := ⟨⟨ℤˣ, fun _ => 1⟩⟩

lemma exists_nontrivial_local_transport {R : Set (Set X)} {T : Set (timeParameter → X)} :
   ∃ W,∃ w : TransportFamilyMember X, (¬∀ V ∈ R, AllTransportsTrivialOn V T) → W ∈ R ∧ IsPathTransport W w.transport ∧¬∀ p ∈ T, w.transport p = 1 := by
   by_cases d :∀ V ∈ R, AllTransportsTrivialOn V T
   · exact ⟨∅, default, fun a => (a d).elim⟩
   unfold AllTransportsTrivialOn at d
   push Not at d
   obtain ⟨V, i, G, x, H, k, y⟩ := d
   exact ⟨V, ⟨G, H⟩, fun _ => ⟨i, k, by push Not; exact y⟩⟩

/--
Triviality of transport around a finite set of loops persists under the prescribed changes of
domain.
-/
theorem eventually_trivial_transport
 {R : I → Set (Set X)} {J : Type} {A : J → MarkedChord X}
 {T : Set (timeParameter → X)}
 (s : T.Finite) (l : ChordImplication U A T univ)
 (pres:∀C,IsCompact C→C⊆U→∀ᶠi in m,∀V∈R i,C⊆V)
 (laws:∀j,∀ᶠi in m, ∀V∈R i, AllTransportsCommute V (A j)):
  ∀ᶠi in m,∀V∈R i,AllTransportsTrivialOn V T:=by
  choose W w y using fun i => exists_nontrivial_local_transport (R := R i) (T := T)
  by_contra d
  let b : Filter I := m ⊓ 𝓟 {i|¬∀ V ∈ R i, AllTransportsTrivialOn V T}
  have : NeBot b := frequently_iff_neBot.mp (not_eventually.mp d)
  have bad:∀ᶠi in b, W i∈R i∧IsPathTransport (W i) (w i).transport∧¬∀p∈T,(w i).transport p=1:=by
    exact ((show ∀ᶠi in 𝓟 {i|¬∀V∈R i,AllTransportsTrivialOn V T},
          ¬∀ V ∈ R i, AllTransportsTrivialOn V T from by simp).filter_mono
          (show b ≤ _ from inf_le_right)).mono y
  have sub : b ≤ m := inf_le_left
  have a : EventuallyTransport U b w := fun c d e =>
    (bad.and ((pres c d e).filter_mono sub)).mono fun _ v =>
      v.1.2.1.restrict (v.2 _ v.1.1)
  have q := l _ a.pathTransport (fun j _ => tests_ultraproduct ((bad.and ((laws j).filter_mono sub)).mono
     fun _ z => z.2 _ z.1.1 _ z.1.2.1))
  have t:∀ᶠi in b,∀f∈T,(w i).transport f=1:=
    (eventually_all_finite s).mpr fun f r => ultraproduct_eq_one_iff.mp (q f r)
  obtain ⟨_, v, n⟩ := (bad.and t).exists
  exact v.2.2 n

end DifferentialTopology.Handles

end

end

end OAI
