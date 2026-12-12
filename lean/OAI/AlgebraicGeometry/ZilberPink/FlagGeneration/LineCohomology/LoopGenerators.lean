module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.MonodromyEquations
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Loops

Existence (no bounds yet) and initialCost.
Uses Curves.FreeLine, as CocycleExtension.Free.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma plane_ncard (b : B.U.Mark) : (plane G (place B b))ᶜ.ncard = G.d+1 := by
  classical
  let f := G.eval (place B b)
  have nf : f ≠ 0 := (h.monic _).ne_zero
  have e : (plane G (place B b))ᶜ = ↑f.roots.toFinset := by
    ext z
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots nf]
    exact not_not
  have d : f.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot nf]
    exact fun k => h.geom.simple _ _ k.1 (fun s => place_off b s.1) k.2
  rw [e, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup d]
  exact (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans (h.degree _)

omit h in
lemma generators_transport {X Y : Type} [Group X] [Group Y] {I : Type}
    {g : I → X} (t : Subgroup.closure (Set.range g) = ⊤)
    (f : X →* Y) (s : Function.Surjective f) :
    Subgroup.closure (Set.range (f ∘ g)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure,t]
  exact top_unique fun y _ => by obtain ⟨x,rfl⟩ := s y; exact ⟨x, trivial, rfl⟩

open Curves in
lemma generators (b) (x : plane G (place B b)) :
    ∃ g : G.Tag → FundamentalGroup _ x, Subgroup.closure (Set.range g) = ⊤ := by
  let S := plane G (place B b)
  have k := h.plane_ncard b
  let a : G.Tag ≃ (Sᶜ : Set ℂ) := by
    letI : Fintype (Sᶜ : Set ℂ) :=
      (Set.finite_of_ncard_pos (k.symm ▸ Nat.succ_pos _)).fintype
    change Sᶜ.ncard = _ at k
    rw [← Set.fintypeCard_eq_ncard] at k
    exact Fintype.equivOfCardEq (by simpa [Geometry.Tag] using k.symm)
  let p : G.Tag ↪ ℂ :=
    ⟨Subtype.val ∘ a, Subtype.val_injective.comp a.injective⟩
  let : FreeLine := Bipartite.assemblyStepFreeLine
  obtain ⟨w,_⟩ := FreeLine.positive S p (by
    change S = (Set.range (Subtype.val ∘ a))ᶜ
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_val]
    exact (compl_compl S).symm)
  exact ⟨_, generators_transport (FreeGroup.closure_range_of G.Tag)
    (w.loops x).symm.toMonoidHom (w.loops x).symm.surjective⟩

lemma existsEquivariantPrimitive (b) (a) : ∃ f : M.Fiber b → _, h.Hot a f := by
  let V := h.lens b
  let y := V.ne.some
  let x := V.proj y
  obtain ⟨g,gen⟩ := h.generators b x
  let s : Curves.Pfiber V.proj x := ⟨y,rfl⟩
  let u i := V.covering.monodromy (g i) s
  exact (h.existsLoopCorrection gen s (fun i => (u i).val) (fun _ => rfl)
    (fun i => h.same rfl (congrArg Subtype.val (Eq.symm (u i).prop)))).2 a
