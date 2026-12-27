module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Bundle

/-! # Simultaneous approximation

On any finite collection we get time already using any unbounded
supply of markers with just projections and shifts. Including Taylor
at global integral centers we get also scalars and place projections.

In particular we obtain lateness, also for infinite collections,
hence a hub that serves all views at once.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Topology TopologicalSpace P2
open scoped RankMetric
attribute [local instance] PhasePlace.compactSpace

namespace View
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {ι : Type*} (X : ι → View p C) (N : ℕ)

/-- Simultaneous primary actions. -/
def all := WindowActions.pi fun i => (X i).screen

lemma laws_all : (all X).Laws := WindowActions.Laws.pi _ (fun i => (X i).screen_laws)

abbrev Big := ∀ i, End (X i).W.V

/-- A marker with the specified elementary operations available
simultaneously. In full mode also Taylor through one. -/
structure Live (R : Subring (Big X)) (full : Prop) (u : Ori) : Prop where
  proj (I) (hi : I ≤ u.span) : (fun i => (X i).marker.proj u I) ∈ R
  shift (I) (hi : I ≤ u.span) : (fun i => (X i).marker.repl u 1 I) ∈ R
  tay (a) (ha : PInt p a) : full → (fun i => (X i).marker.tay u a 1) ∈ R

section

variable {X} {R : Subring (Big X)} {full : Prop} {u : Ori}

lemma Live.ray (h : Live X R full u) :
    Sun.Ray R (fun i => (X i).W.key u) where
  low d := by simpa only [Console.low_eq, View.proj] using! h.proj _ (u.head_le d)
  shift hi := by simpa only [View.shift _ hi] using! h.shift _ hi

lemma Live.mix (h : Live X R full u) (hc : IsClosed (R : Set (Big X))) (hf : full) (s a b) :
    (fun i => (X i).mixed s a b u 1) ∈ R := by
  choose x hx using exists_adjusted s a b
  have ht : Tendsto (fun n i => (X i).marker.tay u (x n) 1) atTop _ :=
    tendsto_pi_nhds.mpr fun i => (X i).tendsto_mixed s a b u 1 hx
  exact hc.mem_of_tendsto ht (Eventually.of_forall fun n => h.tay _ (hx n).1 hf)

theorem simultaneous [Finite ι] (hc : IsClosed (R : Set (Big X)))
    (h : ∀ m, ∃ u : Ori, m ≤ u.aperture ∧ Live X R full u) :
    (∀ B, (all X).time B ∈ R) ∧
    (full → ∀ a, (all X).t a ∈ R) ∧
    (full → ∀ s, (all X).place s ∈ R) := by
  obtain ⟨cap,hcap⟩ := (finite_range (fun i => (X i).W.D)).bddAbove
  obtain ⟨n,hn⟩ := (finite_range (fun i => (X i).n)).bddAbove
  have hp (i) : (p : End (X i).W.V)^n = 0 :=
    pow_eq_zero_of_le (hn (mem_range_self i)) (X i).c.killed
  have g : Actor.Concert (fun i => (X i).player) R cap full := by
    intro m
    obtain ⟨u,hu,h⟩ := h m
    exact ⟨_,_,hu,h.ray,fun i => ((X i).resonates u).mono (hcap ⟨i,rfl⟩),
      fun c hf => by simpa only [mixed_const] using! h.mix hc hf ⊤ c c⟩
  refine ⟨g.time hp hc, g.scalar hp hc, fun hf s => ?_⟩
  obtain ⟨u,hu,h⟩ := h 2
  have hi : offset ≤ u.span := ⟨zero_le_one,hu⟩
  convert h.ray.rack (mul_mem (h.mix hc hf s 1 0) (h.ray.shift hi)) 1 using 1
  exact funext fun i => ((X i).mixed_place s u hi).symm

end

def pool := (all X).marker.genRing N

lemma wide (m) : ∃ u : Ori, N ≤ u.marker.tag ∧ m ≤ u.aperture := by
  obtain ⟨u,hu⟩ := (eventually_wide m).exists
  exact ⟨⟨{ u.marker with tag := N },u.rev⟩,le_rfl,hu⟩


lemma finite_late [Finite ι] : (all X).Late := by
  have live (N m) : ∃ u : Ori, m ≤ u.aperture ∧ Live X (pool X N).topologicalClosure True u := by
    obtain ⟨u,hu,h⟩ := wide N m
    exact ⟨u,h,{
      proj := fun I _ => (pool X N).le_topologicalClosure ((laws_all X).marker.proj_mem hu I)
      shift := fun I _ => (pool X N).le_topologicalClosure ((all X).marker.repl_mem hu 1 I)
      tay := fun a _ _ => (pool X N).le_topologicalClosure ((all X).marker.repl_mem hu a _)
    }⟩
  have h N := simultaneous (pool X N).isClosed_topologicalClosure (live N)
  exact ⟨fun s => Subring.mem_iInf.mpr (fun N => (h N).2.2 trivial s),
    fun B => Subring.mem_iInf.mpr (fun N => (h N).1 B),
    fun a => Subring.mem_iInf.mpr (fun N => (h N).2.1 trivial a)⟩

lemma late_of_finite {z : Big X} (h : ∀ F : Finset ι,
    (fun i : F => z i) ∈ (all (fun i : F => X i)).marker.lateRing) :
    z ∈ (all X).marker.lateRing := by
  refine Subring.mem_iInf.mpr fun N => mem_closure_iff.mpr fun o ho hz => ?_
  obtain ⟨F,U,hu,hs⟩ := isOpen_pi_iff.mp ho z hz
  let Y := fun i : F => X i
  let f : Big X →+* Big Y := RingHom.pi fun i => Pi.evalRingHom _ i.val
  have hopen : IsOpen (univ.pi fun i : F => U i.val) :=
    isOpen_set_pi (toFinite _) fun i _ => (hu _ i.property).1
  have hy : f z ∈ closure (pool Y N : Set (Big Y)) :=
    (all Y).marker.lateRing_le N (h F)
  obtain ⟨y,hy,hp⟩ := mem_closure_iff.mp hy _ hopen (fun i _ => (hu _ i.property).2)
  have hg : pool Y N ≤ (pool X N).map f :=
    (Ops.genRing_le ..).mpr fun u hu a I =>
      ⟨_, (all X).marker.repl_mem hu a I,rfl⟩
  obtain ⟨g,hg,rfl⟩ := hg hp
  exact ⟨g,hs (fun i hi => hy ⟨i,hi⟩ trivial),hg⟩

lemma all_late : (all X).Late where
  place s := late_of_finite X fun F => (finite_late (fun i : F => X i)).place s
  time B := late_of_finite X fun F => (finite_late (fun i : F => X i)).time B
  t a := late_of_finite X fun F => (finite_late (fun i : F => X i)).t a


theorem thesis_complete : Thesis p C := by
  let X := id (α := View p C)
  have hc : (all X).time.IsCountablyAdditive :=
    fun _ hm he => tendsto_pi_nhds.mpr fun i => (X i).player.countable hm he
  obtain ⟨H,h⟩ := WindowActions.exists_hub (laws_all X) hc (all_late X)
  exact ⟨H,fun Y => ⟨_, Y.served H (h.map (Pi.evalRingHom _ Y) (continuous_apply Y))⟩⟩

end View
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
