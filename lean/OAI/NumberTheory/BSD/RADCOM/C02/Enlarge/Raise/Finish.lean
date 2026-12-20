module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Coat

/-!
# Closed space of fixed families

Closure in product topology; distances still common, so approximation
at one sample gives uniform approximation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Classical Topology

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
  {X Y : Mark.frame F τ}

def Finish (d : Ink r) : Set (Family r X) := closure {x | ∃ l, Coat d l x}

namespace Finish
variable {d : Ink r} {x : Family r X}

lemma of_coat {l} (hx : Coat d l x) : x ∈ Finish d := subset_closure ⟨l,hx⟩

lemma tiny (hx : x ∈ Finish d) : Tiny X.1 := by
  obtain ⟨_,_,l,h⟩ := mem_closure_iff.mp hx Set.univ isOpen_univ (Set.mem_univ _)
  exact h.tiny

lemma common {y} (hx : x ∈ Finish d) (hy : y ∈ Finish d) (i j) :
    dist (x i) (y i) = dist (x j) (y j) := by
  let s := {x : Family r X | ∃ l, Coat d l x}
  have both : (x,y) ∈ closure (s ×ˢ s) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  apply closure_minimal (t := {p : Family r X × Family r X |
      dist (p.1 i) (p.2 i) = dist (p.1 j) (p.2 j)}) _
    (isClosed_eq (by fun_prop) (by fun_prop)) both
  rintro _ ⟨⟨_,h⟩,_,k⟩
  exact h.common k i j

lemma approx [Nonempty σ] (hx : x ∈ Finish d) {ε : ℝ} (hε : 0 < ε) :
    ∃ l y, Coat d l y ∧ ∀ i, dist (x i) (y i) < ε := by
  obtain ⟨a⟩ := ‹Nonempty σ›
  obtain ⟨y,hy,l,h⟩ := mem_closure_iff.mp hx {y | dist (x a) (y a) < ε}
    (isOpen_lt (by fun_prop) continuous_const) (by simpa)
  exact ⟨l,y,h, fun i => (common hx (of_coat h) i a).trans_lt hy⟩

lemma step {y} (hx : x ∈ Finish d) (hy : y ∈ Finish d) (b) :
    (fun a => pick b (x a) (y a)) ∈ Finish d := by
  refine map_mem_closure₂ (f := fun x y a => pick b (x a) (y a)) ?_ hx hy ?_
  · cases b <;> unfold Function.uncurry <;> dsimp only [pick] <;> fun_prop
  · rintro _ ⟨l,h⟩ _ ⟨m,k⟩
    exact ⟨_, Coat.step b (h.mono (List.sublist_append_left l m))
      (k.mono (List.sublist_append_right l m))⟩

lemma stack (I : Slots) {x : I → Family r X} (hx : ∀ i, x i ∈ Finish d) :
    (fun a => lstk I (x · a)) ∈ Finish d := by
  let s := {y : Family r X | ∃ l, Coat d l y}
  have h : x ∈ closure (Set.pi Set.univ (fun _ => s)) := by
    rw [closure_pi_set]
    exact fun i _ => hx i
  refine map_mem_closure (f := fun y a => lstk I (y · a)) (by fun_prop) h ?_
  intro y hy
  choose l hl using (fun i => show ∃ l, Coat d l (y i) from hy i (Set.mem_univ i))
  let L := Finset.univ.toList.map l
  exact ⟨L.flatten, Coat.stack I (fun i =>
    (hl i).mono (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨i,by simp,rfl⟩)))⟩

@[instance_reducible] def system (d : Ink r) : Fixed r where
  has x := x ∈ Finish d
  origin X ht := of_coat (.nil (atom_zero d X ht))
  tiny hx := tiny hx
  inf hx hy := step hx hy false
  sup hx hy := step hx hy true
  stack I _ _ hx := stack I hx
  dist_eq hx hy := common hx hy
  closed hx hy := isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr hy) (.of_forall hx)
  shift s hx := by
    refine map_mem_closure (f := fun x a => shift (x a) s) (by fun_prop) hx ?_
    rintro _ ⟨_,h⟩
    exact ⟨_, h.slide s⟩
  ten hx hy := by
    refine map_mem_closure₂ (f := fun x y a => x a ⊗ᵍ y a)
      (by unfold Function.uncurry; fun_prop) hx hy ?_
    rintro _ ⟨_,h⟩ _ ⟨_,k⟩
    exact ⟨_, h.ten k⟩
  act g _ hx := by
    refine map_mem_closure (f := fun x a => g ▷ᵍ x a) (by fun_prop) hx ?_
    rintro _ ⟨_,h⟩
    exact ⟨_, h.act g⟩
  mix I _ ht g _ hx := by
    refine map_mem_closure (f := fun x a => lmix I g (x a)) (by fun_prop) hx ?_
    rintro _ ⟨_,h⟩
    exact ⟨_, Coat.mix _ h ht g⟩

lemma supports (d : Ink r) : (system d).Supports d.pt :=
  fun L I q h => of_coat (.nil (atom_box d L I q h))

end Finish
end OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise
