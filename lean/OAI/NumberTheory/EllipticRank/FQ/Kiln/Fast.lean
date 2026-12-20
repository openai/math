module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Window
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.WidePi
public import OAI.NumberTheory.RankCircuits.Rich.Glue
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {I : Obj} {a b : I → z.sig.Wire}

/-- `Low` Fast on cold side: stamps through given depth. -/
def Slow {z : Input} {I : Obj} (d : I → ℝˢ) {a : I → z.sig.Wire}
    (U : ∀ i, (C z).Zone (a i)) :=
  ∃ s : ∀ i, Stamp (a i), Boxed s ∧ ∀ i, (s i).Calls (d i) (U i)

/-- `Low` Fast on hot side: via plans (no depth accounting). -/
def Flash {z : Input} {I : Obj} {a : I → z.sig.Wire} (U : ∀ i, (H z).Zone (a i)) :=
  ∃ E : ∀ i, Plan (a i), Wide E ∧ ∀ i, (ambient z).zone (E i) = U i

namespace Slow

variable {d : I → ℝˢ} {U : ∀ i, (C z).Zone (a i)}

theorem mono (h : Slow d U) {e : I → ℝˢ} (l : ∀ i, d i ≤ e i) : Slow e U :=
  let ⟨s,k,u⟩ := h; ⟨s,k,fun i => (u i).mono (l i)⟩

theorem pull (h : Slow d U) {J : Obj} {g : J → I} (hg : IsInternal g) :
    Slow (fun j => d (g j)) (fun j => U (g j)) :=
  let ⟨_,k,u⟩ := h; ⟨_,k.pull hg,fun _ => u _⟩

theorem split (p q : IPred I) (pq : ∀ i, i ∈ q ↔ i ∉ p)
    (l : Slow (fun j : ISub p => d (ival j)) (fun j => U (ival j)))
    (r : Slow (fun j : ISub q => d (ival j)) (fun j => U (ival j))) :
    Slow d U := by
  have : q = otherSide p := ipred_ext (fun i => (pq i).trans mem_other.symm)
  subst q
  obtain ⟨s,a',u⟩ := l
  obtain ⟨t,b,v⟩ := r
  obtain ⟨x,rfl,rfl⟩ := reunite (fun i => Stamp (a i)) p s t
  exact ⟨x,Boxed.split p a' b,ival_cover p u v⟩

open Classical in
theorem piece {dV dW : I → ℝˢ} {V W : ∀ i, (C z).Zone (a i)}
    (p : I → Prop) (hp : IsPredicate p)
    (e : ∀ i, p i → U i = V i ∧ dV i ≤ d i)
    (f : ∀ i, ¬p i → U i = W i ∧ dW i ≤ d i)
    (l : Slow dV V) (r : Slow dW W) : Slow d U := by
  obtain ⟨s,a,u⟩ := l
  obtain ⟨t,b,v⟩ := r
  refine ⟨_,Boxed.ifRule p _ _ hp a b,fun i => ?_⟩
  split_ifs with h
  · rw [(e i h).1]; exact (u i).mono (e i h).2
  · rw [(f i h).1]; exact (v i).mono (f i h).2

end Slow

namespace Flash

variable {U : ∀ i, (H z).Zone (a i)}

theorem pull (h : Flash U) {J : Obj} {g : J → I} (hg : IsInternal g) :
    Flash (fun j => U (g j)) :=
  let ⟨_,k,u⟩ := h; ⟨_,k.pull hg,fun _ => u _⟩

theorem split (p q : IPred I) (pq : ∀ i, i ∈ q ↔ i ∉ p)
    (l : Flash (fun j : ISub p => U (ival j)))
    (r : Flash (fun j : ISub q => U (ival j))) :
    Flash U := by
  have : q = otherSide p := ipred_ext (fun i => (pq i).trans mem_other.symm)
  subst q
  obtain ⟨s,h,u⟩ := l
  obtain ⟨t,k,v⟩ := r
  obtain ⟨E,rfl,rfl⟩ := reunite (fun i => Plan (a i)) p s t
  exact ⟨E,⟨IsInternal.split p h.g k.g,Boxed.split p h.x k.x⟩,ival_cover p u v⟩

theorem piece {V W : ∀ i, (H z).Zone (a i)}
    {p : I → Prop} (hp : IsPredicate p)
    (e : ∀ i, p i → U i = V i) (f : ∀ i, ¬p i → U i = W i)
    (l : Flash V) (r : Flash W) : Flash U := by
  obtain ⟨q,h⟩ := hp
  apply split q (otherSide q) (fun _ => mem_other)
  · simp_rw [fun i => e _ ((h _).mpr (ival_mem i))]
    exact l.pull (by is_internal)
  · simp_rw [fun i => f _ (mt (h _).mp (mem_other.mp (ival_mem i)))]
    exact r.pull (by is_internal)
