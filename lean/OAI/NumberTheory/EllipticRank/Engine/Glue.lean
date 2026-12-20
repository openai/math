module
public import OAI.NumberTheory.EllipticRank.Engine.LiveMany
public import OAI.NumberTheory.EllipticRank.Engine.Generic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

namespace Market

variable {I : NSA.Obj.{0}} [o.q.Small I]

/-- Combine apart sockets to a single ready socket. -/
theorem Ready.glue (F : I → Socket s) (l : Legal F)
    (p : ∀ i, M.Ready o (F i)) (a : ∀ i j, i ≠ j → (F i).Apart (F j)) :
    ∃ k, M.Ready o k ∧ ∀ i, k.comp (channel s i) = F i := by
  classical
  rcases isEmpty_or_nonempty I with n|⟨t⟩
  · obtain ⟨k,w⟩ := M.exists_ready o
    exact ⟨k,w,fun i => isEmptyElim i⟩
  have := o.q.small_hFinite I
  obtain ⟨F,rfl⟩ := l.internal
  obtain ⟨k,e⟩ := glue_channels F a
  obtain ⟨D,v,h⟩ := Valid.covers (opack fun i => Socket.range (F i)) (by
    intro i
    rw [opack_apply (by legal)]
    exact p i)
  refine ⟨k,⟨D,v,?_⟩,e⟩
  intro x m
  obtain ⟨y,rfl⟩ := k.mem_range.mp m
  obtain ⟨i,z,rfl⟩ := channel_surj t.some y
  rw [← k.comp_apply,e]
  specialize h i
  rw [opack_apply (by legal)] at h
  exact h (Socket.mem ..)

/-- Distributed silence: if the guards individually live on a board.
We apply this with all of them on the glued socket. -/
theorem Silent.gather_plug {k} (w : M.Ready o k) (F : I ⟶ᵢ HFinset (claims s)) :
    M.Silent o (plug k ▷ gather F) ↔ ∀ i, M.Silent o (plug k ▷ F i) := by
  have hk := o.q.small_hFinite I
  refine ⟨fun h i => h.down (Op.load_mono (le_gather hk F i)),fun h => ?_⟩
  let Y := opack fun i => plug k ▷ F i
  have app (i) : Y i = plug k ▷ F i := opack_apply (by legal) _
  obtain ⟨D,d,l⟩ := w
  have p : M.Silent o (gather Y) :=
    joinAll Y (fun i => ⟨D,d,by rw [app]; exact (Guard.onPlug _ _).mono l⟩) (fun i => by rw [app]; exact h i)
  apply p.down
  intro _ m
  obtain ⟨c,g,rfl⟩ := Op.mem_load _ |>.mp m
  obtain ⟨i,v⟩ := (mem_gather hk).mp g
  exact (mem_gather hk).mpr ⟨i,by rw [app]; exact Op.run_mem _ v⟩
