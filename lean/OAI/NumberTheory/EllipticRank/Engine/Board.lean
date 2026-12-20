module
public import OAI.NumberTheory.EllipticRank.Engine.Decode
public import OAI.NumberTheory.EllipticRank.Engine.Entail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

open Classical
variable {i j : Owner s} {D E : Board s}

@[internal] def Board.area (D : Board s) : Region s := ★({x | x.owner ∈ D})
@[internal] def Owner.area (j : Owner s) : Region s := ({j} : Board s).area

@[simp] theorem mem_board {x : Store s} : x ∈ D.area ↔ x.owner ∈ D := by standardize; rfl
@[simp] theorem mem_owner {x : Store s} : x ∈ j.area ↔ x.owner = j := by simp [Owner.area]

theorem Owner.socket_in (j : Owner s) : j.socket.range ⊆ j.area := by
  intro x m
  obtain ⟨i,rfl⟩ := j.socket.mem_range.mp m
  simp

theorem Board.area_mono (l : D ≤ E) : D.area ⊆ E.area :=
  fun _ m => mem_board.mpr (l (mem_board.mp m))

theorem Owner.area_in (m : j ∈ D) : j.area ⊆ D.area :=
  Board.area_mono (only_iff.mpr m)

theorem Owner.socket_sub (m : j ∈ D) : j.socket.range ⊆ D.area :=
  fun _ v => area_in m (j.socket_in v)

theorem Board.area_miss (n : j ∉ D) : D.area ⊆ j.areaᶜ :=
  fun _ v => mem_compl.mpr fun w => n (mem_owner.mp w ▸ mem_board.mp v)

theorem Board.miss_socket (n : j ∉ D) : D.area ⊆ j.socket.rangeᶜ :=
  fun _ v => mem_compl.mpr fun w => mem_compl.mp (area_miss n v) (j.socket_in w)

theorem Owner.apart (n : i ≠ j) : i.socket.Apart j.socket :=
  fun _ v => Board.miss_socket (D := {i}) (by simp [Ne.symm n]) (i.socket_in v)

theorem Board.outside (D : Board s) : ∃ j : Owner s, j ∉ D := by
  have : ∃ j : Owner s, j.level = D.nextLevel := by
    standardize; exact ⟨⟨0,_,0,Sum.inl 0⟩,rfl⟩
  obtain ⟨j,h⟩ := this
  exact ⟨j,fun m => (Board.level_lt m).ne h⟩

theorem Board.fresh (D : Board s) : ∃ i : Socket s, D.area ⊆ i.rangeᶜ := by
  obtain ⟨j,n⟩ := D.outside; exact ⟨_,Board.miss_socket n⟩

namespace Board

/-- Joint guard. -/
@[internal] def jobs (D : Board s) : Guard s := splice D (opack Owner.job)

theorem mem_jobs {c} : c ∈ D.jobs ↔ ∃ j ∈ D, c ∈ Owner.job j := by
  standardize; exact Finset.mem_biUnion

@[simp] theorem jobs_bot : (⊥ : Board s).jobs = ⊥ := splice_bot _
@[simp] theorem jobs_only (j : Owner s) : ({j} : Board s).jobs = j.job := by
  apply HFinset.ext; simp [mem_jobs]
@[simp] theorem jobs_sup (D E : Board s) : (D ⊔ E).jobs = D.jobs ⊔ E.jobs := splice_sup ..

theorem jobs_mono (l : D ≤ E) : D.jobs ≤ E.jobs := splice_mono l
theorem le_jobs (m : j ∈ D) : j.job ≤ D.jobs := by
  rw [← jobs_only]; exact jobs_mono (only_iff.mpr m)

/-- Closed under parents. -/
@[internal] def Closed (D : Board s) :=
  ∀ j : Owner s, j ∈ D → j.parents ≤ D

theorem closed_bot : Closed (⊥ : Board s) := by simp [Closed]

theorem Closed.sup (hD : D.Closed) (hE : E.Closed) : (D ⊔ E).Closed :=
  fun j m => (mem_sup.mp m).elim (fun v => (hD j v).trans le_sup_left)
    (fun v => (hE j v).trans le_sup_right)

theorem closed_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (owners s))
    (h : ∀ i ∈ t, Closed (f i)) : Closed (splice t f) := by
  intro j m
  obtain ⟨k,v,w⟩ := mem_splice.mp m
  exact (h k v j w).trans (le_splice f v)

end Board

@[internal] def Owner.cluster (j : Owner s) := j.parents ⊔ ({j} : Board s)

theorem Owner.self (j : Owner s) : j ∈ j.cluster := by simp [cluster]
theorem Board.Closed.sub (h : D.Closed) (m : j ∈ D) : j.cluster ≤ D :=
  sup_le (h _ m) (only_iff.mpr m)

theorem Owner.closed (h : j.parents.Closed) : j.cluster.Closed := by
  intro i m
  rcases mem_sup.mp m with v|v
  · exact (h _ v).trans le_sup_left
  · obtain rfl : i = j := by simpa using v
    exact le_sup_left

/-- Private part of job, setting the other variables to zero. -/
@[internal] def Owner.localJob (j : Owner s) : Guard s := cut j.area ▷ j.job
