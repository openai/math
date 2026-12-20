module
public import OAI.NumberTheory.EllipticRank.Engine.Board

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

namespace Market

/-- Local owner requirements. Last clause: parents pay enough
that one only needs to pay the local cut cost to run this job. -/
structure Certified (M : Market B) (o : Obs G) (j : Owner s) : Prop where
  closed : j.parents.Closed
  lower (i : Owner s) : i ∈ j.parents → i.level < j.level
  ok : B.Ok j.job
  place : j.job.On j.cluster.area
  fee : o.Vanish (M.delta j.parents.jobs j.job - M.cost j.localJob)

/-- A board we can use. Local requirements so that boards combine (`sup`,
`joinAll`) while extensions preserve price information (`Persist`). -/
structure Valid (M : Market B) (o : Obs G) (D : Board s) : Prop where
  light : o.q.Light D
  closed : D.Closed
  cert {j : Owner s} : j ∈ D → M.Certified o j

namespace Valid

theorem ok (p : M.Valid o D) : B.Ok D.jobs := by
  apply B.ok_splice _ _ (light_of_obs o p.light)
  intro j m
  rw [show opack Owner.job j = Owner.job j by standardize; rfl]
  exact (p.cert m).ok

theorem place (p : M.Valid o D) : D.jobs.On D.area := by
  intro c m
  obtain ⟨j,v,w⟩ := Board.mem_jobs.mp m
  exact ((p.cert v).place.mono (Board.area_mono (p.closed.sub v))) c w

theorem bot : M.Valid o ⊥ := ⟨light_bot,Board.closed_bot,by simp⟩

theorem sup (p : M.Valid o D) (q : M.Valid o E) : M.Valid o (D ⊔ E) :=
  ⟨light_sup p.light q.light,p.closed.sup q.closed,
    fun {_} m => (mem_sup.mp m).elim (fun v => p.cert v) (fun v => q.cert v)⟩

theorem down (p : M.Valid o D) (closed : E.Closed) (l : E ≤ D) : M.Valid o E :=
  ⟨light_mono p.light l,closed,fun {_} m => p.cert (l m)⟩

theorem extend (p : M.Valid o j.parents) (cj : M.Certified o j) :
    M.Valid o j.cluster := by
  refine ⟨light_sup p.light inferInstance,Owner.closed p.closed, ?_⟩
  intro i m
  rcases mem_sup.mp m with v|v
  · exact p.cert v
  · obtain rfl : i = j := by simpa using v
    exact cj

variable {I : NSA.Obj} (F : I ⟶ᵢ HFinset (owners s))

theorem batch {t : HFinset I} (ht : o.q.Light t) (p : ∀ i ∈ t, M.Valid o (F i)) :
    M.Valid o (splice t F) := by
  refine ⟨light_splice ht (fun i m => (p i m).light),
    Board.closed_splice t F (fun i m => (p i m).closed), ?_⟩
  intro j m
  obtain ⟨k,v,w⟩ := mem_splice.mp m
  exact (p k v).cert w

theorem joinAll [o.q.Small I] (p : ∀ i, M.Valid o (F i)) : M.Valid o (gather F) := by
  have := o.q.small_hFinite I
  rw [gather_splice]; exact batch F inferInstance (fun i _ => p i)
