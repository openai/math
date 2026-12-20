module
public import OAI.NumberTheory.EllipticRank.Engine.Live
public import OAI.NumberTheory.EllipticRank.Engine.EntailSum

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

theorem le_gather {I J : NSA.Obj} (h : HFinite I) (F : I ⟶ᵢ HFinset J) (i : I) :
    F i ≤ gather F := by
  rw [gather_splice]; exact le_splice _ (HFinset.mem_univ i)

namespace Market
variable {I : NSA.Obj.{0}} [o.q.Small I]

/-- Coverage of an `o`-small family: use home boards for legal choice,
then valid union. -/
theorem Valid.covers (F : I ⟶ᵢ regions s)
    (p : ∀ i, ∃ D, M.Valid o D ∧ F i ⊆ D.area) :
    ∃ D, M.Valid o D ∧ ∀ i, F i ⊆ D.area := by
  let t := opack fun i => Region.home (F i)
  have v (i) : M.Valid o (t i) ∧ F i ⊆ Board.area (t i) := by
    unfold t
    rw [opack_apply (by legal)]
    obtain ⟨_,d,h⟩ := p i
    exact Region.spec d h
  exact ⟨_,Valid.joinAll t (fun i => (v i).1),
    fun i _ h => Board.area_mono (le_gather (o.q.small_hFinite I) t i) ((v i).2 h)⟩

variable (z : I ⟶ᵢ exprs a)

theorem Live.covers (p : ∀ i, M.Live o (z i)) :
    ∃ D, M.Valid o D ∧ ∀ i, Expr.On (z i) D.area := by
  obtain ⟨D,v,h⟩ := Valid.covers (opack fun i => Expr.footprint (z i)) (by
    intro i
    rw [opack_apply (by legal)]
    simpa only [Expr.footprint_sub] using (p i).cover)
  refine ⟨D,v,fun i => ?_⟩
  specialize h i
  rw [opack_apply (by legal),Expr.footprint_sub] at h
  exact h

theorem Live.sum (t) (p : ∀ i, M.Live o (z i)) : M.Live o (Expr.sum t z) := by
  have := o.small I
  obtain ⟨_,v,h⟩ := Live.covers z p
  exact ⟨B.good_sum _ _ (fun i => (p i).good),_,v,Expr.on_sum _ _ (fun i _ => h i)⟩

theorem Silent.sum (t) (live : ∀ i, M.Live o (z i)) (hr : B.sense r) (md : G.Mod d)
    (p : ∀ i, M.Silent o {see r d (z i)}) : M.Silent o {see r d (Expr.sum t z)} :=
  let ⟨_,v,h⟩ := Live.covers z live
  ⟨_,v,.sum z v.ok hr md t (fun i => (p i).knows v (by simp [h]))⟩

theorem Silent.joinAll (F : I ⟶ᵢ HFinset (claims s))
    (live : ∀ i, ∃ D, M.Valid o D ∧ Guard.On (F i) D.area)
    (p : ∀ i, M.Silent o (F i)) : M.Silent o (gather F) := by
  obtain ⟨D,v,h⟩ := Valid.covers (opack fun i => Guard.footprint (F i)) (by
    intro i
    rw [opack_apply (by legal)]
    simpa only [Guard.footprint_sub] using live i)
  refine ⟨D,v,.joinAll v.ok F (fun i => (p i).knows v ?_)⟩
  specialize h i
  rw [opack_apply (by legal),Guard.footprint_sub] at h
  exact h
