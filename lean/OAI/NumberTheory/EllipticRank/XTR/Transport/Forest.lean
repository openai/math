module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Spell
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Paths

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {v} {x a : V.Sector}

def Bound (v : Vertical D V O) (x) := v.south ≤ x ∧ x ≤ v.north
theorem bound_tight (h : v.Tight x) : v.Bound x := ⟨h.1,h.2.1⟩

theorem Move.bound {tokens : V.Sector → Prop} {d}
    (m : Move tokens x d a) (bx : v.Bound x) (bt : ∀ a, tokens a → v.Bound a) :
    v.Bound a := by
  induction m with
  | read => exact bx
  | token h => exact bt _ h
  | inf _ _ i j => exact ⟨le_inf i.1 j.1,inf_le_left.trans i.2⟩
  | sup _ _ i j => exact ⟨i.1.trans le_sup_left,sup_le i.2 j.2⟩

variable (v) {J : NSA.Obj.{0}}

def trim (x) := x ⊓ v.north ⊔ v.south
@[legal] theorem legal_trim : Legal v.trim := by unfold trim; legal
theorem bound_trim (x) : v.Bound (v.trim x) :=
  ⟨le_sup_right,sup_le inf_le_right v.ord⟩
theorem trim_of {x} (hx : v.Bound x) : v.trim x = x := by
  rw [trim,inf_eq_left.mpr hx.2,sup_eq_left.mpr hx.1]

/-- An inventory with room for iterated shallow moves. -/
structure Forest (tile : J → V.Sector) where
  I : NSA.Obj.{0}
  [test : Testable I]
  time : I → ℕˢ
  ltLeg : Legal time
  ltCap (i) : time i ≤ iterCap
  y : I → V.Sector
  leg : Legal y
  safe (i) : v.Bound (y i)
  root (j) : ∃ i, time i = 0 ∧ y i = tile j
  step (i) (h : time i < iterCap) (a)
    (m : Move (· ∈ Set.range tile) (y i) 5 a) :
    ∃ u, time u = time i + 1 ∧ y u = a

attribute [instance] Forest.test
-- legal projections at a fixed forest; use local facts when needed.

theorem forest (idc : V.IDC iterCap) [shelf.Small J] [Nonempty J]
    {tile : J → V.Sector} (leg : Legal tile) (bt : ∀ j, v.Bound (tile j)) :
    Nonempty (v.Forest tile) := by
  obtain ⟨K,m,⟨k⟩,f,enc,br⟩ := move_codes shelf leg 5
  have := Script.fit (K := K)
  have := Scale.Small.testable shelf J
  let W := J ×ᵢ Script K iterCap
  let parent (t : ℕˢ) (w : W) := ipair (ifst w) (Script.keep k t (isnd w))
  obtain ⟨z,lz,z0,zs⟩ := idc.braid (x := fun w : W => tile (ifst w)) (by legal)
    (fun t w p => f (Script.read k t (isnd w)) (v.trim (p (parent t w))))
    (br (by legal) (.sup (.inf (.read (by legal)) (.const (by legal))) (.const (by legal))))
  have small : shelf.Small (HFin (iterCap+1)) :=
    Scale.small_hFin (by push_cast; unfold iterCap; trop [shelf_cmp])
  have := Scale.Small.testable shelf (HFin (iterCap+1))
  let time (i : HFin (iterCap+1) ×ᵢ W) := hval (ifst i)
  let y i := v.trim (z (time i) (parent (time i) (isnd i)))
  refine ⟨⟨_,time,by legal, fun i => ?_, y,by legal,fun _ => v.bound_trim _, ?_, ?_⟩⟩
  · unfold time
    suffices ∀ n (j : HFin (n+1)), hval j ≤ n from this _ _
    standardize; omega
  · intro j
    obtain ⟨t,ht⟩ : ∃ t : HFin (iterCap+1), hval t = 0 := by
      generalize iterCap = n; standardize; exact ⟨0,rfl⟩
    refine ⟨ipair t (ipair j (Script.constant k)), ?_⟩
    simp [y,parent,time,ht,z0,v.trim_of (bt j)]
  · intro i h a mv
    obtain ⟨c,hc⟩ := enc _ _ mv
    obtain ⟨u,u₁,u₂⟩ := Script.extend k (isnd (isnd i)) h c
    obtain ⟨t,ht⟩ : ∃ t : HFin (iterCap+1), hval t = time i + 1 := by
      revert h; generalize time i = b; generalize iterCap = n
      standardize; intro g; exact ⟨⟨_,by omega⟩,rfl⟩
    refine ⟨ipair t (ipair (ifst (isnd i)) u), ?_⟩
    simp [y,parent,time,ht,zs _ h,u₁,u₂,← hc]
    have ba := mv.bound (v.bound_trim _) (by rintro _ ⟨j,rfl⟩; exact bt j)
    rw [← hc] at ba
    exact v.trim_of ba

end OAI.NumberTheory.RankCircuits.XTR.Vertical
