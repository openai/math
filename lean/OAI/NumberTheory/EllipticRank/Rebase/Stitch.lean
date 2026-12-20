module
public import OAI.NumberTheory.EllipticRank.Rebase.Send
public import OAI.NumberTheory.EllipticRank.XTR.Sector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

variable {N D : C.Zone X.wire}

/-- New object on same wire, `N/D`. -/
abbrev sheetObj (X : C.Obj) {N D : C.Zone X.wire} (e : D ≤ N) : C.Obj :=
  ⟨X.wire,N,D,e⟩

/-- Relate via common representative in `U`. -/
def stitch (U : X.Sub) (e : D ≤ N) : Trace X (sheetObj X e) :=
  (X ×ₕ sheetObj X e).hull (U.zone.image ((Knobs.id _).pair (Knobs.id _)))

@[legal] theorem legal_sheetObj : Legal (@sheetObj G κ C) := by unfold sheetObj; legal
@[legal] theorem legal_stitch : Legal (@stitch G κ C) := by unfold stitch; legal

variable {e : D ≤ N}

/-- Framing via common wire. `lo`, `hi`: denominator cuts out `L`
within `U`, and new numerator fills no extra. `same`: the relation is
precisely by common representative from `U`. -/
structure Anchor (r : Trace X (sheetObj X e)) (L U : X.Sub) : Prop where
  lo : L.zone = U.zone ⊓ D
  hi : N = U.zone ⊔ D
  same {o : Obs G} {x : X.El o} {x'} :
    Match r x x' ↔ ∃ a ∈ₕ U.zone, ∃ h h', X.view a h = x ∧ (sheetObj X e).view a h' = x'

theorem Anchor.mk_stitch (l : L.zone = U.zone ⊓ D) (u : N = U.zone ⊔ D) :
    Anchor (stitch U e) L U := by
  refine ⟨l,u,?_⟩
  intro o x x'
  rw [Match,stitch,mem_hull]
  constructor
  · rintro ⟨a,i,h,d⟩
    obtain ⟨b,v,ab⟩ := Zone.mem_image.mp i
    rw [act_pair,act_id] at ab
    subst a
    refine ⟨_,v,U.hi v,(le_sup_left.trans u.ge) v,El.pair_inj.mp ?_⟩
    rw [El.pair_view]
    exact d
  · rintro ⟨a,k,h,h',rfl,rfl⟩
    rw [El.pair_view]
    exact ⟨_,Zone.mem_image.mpr ⟨_,k,by simp⟩,_,rfl⟩

namespace Anchor
variable {r : Trace X (sheetObj X e)}
variable (h : Anchor r L U)
include h

theorem top : U.zone ≤ N := le_sup_left.trans h.hi.ge

theorem den : X.den ≤ D := L.lo.trans (h.lo.le.trans inf_le_right)

theorem post {a : C.Pin o X.wire} (u : a ∈ₕ U.zone) :
    Match r (X.view a (U.hi u)) ((sheetObj X e).view a (h.top u)) :=
  h.same.mpr ⟨_,u,_,_,rfl,rfl⟩

theorem frames : Frames r L U := by
  apply Frames.of_match
  · intro _ _ _ m n
    obtain ⟨a,_,_,_,rfl,rfl⟩ := h.same.mp m
    obtain ⟨b,_,_,_,eqn,rfl⟩ := h.same.mp n
    exact view_eq.mpr (h.den (view_eq.mp eqn.symm))
  · rw [forall_view]
    intro a u
    obtain ⟨b,v,c,d,rfl⟩ := Zone.mem_sup.mp (h.hi.le u)
    have w : (sheetObj X e).view c (e d) = 0 := view_eq_zero.mpr d
    rw [← add_view (h := h.top v) (k := e d),w,add_zero]
    exact ⟨_,h.post v⟩
  · intro x
    constructor
    · intro m
      obtain ⟨_,v,_,_,rfl,a⟩ := h.same.mp m
      exact Sub.view_mem.mpr <| h.lo.ge <| Zone.mem_inf.mpr ⟨v,view_eq_zero.mp a⟩
    induction x using El.ind with | view a u =>
    rw [Sub.view_mem,h.lo,Zone.mem_inf]
    rintro ⟨v,d⟩
    have w : (sheetObj X e).view a (h.top v) = 0 := view_eq_zero.mpr d
    exact w ▸ h.post v
  · intro x
    constructor
    · rintro ⟨_,m⟩
      obtain ⟨_,v,_,_,rfl,_⟩ := h.same.mp m
      exact Sub.view_mem.mpr v
    induction x using El.ind with | view a u =>
    intro v; exact ⟨_,h.post (Sub.view_mem.mp v)⟩

theorem down_zone (T : X.Sub) :
    (r.down T).zone = (U.zone ⊓ T.zone) ⊔ D := by
  refine le_antisymm ?_ (sup_le ?_ (r.down T).lo)
  · intro _ a i
    have k := (r.down T).hi i
    obtain ⟨_,u,m⟩ := mem_down.mp ((Sub.view_mem (h := k)).mpr i)
    obtain ⟨b,v,_,_,rfl,d⟩ := h.same.mp m
    exact Zone.mem_sup.mpr ⟨_,Zone.mem_inf.mpr ⟨v,Sub.view_mem.mp u⟩,
      a-b,view_eq.mp d.symm,by abel⟩
  intro _ _ i
  obtain ⟨v,a⟩ := Zone.mem_inf.mp i
  exact Sub.view_mem.mp ((h.post v).down (Sub.view_mem.mpr a))

theorem sends_wire {M F : C.Zone Y.wire} {i : F ≤ M} {s : Trace Y (sheetObj Y i)}
    (g : Anchor s K V)
    {w} (d : Descends X Y w) (a : D.image w ≤ F)
    (yes : d.hom.image U ≤ V) :
    ∃ m : Descends (sheetObj X e) (sheetObj Y i) w, Sends r s d.hom m.hom := by
  have v : U.zone.image w ≤ V.zone := by
    rw [← Sub.zone_le,d.zone_image] at yes
    exact le_sup_left.trans yes
  have num : N.image w ≤ M := by
    rw [h.hi,g.hi]
    intro _ _ c
    obtain ⟨_,k,rfl⟩ := Zone.mem_image.mp c
    obtain ⟨_,b,_,l,rfl⟩ := Zone.mem_sup.mp k
    rw [act_add]
    exact Zone.mem_sup.mpr ⟨_,v (Zone.mem_image.mpr ⟨_,b,rfl⟩),_,a (Zone.mem_image.mpr ⟨_,l,rfl⟩),rfl⟩
  have m : Descends (sheetObj X e) (sheetObj Y i) w := by
    apply Descends.mk'
    · exact fun _ u => num (Zone.mem_image.mpr ⟨_,u,rfl⟩)
    · exact fun _ u => a (Zone.mem_image.mpr ⟨_,u,rfl⟩)
  refine ⟨m,h.frames.toPartial,g.frames.toPartial,?_⟩
  intro _ _ _ n
  obtain ⟨_,u,_,_,rfl,rfl⟩ := h.same.mp n
  rw [Descends.hom_view,Descends.hom_view]
  exact g.post (v (Zone.mem_image.mpr ⟨_,u,rfl⟩))

end Anchor

/-- Canonical sector quotient. -/
def stone (s : X.Sector) : Trace X s.obj :=
  stitch s.hi (Sub.zone_le.mpr s.le)

@[legal] theorem legal_stone : Legal (@stone G κ C) := by unfold stone; legal

theorem stone_frames (s : X.Sector) : Frames (stone s) s.lo s.hi :=
  (Anchor.mk_stitch (inf_eq_right.mpr (Sub.zone_le.mpr s.le)).symm
    (sup_eq_left.mpr (Sub.zone_le.mpr s.le)).symm).frames

end OAI.NumberTheory.RankCircuits.Square
