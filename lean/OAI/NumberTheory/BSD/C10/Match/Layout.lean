module

public import OAI.NumberTheory.BSD.C10.Match.Span
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : ShaFiniteness.Stage} [C.Tensor]

theorem cylinder_mono {X Y : C.Obj} (p : Slot X Y) : Monotone p.cut := by
  intro U V h
  refine (Slot.facLink p.fac).iso.hom.map_mono ?_
  let f := U.incl.restrict V ((U.range_incl).le.trans h)
  let F := p.aux.tensRight
  have hh : F.map U.incl = F.map V.incl ∘ₒ F.map f := F.map_comp V.incl f
  change (F.map U.incl).range ≤ (F.map V.incl).range
  rw [hh]
  intro x hx
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨F.map f y, rfl⟩

@[simps]
def Span.cyl {X Y : C.Obj} (s : Span X) (p : Slot X Y) : Span Y where
  lo := p.cut s.lo
  hi := p.cut s.hi
  le := cylinder_mono p s.le

def Span.tens {X Y : C.Obj} (s : Span X) (t : Span Y) : Span (X ⊗ₒ Y) :=
  (s.cyl (Slot.left X Y)).pair (t.cyl (Slot.right X Y))

/-- Single summand with site ordering and disjoint coefficient slots. -/
structure Ribbon (D E : C.Obj) (P I : Type) where
  order : P × Bool ≃ I
  atPair : P → Slot D E
  joint : Slot.Joint atPair

/-- Direct sum decomposition (when R finite) with ribbons on the summands. -/
structure Layout (D E : C.Obj) (R P I : Type) where
  piece : R → C.Obj
  inc : ∀ r, piece r ⟶ₒ E
  prj : ∀ r, E ⟶ₒ piece r
  sum : ∀ [Fintype R], ∑ r, inc r ∘ₒ prj r = E.id
  retr : ∀ r, prj r ∘ₒ inc r = (piece r).id
  orth : ∀ {r s}, r ≠ s → prj r ∘ₒ inc s = 0
  ribbon : ∀ r, Ribbon D (piece r) P I

def Ribbon.sites {D E : C.Obj} {P I : Type} (d : Ribbon D E P I) (p : P) : Bool ↪ I where
  toFun b := d.order (p,b)
  inj' _ _ h := congrArg Prod.snd (d.order.injective h)

def Layout.sector {D E : C.Obj} {R P I : Type} (d : Layout D E R P I) (r : R) : E ⟶ₒ E :=
  d.inc r ∘ₒ d.prj r

end OAI.NumberTheory.BSD.C10
