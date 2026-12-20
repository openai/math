module
public import OAI.NumberTheory.BSD.C10.Match.Layout
public import OAI.NumberTheory.BSD.C10.Twins.Operators
public import OAI.NumberTheory.BSD.Cat.Direct.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

@[simps]
def Span.direct {C : Stage} {R : Type} [Finite R] {X : C.Obj} {Y : R → C.Obj}
    (w : Direct X Y) (s : ∀ r, Span (Y r)) : Span X where
  lo := w.cut fun r => (s r).lo
  hi := w.cut fun r => (s r).hi
  le := w.cut_mono fun r => (s r).le

variable {L M : Stage} [L.Tensor] [M.Tensor] {D E : L.Obj}
variable {R P I : Type} [Finite R]

@[simps]
def Layout.direct (d : Layout D E R P I) : Direct E d.piece where
  inj := d.inc
  proj := d.prj
  same := d.retr
  ne := d.orth
  sum := by
    cases nonempty_fintype R
    rw [finsum_eq_sum_of_fintype]
    exact d.sum

def Layout.ofDirect {F : R → L.Obj} (w : Direct E F) (s : ∀ r, Ribbon D (F r) P I) :
    Layout D E R P I where
  piece := F
  ribbon := s
  inc := w.inj
  prj := w.proj
  sum := w.sum_univ
  retr := w.same
  orth := w.ne

variable [Fintype I] [DecidableEq I]

/-- Slot on cubes for a matched pair. -/
def Ribbon.slot (d : Ribbon D E P I) (c : Carrier L M) (p : P) :
    Slot (c.cube (.of Bool) D) (c.cube (.of I) E) :=
  c.slot (.of Bool) (.of I) (d.sites p) (d.atPair p)

/-- The layout's induced decomposition on the cube. -/
def Layout.directCube (d : Layout D E R P I) (c : Carrier L M) :
    Direct (c.cube (.of I) E) (fun r => c.cube (.of I) (d.piece r)) :=
  d.direct.map (c.functor (.of I))

theorem Layout.directCube_inj (d : Layout D E R P I) (c : Carrier L M) (r) :
    (d.directCube c).inj r = c.map (.of I) (d.inc r) := rfl

theorem Layout.directCube_proj (d : Layout D E R P I) (c : Carrier L M) (r) :
    (d.directCube c).proj r = c.map (.of I) (d.prj r) := rfl

theorem Layout.directCube_e (d : Layout D E R P I) (c : Carrier L M) (r) :
    (d.directCube c).e r = c.map (.of I) (d.sector r) :=
  ((c.functor (.of I)).map_comp ..).symm

variable [M.Full]

def Ribbon.interval (d : Ribbon D E P I) (c : Carrier L M)
    (pair : Span (c.cube (.of Bool) D)) : Span (c.cube (.of I) E) :=
  Span.box fun p => pair.cyl (d.slot c p)

def Layout.interval (d : Layout D E R P I) (c : Carrier L M)
    (pair : Span (c.cube (.of Bool) D)) : Span (c.cube (.of I) E) :=
  Span.direct (d.directCube c) fun r => (d.ribbon r).interval c pair

namespace Layout
variable (d : Layout D E R P I) (c : Carrier L M) (pair : Span (c.cube (.of Bool) D))

theorem interval_lo : (d.interval c pair).lo =
    (d.directCube c).cut (fun r => ((d.ribbon r).interval c pair).lo) := rfl

theorem interval_hi : (d.interval c pair).hi =
    (d.directCube c).cut (fun r => ((d.ribbon r).interval c pair).hi) := rfl

/-- The cut isolating the sector in the interval. -/
def zone (r : R) : (c.cube (.of I) E).Cut :=
  (d.interval c pair).lo ⊔ (c.map (.of I) (d.sector r)).map (d.interval c pair).hi

theorem zone_eq (r : R) :
    d.zone c pair r = (d.interval c pair).lo ⊔
      ((d.directCube c).inj r).map ((d.ribbon r).interval c pair).hi := by
  rw [zone, ← directCube_e, Direct.e, Hom.comp_map, interval_hi, Direct.map_proj_cut]

theorem lo_le_zone (r : R) : (d.interval c pair).lo ≤ d.zone c pair r :=
  le_sup_left

theorem zone_le_hi (r : R) : d.zone c pair r ≤ (d.interval c pair).hi := by
  rw [zone_eq]
  refine sup_le (d.interval c pair).le ?_
  rw [interval_hi]
  exact (d.directCube c).map_inj_le (fun r => ((d.ribbon r).interval c pair).hi) r

theorem map_proj_zone (r : R) :
    ((d.directCube c).proj r).map (d.zone c pair r) = ((d.ribbon r).interval c pair).hi := by
  rw [zone_eq, Hom.map_sup, ← Hom.comp_map, Direct.same, Hom.id_map,
    interval_lo, Direct.map_proj_cut, sup_eq_right.mpr ((d.ribbon r).interval c pair).le]

end Layout
end OAI.NumberTheory.BSD.C10
