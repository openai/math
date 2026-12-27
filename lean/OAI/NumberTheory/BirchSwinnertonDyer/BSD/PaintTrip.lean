module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Trip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Switch

/-!
# Trip arrows induce maps of glints

Other side of `Trip`, now viewing the pitch arrow as the low-corner
instance of a comparison on a full pane with stellar satellite
operations. Assume the phase, if any, pays through an intermediate
depth after static switch. Assume spell computed on the crown with
this phase. The switches elsewhere stay compatible by credit:
the actual degree of the raw operation can be readjusted as the
mask varies, without changing the action at any common twists.
Thus the trip arrow induces that same comparison via the extended
crown square.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Dawn P6 Epoch

namespace P4.WX.Paint

variable {C : Context} {W : WX C} {P : Type*} [Category.{0} P] [Preadditive P]
  (p : W.Paint P)
  {v w : W.α → Wrd W.I} {ps qs : List (Cut W.T)}
  {d e : W.T} {f : Sat (W.limb v ps) (W.limb w qs) d}
  {g : Sat (W.limb v ps) (W.limb w qs) e}

lemma push_agrees (h : f.Agrees g) :
    (p.push f).Agrees (p.push g) := by
  intro x y a b
  have a' : d ≤ y - x := le_sub_iff_add_le'.mpr a
  have b' : e ≤ y - x := le_sub_iff_add_le'.mpr b
  have t : f.relax a' = g.relax b' := Sat.ext fun _ _ _ => h ..
  have z := congrArg p.push t
  rw [push_relax,push_relax] at z
  exact congrArg (fun u => u.app x y (add_sub_cancel ..).le) z

end P4.WX.Paint

namespace P6.Epoch.Roster

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
  {I : Type} {b : Bgt I} {k : I → Docking}
  (X Y : e.Roster hs b k) (p : Spend b)
  {ps qs : List (Cut (hs.wx b.u).T)}

abbrev Restricts (ps qs) :=
  QSlot.Restr ((hs.wx b.u).trunk X.w) ps qs

abbrev payload :=
  X.pose.go Y.pose X.band Y.band

/-- Static switch trip. -/
def swerve (r : X.Restricts ps qs) (u v) :=
  Jet.trip (p.rail.paint hs) r (X.charge Y) (X.payload Y) u v

/-- Last stage of the trip after static switch. Allow slots matching
the target; i.e., the operation itself at target slot (not just the
canonical roster list), with supplied proof these agree. -/
abbrev Gust (z : (hs.wx b.u).T) :=
  ∀ qs, qs = Y.ps →
    Sat ((p.rail.paint hs).slot Y.w qs) ((p.rail.paint hs).slot Y.w qs) z

attribute [local irreducible] LegTwist.instPartialOrder

namespace Move

variable {P : Type*} [Category.{0} P] [Preadditive P]
  (L : (hs.wx b.u).Paint P)
  {X Y} (M : X.Move Y)
  {d t l a d' t' : Rise b.u}

abbrev mistStroke (d t l a : Rise b.u) (m) :=
  L.push (M.stroke d t m l a m)

@[instance_reducible]
def shade (d t l a : Rise b.u) (m) :
    X.wash L d t m ⟶ Y.wash L l a m :=
  (M.mistStroke L d t l a m).app _ _ (Jet.gap (hs.wx b.u) _ _)

variable [Nonempty I] {m n : Finset Bool}

lemma brush_shade (h : X.Funded Y d t l a) (mn : m ⊆ n) :
    X.brush L d t mn ≫ shade L M d t l a n =
      shade L M d t l a m ≫ Y.brush L l a mn := by
  have z : (M.mistStroke L d t l a m).Agrees (M.mistStroke L d t l a n) :=
    L.push_agrees
      ((M.credit (h m)).agrees₂ (M.credit (h n)) M.go)
  exact (z.square ..).symm

private lemma swerve_shade (r : X.Restricts X.ps Y.ps) (h : X.Funded Y d t l a) (m) :
    X.swerve Y p r (X.hat d t m) (Y.hat l a m) = shade (p.rail.paint hs) M d t l a m := by
  have z : Jet.operate (hs.wx b.u) r (X.charge Y) (X.payload Y) (X.gain Y d t m l a m) =
      M.stroke d t m l a m :=
    ((M.credit (h m)).advance_prepend (X.lay.goSlot Y.lay)
      (QSlot.res _ _ _ r)).symm
  rw [swerve,Jet.trip]
  erw [z]
  rfl

variable {u v : (hs.wx b.u).T}
  {p} {g : X.Gate d t} {g' : Y.Gate d' t'}
  {w : X.hem p d ⟶ Y.hem p d'}
  (hp : ps = X.ps) (hq : qs = Y.ps)
  (hu : u = X.hat d t ∅) (hv : v = Y.hat d' t' ∅)
  (r : X.Restricts ps qs)

/-- No phase; at crown use the nominal static
charge operation (`go`). -/
lemma placid
    (h : X.Funded Y d t d' t')
    (S : Spell p g g' ((p.rail.paint hs).push M.go) w) :
    (X.shine p g hp hu).Map (Y.shine p g' hq hv) (X.swerve Y p r u v) w := by
  subst hp hq hu hv
  rw [swerve_shade p M r h]
  refine shine_map _ (fun mn => brush_shade (p.rail.paint hs) M h mn) S ?_
  exact (p.rail.paint hs).push_agrees
    ((M.credit (h Finset.univ)).agrees M.go) ..

/-- With phase; spell at crown via static stroke followed
by phase, with a paid intermediate trip twist for each mask. -/
lemma billowing
    (h : X.Funded Y d t l a)
    {z} (f : Y.Gust p z)
    (fee : ∀ m, Y.hat l a m + z ≤ Y.hat d' t' m)
    (S : Spell p g g' (((p.rail.paint hs).push (M.top d t l a)).comp (f _ rfl)) w) :
    (X.shine p g hp hu).Map (Y.shine p g' hq hv)
      (X.swerve Y p r u (Y.hat l a ∅) ≫ (f qs hq).app _ v ((fee ∅).trans hv.ge)) w := by
  subst hp hq hu hv
  rw [swerve_shade p M r h]
  let φ (m) : Y.wash (p.rail.paint hs) l a m ⟶ Y.wash (p.rail.paint hs) d' t' m :=
    (f _ rfl).app _ _ (fee m)
  refine shine_map (fun m => shade (p.rail.paint hs) M d t l a m ≫ φ m) ?_ S ?_
  · intro m n mn
    rw [← Category.assoc, brush_shade (p.rail.paint hs) M h, Category.assoc, Category.assoc]
    exact _ ≫= ((Sat.Agrees.refl (f _ rfl)).square ..).symm
  · exact (Sat.comp_app _ _ (Jet.gap (hs.wx b.u) _ _) (fee Finset.univ)).symm

end Move
end P6.Epoch.Roster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
