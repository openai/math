module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Persistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SimultaneousTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map.MapCell
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes

/-!
# Simultaneous interpolation: unified statement

The spindle-indexed tapes and slots (closes), field labels and aperture
are for the very family carrying packets with the asserted geometry.
Also, monomial projections send colors onto colors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open Mixed

variable {B : Base}
namespace Loom

variable (s : Loom B)

abbrev cells (a : Shape) (F : GField) :=
  ((s.spindle a).color B.P a.mult F).cell

/-- Properties of the unified family. -/
structure Joint [B.Valid] (p : s.Packets) : Prop extends s.Valid where
  pal : Palettes.Good B.pal Set.univ
  closes (a) : (s.spindle a).Closes B.pal Set.univ a.mult
  active (a F) {w} : 0 ≤ w →
    Price.IsActive (B.pal F) ((s.spindle a).X w) a.mult w ((s.spindle a).slot w F)
  aperture (a F) {w} (v) : 0 ≤ w →
    Price.Aperture (B.pal F) ((s.spindle a).X w) a.mult w ((s.spindle a).slot w F) v
  laws : (s.jets p).Laws
  extra : (s.jets p).Extra
  costs : (s.jets p).Costs
  exactness : (s.jets p).Exactness
  sectors {F : LField} (v : FinPlace F) {x y} (a I w) :
    5 ≤ v.p.val → x ≤ y → (s.jets p).Persistent v x y a I w
  compatible {a b} (f : Slice a b) (F I w g) :
    ((s.jets p).projSG f I w).push (s.cells a F I w g) = s.cells b F I w g

end Loom

def Unified : Prop :=
  ∀ (B : Base) [B.Valid], ∃ (s : Loom B) (p : s.Packets), s.Joint p

lemma Loom.joint [Price.ApertureTheory] [B.Valid] {s : Loom B} {p : s.Packets}
    (h : s.Valid) (hp : (s.jets p).Laws)
    (pg : Palettes.Good B.pal Set.univ)
    (hc : ∀ a, (s.spindle a).Closes B.pal Set.univ a.mult)
    (geo : Jets.ExactGeometry) (persist : Jets.Persistence) :
    s.Joint p where
  toValid := h
  pal := pg
  closes := hc
  active a _ _ hw := ((h.spindle a).holds hw).active trivial
  aperture a _ _ v hw := (((h.spindle a).holds hw).active trivial).aperture (pg.good trivial) v
  laws := hp
  extra := geo.extra _ hp
  costs := geo.costs _ hp
  exactness := geo.exactness _ hp
  sectors := persist.sectors _ hp
  compatible {a b} f F I u g := by
    have hv : (s.projMap f).Valid := hp.valid f
    have laws a : (s.tape a).Laws := hp.tape a
    have cell a := (hc a).color (F:=F) trivial
    obtain ⟨w,gt⟩ := exists_gt (max I.mass (max 0 u))
    rw [max_lt_iff, max_lt_iff] at gt
    have hw := gt.2.1.le
    have he : ((s.projMap f).SG I w).push (s.cells a F I w g) = s.cells b F I w g := by
      apply ((laws b).evG_monic gt.1).push_injective
      rw [← Mor.seq_push, ← hv.evG _ hw, Mor.seq_push]
      erw [(hc a).cell_ev I g trivial hw,(hc b).cell_ev I g trivial hw]
      exact h.push f _ _ hw
    change ((s.projMap f).SG I u).push _ = _
    let q : Nat.Primes := default
    have wide a :
        ((s.tape a).radSG q I u w).push (s.cells a F I w g) = s.cells a F I u g :=
      (cell a).rad_eq (laws a) q I g gt.2.2.le
    rw [← wide a, ← Mor.seq_push,hv.radSG q I gt.2.2.le,Mor.seq_push,he,wide]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
