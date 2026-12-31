module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Clearing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AF.AFProdSb

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Year-round bridge: active field placements
-/

open Filter
open scoped Ac Topology
variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  {Ω : Store.{0}} {I : Type}

theorem Case.distance (x : Case K A Ω) [x.w.Sound] {X : K}
    (f g : x.sys.pred X) :
    dist f g = (len x.w.C).sbDist (X := x.stock.F X) f g := by
  let p : Sb (x.stock.F X) := f
  let q : Sb (x.stock.F X) := g
  change rdist f g = (len _).sbDist p q
  rw [← Sb.dist_eq]
  change rdist f g = rdist p q
  rw [rdist_eq,rdist_eq]
  change rk (p ⊔ q) / x.w.port.W - rk (p ⊓ q) / x.w.port.W = _
  rw [Stock.Sound.unit,div_one,div_one]

private theorem push_dist {C : Ac} [Abel C] [Measured C] {X Y : C}
    (e : IsoA X Y) (p q : Sb X) :
    dist (e.hom.push p) (e.hom.push q) = dist p q := by
  apply (Mor.dist_push_le ..).antisymm
  refine le_trans ?_ (e.inv.dist_push_le ..)
  rw [← Mor.seq_push, ← Mor.seq_push, IsoA.hom_inv,Mor.aid_push,Mor.aid_push]

theorem Case.dist_graph (x : Case K A Ω) [x.w.Sound] {X Y : K}
    (f g : x.stock.arr X Y) :
    dist (x.graph f) (x.graph g) = 2 * (len _).rk (f-g) := by
  rw [x.distance]
  change (len _).sbDist (x.stock.F.graphSb f) (x.stock.F.graphSb g) = _
  rw [← Sb.dist_eq,AF.graphSb_eq,AF.graphSb_eq]
  exact (push_dist (x.stock.F.bipIso X Y).symm _ _).trans (Mor.dist_graph f g)

private theorem shift_clear {D : I → Type} [∀ i, MetricSpace (D i)]
    {x y z : ∀ i, D i} {L : Filter I}
    (h : Tendsto (fun i => dist (x i) (y i)) L (𝓝 0)) :
    Tendsto (fun i => dist (x i) (z i)) L (𝓝 0) ↔
      Tendsto (fun i => dist (y i) (z i)) L (𝓝 0) := by
  constructor <;> intro hz <;>
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa only [add_zero] using h.add hz)
  · intro i
    rw [dist_comm (x i) (y i)]
    exact dist_triangle _ _ _
  · exact fun _ => dist_triangle _ _ _

variable [Serre.Available.{0}] [Abel B] [Measured B] [TensorMeasured B]
  {D : UFrame I} {x : Case K A Ω} {y : Case K B Ω} {v : y.w.F.Scales 1}

theorem clears_iff [y.w.Sound] (q : Session D y.w v) (c : Chart I x y)
    (X Y : y.Obj D)
    (f : ∀ i, x.stock.arr (X.val i) (Y.val i))
    (e f' : ∀ i, y.stock.arr (X.val i) (Y.val i)) (h : Clears D c f e) :
    Clears D c f f' ↔ Case.lift q X Y e = Case.lift q X Y f' := by
  change _ ↔ q.roll X.get Y.get e = q.roll X.get Y.get f'
  rw [q.roll_eq_iff,Clears, shift_clear h]
  simp only [y.dist_graph]
  constructor
  · intro he
    simpa using! he.div_const 2
  · intro he
    simpa using! he.const_mul 2

@[instance_reducible]
def Case.tag (y : Case K B Ω) (D : UFrame I) (X : K) : y.Obj D :=
  ⟨fun _ => X, (D.ranked_ok _ _).mpr ⟨_, Eventually.of_forall fun _ => le_rfl⟩⟩

/-- A year-round bridge: core wires aligned; for active core arrows
there are aligned raw images clearing the static graph test. -/
structure Bridge (q : Session D y.w v) (g : Gate x.w q.stock) (c : Chart I x y) where
  iso (X : K) : IsoA (g.j (x.wire X)) (y.tag D X).get
  unit : g.j.unit.hom ≫ₐ g.j.map x.wire.unit.hom ≫ₐ (iso (tUnit K)).hom = (y.unity D).hom
  tensor (X Y : K) :
    (g.j.mul _ _).hom ≫ₐ g.j.map (x.wire.mul X Y).hom ≫ₐ (iso (X ⊗ₒ Y)).hom =
      (iso X).hom ⊗ₐ (iso Y).hom ≫ₐ (Case.mul (y.tag D X) (y.tag D Y)).hom
  aligns {X Y} (f : x.stock.arr X Y) :
    ∃ f' : I → y.stock.arr X Y,
      Clears D c (fun _ => f) f' ∧
      g.map (X := x.wire X) (Y := x.wire Y) f ≫ₐ q.stock.F.map (iso Y).hom =
        q.stock.F.map (iso X).hom ≫ₐ Case.lift q (y.tag D X) (y.tag D Y) f'

namespace Bridge
variable {q : Session D y.w v} {g : Gate x.w q.stock} {c : Chart I x y}
    (b : Bridge q g c) [y.w.Sound]

theorem iff_aligns {X Y} (f : x.stock.arr X Y) (f' : I → y.stock.arr X Y) :
    Clears D c (fun _ => f) f' ↔
      g.map (X := x.wire X) (Y := x.wire Y) f ≫ₐ q.stock.F.map (b.iso Y).hom =
        q.stock.F.map (b.iso X).hom ≫ₐ Case.lift q (y.tag D X) (y.tag D Y) f' := by
  obtain ⟨e,h,he⟩ := b.aligns f
  rw [he, (q.stock.F.map_isIso (b.iso X).hom_isIso).cancel_left]
  exact clears_iff q c (y.tag D X) (y.tag D Y) _ e _ h

omit [y.w.Sound] [Serre.Available] in
private theorem stamp (f : Shelf x.w) :
    x.w.F.map x.wire.unit.hom ≫ₐ x.atUnit f =
      f ≫ₐ x.w.F.map x.wire.unit.hom := by
  unfold Case.atUnit
  rw [← Mor.seq_assoc,← AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq]

omit [y.w.Sound] in
private theorem send_stamp (f : Shelf x.w) :
    g.send f ≫ₐ q.stock.F.map (y.unity D).hom =
      q.stock.F.map (g.j.unit.hom ≫ₐ g.j.map x.wire.unit.hom) ≫ₐ
        g.map (X := x.wire _) (Y := x.wire _) (x.atUnit f) ≫ₐ
          q.stock.F.map (b.iso _).hom := by
  rw [← b.unit,AF.map_seq,AF.map_seq,AF.map_seq,raₐ% g.send_unit,
    ← g.passive, ← raₐ% Gate.map_seq, ← stamp, Gate.map_seq, Mor.seq_assoc,Mor.seq_assoc]

omit [y.w.Sound] in
private theorem roll_stamp (q : Session D y.w v) (f : I → Shelf y.w) :
    entry q f ≫ₐ q.stock.F.map (y.unity D).hom =
      q.stock.F.map (y.unity D).hom ≫ₐ
        Case.lift q (y.tag D (tUnit K)) (y.tag D (tUnit K)) (fun i => y.atUnit (f i)) := by
  let X := (y.tag D (tUnit K)).get
  have e : (y.unity D).hom = (Stack D B).map (tUnit _) X (fun _ => y.wire.unit.hom) := rfl
  change _ = q.stock.F.map (y.unity D).hom ≫ₐ q.roll X X _
  erw [q.entry_roll,e,q.raw, ← q.roll_seq, ← q.roll_seq]
  exact q.congr _ _ (fun i => (stamp (f i)).symm)

include b in
theorem send_iff (f : Shelf x.w) (f' : I → Shelf y.w) :
    ClearsOne D c f f' ↔ g.send f = entry q f' := by
  rw [ClearsOne, b.iff_aligns,
    ← (q.stock.F.map_isIso (y.unity D).hom_isIso).cancel_right, b.send_stamp,roll_stamp,
    ← b.unit, ← Mor.seq_assoc g.j.unit.hom, q.stock.F.map_seq _ (b.iso _).hom,Mor.seq_assoc]
  exact (q.stock.F.map_isIso
    (g.j.unit.hom_isIso.seq (g.j.map_isIso x.wire.unit.hom_isIso))).cancel_left.symm

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
