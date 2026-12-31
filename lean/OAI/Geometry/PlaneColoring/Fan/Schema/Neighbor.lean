module

public import OAI.Geometry.PlaneColoring.Fan.Schema.Vertex

/-!
# Fan schema II — neighbors and rail observations

`d` is a direction in the phase grid; the formal neighbor of
`v` is `v.step d`. For neighbor rules we require safe positions
(coefficient room to step) and valid directions (`d.ok`).

For rail observations at center `v`, direction `d`, sense `t` (`true`
is positive), no validity test is needed unless using more geometry. The
semantic model makes observations available even at nonstandard indices,
simplifying some guards.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan.Schema

open FiniteModel

def Step (l : Lot) (v : V) (d : D) : Prop := v.safe ∧ d.ok l

structure Neighbor (s : Stage) extends Vertex s where
  /-- Sample reading is multi-color. -/
  many : s.Slot → V → D → Bool → Prop
  /-- Some cluster reading on the rail is disjoint from the given palette. -/
  miss : s.Slot → V → D → Bool → Mask → Prop
  /-- Some letter is disjoint from the given palette. -/
  omits : s.Slot → V → Mask → Prop
  /-- Seen at a transverse neighbor. -/
  transM : s.Slot → V → D → C → Prop
  /-- Edge at a transverse neighbor. -/
  transE : s.Slot → V → D → Mask → Prop
  /-- Cluster reading in the direction, either side. -/
  eitherB : s.Slot → V → D → Mask → Prop

structure NeighborRules {s : Stage} (x : Neighbor s) : Prop where
  prev : VertexRules x.toVertex
  rigid_many (v : V) (d : D) (t : Bool) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.many i v d t
  rigid_miss (v : V) (d : D) (t : Bool) (p : Mask) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.miss i v d t p
  rigid_omits (v : V) (p : Mask) : v.fixed s.lot →
    s.Rigid fun i => x.omits i v p
  rigid_transM (v : V) (d : D) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.transM i v d a
  rigid_transE (v : V) (d : D) (p : Mask) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.transE i v d p
  rigid_eitherB (v : V) (d : D) (p : Mask) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.eitherB i v d p

  /- Cluster readings, rail color/core/interface sets. -/

  cluster_letter (v : V) (d : D) (t : Bool) (p : Mask) :
    s.All fun i => x.B i v d t p → x.G i v p
  railY_def (v : V) (d : D) (t : Bool) (a : C) : a < 6 →
    s.All fun i =>
      x.railY i v d t a ↔ x.B i v d t (single a) ∨ AnyOther a fun b => x.railE i v d t (pair a b)
  railE_def (v : V) (d : D) (t : Bool) (p : Mask) : p.card = 2 →
    s.All fun i =>
      x.railE i v d t p ↔ x.B i v d t p ∨ ∃ c, (3 ≤ width s.lot ∧ c < 6 ∧ ¬ p.has c) ∧
      x.B i v d t (p ||| single c)
  miss_def (v : V) (d : D) (t : Bool) (p : Mask) :
    s.All fun i =>
      x.miss i v d t p ↔ (pal s.lot (~~~p) ∧ x.B i v d t (~~~p)) ∨ ∃ c, (p.card < 5 ∧ c < 6 ∧
      ¬ p.has c) ∧ x.miss i v d t (p ||| single c)
  railH_def (v : V) (d : D) (t : Bool) (a : C) : a < 6 →
    s.All fun i => ¬ x.railH i v d t a ↔ x.miss i v d t (single a)
  miss_hits (v : V) (d : D) (t : Bool) (p : Mask) :
    s.All fun i => x.miss i v d t p → Hits (~~~p) (x.railY i v d t)
  miss_step (v : V) (d : D) (t : Bool) (p : Mask) (a : C) : a < 6 →
    s.All fun i => x.miss i v d t p → ¬ x.railY i v d t a → x.miss i v d t (p ||| single a)
  eitherB_def (v : V) (d : D) (p : Mask) :
    s.All fun i => x.eitherB i v d p ↔ x.B i v d false p ∨ x.B i v d true p
  eitherB_letter (v : V) (d : D) (p : Mask) :
    s.All fun i => x.eitherB i v d p → x.G i v p

  /- Sampled letter is one of the cluster readings. -/

  sample_some (v : V) (d : D) (t : Bool) :
    s.All fun i => AnyColor (x.A i v d t)
  sample_width (v : V) (d : D) (t : Bool) (p : Mask) : p.card = width s.lot + 1 →
    s.All fun i => ¬ Contains p (x.A i v d t)
  sample_exact (v : V) (d : D) (t : Bool) (p : Mask) :
    s.All fun i => Exactly p (x.A i v d t) → x.B i v d t p
  sample_railY (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => x.A i v d t a → x.railY i v d t a
  sample_railH (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => x.railH i v d t a → x.A i v d t a

  many_of_pair (v : V) (d : D) (t : Bool) (a b : C) : VPair a b →
    s.All fun i => x.A i v d t a → x.A i v d t b → x.many i v d t
  many_further (v : V) (d : D) (t : Bool) (a : C) : a < 6 →
    s.All fun i => x.many i v d t → AnyOther a (x.A i v d t)
  many_present (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => x.many i v d t → x.A i v d t a → x.M i v a
  single_absent (v : V) (d : D) (t : Bool) (a : C) :
    s.All fun i => ¬ x.many i v d t → x.A i v d t a → ¬ x.M i v a
  many_four (v : V) (d : D) (t : Bool) :
    s.All fun i => x.many i v d t → x.m i v 4

  /- Disjointness from samples at 60° or a translated center. -/

  sample_rot (v : V) (d : D) (t : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.A i v d t a → ¬ x.A i v d.rot t a
  sample_step (v : V) (d e : D) (t : Bool) (a : C) : Step s.lot v e →
    s.All fun i => x.A i v d t a → ¬ x.A i (v.step e) d t a

  /- Transversals. -/

  omits_choice (v : V) (p : Mask) :
    s.All fun i => x.omits i v p → ∃ q, (pal s.lot q ∧ p.disj q) ∧ x.G i v q
  omits_blocker (v : V) (p : Mask) : 2 ≤ p.card →
    s.All fun i => x.G i v p → x.omits i v p
  omits_edge (v : V) (p : Mask) :
    s.All fun i => x.E i v p → x.omits i v p
  omits_blocker_at (v : V) (d : D) (p : Mask) : Step s.lot v d ∧ 2 ≤ p.card →
    s.All fun i => x.G i (v.step d) p → x.omits i v p
  omits_edge_at (v : V) (d : D) (p : Mask) : Step s.lot v d →
    s.All fun i => x.E i (v.step d) p → x.omits i v p

  /- Contacts and probe rules. -/

  shared_contact (v : V) (d : D) (a : C) : Step s.lot v d →
    s.All fun i => x.M i v a → x.M i (v.step d) a → x.contact i v a
  R_unique (v : V) (d e : D) (p : Mask) : Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d →
    s.All fun i => x.E i v p → x.R i (v.step d) p → ¬ x.R i (v.step e) p
  R_other (v : V) (d : D) (p : Mask) : Step s.lot v d →
    s.All fun i => x.R i v p → Contains p (x.M i (v.step d)) → x.O i (v.step d) p
  R_rail (v : V) (d : D) (p : Mask) : Step s.lot v d →
    s.All fun i => x.R i v p → x.E i (v.step d) p → x.railE i v d false p ∨ x.railE i v d true p
  R_of_rail (v : V) (d : D) (t : Bool) (p : Mask) : Step s.lot v d →
    s.All fun i => x.railE i v d t p → x.O i (v.step d) p → x.R i v p
  triple_dust (v : V) (d : D) (t : Bool) (p : Mask) : Step s.lot v d ∧ 2 ≤ p.card →
    s.All fun i => x.B i v d t p → ¬ x.G i (v.step d) p

  /- Crossing and transverse contacts. -/

  transM_step (v : V) (d e : D) (a : C) : Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d ∧ e ≠ d.opp →
    s.All fun i => x.M i (v.step e) a → x.transM i v d a
  transE_step (v : V) (d e : D) (p : Mask) : Step s.lot v d ∧ e.ok s.lot ∧ e ≠ d ∧ e ≠ d.opp →
    s.All fun i => x.E i (v.step e) p → x.transE i v d p
  trans_degree (v : V) (d : D) (a : C) : Step s.lot v d →
    s.All fun i => x.m i v 3 → x.M i v a → x.M i (v.step d) a → x.transM i v d a → x.big i v a
  cross_single (v : V) (d : D) (p : Mask) (a : C) : Step s.lot v d ∧ a < 6 →
    s.All fun i => x.E i (v.step d) p → x.transM i v d a → ¬ Within (p ||| single a) (x.M i v)
  cross_pair (v : V) (d : D) (p q : Mask) : Step s.lot v d →
    s.All fun i =>
      x.E i (v.step d) p → x.transE i v d q → Within (p ||| q) (x.M i v) → x.eitherB i v d p

end OAI.Geometry.PlaneColoring.Fan.Schema
