module

public import OAI.Geometry.PlaneColoring.Fan.View

/-!
# Fan schema I — local vertex constraints

Antecedents of every rule outside `s.All` and `s.Rigid` are pure guard
conditions. Except `Rigid` (independence of slot), every rule body is
about a single slot `i` quantified uniformly by `s.All`. All are just
ordinary logical statements over the given interpretations `x` of the
predicate symbols; they double as propositional clause schemes, in the
fragment supported by FiniteModel.

Throughout, `v` indexes a formal position. Colors are encoded in [0,6);
masks are sets of colors in that range.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan.Schema

open FiniteModel

/-! Color-set formula abbreviations. Each one unfolds in FiniteModel. -/

def VPair (a b : C) : Prop := a < 6 ∧ b < 6 ∧ a ≠ b

def AnyColor (P : C → Prop) : Prop :=
  ∃ c, c < 6 ∧ P c

def AnyOther (a : C) (P : C → Prop) : Prop :=
  ∃ c, (c < 6 ∧ c ≠ a) ∧ P c

def Hits (p : Mask) (P : C → Prop) : Prop :=
  ∃ c, p.has c ∧ P c

def Contains (p : Mask) (P : C → Prop) : Prop :=
  ∀ c, p.has c → P c

def Within (p : Mask) (P : C → Prop) : Prop :=
  ¬Hits (~~~p) P

def Exactly (p : Mask) (P : C → Prop) : Prop :=
  Contains p P ∧ Within p P

def Bipartite (p q : Mask) (E : Mask → Prop) : Prop :=
  ∀ r, r.card = 2 ∧ (p &&& r) ≠ 0 ∧ (q &&& r) ≠ 0 → E r

structure Vertex (s : Stage) extends View s where
  /-- Color with degree at least two in the interface graph. -/
  big : s.Slot → V → C → Prop
  /-- Positive alternating OR-reachability on colors. -/
  zigzag : s.Slot → V → C → C → Prop

structure VertexRules {s : Stage} (x : Vertex s) : Prop where
  prev : ViewRules x.toView
  rigid_big (v : V) (a : C) :
    v.fixed s.lot → s.Rigid fun i => x.big i v a
  rigid_zigzag (v : V) (a b : C) :
    v.fixed s.lot → s.Rigid fun i => x.zigzag i v a b

  /- Multiplicity thresholds and flags at the vertex. -/

  m_one (v : V) : s.All fun i => x.m i v 1
  m_cap (v : V) : s.All fun i => ¬ x.m i v (cap s.lot + 1)
  m_mono (v : V) (c : C) : c < 7 →
    s.All fun i => x.m i v (c + 1) → x.m i v c
  m_lower (v : V) (p : Mask) :
    s.All fun i => Contains p (x.M i v) → x.m i v p.card
  m_upper (v : V) (p : Mask) :
    s.All fun i => Within p (x.M i v) → ¬ x.m i v (p.card + 1)

  thru_mem (v : V) (a : C) :
    s.All fun i => x.thru i v a → x.M i v a
  solid_thru (v : V) (a : C) :
    s.All fun i => x.solid i v a → x.thru i v a
  tame_mem (v : V) (a : C) :
    s.All fun i => x.tame i v a → x.M i v a
  contact_mem (v : V) (a : C) :
    s.All fun i => x.contact i v a → x.M i v a
  big_mem (v : V) (a : C) :
    s.All fun i => x.big i v a → x.M i v a

  hard_contact (v : V) (a : C) :
    s.All fun i => x.hard i v → x.M i v a → x.contact i v a
  nonhard (v : V) :
    s.All fun i => x.hard i v ∨ AnyColor fun a => x.M i v a ∧ ¬ x.contact i v a
  five_hard (v : V) :
    s.All fun i => x.m i v 5 → x.hard i v
  five_blocker (v : V) :
    s.All fun i => x.m i v 5 → ∃ p, multi s.lot p ∧ x.G i v p

  /- Pair graphs. Letters and blockers (multi-color letters). -/

  E_mem (v : V) (a b : C) : VPair a b →
    s.All fun i => x.E i v (pair a b) → x.M i v a
  O_mem (v : V) (a b : C) : VPair a b →
    s.All fun i => x.O i v (pair a b) → x.M i v a
  R_mem (v : V) (a b : C) : VPair a b →
    s.All fun i => x.R i v (pair a b) → x.M i v a

  G_single (v : V) (a : C) : a < 6 →
    s.All fun i => x.G i v (single a) → ¬ x.M i v a
  G_big (v : V) (p : Mask) (a : C) : 2 ≤ p.card ∧ p.has a →
    s.All fun i => x.G i v p → x.big i v a
  G_mem (v : V) (p : Mask) (a : C) : 2 ≤ p.card ∧ p.has a →
    s.All fun i => x.G i v p → x.M i v a
  G_hard (v : V) (p : Mask) : 2 ≤ p.card →
    s.All fun i => x.G i v p → x.hard i v
  G_extra (v : V) (p : Mask) : multi s.lot p →
    s.All fun i => x.G i v p → x.m i v (p.card + 2)
  G_pal (v : V) (p : Mask) : ¬ pal s.lot p →
    s.All fun i => ¬ x.G i v p
  G_complement (v : V) (p : Mask) :
    s.All fun i => x.G i v p → ¬ x.G i v (~~~p)
  G_nonedge (v : V) (p : Mask) : p.card = 2 →
    s.All fun i => x.G i v p → ¬ x.E i v p
  G_other (v : V) (p : Mask) : p.card = 2 →
    s.All fun i => x.G i v p → x.O i v p
  G_opposite (v : V) (p q : Mask) :
    2 ≤ p.card ∧ q.card = 2 →
    s.All fun i => x.G i v p → Within (p ||| q) (x.M i v) → x.R i v q

  /- Graph connectivity consequences. -/

  E_partner (v : V) (a : C) : a < 6 →
    s.All fun i => x.m i v 2 → x.M i v a → AnyOther a fun b => x.E i v (pair a b)
  E_second (v : V) (a b : C) : VPair a b →
    s.All fun i => x.big i v a →
      ∃ c : C, (c < 6 ∧ c ≠ a ∧ c ≠ b) ∧ x.E i v (pair a c)

  forbid_G (v : V) (p q : Mask) :
    p ≠ 0 ∧ q ≠ 0 ∧ p.disj q ∧ (p ||| q).card ≤ 5 →
    s.All fun i => Bipartite p q (x.G i v) → x.m i v ((p ||| q).card + 2)
  forbid_R (v : V) (p q : Mask) :
    p ≠ 0 ∧ q ≠ 0 ∧ p.disj q ∧ (p ||| q).card = 5 →
    s.All fun i => x.m i v 6 → ¬ Bipartite p q (x.R i v)

  /- Through/tame/solid propagation. -/

  G_tame (v : V) (a b : C) : VPair a b →
    s.All fun i => x.G i v (pair a b) → x.thru i v a → x.tame i v b
  O_tame (v : V) (a b : C) : VPair a b →
    s.All fun i => x.O i v (pair a b) → x.solid i v a → x.tame i v b
  R_solid (v : V) (a b : C) : VPair a b →
    s.All fun i => x.R i v (pair a b) → x.tame i v a → x.solid i v b
  R_nonedge (v : V) (a b : C) : VPair a b →
    s.All fun i => x.R i v (pair a b) → ¬ x.E i v (pair a b) → x.solid i v a
  zigzag_of (v : V) (a b c : C) : VPair a b ∧ VPair b c →
    s.All fun i => x.O i v (pair a b) → x.R i v (pair b c) → x.zigzag i v a c
  zigzag_more (v : V) (a b c : C) : VPair a b ∧ VPair b c →
    s.All fun i => x.zigzag i v a b → x.zigzag i v b c → x.zigzag i v a c
  zigzag_solid (v : V) (a : C) :
    s.All fun i => x.zigzag i v a a → x.solid i v a
  zigzag_tame (v : V) (a : C) :
    s.All fun i => x.zigzag i v a a → x.tame i v a

end OAI.Geometry.PlaneColoring.Fan.Schema
