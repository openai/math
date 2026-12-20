module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Fare
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper

/-!
# Panels

A panel is a specification of an intended contact box, with a special
involution on rows. We aim to construct panels having large volume gain
after taking powers and concatenating with their swapped version;
and such that any hall seeing a contact along with a minimum separation
in distance gives a clipper (hence separating rays).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil G AR Filter

def height (D : ℕ) : ℝ := 1 / (2 * Real.sqrt (Real.log D))

lemma height_pos {D : ℕ} (h : 2 ≤ D) : 0 < height D := by
  have hl : 0 < Real.log D := Real.log_pos (by exact_mod_cast h)
  unfold height
  positivity

structure Panel (E : Type) where
  i : Slots
  P : QBox i E
  good : P.Good
  S : i ≃ i
  invol : Function.Involutive S

variable {E : Type} (p : Panel E)

@[instance_reducible] def Panel.Q : QBox p.i E := p.P.perm p.S

lemma Panel.good' : p.Q.Good := p.good.perm _

variable [Fintype E]

/-- Lower bound for untagged power switch. -/
def Panel.Gain (f : Fare) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ J : Slots, Fintype.card J = m →
    m * f.w p.P + 0.1 * Real.sqrt m ≤ f.w ((p.P.power J).concat (p.Q.power J))

structure Scene (H : Hall) (E : Type) where
  pt (i : Slots) : QBox i E → H.Pt i
  tax : ℝ

def Scene.val {H : Hall} (s : Scene H E) (i : Slots) (x : QBox i E) : ℝ :=
  len (s.pt i x) + s.tax

structure Scene.Renders {H : Hall} (s : Scene H E) (f : Fare) (p : Panel E) : Prop
    extends H.Realizes s.pt where
  dominates (i : Slots) (x : QBox i E) (hx : x.Good) : f.w x ≤ s.val i x
  contact : f.w p.P = s.val p.i p.P
  apart : 0.2 ≤ dist (s.pt p.i p.P) (s.pt p.i p.Q)

structure Panel.Works (q : Request) (f : Fare) (p : Panel E) : Prop where
  gain : p.Gain f
  clipper {H : Hall} {s : Scene H E} : s.Renders f p → ∃ B, H.Clipper q B

/-- Uniform existence of panels. -/
class PanelAPI : Prop where
  panels : ∃ N : ℕ → ℕ, ∀ q : Request, N q.p ≤ q.D →
    ∀ (E : Type) [Fintype E], Fintype.card E = q.D →
    ∃ p : Panel E, ∀ f : Fare, f.h = height q.D → p.Works q f

end OAI.NumberTheory.BSD.RADCOM.Sep
