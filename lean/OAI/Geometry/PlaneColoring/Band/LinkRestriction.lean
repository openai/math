module

public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# Forgetting one or more constraints of a link
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular

def Link.slice (d : Tree) (k : Link) (l r b : Bool) : Link where
  sp := k.sp
  p0 := if l then k.p0 else .root d (k.sp.ty false)
  p1 := if r then k.p1 else .root d (k.sp.ty true)
  gate := if b then k.gate else .any

variable {H : Cover} {s : Score H} {d : Tree}
variable [Sound] [Census s] [d.Good]

lemma Linked.slice {A : Atlas} {p : PreferredFrames d s} {w : RayId → Wants} {k : Link} {e : Edge s}
    (h : Linked A p w e k) (l r b : Bool) :
    Linked A p w e (k.slice d l r b) := by
  refine ⟨h.sp, ?_, ?_⟩
  · intro i
    have keep := h.docks i
    have drop := p.docks_root (e.v i)
    rw [Edge.ty, h.sp] at drop
    cases i
    · cases l <;> assumption
    · cases r <;> assumption
  · cases b
    · exact meets_any ..
    · exact h.meets

variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)
variable [A.Correct] [A.Good s]

lemma has_slice (k : Link) (l r b : Bool) :
    (edgeSetup A p w).Has k → (edgeSetup A p w).Has (k.slice d l r b) := by
  rw [edge_has_iff]
  rintro ⟨_, h⟩
  exact (h.slice l r b).has

lemma sym_slice (k : Link) (x : RayId) (l r b : Bool) :
    (edgeSetup A p w).Sym k x →
    (edgeSetup A p w).Sym (k.slice d l r b) x := by
  rw [edge_sym_iff]
  rintro ⟨_, a, h, rfl⟩
  exact (h.slice l r b).sym a

lemma pair_slice (k : Link) (x : RayId) (δ : GapI) (y : RayId) (l r b : Bool) :
    (edgeSetup A p w).Pair k x δ y →
    (edgeSetup A p w).Pair (k.slice d l r b) x δ y := by
  rw [edge_pair_iff]
  rintro ⟨_, a, c, h, rfl, rfl, rfl⟩
  exact (h.slice l r b).pair a c

end OAI.Geometry.PlaneColoring.Band
