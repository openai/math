module

public import OAI.Geometry.PlaneColoring.Band.Lease
public import OAI.Geometry.PlaneColoring.Band.LinkRestriction

/-!
# Recovering votes on endpoint choices

Packages the frontier challenge with some projections. Pulling out
intermediate values (such as the projection of the reading to a single
pipe) makes functional dependencies plain.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular SIMD

namespace Votes

def link (sp : Spine) (r : Bool) (a b : Port) (g : Gate) : Link :=
  ⟨sp, if r then a else b, if r then b else a, g⟩

def root (d : Tree) (sp : Spine) (r : Bool) : Port :=
  .root d (sp.ty r)

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (c : CanonicalCosets)
variable [d.Good] [Sound] [CanonicalCosets.Good d c] [Census s] [A.Correct] [A.Good s]

def gate (x : RayId) (force : Bool) : Gate :=
  if force && wantsBit (w x) 0 then ⟨1, 0⟩ else .any

lemma challenge (k : Link) (y : RayId) (r : Bool) (t : Epoch) (force : Bool) :
    (edgeSetup A p w).Sym k y →
    ∃ b a g δ z,
      a = k.port (!r) ∧
      g = gate w y force ∧
      δ = (A.ray y).gap r ∧
      z = (A.ray y).q r ∧
      Lease.Station p c t k.sp r b ∧
      (edgeSetup A p w).Sym (link k.sp r a (root d k.sp r) g) y ∧
      (edgeSetup A p w).Has (link k.sp r (root d k.sp (!r)) b g) ∧
      (edgeSetup A p w).Sym (link k.sp r (root d k.sp (!r)) b g) y ∧
      p.node.Sym b.i (b.g.q z) ∧
      p.node.Pair b.i (b.g.q (k.sp.pivot r)) (b.g.gap δ) (b.g.q z) ∧
      (edgeSetup A p w).Has (link k.sp r a b g) ∧
      (edgeSetup A p w).Sym (link k.sp r a b g) y := by
  intro h
  obtain ⟨b, hf, hc, hb⟩ := Projections.sym_front A p w c _ _ r t force h
  let j := Projections.update w k y r force b
  have hj : j = link k.sp r (k.port (!r)) b (gate w y force) := by cases r <;> rfl
  have hp : j.port r = b := by cases r <;> rfl
  have hn := Projections.sym_node A p w c j y r hb
  rw [hp, hc] at hn
  have hnz : p.node.Sym b.i (b.g.q ((A.ray y).q r)) := by
    obtain ⟨_, _, _, hf', _, _, he⟩ := PreferredFrames.node_pair.mp hn
    exact PreferredFrames.node_sym.mpr ⟨_, _, hf', he⟩
  obtain ⟨e, x, he, hx⟩ := edge_sym_iff.mp hb
  change Linked A p w e j at he
  refine ⟨b, _, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hnz, hn, hj ▸ he.has, hj ▸ hb⟩
  · exact ⟨hf, hc, e, he.sp, hp ▸ he.docks r⟩
  · have ha := sym_slice A p w _ _ r (!r) true hb
    cases r <;> exact ha
  · have ha := (he.slice (!r) r true).has
    cases r <;> exact ha
  · have ha := sym_slice A p w _ _ (!r) r true hb
    cases r <;> exact ha

end Votes

end OAI.Geometry.PlaneColoring.Band
