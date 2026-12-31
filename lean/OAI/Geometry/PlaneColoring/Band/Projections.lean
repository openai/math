module

public import OAI.Geometry.PlaneColoring.Band.Link
public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node

/-!
# Band projections

Transfer information between edge words and the words at their endpoints.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular SIMD

namespace Projections

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)
variable [Sound] [Census s] [A.Correct] [A.Good s]

lemma sym_static (k : Link) (y : RayId) :
    (edgeSetup A p w).Sym k y →
    y.ult A.nr ∧ (A.ray y).sp = k.sp := by
  intro h₀
  obtain ⟨e, a, h, rfl⟩ := edge_sym_iff.mp h₀
  rw [Atlas.ray_rid]
  exact ⟨Atlas.rid_ult .., h.sp⟩

variable [d.Good]

lemma beat_node (k : Link) (j : EndId) (t : Tune) (z : Zone) :
    (edgeSetup A p w).Beat k j t z →
    p.node.Beat (k.port (edgeSide j)).i 0 t ⟨0, 0⟩ := by
  rintro ⟨_, c, a, rfl, rfl, _⟩
  exact PreferredFrames.node_beat.mpr ⟨rfl, rfl, _, a, (c.linked.docks _).fit, rfl⟩

def weaker (d : Tree) (k k' : Link) : Prop :=
  k'.sp = k.sp ∧ k'.p0.over d k.p0 ∧ k'.p1.over d k.p1 ∧
    (k'.gate = .any ∨ k'.gate = k.gate)

variable {A p w} in
omit [Census s] [A.Correct] [A.Good s] in
lemma lower {k k' e} (h : Linked A p w e k) (hw : weaker d k k') :
    Linked A p w e k' := by
  refine ⟨h.sp.trans hw.1.symm, fun r => (h.docks r).lower ?_, ?_⟩
  · cases r
    · exact hw.2.1
    · exact hw.2.2.1
  rcases hw.2.2.2 with hg | hg <;> rw [hg]
  · exact meets_any ..
  · exact h.meets

lemma has_lower (k k' : Link) :
    (edgeSetup A p w).Has k →
    weaker d k k' → (edgeSetup A p w).Has k' := by
  rw [edge_has_iff]
  rintro ⟨_, h⟩ hw
  exact (lower h hw).has

lemma sym_lower (k : Link) (y : RayId) (k' : Link) :
    (edgeSetup A p w).Sym k y →
    weaker d k k' → (edgeSetup A p w).Sym k' y := by
  rw [edge_sym_iff]
  rintro ⟨_, _, h, rfl⟩ hw
  exact (lower h hw).sym _

section

variable (c : CanonicalCosets) [CanonicalCosets.Good d c]

local notation "g" k:max r:max => Port.g (canon d c (Link.port k r))

lemma has_node (k : Link) (r : Bool) :
    (edgeSetup A p w).Has k →
    k.sp.valid ∧ d.valid (k.port r).i ∧ d.ty (k.port r).i = k.sp.ty r ∧
    (k.port r).g.stab (k.sp.ty r) ∧
    p.node.Sym (k.port r).i ((g k r).q (k.sp.pivot r)) := by
  rw [edge_has_iff]
  rintro ⟨e, h⟩
  rw [← h.sp, ← e.ty r]
  have b := h.docks r
  refine ⟨e.valid, b.valid, b.ty, b.stab, ?_⟩
  refine PreferredFrames.node_sym.mpr ⟨_, e.angle r, (b.normalized c).fit, ?_⟩
  rw [PreferredFrames.docks.dst, View.pipe_turn, Edge.pipe]

lemma sym_node (k : Link) (y : RayId) (r : Bool) :
    (edgeSetup A p w).Sym k y →
    p.node.Pair (k.port r).i
      ((g k r).q (k.sp.pivot r))
      ((g k r).gap ((A.ray y).gap r))
      ((g k r).q ((A.ray y).q r)) := by
  rw [edge_sym_iff]
  rintro ⟨e, a, h, rfl⟩
  refine PreferredFrames.node_pair.mpr ⟨_, e.angle r, a, ((h.docks r).normalized c).fit, ?_⟩
  rw [PreferredFrames.docks.dst, View.pipe_turn, Edge.pipe, View.gap_turn, View.pipe_turn,
    Atlas.ray_rid, Edge.gap_ray, Edge.q_ray, h.sp]
  exact ⟨rfl, rfl, rfl⟩

lemma pair_node (k : Link) (x : RayId) (δ : GapI) (y : RayId) (r : Bool) :
    (edgeSetup A p w).Pair k x δ y →
    p.node.Pair (k.port r).i
      ((g k r).q ((A.ray x).q r))
      ((g k r).gap δ)
      ((g k r).q ((A.ray y).q r)) := by
  rw [edge_pair_iff]
  rintro ⟨e, a, b, h, rfl, rfl, rfl⟩
  refine PreferredFrames.node_pair.mpr ⟨_, a, b, ((h.docks r).normalized c).fit, ?_⟩
  rw [PreferredFrames.docks.dst, View.pipe_turn, View.gap_turn, View.pipe_turn,
    Atlas.ray_rid, Atlas.ray_rid, Edge.q_ray, Edge.q_ray,
    (e.v r).gap_of_rev_eq (e.v false) (e.rev r)]
  exact ⟨rfl, rfl, rfl⟩

def update (k : Link) (y : RayId) (r force : Bool) (b : Port) : Link where
  sp := k.sp
  p0 := if r then k.p0 else b
  p1 := if r then b else k.p1
  gate := if force && wantsBit (w y) 0 then ⟨1, 0⟩ else .any

lemma sym_front (k : Link) (y : RayId) (r : Bool) (t : Epoch) (force : Bool) :
    (edgeSetup A p w).Sym k y →
    ∃ b : Port, d.front t b.i ∧ canon d c b = b ∧
      (edgeSetup A p w).Sym (update w k y r force b) y := by
  rw [edge_sym_iff]
  rintro ⟨e, a, h, rfl⟩
  obtain ⟨b, hd, hf, hc⟩ := p.normal_front c (e.v r) t
  refine ⟨b, hf, hc, Linked.sym ?_ _⟩
  refine ⟨h.sp, ?_, ?_⟩
  · intro j
    have h' := h.docks j
    cases j <;> cases r <;> assumption
  · simp only [update]
    split
    next hbit =>
      refine ⟨?_, by simp [wantsBit]⟩
      have hi : ∀ i, wantsBit 1 i → i = 0 := by decide
      intro i hb
      rw [hi i hb]
      exact ⟨a, (Bool.and_eq_true_iff.mp hbit).2⟩
    · exact meets_any ..

end

open Sound

def half (d : Tree) (sp : Spine) (r : Bool) (b : Port) : Link where
  sp := sp
  p0 := if r then .root d (sp.ty false) else b
  p1 := if r then b else .root d (sp.ty true)
  gate := .any

def canPlay (d : Tree) (i : Ctx) (x : Q) (sp : Spine) (r : Bool) (g : GI) : Prop :=
  sp.valid ∧ sp.ty r = d.ty i ∧ g.stab (sp.ty r) ∧ g.q (sp.pivot r) = x

private lemma stab_inv {g : GI} {t} (h : g.stab t) : g.inv.stab t := by
  refine stab_iff.mpr ⟨valid_inv _, ?_⟩
  have hi := Sig.turn_inv_turn g.frame t.sig
  rw [(stab_iff.mp h).2] at hi
  rwa [frame_inv]

lemma inv_q {g : GI} {x : Q} (hx : x.valid) (hg : g.stab x.ty) :
    g.inv.q (g.q x) = x := by
  have hi : g.inv.stab (g.q x).ty := by rw [GI.ty_q]; exact stab_inv hg
  have hm := valid_q hx hg
  apply decode_inj (valid_q hm hi) hx
  rw [decode_q hm hi, decode_q hx hg, frame_inv, Pipe.turn_inv_turn]

lemma play (i : Ctx) (x : Q) (δ : GapI) (z : Q) (sp : Spine) (r : Bool) (g : GI) :
    p.node.Pair i x δ z →
    ∃ y, canPlay d i x sp r g →
      (A.ray y).q r = g.inv.q z ∧ (A.ray y).gap r = g.gap δ ∧
      (edgeSetup A p w).Sym (half d sp r ⟨i, g⟩) y := by
  rw [PreferredFrames.node_pair]
  rintro ⟨v, a, b, hf, rfl, rfl, rfl⟩
  by_cases hc : canPlay d i (v.pipe a) sp r g
  swap; · exact ⟨0, fun hc' => (hc hc').elim⟩
  obtain ⟨hs, ht, hg, ha⟩ := hc
  have hi : g.inv.stab v.ty := by rw [← hf.ty, ← ht]; exact stab_inv hg
  have hp : (v.turn g.inv hi).pipe a = sp.pivot r := by
    rw [View.pipe_turn, ← ha]
    exact inv_q (valid_on (on_pivot hs r)) hg
  obtain ⟨e, rfl, hr, ha⟩ := Edge.through hs r _ _ hp
  refine ⟨A.rid e b, fun _ => ?_⟩
  rw [A.ray_rid, e.q_ray, e.gap_ray, hr, ha, View.pipe_turn, View.gap_turn]
  refine ⟨rfl, ?_, Linked.sym ?_ _⟩
  · have he : g.inv.rev = g.rev := by
      rw [← GI.rev_frame, frame_inv, Frame.rev_inv, GI.rev_frame]
    simp [GI.gap, he]
  · refine ⟨rfl, fun j => ?_, meets_any ..⟩
    have hd : p.docks (e.v r) ⟨i, g⟩ := by
      rw [hr]
      refine ⟨v, rfl, hf, ?_⟩
      apply frame_inj (View.valid_delta ..) (stab_iff.mp hg).1
      simp [View.frame_delta]
    have hj := p.docks_root (e.v j)
    rw [Edge.ty] at hj
    cases r <;> cases j <;> assumption

end Projections

end OAI.Geometry.PlaneColoring.Band
