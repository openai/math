module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tints.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelSee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlainSee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.HubSplit

/-!
# The pane poses are strict

Split each into a strict unary pose and a strict rectangle. The
labeled peel of the center and edge at each position then witnesses
strictness of the whole family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log

variable {C : Context} {W : WX C}

namespace Shot
variable (s : W.Shot)

/-! ## Decomposing a shot

As in Joint's axis limbs ([JointProof](JointProof.lean)), for minimal limbs the
Apart condition is purely combinatorial.
-/

/-- Restrict to one point axis. -/
abbrev L : W.Limb where
  I := Unit
  B i := C.model.block (s.peek i).center.single
  e := ⟨fun _ => s.root,fun _ _ _ => Subsingleton.elim ..⟩
  allows i := C.model.allows_block
    (fun _ => (s.peek i).valid.subset ((s.peek i).X.root_live _))
  sub i :=
    ⟨W.spread_subset i (by rintro _ ⟨_,rfl⟩; exact ⟨s.root,s.lays.root i⟩), fun _ => s.lays.root i⟩

abbrev Rest := {x : W.I // x ≠ s.root}

abbrev emb (i : W.α) : s.Rest ↪ ℝ :=
  (Function.Embedding.subtype _).trans (W.k i)

lemma emb_range (i) : Set.range (s.emb i) ⊆ W.range i := by
  rintro _ ⟨a,rfl⟩; exact ⟨a,rfl⟩

/-- Complement of the point. -/
abbrev R : W.Limb where
  I := s.Rest
  B i := C.model.block (s.emb i)
  e := Function.Embedding.subtype _
  allows i := C.model.allows_block (fun a => (W.allows i).mem a.val)
  sub i := ⟨W.spread_subset i (s.emb_range i), fun _ => rfl⟩

lemma apart : s.L.Apart s.R := by
  intro i
  refine C.model.spread_disjoint (s.L.allows i).range_subset
    (s.R.allows i).range_subset (Set.disjoint_left.mpr ?_)
  rintro _ ⟨_,rfl⟩ ⟨a,h⟩
  exact a.property ((W.k i).injective (h.trans (s.lays.root i).symm))

abbrev cores (i) := (s.peek i).center

lemma solo : Pebble.Solo W.b s.cores where
  unary i := (s.peek i).unary
  light := s.lays.weight
  geo := s.lays.geo.crop ..
  v := s.v.ctrl
  k := s.k.2
  l := s.l.2

abbrev heart : s.L.wx.Shot := s.solo.shot

lemma heart_strict : s.heart.captures_portraits.Strict :=
  (s.heart.unary_portraits (Tints.sharp_spot _) s.solo.unary).choose_spec

abbrev edges (i) := (s.peek i).edge

abbrev poles (a : s.Rest) : s.R.wx.P :=
  ⟨_, (s.lays.ctrl.fringeRect (fun i => (s.peek i).focus)).pole (fun i => s.emb i a)⟩

lemma plots : s.R.wx.PlotsRect s.poles s.edges := by
  refine s.R.wx.plots_of_eq (fun i => (s.peek i).more.plain) (fun i x hx => ?_) (fun _ _ => rfl)
  obtain ⟨a,rfl⟩ := s.lays.axes i ((s.peek i).more.right hx)
  have ne : W.k i a ≠ (s.peek i).X.star.root :=
    (s.peek i).X.live_fringe C (s.peek i).focus hx
  exact ⟨⟨a,by rintro rfl; exact ne (s.lays.root i)⟩,rfl⟩

abbrev rim := s.R.wx.rectBox s.poles

lemma peelBox : s.L.PeelBox s.R s.heart.box s.rim s.box := by
  rw [← s.eq_box (s.L.plug s.R s.heart.box s.rim)]
  · exact s.apart.plug _ rfl
  · intro i
    unfold rim
    rw [Limb.plug_addr,s.heart.addr,s.plots.addr]
    exact ((s.peek i).more.cellB ..).symm
  · exact ⟨_,rfl⟩

lemma split (i) :
    Dress.Split (s.heart.portraits i) (C.plain (s.edges i)) (s.portraits i) := by
  change Dress.Split (s.peek i).center.portrait _ (s.peek i).portrait
  rw [← Pebble.hubDress, ← Pebble.hubDress]
  exact (s.peek i).more.hub_split (s.peek i).leaves ..

theorem strict : s.captures_portraits.Strict :=
  (s.peelBox.strict_iff _ s.plots.captures _ s.heart_strict s.plots.strict).mpr
    (Knot.Tame.of_label (fun i => (s.split i).label)
      (Knot.Label.good (fun i => (s.split i).label) s.heart_strict.good s.plots.strict.good))

theorem strict_pane (hp : ∀ i, (s.X i).pane = s.X i) :
    (s.lays.records.capturesB s.v s.k s.l).Strict := by
  have h : s.Exact (fun i => ((s.X i).wire C).dressB (s.v i) (s.k i) (s.l i)) := by
    refine (congrArg s.Exact (funext fun i => ?_)).mp (s.portraits_exact.mpr s.strict)
    rw [(s.lays.valid i).pane_dress (hp i)]
    exact (s.peek i).hubDress.symm
  exact h.choose_spec

end Shot

namespace Pose.Lays

variable {p : W.Pose} {X : W.α → Ribbon} (h : p.Lays X)

theorem strict_pane_impl (he : p.leaves = ∅) (hp : ∀ i, (X i).pane = X i)
    (v : W.Plc) (k l : W.Depth) :
    (h.records.capturesB v k l).Strict := by
  obtain ⟨a,rfl⟩ : ∃ a, p = .point a := ⟨_,p.eq_point he⟩
  exact (Shot.mk X a h v k l).strict_pane hp

end Pose.Lays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
