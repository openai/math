module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelNear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Lamps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Turn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps

/-!
# Comparing passage views, wire transport

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

/-! ## Comparing passages on arrows -/

section

variable {R T : Arith} [R.NeutralTensor]

/-- Rank-preserving family of additive functors with coherent spectator wires. -/
structure Pole (I : Type) (F : TFun R.N T.B) where
  m : I → AddMap T R
  mover : ∀ i, (m i).Mover F R.nInclT
  coh : ∀ i, (mover i).Coh
  rank : ∀ i X, R.rank ((m i).g X) = T.rank X

/-- An ordered pair of viewpoints; the first reflects rationality. -/
structure Compass (I : Type) (F : TFun R.N T.B) where
  north : Pole I F
  south : Pole I F
  reflects : ∀ i, (north.m i).ReflectsRat

variable {I : Type} {U : UFrame I} {S : Arith} {p : Passage U (fun _ => R) S} {F : TFun R.N T.B}


abbrev Pole.Vantage (o : Pole I F) (p : Passage U (fun _ => R) S)
    (X : I → T.B) (A : S.B) :=
  Bridge p (Post.bundles o.m X) A

def Pole.Sees (o : Pole I F) {X Y : I → T.B} {A C : S.B} (a : o.Vantage p X A)
    (b : o.Vantage p Y C) (r : RelSeq X Y) (f : Mor A C) : Prop :=
  a.Lifts b (Post.rel o.m r) f

namespace Pole

variable {X : I → T.B} {A B : S.B} {Y : I → T.B} {C D : S.B}
variable (o : Pole I F)

private theorem scaled (i Z) : R.rank ((o.m i).g Z) = 1 * T.rank Z := by
  rw [one_mul]; exact o.rank i Z

theorem brank (a : o.Vantage p X A) :
    Tendsto (fun i => brank (X i)) U.f (𝓝 (brank A)) := by
  apply a.tendsto_rank.congr'
  exact Eventually.of_forall fun i => o.rank i _

variable {o} {a : o.Vantage p X A} {b : o.Vantage p Y C}
variable {f f' : Mor A C} {r r' : RelSeq X Y}

theorem Sees.eq_iff (h : o.Sees a b r f) (k : o.Sees a b r' f') :
    f = f' ↔ r.Near U r' := by
  have H := Bridge.Lifts.near_iff h k
  erw [Post.near_rel_iff _ 1 o.scaled one_ne_zero] at H
  exact H.symm

theorem Sees.rank [RelRules p] (h : o.Sees a b r f) :
    Tendsto (fun i => rk (r i).range) U.f (𝓝 (imageRank f)) := by
  have H := (RelRules.push (Bridge.Lifts.rel h) a.Cut_top).tendsto_rk
  simp only [RelA.push_top] at H
  apply H.congr'
  refine Eventually.of_forall fun i => ?_
  change rk ((o.m i).g.relMap (r i)).range = _
  rw [← (o.m i).exactG.sub_rel_range, AddMap.rk_sub _ 1 (o.scaled i), one_mul]

theorem Sees.flip [RelRules p] (e : IsoA A C) (h : o.Sees a b r e.hom) :
    o.Sees b a (fun i => (r i).flip) e.inv := by
  have he : Post.rel o.m (fun i => (r i).flip) = fun i => (Post.rel o.m r i).flip :=
    funext fun i => (o.m i).g.relMap_flip _
  rw [Sees, he]
  exact flips e h

variable [LiftRules p]

theorem Sees.seq {Z : I → T.B} {E : S.B} {d : o.Vantage p Z E} {s : RelSeq Y Z} {g : Mor C E}
    (h : o.Sees a b r f) (k : o.Sees b d s g) :
    o.Sees a d (fun i => r i ≫ᵣ s i) (f ≫ₐ g) := by
  have H := LiftRules.seq h k
  unfold Sees; apply LiftRules.congr H
  exact Eventually.of_forall fun i => ((o.m i).exactG.relMap_seq _ _).symm

theorem sees_graph {v : ∀ i, Mor (X i) (Y i)}
    (h : a.Arrives b (fun i => (o.m i).bundleAF.map (v i)) f) :
    o.Sees a b (fun i => (T.gen.map (v i)).asRel) f := by
  have H := backed h
  unfold Sees; apply LiftRules.congr H
  refine Eventually.of_forall fun i => ?_
  have hm : R.gen.map ((o.m i).bundleAF.map (v i)) = (o.m i).g.map (T.gen.map (v i)) :=
    (o.m i).bundle_map _ _ _
  exact (congrArg Mor.asRel hm).trans ((o.m i).g.relMap_asRel _).symm

theorem sees_aid (a : o.Vantage p X A) :
    o.Sees a a (fun i => (T.gen.map (aid (X i))).asRel) (aid _) := by
  apply sees_graph
  simp only [AF.map_aid]
  exact a.arrives_aid

end Pole

set_option backward.isDefEq.respectTransparency.types false in
/-- Two views of the same vertical family. -/
structure Seen (p : Passage U (fun _ => R) S) (c : Compass I F)
    (X : I → T.B) (A B : S.B) where
  pin : c.north.Vantage p X A
  slot : c.south.Vantage p X B

variable {c : Compass I F} {X : I → T.B} {A B : S.B} {Y : I → T.B} {C D : S.B}

/-- Both recoveries via one arrow relation. -/
def Seen.Tags (x : Seen p c X A B) (y : Seen p c Y C D) (f : Mor A C) (g : Mor B D) : Prop :=
  ∃ r, c.north.Sees x.pin y.pin r f ∧ c.south.Sees x.slot y.slot r g

namespace Seen

theorem rank (x : Seen p c X A B) : brank A = brank B :=
  tendsto_nhds_unique (c.north.brank x.pin) (c.south.brank x.slot)


theorem tags_aid [LiftRules p] (x : Seen p c X A B) : x.Tags x (aid _) (aid _) :=
  ⟨_, Pole.sees_aid x.pin, Pole.sees_aid x.slot⟩

variable {x : Seen p c X A B} {y : Seen p c Y C D} {f : Mor A C} {g : Mor B D}

theorem Tags.eq {f' g'} (h : x.Tags y f g) (k : x.Tags y f' g') (e : f = f') : g = g' := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, i, j⟩ := k
  exact (b.eq_iff j).mpr ((a.eq_iff i).mp e)

theorem Tags.rank [RelRules p] (h : x.Tags y f g) : imageRank f = imageRank g := by
  obtain ⟨_, a, b⟩ := h
  exact tendsto_nhds_unique a.rank b.rank

theorem Tags.zero [RelRules p] (h : x.Tags y f g) (he : f = 0) : g = 0 := by
  rwa [← imageRank_zero, ← h.rank, imageRank_zero]

theorem Tags.seq [LiftRules p] {Z : I → T.B} {E E' : S.B} {z : Seen p c Z E E'}
    {f' g'} (h : x.Tags y f g) (k : y.Tags z f' g') :
    x.Tags z (f ≫ₐ f') (g ≫ₐ g') := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, i, j⟩ := k
  exact ⟨_, a.seq i, b.seq j⟩

theorem Tags.flip [RelRules p] (e : IsoA A C) (d : IsoA B D) (h : x.Tags y e.hom d.hom) :
    y.Tags x e.inv d.inv := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a.flip e, b.flip d⟩

end Seen

end

/-! ## Wire transport in two views -/

section

variable {I : Type} {U : UFrame I} {S R T : Arith} [R.NeutralTensor]
variable {p : Passage U (fun _ => R) S} {F : TFun R.N T.B}

abbrev Cable (p : Passage U (fun _ => R) S) (P : I → R.N) (Q : S.B) :=
  Bridge p (fun i => R.ofN (P i)) Q

namespace Pole

def runner (o : Pole I F) (X : T.B) (P : R.N) (i : I) :
    IsoA ((o.m i).bundleAF (X ⊗ₒ F P)) ((o.m i).bundleAF X ⊗ₒ R.nInclT P) where
  hom := (o.mover i).app _ P
  inv := ((o.coh i).iso X.1 P).choose
  hom_inv := ((o.coh i).iso X.1 P).choose_spec.1
  inv_hom := ((o.coh i).iso X.1 P).choose_spec.2

variable {o : Pole I F}
variable {X : I → T.B} {A B : S.B} {Y : I → T.B} {C D : S.B} {P : I → R.N}
variable {Q : S.B} {b : Cable p P Q} {P' : I → R.N} {Q' : S.B} {b' : Cable p P' Q'}

def cable (a : o.Vantage p X A) (b : Cable p P Q) :
    o.Vantage p (Post.withWire F X P) (A ⊗ₒ Q) :=
  (Bridge.Turn.pull (a.tensor b) (fun i => o.runner (X i) (P i) i)).choose

theorem turn (a : o.Vantage p X A) (b : Cable p P Q) :
    (cable a b).Turn (a.tensor b) (fun i => o.runner (X i) (P i) i) (.refl _) :=
  (Bridge.Turn.pull ..).choose_spec

variable [LiftRules p] {a : o.Vantage p X A} {d : o.Vantage p Y C}

theorem sees_cable {r : Post.WithRel F X Y P P'} {f : Mor (A ⊗ₒ Q) (C ⊗ₒ Q')}
    (h : (a.tensor b).Lifts (d.tensor b') (Post.rotate o.mover r) f) :
    o.Sees (cable a b) (cable d b') r f := by
  unfold Sees
  exact (turn a b).back (turn d b') h (fun _ => rfl) (by simp; exact (Mor.seq_aid f).symm)

theorem Sees.right {r : RelSeq X Y} {f} (h : o.Sees a d r f)
    (hr : ∀ᶠ i in U.f, ((X i).bip (Y i)).Rational (r i).sb) (b : Cable p P Q) :
    o.Sees (cable a b) (cable d b)
      (fun i => (tRight (F.bundle (P i)).gen).relMap (r i)) (f ⊗ₐ aid _) := by
  apply sees_cable
  have H := LiftRules.right h b
  apply LiftRules.congr H
  filter_upwards [hr] with i hi
  exact ((o.coh i).toValid.rotate_tRight _ _ _ hi).symm

private theorem sees_closed {Z : I → T.B} {k : o.Vantage p Z B}
    {v : ∀ i, Mor (Z i) (X i ⊗ₒ F (P i))} {f : Mor B (A ⊗ₒ Q)}
    (h : k.Arrives (a.tensor b)
      (fun i => (o.m i).bundleAF.map (v i) ≫ₐ (o.runner _ _ i).hom) f) :
    o.Sees k (cable a b) (fun i => (T.gen.map (v i)).asRel) f := by
  apply sees_graph
  have c := h.seq (turn a b).symm
  erw [IsoA.symm_hom, IsoA.refl_inv, Mor.seq_aid] at c
  apply c.of_eq
  intro i
  erw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

theorem sees_left (a : o.Vantage p X A) {v : ∀ i, Mor (P i) (P' i)} {g : Mor Q Q'}
    (h : b.Arrives b' (fun i => R.nInclT.map (v i)) g) :
    o.Sees (cable a b) (cable a b')
      (fun i => (T.gen.map (aid (X i) ⊗ₐ F.map (v i))).asRel) (aid A ⊗ₐ g) := by
  apply sees_closed
  have c := Bridge.Arrives.seq (turn a b) (a.arrives_aid.tensor h)
  erw [IsoA.refl_hom, Mor.aid_seq] at c
  apply c.of_eq
  intro i
  have e := (o.coh i).natural (aid (X i).obj) (v i)
  rw [AF.map_aid] at e
  exact e

private theorem gather (X : R.C) (P P' : R.N) :
    (R.nInclT.gather X P P').hom =
      (tAssoc X (R.ofN P).obj (R.ofN P').obj).hom := by
  change _ ≫ₐ aid X ⊗ₐ aid _ = _
  rw [tMap_aid, Mor.seq_aid]
  rfl

def gathered (F : TFun R.N T.B) (Z : T.B) (P P' : R.N) :
    Mor ((Z ⊗ₒ F P) ⊗ₒ F P') (Z ⊗ₒ F (P ⊗ₒ P')) :=
  (F.gather Z.obj P P').hom

theorem sees_assoc (a : o.Vantage p X A) (b : Cable p P Q) (b' : Cable p P' Q') :
    o.Sees (cable (cable a b) b')
      (cable a (P := fun i => P i ⊗ₒ P' i) (b.tensor b'))
      (fun i => (T.gen.map (gathered F (X i) (P i) (P' i))).asRel)
      (tAssoc ..).hom := by
  apply sees_closed
  have c := Bridge.Arrives.seq (turn (cable a b) b')
    ((Bridge.Arrives.tensor (turn a b) b'.arrives_aid).seq (Bridge.Turn.assoc a b b'))
  erw [IsoA.refl_hom, IsoA.refl_hom, tMap_aid, Mor.aid_seq, Mor.aid_seq] at c
  apply c.of_eq
  intro i
  have e := (o.coh i).assoc (X i).obj (P i) (P' i)
  rw [gather] at e
  exact e

end Pole

namespace Seen

variable {c : Compass I F} {X : I → T.B} {A B : S.B} {Y : I → T.B} {C D : S.B}
variable {x : Seen p c X A B} {y : Seen p c Y C D} {f : Mor A C} {g : Mor B D} {P : I → R.N}
variable {Q : S.B} {b : Cable p P Q} {P' : I → R.N} {Q' : S.B} {b' : Cable p P' Q'}

def cable (x : Seen p c X A B) (b : Cable p P Q) :
    Seen p c (Post.withWire F X P) (A ⊗ₒ Q) (B ⊗ₒ Q) where
  pin := Pole.cable x.pin b
  slot := Pole.cable x.slot b

variable [LiftRules p]

theorem tags_cable {r : Post.WithRel F X Y P P'}
    {f : Mor (A ⊗ₒ Q) (C ⊗ₒ Q')} {g : Mor (B ⊗ₒ Q) (D ⊗ₒ Q')}
    (hf : (x.pin.tensor b).Lifts (y.pin.tensor b') (Post.rotate c.north.mover r) f)
    (hg : (x.slot.tensor b).Lifts (y.slot.tensor b') (Post.rotate c.south.mover r) g) :
    (x.cable b).Tags (y.cable b') f g :=
  ⟨_, Pole.sees_cable hf, Pole.sees_cable hg⟩

theorem Tags.right (h : x.Tags y f g) (b : Cable p P Q) :
    (x.cable b).Tags (y.cable b) (f ⊗ₐ aid _) (g ⊗ₐ aid _) := by
  obtain ⟨r, a, d⟩ := h
  have hl : Post.Liftable c.north.m U r := LiftRules.liftable a
  have hr := hl.eventually_rat c.reflects
  exact ⟨_, a.right hr b, d.right hr b⟩

theorem tags_assoc (x : Seen p c X A B) (b : Cable p P Q) (b' : Cable p P' Q') :
    ((x.cable b).cable b').Tags
      (x.cable (P := fun i => P i ⊗ₒ P' i) (b.tensor b')) (tAssoc ..).hom (tAssoc ..).hom :=
  ⟨_, Pole.sees_assoc x.pin b b', Pole.sees_assoc x.slot b b'⟩

theorem tags_left (x : Seen p c X A B) {q : Mor Q Q'} {v}
    (h : b.Arrives b' v q) :
    (x.cable b).Tags (x.cable b') (A ◁ₐ q) (B ◁ₐ q) :=
  ⟨_, Pole.sees_left x.pin (v := v) h, Pole.sees_left x.slot (v := v) h⟩

theorem tags_lamp [RelRules p] (x : Seen p c X A B) {q} (l : Lamp b q) :
    (x.cable b).Tags (x.cable b) (A ◁ₐ q) (B ◁ₐ q) := by
  have h := ((x.tags_left l.bot).flip ((IsoA.refl _).tensor l.iso)
    ((IsoA.refl _).tensor l.iso)).seq (x.tags_left l.top)
  change Tags _ _ (A ◁ₐ l.iso.inv ≫ₐ _) (B ◁ₐ l.iso.inv ≫ₐ _) at h
  rwa [← wl_seq, ← wl_seq, ← Mor.seq_assoc, l.iso.inv_hom, Mor.aid_seq] at h

end Seen

end

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
