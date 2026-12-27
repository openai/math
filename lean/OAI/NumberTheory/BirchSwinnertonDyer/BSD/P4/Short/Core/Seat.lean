module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic

/-!
# Seats

We work at one vertex. Specialize the sensor API to two cases:

* grow along identity of axes,
* stack along old/new axes.

At this level we use `CatalogPort` to build the comparisons. That gives
compatibility with the dry-word rigs freely.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Core
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat Plus

variable {R : Realization} [R.World] {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {A B : α → AxBlock ℝ I}
    {Y : α → AxBlock ℝ Unit} {D : α → AxBlock ℝ (Plus I)}

variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)

namespace Widen

abbrev Inside (A B : α → AxBlock ℝ I) : Prop :=
  ∀ i, (A i).Sub (.refl I) (B i)

abbrev again (w : α → Wrd I) (i) := (w i).reaxis (Function.Embedding.refl I)

variable (R) (h : Inside A B) {P Q : Panel b I} (hp : P.Safe)
    {x y : OTb b I}

include h in
omit [Fintype I] [LinearOrder I] in
lemma sub (i : α) : (A i).s ⊆ (B i).s := (h i).subset

abbrev tw (R : Realization) (b : Budget α) :=
  inflateTw R b (.refl I)

omit [R.World] [Fintype I] [LinearOrder I] in
lemma tw_id : tw R b (I:=I) = .id _ := Twist.inflateMap_refl ..

omit [R.World] [Fintype I] [LinearOrder I] in
lemma deg (x : OTb b I) : tw R b x = x := by rw [tw_id]; rfl

omit [R.World] [Fintype I] [LinearOrder I] in
lemma cuts : (tw R b).Arranges P.cuts P.cuts := by
  rw [tw_id]
  intro c
  change _ ↔ c ∈ P.cuts.map id
  rw [List.map_id]

abbrev port (b : Budget α) (w : α → Wrd I) :=
  inflatePort R b (.refl I) h w

include hp in
lemma desc (w : α → Wrd I) :
    (port R h b w).Descends P.on P.on :=
  (port R h b w).descends_panel' P P (cuts R)
    (fun s => s.sense.isPMat _) (fun t => t.sense.isPMat _)
    (fun s => hp.regular R A s _) (fun t => hp.regular R B t _)

def iso (w : α → Wrd I) (x : OTb b I) :
    (Seen.grow id (sub h)).obj (seat R A w x P) ≅ seat R B (again w) x P :=
  ((port R h b w).panel P P (desc R h hp w)).land x x (deg R x)

variable {R}

include hp in
lemma joint (t : Sonde R b B) :
    JointGrow (t.withBlock A).sense (.refl I) ((h t.i).map phy)
      (P.on (t.withBlock A)) (P.on t) :=
  ⟨hp.regular R A _, hp.regular R B _, fun w => desc R h hp (fun _ => w) t⟩

omit [R.World] [Fintype I] [LinearOrder I] in
lemma deg_here (A : α → AxBlock ℝ I) (x : OTb b I) (t : Sonde R b B) :
    LegTwist.inflateTMap t.sense.ref (.refl I) (plate (t.withBlock A) x) = plate t x := by
  rw [LegTwist.inflateTMap_refl]
  rfl

lemma vote {w u : α → Wrd I} {f : ∀ i, WOp (w i) (u i)}
    (hf : Vote R A P x y f)
    (hg : Vote R B P x y (w:=again w) (u:=again u)
      (fun i => (f i).reaxis (Function.Embedding.refl I))) :
    (iso R h hp w x).hom ≫ hg.arrow =
      (Seen.grow id (sub h)).map hf.arrow ≫ (iso R h hp u y).hom :=
  funext fun t => (joint h hp t).vote (deg_here A x t) (deg_here A y t)
    (hf.on (t.withBlock A)) (hg.on t)

lemma step (hq : Q.Safe) (w : α → Wrd I)
    (a : Step R A x P y Q) (b : Step R B x P y Q) :
    (iso R h hp w x).hom ≫ b.arrow (again w) =
      (Seen.grow id (sub h)).map (a.arrow w) ≫ (iso R h hq w y).hom :=
  funext fun t => (joint h hp t).step (deg_here A x t) (deg_here A y t) (joint h hq t)
    (w t.i) (a.on (t.withBlock A) _) (b.on t _)

/-- Liftability on dry words. -/
lemma dry {w : α → Wrd I}
    (hw : (C.station b A).Slot P.cuts w) (hu : (C.station b B).Slot P.cuts (again w))
    (x : OTb b I) :
    ((hw.seatRig P x).push (growSquare id (.refl b) (sub h))).LIso
      (hu.seatRig P x) (iso R h hp w x) :=
  ((C.fits_inflate hw.valid (.refl I) h hu.valid.allows).panel P P hw.regScan hu.regScan
    (cuts R)).lIso_land (deg R x)
end Widen

structure Paired
    (x : OTb b Unit) (P : Panel b Unit) (y : OTb b I) (Q : Panel b I)
    (z : OTb b (Plus I)) (U : Panel b (Plus I)) : Prop where
  left : P.Safe
  right : Q.Safe
  both : U.Safe
  degree : z = knot x y
  cuts : Seamless P.cuts Q.cuts U.cuts

namespace Paired

abbrev pair (v : α → Wrd Unit) (w : α → Wrd I) (i : α) :=
  (v i).reaxis fresh * (w i).reaxis old

omit [Fintype I] [LinearOrder I] in
lemma fork (d : Foyer Y A D) (i) : Forked (Y i).s (A i).s (D i).s :=
  ⟨(d.spare i).subset, (d.active i).subset, d.disjoint i⟩

variable (R) (d : Foyer Y A D)
    {x x' : OTb b Unit} {y y' : OTb b I} {z z' : OTb b (Plus I)}
    {P P' : Panel b Unit} {Q Q' : Panel b I} {U U' : Panel b (Plus I)}
    (p : Paired x P y Q z U)

include p in
omit [R.World] in
lemma deg : joinTw R b fresh old x y = z :=
  (join_knot _ _ _).trans p.degree.symm

abbrev port (b : Budget α) (v : α → Wrd Unit) (w : α → Wrd I) :=
  stackPort R b fresh old d.spare d.active d.disjoint v w

include p in
lemma desc (v : α → Wrd Unit) (w : α → Wrd I) :
    (port R d b v w).Descends P.on Q.on U.on :=
  (port R d b v w).descends_panel' P Q U (p.cuts.arranges _)
    (fun s => s.sense.isPMat _) (fun t => t.sense.isPMat _) (fun u => u.sense.isPMat _)
    (fun s => p.left.regular R Y s _) (fun t => p.right.regular R A t _)
    (fun u => p.both.regular R D u _)

def iso (v : α → Wrd Unit) (w : α → Wrd I) :
    (Seen.tensor (fork d)).obj (seat R Y v x P) (seat R A w y Q) ≅ seat R D (pair v w) z U :=
  ((port R d b v w).panel P Q U (p.desc R d v w)).land x y z (p.deg R)

variable {R}

include p in
lemma joint (u : Sonde R b D) :
    JointStack (u.withBlock Y).sense fresh old
      ((d.spare u.i).map phy) ((d.active u.i).map phy)
      (AxBlock.disjoint_map phy (d.disjoint u.i))
      (P.on (u.withBlock Y)) (Q.on (u.withBlock A)) (U.on u) :=
  ⟨p.left.regular R Y _, p.right.regular R A _, p.both.regular R D _,
    fun v w => p.desc R d (fun _ => v) (fun _ => w) u⟩

include p in
omit [R.World] in
lemma deg_here (Y : α → AxBlock ℝ Unit) (A : α → AxBlock ℝ I) (u : Sonde R b D) :
    LegTwist.joinMap u.sense.ref fresh old
      (plate (u.withBlock Y) x) (plate (u.withBlock A) y) = plate u z := by
  rw [← p.deg R]
  exact (u.tw_join ..).symm

lemma vote (p' : Paired x' P y' Q z' U)
    {v v' : α → Wrd Unit} {w w' : α → Wrd I}
    {f : ∀ i, WOp (v i) (v' i)} {g : ∀ i, WOp (w i) (w' i)}
    (hf : Vote R Y P x x' f) (hg : Vote R A Q y y' g)
    (hl : Vote R D U z z' (w:=pair v w) (u:=pair v' w')
      (fun i => ((f i).reaxis fresh).tensor ((g i).reaxis old))) :
    (p.iso R d v w).hom ≫ hl.arrow =
      (Seen.tensor (fork d)).map hf.arrow hg.arrow ≫ (p'.iso R d v' w').hom :=
  funext fun u => (p.joint d u).vote (p.deg_here Y A u) (p'.deg_here Y A u)
    (hf.on (u.withBlock Y)) (hg.on (u.withBlock A)) (hl.on u)

lemma step (p' : Paired x' P' y' Q' z' U')
    (v : α → Wrd Unit) (w : α → Wrd I)
    (a : Step R Y x P x' P') (b : Step R A y Q y' Q') (c : Step R D z U z' U') :
    (p.iso R d v w).hom ≫ c.arrow (pair v w) =
      (Seen.tensor (fork d)).map (a.arrow v) (b.arrow w) ≫ (p'.iso R d v w).hom :=
  funext fun u => (p.joint d u).step (p.deg_here Y A u) (p'.deg_here Y A u) (p'.joint d u)
    (v u.i) (w u.i) (a.on (u.withBlock Y) _) (b.on (u.withBlock A) _) (c.on u _)

lemma dry {v : α → Wrd Unit} {w : α → Wrd I}
    (hv : (C.station b Y).Slot P.cuts v)
    (hw : (C.station b A).Slot Q.cuts w)
    (hl : (C.station b D).Slot U.cuts (pair v w)) :
    ((hv.seatRig P x).tensor (tensorSquare (fork d)) (hw.seatRig Q y)).LIso
      (hl.seatRig U z) (p.iso R d v w) :=
  ((C.fits_stack hv.valid hw.valid fresh old d.spare d.active d.disjoint hl.valid).panel
    P Q U hv.regScan hw.regScan hl.regScan (p.cuts.arranges _)).lIso_land (p.deg R)
end Paired

/-! ## Paint compatibility -/

variable {C}

abbrev again (w : Yarn α I) := w.reaxis (.refl I)

omit [Fintype I] [LinearOrder I] in
lemma same_keys (w : Yarn α I) : (again w).keys ⊆ w.keys := by
  rintro _ ⟨i,h,rfl⟩
  exact h

private lemma wash {B : α → AxBlock ℝ I} {w : Yarn α I} {P : Panel b I}
    (hw : Tuned C b B w) (c : Chamber w.keys P) (x : OTb b I) :
    (hw.rig c x).LIso ((hw.slot c).seatRig P x) ((c.armed.openOn R B).iso w.wash x) :=
  (c.armed.openOn R B).lIso_washRig _ _ x

private lemma wash_vote (R : Realization) [R.World] (B : α → AxBlock ℝ I)
    (w : Yarn α I) {P : Panel b I} (c : Chamber w.keys P) (x : OTb b I) :
    Vote R B P x x (w:=w.word) (u:=w.dry) (fun i => (w.wash i).hom.op) :=
  (c.armed.openOn R B).vote (fun i => (w.wash i).hom) x

namespace Widen

variable (h : Inside A B) {P : Panel b I} {w : Yarn α I}
    (hw : Tuned C b A w) (hu : Tuned C b B (Core.again w)) (x : OTb b I)

lemma lIso (c : Chamber w.keys P) :
    ((hw.rig c x).push (growSquare id (.refl b) (sub h))).LIso
      (hu.rig (c.mono (same_keys w)) x) (iso R h c.safe w.word x) := by
  have k := c.mono (same_keys w)
  refine (dry C h c.safe (hw.slot c) (hu.slot k) x).of_conjugate
    ((wash hw c x).push _) (wash hu k x) ?_
  exact vote h c.safe (wash_vote R A w c x) (wash_vote R B (Core.again w) k x)

/-- Paint the widening. Use widening of the shield as lifted comparison. -/
lemma bright (hp : P.Safe) (p : Probe w.keys P) :
    ((hw.paint p x).grow (sub h)).Bright
      (hu.paint (p.mono (same_keys w)) x)
      (iso R h hp w.word x) :=
  ⟨_, lIso h hw hu x p.chamber, (step h hp p.chamber.safe w.word
    (Step.sub p.sub) (Step.sub p.sub)).symm⟩
end Widen

namespace Paired

variable (d : Foyer Y A D)
    {x : OTb b Unit} {y : OTb b I} {z : OTb b (Plus I)}
    {P : Panel b Unit} {Q : Panel b I} {U : Panel b (Plus I)}
    (p : Paired x P y Q z U)
    {v : Yarn α Unit} {w : Yarn α I}
    (hv : Tuned C b Y v) (hw : Tuned C b A w) (hl : Tuned C b D (v.outer w))

lemma lIso (c : Chamber v.keys P) (k : Chamber w.keys Q) (l : Chamber (v.outer w).keys U) :
    ((hv.rig c x).tensor (tensorSquare (fork d)) (hw.rig k y)).LIso (hl.rig l z)
      (p.iso R d v.word w.word) := by
  refine (p.dry C d (hv.slot c) (hw.slot k) (hl.slot l)).of_conjugate
    ((wash hv c x).tensor _ (wash hw k y)) (wash hl l z) ?_
  exact p.vote d p (wash_vote R Y v c x) (wash_vote R A w k y)
    (wash_vote R D (v.outer w) l z)

/-- Paint the stack. Use pairing of the shields as lifted comparison. -/
lemma bright (r : Probe v.keys P) (s : Probe w.keys Q) (t : Probe (v.outer w).keys U)
    (g : Seamless r.shield.cuts s.shield.cuts t.shield.cuts) :
    ((hv.paint r x).times (fork d) (hw.paint s y)).Bright
      (hl.paint t z) (p.iso R d v.word w.word) :=
  have q : Paired x r.shield y s.shield z t.shield :=
    ⟨r.chamber.safe, s.chamber.safe, t.chamber.safe, p.degree, g⟩
  ⟨_, q.lIso d hv hw hl r.chamber s.chamber t.chamber,
    (p.step d q v.word w.word (.sub r.sub) (.sub s.sub) (.sub t.sub)).symm⟩
end Paired
end BSD.P4.Short.Core

/-! # Cell bridges

Assembly. Reindexing strictly preserves our isomorphisms;
they were computed sensorwise. Vertical compatibility
is `step`. Link compatibility is `vote` in the target.
-/

namespace BSD.P4.Short.Core
open _root_.CategoryTheory CategoryTheory Net P2 Log

variable {α I : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}

namespace Widen
variable (d : Retreat A B)

include d in
omit [Fintype I] [LinearOrder I] in
private lemma inside (i : N.Pt) : Inside (i.pre A) (i.pre B) := fun _ => d _

variable (R)

private def bridge (w : N.Fabric I) (x : N.Weft I) {ps : N.Ps I} (f : N.Secure ps) :
    (grow d.under).obj (w.cell R A x ps) ≅ (w.reaxis (.refl I)).cell R B x ps :=
  wrapIso
    (fun i => iso R (inside d i) (f i) (w.here i).word (x i))
    (fun e => vote (inside d e.tgt) (f e.tgt)
      (w.pattern.vote R A x ps e)
      ((w.reaxis (.refl I)).pattern.vote R B x ps e))

variable {R} {w : N.Fabric I}

theorem exists_reaxis (hw : Ready C A w)
    (hu : Ready C B (w.reaxis (.refl I))) :
    Nonempty (Net.Widen d hw hu w.old_keys) :=
  ⟨{
    iso := bridge R d w
    square f g a b := Graph.Rep.hom_ext fun i =>
      step (inside d i) (f i) (g i) (w.here i).word (a.atPt i) (b.atPt i)
    bright {_} x {_} f p i v :=
      bright (inside d i) (hw.here i) (hu.here i) (x i) (f i) (p.atPt i v) }⟩
end Widen

namespace Splice
variable (d : Foyer Y A D)
    {x : N.Weft Unit} {y : N.Weft I} {z : N.Weft (Plus I)}
    {ps : N.Ps Unit} {qs : N.Ps I} {rs : N.Ps (Plus I)}

private lemma here (f : Fuse x ps y qs z rs) (i : N.Pt) :
    Paired (x i) (i.see ps) (y i) (i.see qs) (z i) (i.see rs) :=
  ⟨f.left i, f.right i, f.joint i, f.degree i, i.seamless f.cuts⟩

private lemma there (f : Fuse x ps y qs z rs) (e : N.Link) :
    Paired (e.turn (x e.src)) (e.tgt.see ps)
      (e.turn (y e.src)) (e.tgt.see qs) (e.turn (z e.src)) (e.tgt.see rs) := by
  refine { here f e.tgt with degree := ?_ }
  rw [f.degree]
  simp only [knot, Link.turn, Twist.reindex_add, Twist.reindex_extend]

variable (R) (v : N.Fabric Unit) (w : N.Fabric I)

private def bridge (f : Fuse x ps y qs z rs) :
    (tensor d.fork).obj (v.cell R Y x ps) (w.cell R A y qs) ≅
      (v.outer w).cell R D z rs :=
  wrapIso
    (fun i => (here f i).iso R (d.pull i.rr) (v.here i).word (w.here i).word)
    (fun e => (there f e).vote (d.pull e.tgt.rr) (here f e.tgt)
      (v.pattern.vote R Y x ps e)
      (w.pattern.vote R A y qs e)
      ((v.outer w).pattern.vote R D z rs e))

variable {R v w}

theorem exists_outer
    (hv : Ready C Y v) (hw : Ready C A w)
    (ho : Ready C D (v.outer w)) :
    Nonempty (Net.Splice d hv hw ho) :=
  ⟨{
    iso f := bridge R d v w f
    square f f' l r j := Graph.Rep.hom_ext fun i =>
      (here f i).step (d.pull i.rr) (here f' i) (v.here i).word (w.here i).word
        (l.atPt i) (r.atPt i) (j.atPt i)
    bright {_ _ _ _ _ _ _} f {p q r} g i a :=
      (here f i).bright (d.pull i.rr) (hv.here i) (hw.here i) (ho.here i)
        (p.atPt i a) (q.atPt i a) (r.atPt i a) (g i a) }⟩
end Splice

end BSD.P4.Short.Core

end OAI.NumberTheory.BirchSwinnertonDyer
