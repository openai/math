module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Picture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Iron

/-!
# Imprinting a station
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
open _root_.CategoryTheory CategoryTheory P2 Log Short Net ShelfSpot
open scoped NNReal Kronecker
variable {α I : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {b : Budget α} (C : Catalog R M n)
    (j : Job R M n b I Φ) [Fintype I] [LinearOrder I]
    (L : ℝ≥0)



section
variable (R)
variable {N : Net b} (w : N.Fabric I) (A : Walls α I)
  (d : N.Weft I) (e : N.Link)

lemma to_shift (h : ∀ i ℓ g, w.paint e i ℓ g = 1) :
    (w.cell R A d []).act e =
      (Step.inc (R:=R) (B:=e.tgt.pre A) (P:=e.tgt.see []) (d.le e)).arrow (e.tgt.pre w.word) := by
  let k := openOn_empty R (e.tgt.pre A) (e.tgt.see [])
  have eq := k.arrow_eq (w.actor e) (fun _ => .id _ _) (d e.tgt) h
  rw [k.arrow_id] at eq
  have s := (w.pattern.vote R A d [] e).step (k.vote (w.actor e) _)
    (Step.inc (d.le e)) (.refl ..)
  change _ ≫ k.arrow (w.actor e) (d e.tgt) = _ at s
  rw [eq,Category.comp_id,Step.arrow_id,Category.comp_id] at s
  exact s.symm

end


abbrev spot := Focus.fixed (j.ears L) (j.bump.dur L)

lemma fitsP :
    ((j.spot L).mark j.x).Fits j.active.keys [] := by
  rw [Ferry.keys_withAt]
  simpa only [show j.backdrop.keys = ∅ from rfl,Set.union_empty] using (j.spot L).nil j.x

lemma fitsO :
    ((j.spot L).mark j.x).Fits j.backdrop.keys [] :=
  ((j.spot L).nil j.x).mono (Set.empty_subset _)

variable (d : j.net.Weft I)

def inkP := (j.activeReady C).mural (j.fitsP L).read d

def inkO := (j.ready C).mural (j.fitsO L).read j.middle

omit [Fintype I] [LinearOrder I] in
lemma color [Fintype I] [LinearOrder I] (i ℓ g) :
    j.active.color i ℓ g = (j.bump.pop i).hom.op.mat ℓ g := by
  unfold active Ferry.withAt Ferry.atAxis Job.pop
  rw [Fabric.color_times,Fabric.color_reaxis,Wash.pop_hom_mat]
  rfl

abbrev pic (i : j.net.Pt) (x : OTb i.full I) :=
  mark j.x x ((j.atPt i).dur L)

lemma stageP (i : j.net.Pt) (x : OTb i.full I)
    (h : Chamber j.active.keys (j.pic L i x).panel) :
    ((j.activeReady C).here i).rig h x = (j.atPt i).pm C x ((j.atPt i).dur L) :=
  (h.armed.openOn R (i.pre j.bump.B)).washRig_eq (j.active.here i).wash
    (((j.activeReady C).here i).slot h) (mark_openOn R _ j.x x _)
    (j.atPt i).pop (fun u => j.color (i.rr u)) x


lemma stageO (i : j.net.Pt) (x : OTb i.full I)
    (h : Chamber j.backdrop.keys (j.pic L i x).panel) :
    (((j.ready C).here i).rig h (x+(j.atPt i).Δ.val)).LIso
      ((j.atPt i).oldRig C (j.pic L i x) h.safe) (.refl _) :=
  (h.armed.openOn R (i.pre j.bump.A)).lIso_washRig_refl
    (((j.ready C).here i).slot h) (x+(j.atPt i).Δ.val)

omit [Fintype I] [LinearOrder I] in
lemma brighten [Fintype I] [LinearOrder I] {A : α → AxBlock ℝ I} {x y : Seen R b A}
    {u v : Rig (saw R b A) y} (f : x ⟶ y)
    (h : u.LIso v (.refl _)) :
    (Paint.mk y f u).Bright (.mk y f v) (.refl _) :=
  ⟨_,h,by simp⟩

omit [Fintype I] [LinearOrder I] in
lemma brighten' [Fintype I] [LinearOrder I] {A : α → AxBlock ℝ I} {x y : Seen R b A}
    {u v : Rig (saw R b A) y} (f : x ⟶ y)
    (h : u = v) :
    (Paint.mk y f u).Bright (.mk y f v) (.refl _) :=
  h ▸ Paint.bright_refl _

lemma paintP (i : j.net.Pt) (w : j.ears L i) :
    ((j.inkP C L d).paint i w).Bright ((j.portraitP C L d).paint i) (.refl _) :=
  brighten' ((j.atPt i).p.hop (rd ..)) (j.stageP C L i (d i) (j.fitsP L i w))

def probeO (i : j.net.Pt) (x : OTb i.full I)
    (h : Chamber j.backdrop.keys (j.pic L i x).panel) :
    Short.Probe j.backdrop.keys (Panel.nil (b:=i.full)) :=
  ⟨_,h,List.nil_subset _⟩

lemma frontO (i : j.net.Pt) (x : OTb i.full I)
    (h : Chamber j.backdrop.keys (j.pic L i x).panel) :
    ((j.ready C).here i).paint (j.probeO L i x h) (x+(j.atPt i).Δ.val) =
      ⟨_,(j.atPt i).o.hop (rd j.x x ((j.atPt i).dur L)),
        ((j.ready C).here i).rig h (x+(j.atPt i).Δ.val)⟩ :=
  rfl

lemma probeO_bright (i : j.net.Pt) (x : OTb i.full I)
    (h : Chamber j.backdrop.keys (j.pic L i x).panel) :
    (((j.ready C).here i).paint (j.probeO L i x h) (x+(j.atPt i).Δ.val)).Bright
      ⟨_,(j.atPt i).o.hop (rd ..),(j.atPt i).oldRig C (j.pic L i x) h.safe⟩ (.refl _) := by
  rw [j.frontO C L]
  exact brighten ((j.atPt i).o.hop (rd ..)) (j.stageO C L i x h)

lemma paintO (i : j.net.Pt) (w : j.ears L i) :
    ((j.inkO C L).paint i w).Bright ((j.portraitO C L).paint i) (.refl _) :=
  j.probeO_bright C L i (j.start i) (j.fitsO L i w)

omit [Fintype I] [LinearOrder I] in
lemma hikeO [Fintype I] [LinearOrder I] (e) (h : j.Rest e) (i ℓ g) :
    j.backdrop.paint e i ℓ g = 1 := by
  change ((j.walk e).bg _).op.mat _ _ = _
  rw [h.2]; rfl

omit [Fintype I] [LinearOrder I] in
lemma quiet_left [Fintype I] [LinearOrder I] (e) (h : (j.walk e).ring = false) (i ℓ g) :
    j.carrier.fabric.paint e i ℓ g = 1 := by
  change (j.carrier.action e i).op.mat _ _ = _
  rw [Ferry.action, ite_eq_right (show ¬ j.carrier.ring e by simp [carrier,h])]
  rfl

lemma hikeP (e) (h : j.Rest e) (i ℓ g) :
    j.active.paint e i ℓ g = 1 := by
  unfold active Ferry.withAt Ferry.atAxis
  rw [Fabric.paint_times, Fabric.paint_reaxis,
    j.quiet_left e h.1, j.hikeO e h]
  exact Matrix.one_kronecker_one

omit [Fintype I] [LinearOrder I] in
lemma hitP [Fintype I] [LinearOrder I] {D} (h : j.Wide D) (i ℓ g) :
    j.active.paint (j.hit h) i ℓ g = (j.bump.dP i).op.mat ℓ g := by
  unfold active Ferry.withAt Ferry.atAxis dP
  rw [Fabric.paint_times,Fabric.paint_reaxis,Brush.right_op,WOp.mat_right]
  rfl

lemma tapP (a) {D} (h : j.Wide D) (i ℓ g) :
    j.active.paint (j.tap a h) i ℓ g =
      (j.bump.bgP (fun k => a k.1) i).op.mat ℓ g := by
  unfold active Ferry.withAt Ferry.atAxis bgP
  rw [Fabric.paint_times,Fabric.paint_reaxis,
    j.quiet_left (j.tap a h) rfl,Brush.left_op,WOp.mat_left]
  rfl


lemma imprintP :
    Fits (j.inkP C L d) (j.portraitP C L d) where
  bright := j.paintP C L d
  hike e h := to_shift R j.active j.bump.B d e (j.hikeP e h)
  d h := (openOn_empty R j.bump.B .nil).arrow_eq
    (j.active.actor (j.hit h)) j.bump.dP (d (j.here h)) (j.hitP h)
  bg a _ h := (openOn_empty R j.bump.B .nil).arrow_eq
    (j.active.actor (j.tap a h)) (j.bump.bgP (fun k => a k.1)) (d (j.here h)) (j.tapP a h)

lemma imprintO :
    Fits (j.inkO C L) (j.portraitO C L) where
  bright := j.paintO C L
  hike e h := to_shift R j.backdrop j.bump.A j.middle e (j.hikeO e h)
  d h := (openOn_empty R j.bump.A .nil).arrow_id j.bump.O (j.middle (j.here h))
  bg _ _ _ := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
