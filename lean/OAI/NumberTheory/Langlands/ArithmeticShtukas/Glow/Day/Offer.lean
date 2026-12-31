module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Contact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Story
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-!
# Comparing motions

Comparisons of a raw move with an enhanced move after unspecified ticketing,
plain and row-wise. Raw comparisons suffice to reflect coherence through
a display. After realizing the move they give contact.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache

variable {G : Graph} {C D E F : DGCat.{0}}
    {n : ℕ} {K : Type}

@[instance_reducible]
def stills (h : Vtx n ⥤ Enh E F) : Pan n E.Obj F.Obj where
  view s := (h.obj s).h
  run l := (underlying E F).map (h.map l)

@[instance_reducible]
def recite (g : G.Rep C.Obj) (f : Vtx n ⥤ Enh C D) : Move (Vtx n) G D where
  act s := g.post (f.obj s).h
  run l i := atV (f.map l) (g.obj i)

variable {g : G.Rep C.Obj} {m : Move (Vtx n) G D} {f : Vtx n ⥤ Enh C D}

section
variable {X Y : Type} [SmallCategory X] [SmallCategory Y]

structure Offer (g : G.Rep C.Obj) (m : Move (Vtx n) G D) (u : Pan n X Y)
    (L : C.Obj ⥤ X) (R : D.Obj ⥤ Y) where
  iso s i : R.obj ((m.act s).obj i) ≅ (u.view s).obj (L.obj (g.obj i))
  natural s {i j} (a : G.edge i j) :
    R.map ((m.act s).map a) ≫ (iso s j).hom =
      (iso s i).hom ≫ (u.view s).map (L.map (g.map a))
  step {s t} (l : s ⟶ t) i :
    R.map (m.run l i) ≫ (iso t i).hom =
      (iso s i).hom ≫ (u.run l).app _

variable {u : Pan n X Y} {L : C.Obj ⥤ X} {R : D.Obj ⥤ Y}

theorem Offer.recited (b : Offer g m u L R) (k : m.Seen g f) :
    Nonempty (Offer g (recite g f) u L R) := by
  let e s i := R.mapIso (k.iso s i)
  refine ⟨⟨fun s i => (e s i).symm ≪≫ b.iso s i,?_,?_⟩⟩
  · intro s i j a
    rw [← cancel_epi (e s i).hom,Iso.trans_hom,Iso.trans_hom, Iso.symm_hom,Iso.symm_hom,
      Category.assoc ((e s i).inv), Iso.hom_inv_id_assoc,← Category.assoc]
    rw [show (e s i).hom ≫ _ = R.map ((m.act s).map a) ≫ (e s j).hom by
      simpa only [R.map_comp] using! congrArg R.map (k.natural s a).symm,
      Category.assoc, Iso.hom_inv_id_assoc,b.natural]
  · intro s t l i
    rw [← cancel_epi (e s i).hom,Iso.trans_hom,Iso.trans_hom, Iso.symm_hom,Iso.symm_hom,
      Category.assoc ((e s i).inv), Iso.hom_inv_id_assoc,← Category.assoc]
    rw [show (e s i).hom ≫ _ = R.map (m.run l i) ≫ (e t i).hom by
      simpa only [R.map_comp] using! congrArg R.map (k.step l i).symm,
      Category.assoc, Iso.hom_inv_id_assoc,b.step]

end

variable {h : Vtx n ⥤ Enh E F} {L : Enh C E} {R : Enh D F}

namespace Offer

variable (b : Offer g m (stills h) L.h R.h)

/-- The raw assignment of each vertex compares after ticketing. -/
def seen (b : Offer g m (stills h) L.h R.h) (s) :
    (m.act s).post R.h ≅ g.post (L.h ⋙ (h.obj s).h) :=
  Graph.Rep.isoMk (b.iso s) (b.natural s)

include b in
theorem good [Stable D] [Stable F] {Q : Zoom D} {T : Zoom F}
    (t : ∀ s i, Q.Tiny ((m.act s).obj i)) (d : Q.Shows T R.h) :
    m.Good := by
  refine Move.Reflect.good (F := h ⋙ (L.pre F).h) ⟨b.iso, ?_, ?_⟩ t d
  · intro s i j a
    change _ = _ ≫ ((h.obj s).comp L).h.map _
    rw [DGCat.Obj.comp_h_map]
    exact b.natural _ _
  · intro s t l i
    change _ = _ ≫ atV ((L.pre F).h.map (h.map l)) _
    rw [atV_pre]
    exact b.step _ _

end Offer

structure Bid (g : G.Rep C.Obj) (m : Move (Vtx n) G D) (h : Vtx n ⥤ Enh E F)
    (L : Enh C E) (R : Enh D F) (α : Nick K C C) (β : Nick K D D) where
  plain : Offer g m (stills h) L.h R.h
  row : Offer g m ((stills h).row K) (α.post L).plays (β.post R).plays

set_option backward.isDefEq.lazyProjDelta false

private theorem split_offers {a : Nick K C E} {b : Nick K D F}
    (z : Offer g (recite g f) ((stills h).row K) a.plays b.plays) (k : K) :
    ∃ (x : Crossover g f h b.src a.src) (y : Crossover g f h b.tgt a.tgt),
      ∀ s i, atV (b.cash k) ((f.obj s).ob (g.obj i)) ≫ (y.iso s i).hom =
        (x.iso s i).hom ≫ (h.obj s).h.map (atV (a.cash k) (g.obj i)) := by
  refine ⟨⟨fun s i => Row.srcIso (z.iso s i),
    fun s _ _ e => congrArg (·.src) (z.natural s e),
    fun l i => congrArg (·.src) (z.step l i)⟩,
    ⟨fun s i => Row.tgtIso (z.iso s i),
    fun s _ _ e => congrArg (·.tgt) (z.natural s e),
    fun l i => congrArg (·.tgt) (z.step l i)⟩,?_⟩
  exact fun s i => (z.iso s i).hom.comm k

variable {α : Nick K C C} {β : Nick K D D}

theorem Bid.contact (b : Bid g m h L R α β) (p : m.Seen g f) (k : K) :
    Nonempty (Contact g f h L R (α.cash k) (β.cash k)) := by
  obtain ⟨d⟩ := b.plain.recited p
  obtain ⟨x,y,t⟩ := split_offers (b.row.recited p).some k
  refine ⟨⟨⟨d.iso,d.natural,d.step⟩,x,y,?_⟩⟩
  intro s i
  rw [← atV_postMap,← atV_postMap]
  exact t s i

/-- Realize a whole bid, given a single-frame fitting principle. -/
theorem Bid.accept [Stable C] [Stable D] [Stable F] [MoritaLaw]
    {P : Zoom C} {Q : Zoom D} {T : Zoom F}
    (b : Bid g m h L R α β)
    (t : ∀ s i, Q.Tiny ((m.act s).obj i)) (d : Q.Shows T R.h)
    (c : P.Cast g) (r : Q.Ready)
    (ok : Vtx n → Enh C D → Prop)
    (fit : ∀ s (x : G.Rep D.Obj), (x.post R.h ≅ g.post (L.h ⋙ (h.obj s).h)) →
      ∃ X, ok s X ∧ P.Mild Q X.h ∧ Nonempty (x ≅ g.post X.h)) :
    ∃ f : Footage (Vtx n) C D, (∀ s, ok s ((frames f).obj s)) ∧ f.Mild P Q ∧
      (∀ k, Nonempty (Contact g (frames f) h L R (α.cash k) (β.cash k))) := by
  obtain ⟨f,w,u,⟨p⟩⟩ := Move.realize c r (b.plain.good t d) ok
    (fun s => fit s _ (b.plain.seen s))
  obtain ⟨F,rfl⟩ := spool_up f (fun s t => (c.grip r (u s) (u t)).noNeg)
  exact ⟨F,w,u,b.contact p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Reading an enhancement receipt on raw operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache

variable {G : Graph} {C D E F : DGCat.{0}}
    {n : ℕ} {K : Type}

namespace Letter

private theorem pre_iso (a : Nick K C E) (f : Enh D C) :
    Nonempty ((a.pre f).plays ≅ f.h ⋙ a.plays) := by
  let i x : (a.pre f).plays.obj x ≅ a.plays.obj (f.ob x) :=
    Row.isoMk (Iso.refl _) (Iso.refl _) (fun k => by
      erw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
      exact atV_preMap f (a.cash k) x)
  refine ⟨NatIso.ofComponents i (fun g => Row.hom_ext _ _ ?_ ?_)⟩
  · change (a.src.comp f).h.map g ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id,Category.id_comp,DGCat.Obj.comp_h_map]
    rfl
  · change (a.tgt.comp f).h.map g ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id,Category.id_comp,DGCat.Obj.comp_h_map]
    rfl

private theorem post_iso (a : Nick K C D) (f : Enh D E) :
    Nonempty ((a.post f).plays ≅ a.plays ⋙ Row.mapF f.h) := by
  let i x : (a.post f).plays.obj x ≅ (a.plays ⋙ Row.mapF f.h).obj x :=
    Row.isoMk (Iso.refl _) (Iso.refl _) (fun k => by
      erw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
      exact atV_postMap f (a.cash k) x)
  refine ⟨NatIso.ofComponents i (fun g => Row.hom_ext _ _ ?_ ?_)⟩
  · change (f.comp a.src).h.map g ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id,Category.id_comp,DGCat.Obj.comp_h_map]
    rfl
  · change (f.comp a.tgt).h.map g ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id,Category.id_comp,DGCat.Obj.comp_h_map]
    rfl

private def changePlay {a b : Nick K C E} (i : a ≅ b) : a.plays ≅ b.plays :=
  NatIso.ofComponents (Nick.evalIso i) (fun f => Row.hom_ext _ _
    (((underlying _ _).map i.hom.src).naturality f)
    (((underlying _ _).map i.hom.tgt).naturality f))

theorem read {a : Nick K C C} {f : Enh D C} {L : Enh C E}
    {t : Nick K D F} {u : Enh F E}
    (paid : (a.pre f).post L ≅ t.post u) :
    Nonempty (f.h ⋙ (a.post L).plays ≅ t.plays ⋙ Row.mapF u.h) := by
  obtain ⟨i⟩ := pre_iso (a.post L) f
  obtain ⟨j⟩ := post_iso t u
  rw [a.pre_post] at i
  exact ⟨i.symm ≪≫ changePlay paid ≪≫ j⟩

end Letter
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Relaying to a deferred ticket
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache

variable {X Y E F : Type} [SmallCategory X] [SmallCategory Y]
  [SmallCategory E] [SmallCategory F] {n : ℕ}

structure Relay (u : Pan n X Y) (v : Pan n E F) (i : X ⥤ E) (j : Y ⥤ F) where
  e s x : j.obj ((u.view s).obj x) ≅ (v.view s).obj (i.obj x)
  natural s {x y} (f : x ⟶ y) :
    j.map ((u.view s).map f) ≫ (e s y).hom = (e s x).hom ≫ (v.view s).map (i.map f)
  step {s t} (l : s ⟶ t) x :
    j.map ((u.run l).app x) ≫ (e t x).hom = (e s x).hom ≫ (v.run l).app (i.obj x)

theorem Relay.row {u : Pan n X Y} {v : Pan n E F} {i : X ⥤ E} {j : Y ⥤ F}
    (p : Relay u v i j) (K : Type) :
    Nonempty (Relay (u.row K) (v.row K) (Row.mapF i) (Row.mapF j)) :=
  ⟨⟨fun s x => Row.isoMk (p.e s x.src) (p.e s x.tgt) (fun k => p.natural s (x.cash k)),
    fun s _ _ f => Row.hom_ext _ _ (p.natural s f.src) (p.natural s f.tgt),
    fun l x => Row.hom_ext _ _ (p.step l x.src) (p.step l x.tgt)⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
