module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Grasp
public import OAI.NumberTheory.Langlands.QFree
public import OAI.NumberTheory.Langlands.DG.PostWhisk
public import OAI.NumberTheory.Langlands.DG.Pre
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Cast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Data

/-!
# From a diagram on a category to its enhancement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG

variable {K : Type} [SmallCategory K]

abbrev Reel (K : Type) [SmallCategory K] := cpx (QFree K)

@[instance_reducible]
def frame (K : Type) [SmallCategory K] : K ⥤ (Reel K).Obj :=
  QFree.inclusion ⋙ cpx.ι _

variable {D : DGCat.{0}}

@[instance_reducible]
def frames (X : Enh (Reel K) D) := frame K ⋙ X.h

private lemma linear {F G : QFree K ⥤ D.Obj} [F.Additive] [G.Additive]
    (a : QFree.inclusion ⋙ F ⟶ QFree.inclusion ⋙ G)
    {s t} (l : s ⟶ t) :
    F.map l ≫ a.app t.obj = a.app s.obj ≫ G.map l := by
  let b (s : QFree K) : F.obj s ⟶ G.obj s := a.app s.obj
  change F.map l ≫ b t = b s ≫ G.map l
  induction l using QFree.induction with
  | zero => simp
  | add f g i j => rw [F.map_add, G.map_add,Preadditive.add_comp, Preadditive.comp_add,i,j]
  | smul r f i => rw [F.map_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul,i]
  | gen l => exact a.naturality l

variable [MoritaLaw] [Stable D]

theorem reel_control : Control (Reel K) D (frame K) where
  reflects a h := (cpx.control D).reflects a fun i => h i.obj
  noNeg n := (cpx.control D).noNeg (fun i j => n i.obj j.obj)
  bijective {X Y} n := by
    have m i j := n (i : QFree K).obj (j : QFree K).obj
    constructor
    · exact fun _ _ h => (cpx.control D).ext m (fun i => congrArg (·.app i.obj) h)
    · intro a
      obtain ⟨u,e⟩ := (cpx.control D).lift (F := X) (G := Y) m
        ⟨fun i => a.app i.obj, fun _ _ l => linear (F := cpx.ι _ ⋙ X.h) (G := cpx.ι _ ⋙ Y.h) a l⟩
      exact ⟨u,NatTrans.ext (funext fun i => e ⟨i⟩)⟩

theorem spool_up (F : K ⥤ D.Obj) (n : ∀ i j, D.NoNeg (F.obj i) (F.obj j)) :
    ∃ X : Enh (Reel K) D, frames X = F := by
  obtain ⟨X,h⟩ := cpx.enhance (QFree.lift F) (fun i j => n i.obj j.obj)
  refine ⟨X,?_⟩
  rw [frames,frame,CategoryTheory.Functor.assoc,h]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_)
  change _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]
  exact QFree.lift_gen F (x := ⟨_⟩) (y := ⟨_⟩) f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Matching diagrams of transformations by matching frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter

variable {G : Graph} {C D E : DGCat.{0}}

variable {K : Type} [SmallCategory K]

abbrev Footage (K : Type) [SmallCategory K] (C D : DGCat.{0}) :=
  Enh (Reel K) (C ⇉ D)

variable {g : G.Rep C.Obj}

structure Sync (g : G.Rep C.Obj) (f h : K ⥤ Enh C D) where
  iso s i : (f.obj s).ob (g.obj i) ≅ (h.obj s).ob (g.obj i)
  natural s {i j} (a : G.edge i j) :
    (f.obj s).h.map (g.map a) ≫ (iso s j).hom =
      (iso s i).hom ≫ (h.obj s).h.map (g.map a)
  step {s t} (l : s ⟶ t) i :
    atV (f.map l) (g.obj i) ≫ (iso t i).hom =
      (iso s i).hom ≫ atV (h.map l) (g.obj i)

namespace Footage

variable [Stable C] [Stable D] {P : Zoom C} {Q : Zoom D}

private lemma sync {f h : K ⥤ Enh C D} (k : Sync g f h)
    (c : P.Cast g) (r : Q.Ready)
    (w : ∀ s, P.Mild Q (f.obj s).h) (v : ∀ s, P.Mild Q (h.obj s).h) :
    ∃ e : f ≅ h, ∀ s i, atV (e.hom.app s) (g.obj i) = (k.iso s i).hom := by
  choose e j using fun s => c.upgrade r (w s) (v s) (k.iso s) (k.natural s)

  refine ⟨NatIso.ofComponents e ?_,j⟩
  intro s t l
  refine (c.grip r (w s) (v t)).ext fun i => ?_
  rw [atV_comp,atV_comp,j,j,k.step]

def Mild (P : Zoom C) (Q : Zoom D) (f : Footage K C D) :=
  ∀ s, P.Mild Q ((frames f).obj s).h

variable [MoritaLaw] {f h : Footage K C D} (c : P.Cast g) (r : Q.Ready)
include c r

theorem lift (w : Mild P Q f) (v : Mild P Q h)
    (k : Sync g (frames f) (frames h)) :
    ∃ e : f ≅ h, ∀ s i, atV (atV e.hom ((frame K).obj s)) (g.obj i) = (k.iso s i).hom := by
  obtain ⟨j,x⟩ := sync k c r w v
  obtain ⟨e,z⟩ := reel_control.lift_iso (F := f) (G := h)
    (fun s t => (c.grip r (w s) (v t)).noNeg) j
  exact ⟨e,fun s i => (congrArg (fun m => atV m (g.obj i)) (z s)).trans (x _ _)⟩

theorem ext (w : Mild P Q f) (v : Mild P Q h) {a b : f ⟶ h}
    (p : ∀ s i, atV (atV a ((frame K).obj s)) (g.obj i) =
      atV (atV b ((frame K).obj s)) (g.obj i)) :
    a = b :=
  reel_control.ext (fun s t => (c.grip r (w s) (v t)).noNeg)
    (fun s => (c.grip r (w s) (v s)).ext (p s))

theorem square {f' h' : Footage K C D}
    (w : Mild P Q f) (v : Mild P Q h)
    (w' : Mild P Q f') (v' : Mild P Q h')
    (k : Sync g (frames f) (frames h)) (k' : Sync g (frames f') (frames h'))
    (a : f ⟶ f') (b : h ⟶ h')
    (p : ∀ s i, atV (atV a ((frame K).obj s)) (g.obj i) ≫ (k'.iso s i).hom =
      (k.iso s i).hom ≫ atV (atV b ((frame K).obj s)) (g.obj i))
    (z : (Reel K).Obj) :
    ∃ (e : f.ob z ≅ h.ob z) (d : f'.ob z ≅ h'.ob z),
      atV a z ≫ d.hom = e.hom ≫ atV b z := by
  obtain ⟨e,x⟩ := lift c r w v k
  obtain ⟨d,y⟩ := lift c r w' v' k'
  have sq : a ≫ d.hom = e.hom ≫ b :=
    ext c r w v' (fun s i => by rw [atV_comp,atV_comp,atV_comp,atV_comp,x,y]; exact p _ _)
  exact ⟨(underlyingIso e).app z,(underlyingIso d).app z,
    (atV_comp _ _ _).symm.trans (by rw [sq]; exact atV_comp ..)⟩

end Footage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Intertwining across two motions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter

variable {G : Graph} {C D E : DGCat.{0}}

variable {K : Type} [SmallCategory K]
variable {F : DGCat.{0}}

/-- Two motions match on raw operations after whiskering. -/
structure Crossover (g : G.Rep C.Obj) (f : K ⥤ Enh C D) (h : K ⥤ Enh E F)
    (a : Enh D F) (b : Enh C E) where
  iso s i : a.ob ((f.obj s).ob (g.obj i)) ≅ (h.obj s).ob (b.ob (g.obj i))
  natural s {i j} (t : G.edge i j) :
    a.h.map ((f.obj s).h.map (g.map t)) ≫ (iso s j).hom =
    (iso s i).hom ≫ (h.obj s).h.map (b.h.map (g.map t))
  step {s t} (l : s ⟶ t) i :
    a.h.map (atV (f.map l) (g.obj i)) ≫ (iso t i).hom =
    (iso s i).hom ≫ atV (h.map l) (b.ob (g.obj i))

section
variable {A : Type} [Category.{0} A] {x y z w u t : A}

/-- Isomorphic arrows. -/
def Crosses (f : x ⟶ y) (g : z ⟶ w) := ∃ (i : x ≅ z) (j : y ≅ w),
  f ≫ j.hom = i.hom ≫ g

theorem Crosses.left {f : x ⟶ y} {g : z ⟶ w} {h : u ⟶ t}
    (a : Aligned f h) : Crosses f g → Crosses h g := by
  cases a; exact id

end

namespace Crossover

set_option backward.isDefEq.lazyProjDelta false

@[instance_reducible]
def out (f : Footage K C D) (a : Enh D F) : Footage K C F :=
  (a.post C.bar).comp f

@[instance_reducible]
def via (h : Footage K E F) (b : Enh C E) : Footage K C F :=
  (b.pre F).enh.comp h

variable {g : G.Rep C.Obj} {f : Footage K C D} {h : Footage K E F}
    {a a' : Enh D F} {b b' : Enh C E}

@[instance_reducible]
def sync (k : Crossover g (frames f) (frames h) a b) :
    Sync g (frames (out f a)) (frames (via h b)) where
  iso := k.iso
  natural s {i j} w := by
    change (a.comp ((frames f).obj s)).h.map _ ≫ _ =
      _ ≫ (((frames h).obj s).comp b).h.map _
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map]
    exact k.natural ..
  step l i := by
    change atV (((a.post _).comp f).h.map ((frame _).map l)) _ ≫ _ =
      _ ≫ atV ((((b.pre _).enh).comp h).h.map ((frame _).map l)) _
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map,Strict.enh_h_map,atV_post_enh,atV_pre]
    exact k.step ..

section
attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post DGCat.instCategoryObj
private def outArrow (f : Footage K C D) (α : a ⟶ a') : out f a ⟶ out f a' := by
  unfold out
  exact preMap f (post2 C.bar α)

end

private def viaArrow (h : Footage K E F) (β : b ⟶ b') : via h b ⟶ via h b' :=
  preMap h (pre2 F β)

private theorem out_at (α : a ⟶ a') (z) :
    Aligned (atV (outArrow f α) z) (preMap (f.ob z) α) :=
  (Aligned.of_eq (atV_preMap f (post2 C.bar α) z)).trans (Aligned.of_eq (atV_post2 α (f.ob z)))

private theorem via_at (β : b ⟶ b') (z) :
    atV (viaArrow h β) z = postMap (h.ob z) β :=
  (atV_preMap h (pre2 F β) z).trans (atV_pre2 β (h.ob z))

variable [Stable C] [Stable D] [Stable E] [Stable F] [MoritaLaw]
    {P : Zoom C} {Q : Zoom D} {R : Zoom E} {S : Zoom F}
    (c : P.Cast g) (r : S.Ready)
    (w : f.Mild P Q) (v : h.Mild R S)
    (x : Q.Mild S a.h) (y : P.Mild R b.h)

include c r w v x y

theorem meet (k : Crossover g (frames f) (frames h) a b) (z) :
    Nonempty (a.comp (f.ob z) ≅ (h.ob z).comp b) := by
  obtain ⟨e,-⟩ := Footage.lift c r (f := out f a) (fun s => (w s).after x)
    (h := via h b) (fun s => y.after (v s)) k.sync
  exact ⟨(underlyingIso e).app z⟩

theorem cross (x' : Q.Mild S a'.h) (y' : P.Mild R b'.h)
    (k : Crossover g (frames f) (frames h) a b)
    (k' : Crossover g (frames f) (frames h) a' b')
    (α : a ⟶ a') (β : b ⟶ b')
    (sq : ∀ s i,
      atV α (((frames f).obj s).ob (g.obj i)) ≫ (k'.iso s i).hom =
      (k.iso s i).hom ≫ ((frames h).obj s).h.map (atV β (g.obj i)))
    (z) :
    Crosses (preMap (f.ob z) α) (postMap (h.ob z) β) := by
  obtain ⟨e,d,t⟩ := Footage.square c r (f := out f a) (fun s => (w s).after x)
    (h := via h b) (fun s => y.after (v s))
    (f' := out f a') (fun s => (w s).after x')
    (h' := via h b') (fun s => y'.after (v s)) k.sync k'.sync (outArrow f α) (viaArrow h β)
    (fun s i => by
      rw [(out_at _ _).eq,via_at,atV_preMap,atV_postMap]
      exact sq s i) z
  rw [via_at] at t
  exact Crosses.left (out_at α z) ⟨e,d,t⟩

end Crossover
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# The bridge after a weight
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter

variable {G : Graph} {C D E : DGCat.{0}}

variable {K : Type} [SmallCategory K]
variable {F : DGCat.{0}}
    {A A' : Enh C C} {B B' : Enh D D}
    {α : A ⟶ A'} {β : B ⟶ B'}
    {J : Enh C D} {W : Enh E F}
    {L : Enh C E} {R : Enh D F}

private def pass (m : R.comp J ≅ W.comp L) : J.h ⋙ R.h ≅ L.h ⋙ W.h :=
  NatIso.ofComponents (fun X => (underlyingIso m).app X) (fun f => by
    have h := (underlyingIso m).hom.naturality f
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map] at h
    exact h)

private def join
    (e : (R.comp B).comp J ≅ W.comp (L.comp A)) :
    (J.h ⋙ B.h ⋙ R.h) ≅ A.h ⋙ L.h ⋙ W.h :=
  NatIso.ofComponents (fun X => (underlyingIso e).app X) (fun f => by
    have h := (underlyingIso e).hom.naturality f
    simp only [DGCat.Obj.comp_h_map] at h
    exact h)

variable [Stable C] [Stable D] [Stable F]

private theorem fill (m : R.comp J ≅ W.comp L)
    (h : Crosses (preMap J (postMap R β)) (postMap W (postMap L α))) :
    Nonempty (Bridge (E := F.triCat) (castBow α) (castBow β) J.h R.h) := by
  obtain ⟨e,d,s⟩ := h

  let i := (pass m).symm
  refine ⟨⟨join e ≪≫ Functor.isoWhiskerLeft _ i, join d ≪≫ Functor.isoWhiskerLeft _ i, ?_⟩⟩
  intro X
  have h := congrArg (fun f => atV f X) s
  rw [atV_comp, atV_comp, atV_preMap, atV_postMap, atV_postMap, atV_postMap] at h
  change R.h.map (atV β (J.ob X)) ≫ atV d.hom X ≫ i.hom.app _ =
    (atV e.hom X ≫ i.hom.app _) ≫ R.h.map (J.h.map (atV α X))
  rw [← Category.assoc,h,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (i.hom.naturality (atV α X))
variable [Stable E] {g : G.Rep C.Obj}

/-- Three crossings: plain, source and target; crossing square.
Only on the raw graph and after seeing both motions. -/
structure Contact (g : G.Rep C.Obj) (f : K ⥤ Enh C D) (h : K ⥤ Enh E F)
    (L : Enh C E) (R : Enh D F) (α : A ⟶ A') (β : B ⟶ B') where
  pass : Crossover g f h R L
  src : Crossover g f h (R.comp B) (L.comp A)
  tgt : Crossover g f h (R.comp B') (L.comp A')
  square s i :
    R.h.map (atV β ((f.obj s).ob (g.obj i))) ≫ (tgt.iso s i).hom =
      (src.iso s i).hom ≫ (h.obj s).h.map (L.h.map (atV α (g.obj i)))

structure Zoom.InTune (P : Zoom C) (Q : Zoom D) (S : Zoom E) (T : Zoom F)
    (L : Enh C E) (R : Enh D F) (_ : A ⟶ A') (_ : B ⟶ B') : Prop where
  L : P.Mild S L.h
  R : Q.Mild T R.h
  A : P.Mild P A.h
  A' : P.Mild P A'.h
  B : Q.Mild Q B.h
  B' : Q.Mild Q B'.h
  final : T.Ready

variable {P : Zoom C} {Q : Zoom D} {S : Zoom E} {T : Zoom F}

theorem Contact.weigh [MoritaLaw] {f : Footage K C D} {h : Footage K E F}
    (k : Contact g (frames f) (frames h) L R α β)
    (c : P.Cast g) (i : P.InTune Q S T L R α β)
    (x : f.Mild P Q) (y : h.Mild S T)

    (z) :
    Nonempty ((f.ob z).h ⋙ R.h ≅ L.h ⋙ (h.ob z).h) ∧
    Nonempty (Bridge (E := F.triCat) (castBow α) (castBow β) (f.ob z).h R.h) := by
  obtain ⟨m⟩ := Crossover.meet c i.final x y i.R i.L k.pass z
  refine ⟨⟨Glow.pass m⟩, fill m (Crossover.cross c i.final x y
    (i.B.after i.R) (i.A.after i.L) (i.B'.after i.R) (i.A'.after i.L)
    k.src k.tgt _ _ ?_ z)⟩
  intro s j
  rw [atV_postMap, atV_postMap]
  exact k.square s j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end
