module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TailMoves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Between
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit

/-!
# Functoriality on step tails
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat Category Panel
section
variable {J D : Type*} [Category* J] [Category* D] {S T : J ⥤ D}

set_option backward.isDefEq.respectTransparency false
lemma iso_via_colim {s : Cocone S} {t : Cocone T} (hs : IsColimit s) (ht : IsColimit t)
    (a : S ⟶ T) (ha : ∀ j, IsIso (a.app j)) {f : s.pt ⟶ t.pt}
    (w : ∀ j, s.ι.app j ≫ f = a.app j ≫ t.ι.app j) : IsIso f := by
  have : IsIso a := NatIso.isIso_of_isIso_app a
  let u : Cocone T := (Cocone.precompose (inv a)).obj s
  have e (j) : t.ι.app j ≫ ht.desc u = (inv a).app j ≫ s.ι.app j := ht.fac u j
  refine ⟨ht.desc u, hs.hom_ext (fun j ↦ ?_), ht.hom_ext (fun j ↦ ?_)⟩
  · rw [← assoc,w,assoc,e]
    simp
  · rw [← assoc,e,assoc,w]
    simp

lemma iso_via_lim {s : Cone S} {t : Cone T} (hs : IsLimit s) (ht : IsLimit t)
    (a : S ⟶ T) (ha : ∀ j, IsIso (a.app j)) {f : s.pt ⟶ t.pt}
    (w : ∀ j, f ≫ t.π.app j = s.π.app j ≫ a.app j) : IsIso f := by
  have : IsIso a := NatIso.isIso_of_isIso_app a
  let u : Cone S := (Cone.postcompose (inv a)).obj t

  have e (j) : hs.lift u ≫ s.π.app j = t.π.app j ≫ (inv a).app j := hs.fac u j
  refine ⟨hs.lift u, hs.hom_ext (fun j ↦ ?_), ht.hom_ext (fun j ↦ ?_)⟩
  · rw [assoc,e,← assoc,w]
    simp
  · rw [assoc,w,← assoc,e]
    simp

end

attribute [local instance_reducible] Tunnel.id
attribute [local instance_reducible] IP.const PIP.const

universe v
variable {p : Cfg}
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E]
    {X : Raw p C} {Y : Raw p D} {Z : Raw p E}
    {x : Valid X} {y : Valid Y} {z : Valid Z}
abbrev markStep (s : p.Plays) (I : Slab) : Frame p := .eye (.step s I)

namespace Between
variable (f : Between x y) (s : p.Plays)

@[reassoc] lemma hereTurn {s u : p.Plays} {I J} (h : Pass s u I J) :
    f.t.base.map (X.sight.turn h) ≫ f.here (markStep u J) =
      f.here (markStep s I) ≫ Y.sight.turn h :=
  f.link.sight.nat_turn _

@[reassoc] lemma herePad {I J} (h : I ≤ J) :
    f.t.base.map (x.sight.pad s h) ≫ f.here (markStep s I) =
      f.here (markStep s J) ≫ y.sight.pad s h := by
  apply (y.sight.factors_pad ..).mpr
  constructor
  · rw [assoc, View.proj, ← f.hereTurn, ← Functor.map_comp_assoc]
    rw [x.sight.pad_proj,f.t.base.map_id,id_comp]
  · intro L l off
    rw [assoc, View.proj, ← f.hereTurn, ← Functor.map_comp_assoc]
    rw [x.sight.pad_proj_off s h l off,Functor.map_zero,zero_comp]


@[reassoc] lemma hereMove (I J) :
    f.t.base.map ((x.panel s).move I J) ≫ f.here (markStep s J) =
      f.here (markStep s I) ≫ (y.panel s).move I J := by
  unfold move
  rw [Functor.map_comp_assoc]
  change f.t.base.map (X.sight.proj s (show I ≤ I ⊔ J from le_sup_left)) ≫ f.t.base.map (x.sight.pad s le_sup_right) ≫ _ = _
  rw [f.herePad, View.proj, f.hereTurn_assoc]
  rfl

@[reassoc] lemma hereIPMove (I J) :
    f.t.ip.map ((x.panel s).ip.move I J) ≫ f.hereIP (markStep s J) =
      f.hereIP (markStep s I) ≫ (y.panel s).ip.move I J := by
  rw [Panel.move_post (x.panel s) IP.const I J, Panel.move_post (y.panel s) IP.const I J]
  exact f.t.baseIP.up_square (f.hereMove ..)

def tallMap (a) :
    (x.panel s).ip.tall a ⋙ f.t.ip ⟶ (y.panel s).ip.tall a where
  app b := f.hereIP (markStep s ⟨a,b⟩)
  naturality {b c} i := f.t.baseIP.up_square (f.herePad s
    (show (⟨a,c⟩ : Slab) ≤ ⟨a,b⟩ from ⟨le_rfl,i.le⟩))

def eMap (a) :
    f.t.ip.obj ((x.E s).obj a) ⟶ (y.E s).obj a :=
  (isColimitOfPreserves f.t.ip ((x.panel s).eColim a)).desc
    ((Cocone.precompose (f.tallMap s a)).obj ((y.E s).cocone a))


@[reassoc] lemma eMap_prefix (a b) :
    f.t.ip.map ((x.E s).put a ⟨a,b⟩) ≫ f.eMap s a =
      f.hereIP (markStep s ⟨a,b⟩) ≫ (y.E s).put a ⟨a,b⟩ :=
  (isColimitOfPreserves f.t.ip ((x.panel s).eColim a)).fac
    ((Cocone.precompose (f.tallMap s a)).obj ((y.E s).cocone a)) b

variable {a b : ℝ}

lemma eMap_iso (h : f.IsoOn s.val.face) (a) : IsIso (f.eMap s a) :=
  iso_via_colim (isColimitOfPreserves f.t.ip ((x.panel s).eColim a)) ((y.panel s).eColim a)
    (f.tallMap s a) (fun _ ↦ h.hereIP _ rfl) (f.eMap_prefix s a)

@[reassoc] lemma eMap_get {I : Slab} (i : a ≤ I.lo) :
    f.eMap s a ≫ (y.E s).get i =
      f.t.ip.map ((x.E s).get i) ≫ f.hereIP (markStep s I) := by
  refine (isColimitOfPreserves f.t.ip ((x.panel s).eColim a)).hom_ext fun b ↦ ?_
  change f.t.ip.map ((x.E s).put _ _) ≫ _ =
    f.t.ip.map ((x.E s).put _ _) ≫ _
  rw [eMap_prefix_assoc, Roll.put_get, ← Functor.map_comp_assoc, Roll.put_get, f.hereIPMove]

@[reassoc] lemma eMap_put (a I) :
    f.t.ip.map ((x.E s).put a I) ≫ f.eMap s a =
      f.hereIP (markStep s I) ≫ (y.E s).put a I := by
  apply (y.E s).ext; intro J j
  rw [assoc,eMap_get,← Functor.map_comp_assoc, Roll.put_get,hereIPMove,assoc,Roll.put_get]


@[reassoc] lemma eMap_jump (a b) :
    f.t.ip.map ((x.E s).jump a b) ≫ f.eMap s b =
      f.eMap s a ≫ (y.E s).jump a b := by
  apply (y.E s).ext; intro J j
  rw [assoc,eMap_get,← Functor.map_comp_assoc, Roll.jump_eval,
    assoc,Roll.jump_eval,eMap_get_assoc,Functor.map_comp_assoc]
  exact _ ≫= f.t.baseIP.up_square (f.herePad s (J.le_right a))

@[reassoc] lemma eMap_go {s u : p.Plays} (h : Flow s u a b) :
    f.t.ip.map (x.eMove.go h) ≫ f.eMap u b =
      f.eMap s a ≫ y.eMove.go h := by
  apply (y.E u).ext; intro J j
  obtain ⟨I,i,g⟩ := h.lift j
  rw [assoc,eMap_get,← Functor.map_comp_assoc, x.eMove.get h j i g,
    assoc,y.eMove.get h j i g,eMap_get_assoc,Functor.map_comp_assoc]
  exact _ ≫= f.t.baseIP.up_square (f.hereTurn g)

lemma Tri.eMap (s) {f : Between x y} {g : Between y z} {k : Between x z}
    (tr : Tri f g k) (a) :
    Arc tr.η.ip (f.eMap s a) (g.eMap s a) (k.eMap s a) :=
  (z.E s).ext fun {I} i ↦
    (tr.hereIP (markStep s I)).post
      (f.eMap_get s i).symm (g.eMap_get s i).symm (k.eMap_get s i).symm


/-- Finite tails under a link (after embedding). -/
abbrev EvMap (a) :
    f.t.pip.obj (x.Ev s a) ⟶ y.Ev s a :=
  f.t.ipPIP.up (f.eMap s a)

lemma EvMap_iso (h : f.IsoOn s.val.face) (a) : IsIso (f.EvMap s a) := by
  have := f.eMap_iso s h a
  unfold EvMap
  infer_instance

@[reassoc] lemma EvMap_get {I : Slab} (i : a ≤ I.lo) :
    f.EvMap s a ≫ y.EvGet s i =
      f.t.pip.map (x.EvGet s i) ≫ f.herePIP (markStep s I) := by
  unfold herePIP
  rw [Tunnel.up_basePIP]
  exact (f.t.ipPIP.up_square (f.eMap_get s i).symm).symm

@[reassoc] lemma EvMap_go {s u : p.Plays} (h : Flow s u a b) :
    f.t.pip.map (x.EvGo h) ≫ f.EvMap u b =
      f.EvMap s a ≫ y.EvGo h :=
  f.t.ipPIP.up_square (f.eMap_go h)

lemma Tri.EvMap (s) {f : Between x y} {g : Between y z} {k : Between x z}
    (tr : Tri f g k) (a) :
    Arc tr.η.pip (f.EvMap s a) (g.EvMap s a) (k.EvMap s a) :=
  Tunnel.arc_ipPIP _ (tr.eMap s a)


def inHat (a) : (y.panel s).inner.Packet a (f.t.pro.obj ((x.hat s).obj a)) where
  row {I} i := f.t.pro.map ((x.hat s).get i) ≫ f.herePro (markStep s I)
  narrow {I J} i l := by
    rw [assoc, ← (x.hat s).get_proj i l, Functor.map_comp_assoc]
    exact _ ≫= (f.t.basePro.up_square (f.hereTurn (.self _ l))).symm

def hatMap (a) :
    f.t.pro.obj ((x.hat s).obj a) ⟶ (y.hat s).obj a :=
  ((y.hat s).packet _).lift ((y.panel s).hatLim _) (f.inHat s a)

@[reassoc] lemma hatMap_get {I : Slab} (i : a ≤ I.lo) :
    f.hatMap s a ≫ (y.hat s).get i =
      f.t.pro.map ((x.hat s).get i) ≫ f.herePro (markStep s I) :=
  ((y.hat s).packet _).lift_row ((y.panel s).hatLim _) (f.inHat s a) _


@[reassoc] lemma hatMap_jump (a b) :
    f.t.pro.map ((x.hat s).jump a b) ≫ f.hatMap s b =
      f.hatMap s a ≫ (y.hat s).jump a b := by
  apply (y.hat s).ext; intro J j
  rw [assoc,hatMap_get,← Functor.map_comp_assoc, Roll.jump_eval,
    assoc,Roll.jump_eval,hatMap_get_assoc,Functor.map_comp_assoc]
  exact _ ≫= f.t.basePro.up_square (f.herePad s (J.le_right a))

@[reassoc] lemma hatMap_go {s u : p.Plays} (h : Flow s u a b) :
    f.t.pro.map (x.hatMove.go h) ≫ f.hatMap u b =
      f.hatMap s a ≫ y.hatMove.go h := by
  apply (y.hat u).ext; intro J j
  obtain ⟨I,i,g⟩ := h.lift j
  rw [assoc,hatMap_get,← Functor.map_comp_assoc, x.hatMove.get h j i g,
    assoc,y.hatMove.get h j i g,hatMap_get_assoc,Functor.map_comp_assoc]
  exact _ ≫= f.t.basePro.up_square (f.hereTurn g)

lemma Tri.hatMap (s) {f : Between x y} {g : Between y z} {k : Between x z}
    (tr : Tri f g k) (a) :
    Arc tr.η.pro (f.hatMap s a) (g.hatMap s a) (k.hatMap s a) :=
  (z.hat s).ext fun {I} i ↦
    (tr.herePro (markStep s I)).post
      (f.hatMap_get s i).symm (g.hatMap_get s i).symm (k.hatMap_get s i).symm

/-- Agreement of finite and completed tail maps. -/
@[reassoc] lemma eMap_toHat (a) :
    f.eMap s a ≫ (y.panel s).toHat a =
      f.t.ip.map ((x.panel s).toHat a) ≫ f.t.proIP.up (f.hatMap s a) := by
  refine (y.panel s).crown_ext ?_
  intro J j
  rw [assoc,toHat_get,eMap_get,assoc,
    ← f.t.proIP.up_square (f.hatMap_get s j).symm,
    ← Functor.map_comp_assoc,toHat_get]
  exact _ ≫= Tunnel.up_baseIP _


end Between

variable {Y Z : Raw p C} {y : Valid Y} {z : Valid Z}

lemma Valid.hom_EvMap (x : Valid X) (y : Valid Y) (f : X ⟶ Y) (s a) :
    (x.hom y f).EvMap s a = Pro.const.map ((x.hom y f).eMap s a) :=
  Tunnel.id_up_ipPIP _

namespace RawSeq
variable (w : RawSeq x y z)

lemma eMap (s a) :
    IsSES (w.a.eMap s a) (w.b.eMap s a) := by
  refine IsSES.of_isColimit ((x.panel s).eColim a) ((y.panel s).eColim a)
    ((z.panel s).eColim a) (w.a.tallMap s a) (w.b.tallMap s a)
    (fun b ↦ ?_) (w.a.eMap_prefix s a) (w.b.eMap_prefix s a)
  change IsSES ((x.hom y w.f).hereIP (markStep s ⟨a,b⟩))
    ((y.hom z w.g).hereIP (markStep s ⟨a,b⟩))
  rw [Valid.hom_hereIP,Valid.hom_hereIP]
  exact (w.exact _).map _

lemma EvMap (s a) :
    IsSES (w.a.EvMap s a) (w.b.EvMap s a) := by
  unfold RawSeq.a RawSeq.b
  rw [Valid.hom_EvMap,Valid.hom_EvMap]
  exact (w.eMap s a).map _

end RawSeq
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
