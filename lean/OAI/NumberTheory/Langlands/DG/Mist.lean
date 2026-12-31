module

public import OAI.NumberTheory.Langlands.DG.PlayExtend
public import OAI.NumberTheory.Langlands.DG.CalibrationPlay
public import OAI.NumberTheory.Langlands.DG.GermReflect
public import OAI.NumberTheory.Langlands.DG.GermFamily.Stable
public import OAI.NumberTheory.Langlands.DG.StableDiag

/-!
# Uniform actions via germ isomorphisms

Use countably-complete filters. An enhanced isomorphism after
passing to the germ forces isomorphy *before* taking the germ,
even on diagrams of countable shape.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory Filter Calibration
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

structure Mist where
  I : Type
  l : Filter I
  proper : l.NeBot
  inter : CountableInterFilter l

namespace Mist

variable (m : Mist) (D : DGCat.{0})

def s : GermFamily := ⟨m.I,m.l,fun _ => D⟩

instance : (m.s D).l.NeBot := m.proper
instance : CountableInterFilter (m.s D).l := m.inter
instance [Stable D] (i) : Stable ((m.s D).C i) := inferInstanceAs (Stable D)

def mistPi : Strict D (m.s D).P := (m.s D).diagPi D
def mist : Strict D (m.s D).cat := (m.s D).q.comp (m.mistPi D)
def melt : Enh D (m.s D).cat := (m.mist D).enh

variable {D}

lemma returns {x y : D.Obj} (e : (m.mist D).obj x ≅ (m.mist D).obj y) :
    Nonempty (x ≅ y) := (m.s D).from_diagonal e

def Like (F G : Enh D D) : Prop :=
  Nonempty ((m.melt D).comp F ≅ (m.melt D).comp G)

lemma same {F G : Enh D D} (h : m.Like F G) (x) : Nonempty (F.ob x ≅ G.ob x) := by
  obtain ⟨e⟩ := h
  exact m.returns ((vert _ (x : D.bar.Obj)).h.mapIso e)

lemma same_diag {F G : Enh D D} (h : m.Like F G) {K : Shape}
    (mild : K.Little) (x : Diag K D) :
    Nonempty (F.comp x ≅ G.comp x) := by
  obtain ⟨e⟩ := h
  apply (m.s D).from_diagonal_post mild
  rw [← Strict.enh_comp, ← Strict.enh_comp, ← DGCat.Obj.comp_assoc, ← DGCat.Obj.comp_assoc]
  exact ⟨(x.pre _).h.mapIso e⟩

section
variable [Stable D] {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]

def Cloudy (f : A → Enh D D) : Prop :=
  ∀ a b, len A a = len A b → m.Like (f a) (f b)

lemma regular (p : Performance D A) (h : m.Cloudy p.actor) : Regular p.action :=
  ⟨⟨p.actionShift⟩, fun X a b e => (m.same (h a b e) X).map acIso⟩

lemma regular_play (p : Play D A) (h : m.Cloudy p.obj) : Regular p.action :=
  ⟨⟨p.actionShift⟩, fun X a b e => (m.same (h a b e) X).map acIso⟩

lemma regular_post (p : Play D A) (h : m.Cloudy p.obj) {K : Shape} (mild : K.Little) :
    Regular (p.post K).action :=
  ⟨⟨(p.post K).actionShift⟩, fun X a b e =>
    (m.same_diag (h a b e) mild X).map acIso⟩

end

section
variable {x y z : D.Obj}

abbrev cone (x : D.Obj) : (m.s D).P.Obj := (m.mistPi D).obj x

def pack (f : m.I → (x ⟶ y)) : m.cone x ⟶ m.cone y := DGCat.piHom f

def blend (f : m.I → (x ⟶ y)) : (m.mist D).obj x ⟶ (m.mist D).obj y :=
  (m.s D).q.h.map (m.pack f)

lemma peek (f : m.I → (x ⟶ y)) (i) :
    ((m.s D).p i).h.map (m.pack f) = f i := DGCat.piEval_piHom f i

lemma blend_eq {f g : m.I → (x ⟶ y)} (h : ∀ᶠ i in m.l, f i = g i) :
    m.blend f = m.blend g :=
  (m.s D).q_h_glue (h.mono (fun i e => by erw [m.peek, m.peek, e]))

lemma pack_comp (f : m.I → (x ⟶ y)) (g : m.I → (y ⟶ z)) :
    m.pack f ≫ m.pack g = m.pack (fun i => f i ≫ g i) := by
  apply DGCat.pi_hom_ext
  intro i
  rw [Functor.map_comp, m.peek,m.peek,m.peek]
  rfl

lemma blend_comp (f : m.I → (x ⟶ y)) (g : m.I → (y ⟶ z)) :
    m.blend f ≫ m.blend g = m.blend (fun i => f i ≫ g i) := by
  unfold blend
  exact ((m.s D).q.h.map_comp (m.pack f) (m.pack g)).symm.trans
    (congrArg (m.s D).q.h.map (m.pack_comp f g))

lemma pack_const (f : x ⟶ y) :
    (m.mistPi D).h.map f = m.pack (fun _ => f) := by
  apply DGCat.pi_hom_ext
  intro i
  rw [m.peek, ← Strict.comp_h_map]
  exact Strict.id_h_map f

lemma blend_const (f : x ⟶ y) :
    (m.mist D).h.map f = m.blend (fun _ => f) := by
  exact (Strict.comp_h_map (m.mistPi D) (m.s D).q f).trans
    (congrArg (m.s D).q.h.map (m.pack_const f))

end

variable [Stable D]

abbrev fog (D : DGCat.{0}) [Stable D] := acFunctor (m.mist D).h

def strictFog {E : DGCat.{0}} [Stable E] (F : Strict D E) :
    OverAF (acFunctor F.h) :=
  ⟨.mkDiag F.enh, fun {x y} u => @Strict.enh_h_map _ _ F x y u⟩

def fogOver (D : DGCat.{0}) [Stable D] : OverAF (m.fog D) :=
  strictFog (m.mist D)

variable {x y z : D.triCat.ac}

def mix (f : m.I → Mor x y) : Mor (m.fog D x) (m.fog D y) :=
  m.blend (x := x) (y := y) f

lemma mix_eq {f g : m.I → Mor x y} (h : ∀ᶠ i in m.l, f i = g i) :
    m.mix f = m.mix g := m.blend_eq (x := x) (y := y) (f := f) (g := g) h

lemma mix_comp (f : m.I → Mor x y) (g : m.I → Mor y z) :
    m.mix f ≫ₐ m.mix g = m.mix (fun i => f i ≫ₐ g i) :=
  m.blend_comp (x := x) (y := y) (z := z) f g

lemma mix_const (f : Mor x y) : (m.fog D).map f = m.mix (fun _ => f) :=
  m.blend_const (x := x) (y := y) f

def mixIso (f : m.I → IsoA x y) : IsoA (m.fog D x) (m.fog D y) :=
  ⟨m.mix (fun i => (f i).hom), m.mix (fun i => (f i).inv),
   by rw [mix_comp]; simp only [IsoA.hom_inv]; rw [← mix_const, AF.map_aid],
   by rw [mix_comp]; simp only [IsoA.inv_hom]; rw [← mix_const, AF.map_aid]⟩

lemma mixIso_square {x' y' : D.triCat.ac} {f : m.I → IsoA x y} {g : m.I → IsoA x' y'}
    {a : Mor x x'} {b : Mor y y'}
    (e : ∀ᶠ i in m.l, a ≫ₐ (g i).hom = (f i).hom ≫ₐ b) :
    (m.fog D).map a ≫ₐ (m.mixIso g).hom = (m.mixIso f).hom ≫ₐ (m.fog D).map b := by
  simp only [mix_const, mixIso, mix_comp]
  exact m.mix_eq e

def mixAI {C : Ac} {F G : AF C D.triCat.ac} (f : ∀ x, m.I → IsoA (F x) (G x))
    (h : ∀ {x y} (a : Mor x y), ∀ᶠ i in m.l,
      F.map a ≫ₐ (f y i).hom = (f x i).hom ≫ₐ G.map a) :
    AI (F.seq (m.fog D)) (G.seq (m.fog D)) :=
  ⟨fun x => m.mixIso (f x), fun a => m.mixIso_square (h a)⟩

variable {C : Ac.{0}} (i : AF C D.triCat.ac)

def MixReturns (F : Enh D (m.s D).cat) : Prop :=
  ∀ x, ∃ y, Nonempty (F.ob (i x) ≅ (m.mist D).obj (i y))

def Wavering {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] (s : ActionA C A) : Prop :=
  ∀ a b, len A a = len A b →
  ∃ t : ∀ x, m.I → IsoA (s x a) (s x b),
  ∀ {x y} (f : Mor x y), ∀ᶠ j in m.l,
    s.map f (aid a) ≫ₐ (t y j).hom = (t x j).hom ≫ₐ s.map f (aid b)

lemma mix_returns {f : AF D.triCat.ac D.triCat.ac} (F : OverAF f) (g : AF C C)
    (l : AI (i.seq f) (g.seq i)) :
    m.MixReturns i (F.seq (m.fogOver D)).enh :=
  fun x => ⟨g x, ⟨((m.fog D).iso (l.app x)).untri⟩⟩

lemma like_of_rev {f g : AF D.triCat.ac D.triCat.ac} (F : OverAF f) (G : OverAF g)
    (r : Records i (m.MixReturns i)) (s t : AF C C)
    (l : AI (i.seq f) (s.seq i)) (k : AI (i.seq g) (t.seq i))
    (e : AI ((s.seq i).seq (m.fog D)) ((t.seq i).seq (m.fog D))) :
    m.Like F.enh G.enh := by
  have h := r.iso (m.mix_returns i F s l) (m.mix_returns i G t k)
    ((l.post (m.fog D)).trans (e.trans (k.symm.post (m.fog D))))
  rw [OverAF.seq_enh, OverAF.seq_enh, show (m.fogOver D).enh = m.melt D from rfl] at h
  exact h

variable {A : Ac.{0}} [Tensor A]

def backIso (p : Play D A) (s : ActionA C A) (b : s.ModData p.action i) (a : A) :
    AI (i.seq (acFunctor (p.obj a).h)) ((s.right a).seq i) :=
  ⟨fun x => b.move x a, fun f => by
    have e := b.natural f (aid a)
    rw [p.right_arrow] at e
    exact e⟩

lemma cloudy [Abel A] [Measured A] (p : Play D A) (s : ActionA C A)
    (d : s.ModData p.action i) (r : Records i (m.MixReturns i))
    (w : m.Wavering s) :
    m.Cloudy p.obj := by
  intro a b e
  obtain ⟨t,h⟩ := w a b e
  refine m.like_of_rev i (.basic _) (.basic _) r _ _ (backIso i p s d a) (backIso i p s d b)
    (m.mixAI (fun x j => i.iso (t x j)) ?_)
  intro x y f
  refine (h f).mono (fun j hj => ?_)
  simp only [AF.seq_map, AF.iso_hom]
  exact (i.map_seq _ _).symm.trans ((congrArg i.map hj).trans (i.map_seq _ _))

end Mist
end OAI.NumberTheory.Langlands.DG
