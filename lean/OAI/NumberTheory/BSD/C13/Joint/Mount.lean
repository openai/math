module
public import OAI.NumberTheory.BSD.C13.Joint.Geometry
public import OAI.NumberTheory.BSD.C06.LexCut.RedCriterion

/-!
# Lifting transformations on an arithmetic comb

To lift an arrow on the spine, provide its extension on each tooth.
The spine arrow has to commute with the marker operators there; no
compatibility condition on tooth extensions is needed.

Generic, bundle, and point-reduction versions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C13.Joint
open AG AC

variable {X : Case} {d : ℕ} {A : AC}

/-- An arithmetic rack mounted on a given spine. -/
structure Mount
    (H : Tooth X d → BLex (toothChart X) A) (B : Tooth X d → A.Bundle)
    (e : ∀ a, (H a).eval 0 ≅ᵦ B a) (act : ∀ a b, MarkVal → (B a ⟶ᵦ B b)) where
  F : BLex (combChart X d) A
  r : Rack F.gen (fun a => (H a).gen)
  sound : r.Sound F H
  sq (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (e a).fiber.hom (e b).fiber.hom ((r.bar a b hs).eval 0) (act a b s).fiber


namespace Rack.Sound

section

variable [A.Tensor] (P : A.Point)

theorem point_sq {U V U' V' : A.Bundle} {e : U ≅ᵦ U'} {d : V ≅ᵦ V'}
    {f : U ⟶ᵦ V} {g : U' ⟶ᵦ V'}
    (h : d.hom ∘ᵦ f = g ∘ᵦ e.hom) :
    Sq (P.mapIso e).hom (P.mapIso d).hom (P.map f) (P.map g) := by
  constructor
  simp only [Point.mapIso_hom, ← Point.map_comp, h]

variable [LexRedAPI]
variable {E : RankCircuits.EC.Geo} {J : Scope}
variable {F G : BLex (widthChart E J) A}

theorem act_sq {U V} (hu : F.Good U) (hv : F.Good V) (s) :
    Sq (F.compareIso P hu).hom (F.compareIso P hv).hom
      (P.map (F.act U V s)) ((F.red P).act U V s) :=
  ⟨F.compareIso_act P hu hv s⟩

theorem hom_sq {U} (h : F.Good U) (k : G.Good U) (f : F.Hom G) :
    Sq (F.compareIso P h).hom (G.compareIso P k).hom
      (P.map (f.eval U)) ((f.red P).eval U) :=
  ⟨(f.red_compareIso P h k).symm⟩

end

variable {F : BLex (combChart X d) A} {H : Tooth X d → BLex (toothChart X) A}
variable {r : Rack F.gen (fun a => (H a).gen)}
variable (h : r.Sound F H)

include h

theorem good_tooth (a) {T} (hT : GoodWidthIn {lam X} T) : (H a).Good T :=
  (h.exact a).good hT

variable [A.Tensor] [LexRedAPI] (P : A.Point)
variable [stage.GradeAPI] [stage.SetupAPI]

/-- Rack on reduction. -/
def red : Rack (F.red P) (fun a => (H a).red P) where
  iso {a _ _} p :=
    ((F.compareIso P (h.good p.positive)).symm.trans (P.mapIso (h.iso p))).trans
      ((H a).compareIso P (h.good_tooth a p.ok))
  bar a b _ hs := (h.bar a b hs).red P
  tooth {a _ _ _ _} p q _ hs :=
    ((act_sq P (h.good p.positive) (h.good q.positive) _).vinv.vert
      (point_sq P (h.tooth p q hs))).vert
        (act_sq P (h.good_tooth a p.ok) (h.good_tooth a q.ok) _)
  across {a b _ _ _} p q _ hs :=
    ((act_sq P (h.good p.positive) (h.good q.positive) _).vinv.vert
      (point_sq P (h.across p q hs))).vert
        (hom_sq P (h.good_tooth a p.ok) (h.good_tooth b q.ok) (h.bar a b hs))

end Rack.Sound

namespace Mount

variable {H K : Tooth X d → BLex (toothChart X) A}
variable {B C : Tooth X d → A.Bundle}
variable {e : ∀ a, (H a).eval 0 ≅ᵦ B a} {e' : ∀ a, (K a).eval 0 ≅ᵦ C a}
variable {act : ∀ a b, MarkVal → (B a ⟶ᵦ B b)}
variable {act' : ∀ a b, MarkVal → (C a ⟶ᵦ C b)}
variable (m : Mount H B e act) (n : Mount K C e' act')

def diag (a : Tooth X d) : m.F.eval (vWidth X a.val 0) ≅ᵦ B a :=
  (m.sound.iso a.base).trans (e a)

theorem spine (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    (m.diag b).hom ∘ᵦ m.F.act _ _ s = act a b s ∘ᵦ (m.diag a).hom :=
  Bundle.Hom.ext_fiber ((m.r.across a.base b.base hs).vert (m.sq a b hs)).w

section

variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [MarkAPI] [LexCogenAPI]
variable (hl : (toothChart X).X.HasLines)

section

variable (f : ∀ a, (B a).fiber ⟶ₒ (C a).fiber)
variable (nat : ∀ (a b : Tooth X d) {s}, s ∈ marks X.E (b.wt - a.wt) →
  Sq (f a) (f b) (act a b s).fiber (act' a b s).fiber)
variable (tooth : ∀ a, ∃ t : (H a).gen.Hom (K a).gen,
  Sq (e a).fiber.hom (e' a).fiber.hom (t.eval 0) (f a))

include hl nat tooth

private theorem generic :
    ∃ g : m.F.gen.Hom n.F.gen,
      (∀ a, Sq (m.diag a).fiber.hom (n.diag a).fiber.hom
        (g.eval (vWidth X a.val 0)) (f a)) ∧
      ((∀ a, (B a).Integral (C a) (f a)) → m.F.Integral n.F g) := by
  choose t ht using tooth
  obtain ⟨g,hg⟩ := m.r.lift n.r hl (fun a => (m.sound.exact a).gen) t
    (fun a b _ hs => Rack.cube (ht a) (ht b) (m.sq a b hs) (n.sq a b hs) (nat a b hs))
  exact ⟨g, fun a => (hg a.base).vert (ht a),
    fun k => m.sound.integral n.sound hl hg
      (fun a => Rack.integral_sq (e a) (e' a) (ht a) (k a))⟩

theorem lift_gen :
    ∃ g : m.F.gen.Hom n.F.gen,
      ∀ a, Sq (m.diag a).fiber.hom (n.diag a).fiber.hom
        (g.eval (vWidth X a.val 0)) (f a) := by
  obtain ⟨g,hg,_⟩ := m.generic n hl f nat tooth
  exact ⟨g,hg⟩

end

include hl in
theorem lift (f : ∀ a, B a ⟶ᵦ C a)
    (nat : ∀ (a b : Tooth X d) {s}, s ∈ marks X.E (b.wt - a.wt) →
      f b ∘ᵦ act a b s = act' a b s ∘ᵦ f a)
    (tooth : ∀ a, ∃ t : (H a).gen.Hom (K a).gen,
      Sq (e a).fiber.hom (e' a).fiber.hom (t.eval 0) (f a).fiber) :
    ∃ g : m.F.Hom n.F,
      ∀ a, (n.diag a).hom ∘ᵦ g.eval _ = f a ∘ᵦ (m.diag a).hom := by
  obtain ⟨g,hg,i⟩ := m.generic n hl (fun a => (f a).fiber)
    (fun a b _ hs => ⟨congrArg Bundle.Hom.fiber (nat a b hs)⟩) tooth
  exact ⟨(i (fun a => (f a).integral)).lift, fun a => Bundle.Hom.ext_fiber (hg a).w⟩

end

variable [A.Tensor] [LexRedAPI] (P : A.Point)

def redTooth (a) : P.obj (B a) ≅ₒ ((H a).red P).eval 0 :=
  (P.mapIso (e a)).symm.trans ((H a).compareIso P (m.sound.good_tooth a .zero))

variable [stage.GradeAPI] [stage.SetupAPI]

theorem red_sq (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (m.redTooth P a).hom (m.redTooth P b).hom
      (P.map (act a b s)) (((m.sound.red P).bar a b hs).eval 0) := by
  have h : (e b).hom ∘ᵦ (m.sound.bar a b hs).eval 0 = act a b s ∘ᵦ (e a).hom :=
    Bundle.Hom.ext_fiber (m.sq a b hs).w
  exact (Rack.Sound.point_sq P h).vinv.vert
    (Rack.Sound.hom_sq P (m.sound.good_tooth a .zero) (m.sound.good_tooth b .zero)
      (m.sound.bar a b hs))

omit [LexRedAPI] [stage.GradeAPI] [stage.SetupAPI] in
private theorem cancel_iso {D : Stage} {W U V U' V' : D.Obj}
    (f : U ≅ₒ U') (g : V ≅ₒ V') (p : U ≅ₒ V) (q : V ≅ₒ W) :
    (p.trans q).symm.trans f =
      (q.symm.trans g).trans ((f.symm.trans p).trans g).symm := by
  rw [Obj.Iso.symm_trans, Obj.Iso.symm_trans, Obj.Iso.symm_trans]
  ext x
  simp

theorem compare_diag (a : Tooth X d) :
    m.F.compareEval P _ ∘ₒ P.map (m.diag a).symm.hom =
      ((m.sound.red P).iso a.base).symm.hom ∘ₒ (m.redTooth P a).hom := by
  have h :
      (P.mapIso (m.diag a).symm).trans (m.F.compareIso P (m.sound.good a.base.positive)) =
        (m.redTooth P a).trans ((m.sound.red P).iso a.base).symm := by
    rw [diag, P.mapIso_symm, P.mapIso_trans]
    exact cancel_iso _ ((H a).compareIso P (m.sound.good_tooth a .zero)) _ _
  exact congrArg Obj.Iso.hom h

theorem lift_red [EncodeAPI] [MarkAPI] [LexCogenAPI]
    (hl : (toothChart X).X.HasLines)
    (f : ∀ a, P.obj (B a) ⟶ₒ P.obj (C a))
    (nat : ∀ (a b : Tooth X d) {s}, s ∈ marks X.E (b.wt - a.wt) →
      Sq (f a) (f b) (P.map (act a b s)) (P.map (act' a b s)))
    (tooth : ∀ a, ∃ t : ((H a).red P).Hom ((K a).red P),
      Sq (m.redTooth P a).hom (n.redTooth P a).hom (f a) (t.eval 0)) :
    ∃ g : (m.F.red P).Hom (n.F.red P),
      ∀ a, Sq (m.F.compareEval P _ ∘ₒ P.map (m.diag a).symm.hom)
        (n.F.compareEval P _ ∘ₒ P.map (n.diag a).symm.hom) (f a)
        (g.eval (vWidth X a.val 0)) := by
  choose t ht using tooth
  obtain ⟨g,hg⟩ := (m.sound.red P).lift (n.sound.red P) hl
    (fun a => (m.sound.exact a).red P) t
    (fun a b _ hs => Rack.cube (ht a).vinv (ht b).vinv
      (m.red_sq P a b hs).vinv (n.red_sq P a b hs).vinv (nat a b hs))
  refine ⟨g, fun a => ?_⟩
  rw [m.compare_diag, n.compare_diag]
  exact (ht a).vert (hg a.base).vinv

end Mount
end OAI.NumberTheory.BSD.C13.Joint
