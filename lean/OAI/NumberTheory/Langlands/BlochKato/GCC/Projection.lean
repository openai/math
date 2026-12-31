module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Window.Forms

/-! # Algebraic projections -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


namespace Window
open LAG

structure Project (w v : Window ι) where
  send : w.Room →* v.Room
  regular : Regular ℂ send
  orbit : ∀ σ, send (w.orbit σ) = v.orbit σ

variable {u v w : Window ι}

def Project.id (w : Window ι) : Project w w :=
  ⟨.id _,regular_id,fun _ => rfl⟩

def Project.comp (g : Project v u) (f : Project w v) : Project w u :=
  ⟨g.send.comp f.send,g.regular.comp f.regular,
   fun σ => (congrArg g.send (f.orbit σ)).trans (g.orbit σ)⟩

namespace Project

lemma uniq (f g : Project w v) {x : w.Room} (hx : x ∈ w.monodromy) :
    f.send x = g.send x :=
  f.regular.eqOn_zClosure g.regular
    (by rintro _ ⟨σ,rfl⟩; rw [f.orbit,g.orbit]) hx

lemma onto (f : Project w v) : w.monodromy.map f.send = v.monodromy :=
  Window.onto f.send f.regular f.orbit

def cut (w : Window ι) {I : Type} [Finite I] (idx : I → w.I) :
    Project w (w.pull idx) where
  send := MonoidHom.pi fun i => Pi.evalMonoidHom _ (idx i)
  regular := by
    apply regular_pi_iff.mpr
    exact fun i => regular_apply (idx i)
  orbit _ := rfl

abbrev atSlot (w : Window ι) (i : w.I) : Project w (single (w.x i)) :=
  cut w (fun _ => i)

abbrev left : Project (w.sum v) w := cut (w.sum v) Sum.inl

abbrev right : Project (w.sum v) v := cut (w.sum v) Sum.inr


def collect (f : ∀ i, Project w (single (v.x i))) : Project w v where
  send := MonoidHom.pi fun i => (Pi.evalMonoidHom _ ()).comp (f i).send
  regular := regular_pi_iff.mpr fun i => (regular_apply ()).comp (f i).regular
  orbit σ := funext fun i => congrFun ((f i).orbit σ) ()

def iso {s t : Slot ι ℚ} (e : s.1.Equiv t.1) : Project (single s) (single t) :=
  let c := e.toLinearEquiv.conjAlgEquiv ℂ
  { send := MonoidHom.pi fun _ => (Units.map c.toAlgHom.toMonoidHom).comp (Pi.evalMonoidHom _ ())
    regular := by
      apply regular_pi_iff.mpr
      intro _
      apply regular_units_iff.mpr
      have r : Regular ℂ (fun x : (single s).Room => x ()) := regular_apply ()
      exact ⟨r.units_val.linear c.toLinearMap,
        r.inv.units_val.linear c.toLinearMap⟩
    orbit := fun σ => funext fun _ => Units.ext (LinearMap.ext fun x => by
      change e (s.1.ρ σ (e.symm x)) = t.1.ρ σ x
      rw [e.comm,e.apply_symm_apply]) }

lemma of_iso (w v : Window ι) (h : ∀ j, ∃ i, (w.x i).1.Iso (v.x j).1) :
    Nonempty (Project w v) := by
  choose i e using h
  exact ⟨collect fun j => (iso (e j).some).comp (atSlot w (i j))⟩

end Project
end Window

open LAG
variable [CompactAPI]

namespace Folio

variable (P : Folio ι .weighted) {w v : Window ι} (a : w.Good)

lemma cut {I : Type} [Finite I] (idx : I → w.I) (hi : Function.Injective idx)
    (b : (w.pull idx).Good) :
    (P.H w a).map (Project.cut w idx).send = P.H _ b := by
  let f := Project.cut w idx
  have k := (P.form w a).map f.send f.regular f.onto
  refine (k.eq_of_ge (P.form _ b).1 ?_).symm
  rintro _ ⟨g,hg,rfl⟩
  exact P.restrict w a idx hi b g hg

lemma map (f : Project w v) (b : v.Good) :
    (P.H w a).map f.send = P.H v b := by
  have l : (P.H _ (a.left v)).map Project.left.send = P.H w a :=
    P.cut (a.left v) _ Sum.inl_injective a
  have r : (P.H _ (a.left v)).map Project.right.send = P.H v b :=
    P.cut (a.left v) _ Sum.inr_injective b
  rw [← l, ← r, Subgroup.map_map]
  change (P.H _ (a.left v)).map (f.comp Project.left).send = _
  apply SetLike.coe_injective
  apply Set.EqOn.image_eq
  exact fun _ hx => Project.uniq _ _ ((P.form ..).le_mono hx)

end Folio

namespace Display

variable [GeoAPI] {G : Type} [Group G] [TopologicalSpace G] {D : Display ι G}

lemma Framed.all (h : D.Framed .weighted) (w : Window ι) :
    w.MaxForm .weighted (D.pack w).range := by
  obtain ⟨v,hv⟩ := nonempty_good (ι := ι)
  let f : Project (w.sum v) w := Project.left
  have m := (h _ (hv.right w)).map f.send f.regular f.onto
  have e : (D.pack (w.sum v)).range.map f.send = (D.pack w).range := by
    ext; constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩; exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩; exact ⟨_,⟨g,rfl⟩,rfl⟩
  rwa [e] at m

lemma Framed.closure (h : D.Framed .weighted) (w : Window ι) :
    zClosure ℂ (Set.range (D.pack w)) = zClosure ℂ (Set.range w.orbit) :=
  (h.all w).closure

end Display
