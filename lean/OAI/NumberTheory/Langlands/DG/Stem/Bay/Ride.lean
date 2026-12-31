module
import OAI.NumberTheory.Langlands.DG.DiagZero
public import OAI.NumberTheory.Langlands.DG.StableDiag

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Pays

/-!
# Paid buses on a shape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem.Bay

open CategoryTheory DGCat Filter


open Topology CategoryTheory.Limits

variable {I : Type} {U : UFrame I}
variable [RoofLaw] [BUP.Law] [U.CI]

section

variable {A B C D : DGCat.{0}}

omit [RoofLaw] [BUP.Law] in
lemma square_h {f : Enh A B} {g : Enh C D} {u : Enh A C} {v : Enh B D}
    (e : Nonempty (v.comp f ≅ g.comp u)) :
    Nonempty (f.h ⋙ v.h ≅ u.h ⋙ g.h) := by
  rw [← Obj.comp_h, ← Obj.comp_h]
  exact ⟨underlyingIso e.some⟩

end

variable (b c : Bay U) (K : Shape)

structure Ride where
  ground : Enh b.germ (K ⤇ c.germ)
  pays (k : K.Obj) : Pays b c (fun X => (ground.ob X).ob k)
  high : Enh b.sky (K ⤇ c.sky)
  low : Enh b.sea (K ⤇ c.sea)
  lift : Nonempty ((c.sail.post K).comp ground ≅ high.comp b.sail)
  rise : Nonempty ((c.arch.post K).comp low ≅ high.comp b.arch)

variable {b c K}

namespace Ride

variable (r : Ride b c K)

/-- Ground-level map to an unrestricted sky. -/
abbrev glass :=
  r.ground.h ⋙ (c.sail.post K).h

lemma costs {X V} (t : b.Tickets X V) :
    Nonempty (r.glass.obj X ≅ ((r.low.h ⋙ (c.arch.post K).h).obj V)) :=
  ⟨(square_h r.lift).some.app X ≪≫
    r.high.h.mapIso t.some ≪≫ ((square_h r.rise).some.app V).symm⟩

lemma points (k : K.Obj) :
    Costs b c (fun X => (r.ground.ob X).ob k) (fun V => (r.low.ob V).ob k) :=
  fun t => ⟨(vert c.sky k).h.mapIso (r.costs t).some⟩

abbrev stop (k : K.Obj) := (vert c.sea k).enh.comp r.low

end Ride

lemma ride [RangeLaw.{0}] (f : Enh b.germ (K ⤇ c.germ))
    (p : ∀ k, Pays b c (fun X => (f.ob X).ob k)) :
    ∃ r : Ride b c K, r.ground = f := by
  obtain ⟨g,⟨e⟩⟩ := b.verdier.desc ((c.sail.post K).comp f) (fun X h =>
    Diag.isZero_of_ob (fun k => c.verdier.isZero_iff.mpr ((p k).gone h)))
  have one (X : b.standard.pre.Obj) :
      (c.arch.post K).h.essImage ((g.comp b.arch).ob (b.standard.ob X)) := by
    obtain ⟨Y,⟨j⟩⟩ := enters c.arch ((c.sail.post K).ob (f.ob X.val)) (fun k => by
      obtain ⟨V,t⟩ := ticket_exists ((p k).bulk X.2)
      exact ⟨V,⟨t.some.symm⟩⟩)
    exact ⟨Y, ⟨j ≪≫ (underlyingIso e).symm.app X.val ≪≫
      g.h.mapIso (b.ticketsRep X).some⟩⟩
  have ff := post_ff c.arch K
  have := ff.full
  have := ff.faithful
  obtain ⟨h,j⟩ := enters (c.arch.post K) (g.comp b.arch) (fun V => by
    obtain ⟨X,⟨i⟩⟩ := b.matchNow.valid.exists_rep V
    obtain ⟨Y,⟨j⟩⟩ := one X
    exact ⟨_,⟨j ≪≫ (g.comp b.arch).h.mapIso i⟩⟩)
  exact ⟨⟨f,p,g,h,⟨e.symm⟩,j⟩,rfl⟩

end OAI.NumberTheory.Langlands.DG.Stem.Bay
