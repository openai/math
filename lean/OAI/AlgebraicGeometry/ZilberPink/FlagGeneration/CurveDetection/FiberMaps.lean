module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization

/-!
# Maps of families of punctured lines
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain.Strip
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped Polynomial

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
  {P Q : Plain E ι} {S : Hall} (B : Strip P)

theorem ext_pt {s t : B.total.H.Pt} (h : B.base.pt s = B.base.pt t) (hz : s B.z = t B.z) : s = t := by
  refine B.total.injective_coord (funext ?_)
  rintro (_|i)
  · exact hz
  · have := congrArg P.coord h
    rw [base_coord,base_coord] at this
    exact congrFun this i

theorem make_unique (s : B.total.H.Pt) :
    B.make (B.base.pt s) (s B.z) (B.good_coord s) = s :=
  B.ext_pt (B.make_base ..) (B.make_z ..)

theorem ext_hom {f g : Hom S B.total.H} (h : B.base.comp f = B.base.comp g)
    (hz : f.ψ B.z = g.ψ B.z) :
    f = g := by
  refine B.total.ext_hom S ?_
  rintro (_|i)
  · exact hz
  · rw [← base_X]
    exact congrArg (fun u => u.ψ (P.X i)) h

theorem ringMap_map (f : Hom S B.total.H) (g : Hom S P.H) (h : B.base.comp f = g)
    (p : Polynomial P.A) :
    f.ψ (B.ringMap p) = p.eval₂ g.ψ (f.ψ B.z) := by
  subst g
  exact Polynomial.hom_eval₂ ..

def Defined (g : Hom S P.H) (z : S.A) : Prop :=
  IsUnit (B.poly.eval₂ g.ψ z)

theorem defined_iff (g : Hom S P.H) (z : S.A) :
    B.Defined g z ↔ ∀ s : S.Pt, B.Good (g.pt s) (s z) := by
  rw [Defined, unit_hall]
  apply forall_congr'
  intro s
  change s.toRingHom _ ≠ 0 ↔ _
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map]
  exact .rfl

def liftHom (g : Hom S P.H) (z : S.A) (h : B.Defined g z) : Hom S B.total.H :=
  B.total.liftHom S g.le (splice (g.ψ ∘ P.X) z) (by
    refine (B.total.defined_iff ..).mpr (fun s => ?_)
    rw [B.total_good]
    exact ⟨g.pt s,rfl,(B.defined_iff ..).mp h s⟩)

theorem liftHom_z (g : Hom S P.H) (z : S.A) (h) : (B.liftHom g z h).ψ B.z = z := by
  unfold liftHom Strip.z
  rw [liftHom_X]
  rfl

theorem base_liftHom (g : Hom S P.H) (z : S.A) (h) : B.base.comp (B.liftHom g z h) = g := by
  refine P.ext_hom S (fun i => ?_)
  rw [Hom.comp_ψ, RingHom.comp_apply, base_X]
  unfold liftHom
  rw [liftHom_X]
  rfl

theorem liftHom_ringMap (g : Hom S P.H) (z : S.A) (h) (p : Polynomial P.A) :
    (B.liftHom g z h).ψ (B.ringMap p) = p.eval₂ g.ψ z := by
  rw [B.ringMap_map _ _ (B.base_liftHom ..), liftHom_z]

section
variable {K : IntermediateField ℚ ℂ} {κ : Type} [FiniteDimensional ℚ K] [Finite κ]
  {R : Plain K κ} (C : Strip R)

structure Over (g : Hom R.H P.H) (f : Hom C.total.H B.total.H) : Prop where
  base : B.base.comp f = g.comp C.base
  z : f.ψ B.z = C.z

variable {B C} {g : Hom R.H P.H} {f : Hom C.total.H B.total.H} (h : B.Over C g f)

include h

theorem Over.base_ψ (a) :
    f.ψ (B.base.ψ a) = C.base.ψ (g.ψ a) :=
  congrArg (fun u => u.ψ a) h.base

theorem Over.base_pt (s) : B.base.pt (f.pt s) = g.pt (C.base.pt s) :=
  congrArg (fun u => u.pt s) h.base

theorem Over.z_pt (s) : f.pt s B.z = s C.z :=
  congrArg s h.z

theorem Over.ringMap (p : Polynomial P.A) :
    f.ψ (B.ringMap p) = C.ringMap (p.map g.ψ) := by
  rw [B.ringMap_map _ _ h.base, h.z]
  exact (Polynomial.eval₂_map ..).symm

theorem Over.unique {f' : Hom C.total.H B.total.H} (h' : B.Over C g f') : f = f' :=
  B.ext_hom (h.base.trans h'.base.symm) (h.z.trans h'.z.symm)

theorem Over.good (s : R.H.Pt) (z : ℂ) (h0 : C.Good s z) : B.Good (g.pt s) z := by
  have := B.good_coord (f.pt (C.make s z h0))
  rw [h.base_pt,h.z_pt,make_base,make_z] at this
  exact this

theorem Over.pt_make (s : R.H.Pt) (z : ℂ) (h0 : C.Good s z) :
    f.pt (C.make s z h0) = B.make (g.pt s) z (h.good s z h0) := by
  apply B.ext_pt
  · rw [h.base_pt,make_base,make_base]
  · rw [h.z_pt,make_z,make_z]

omit h
variable (B C g)

lemma exists_over (hq : ∀ s z, C.Good s z → B.Good (g.pt s) z) :
    ∃ f, B.Over C g f := by
  have e : B.Defined (g.comp C.base) C.z :=
    (B.defined_iff ..).mpr (fun s => hq _ _ (C.good_coord s))
  exact ⟨_,B.base_liftHom _ _ e, B.liftHom_z ..⟩

end

lemma shrinks_over (C : Strip Q) (a : Q.Shrinks P) (h : C.total.Shrinks B.total) :
    B.Over C a.incl h.incl where
  base := by
    refine P.ext_hom _ (fun i => ?_)
    change h.incl.ψ (B.base.ψ _) = C.base.ψ (a.incl.ψ _)
    rw [base_X,h.incl_X,a.incl_X,base_X]
  z := h.incl_X _

lemma shrink_over (a : Q.Shrinks P) :
    B.Over (B.shrink a) a.incl (B.shrink_total a).incl :=
  B.shrinks_over ..
