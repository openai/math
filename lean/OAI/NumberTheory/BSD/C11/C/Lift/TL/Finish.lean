module

public import OAI.NumberTheory.BSD.C11.C.Lift.Interface
public import OAI.NumberTheory.BSD.AG.Rel.Serre
import OAI.NumberTheory.BSD.C11.C.Lift.TL.Inherit
import OAI.NumberTheory.BSD.AG.Pos.Setup
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel

/-!
# Transverse lifting: final degree argument

We get the valid lift by the admissibility and basis-localization
machinery. Here we check transversality of the result.

First check at the seed line itself: over the origin section squared
we have the degree-2 pencil generating the line, and its two ratios are
integral, so the inverse of that denominator is integral. Thus degree
does not grow.

To move to any line, use that "growth of degree" is nonnegative
(on all bundles, because denominator always evaluates as an iso,
and as an actual arrow it's integral), additive on SES, so by a
general principle with `HasLines`, proportional to rank.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C11.TL

open ShaFiniteness Stage Obj AG AuxGeom
open scoped AuxFast
set_option autoImplicit false

variable {G : Stage} [G.Full] {P : Palette G}

section Degree

variable {S : LexChart} {F : LexMod S G}
    {R : P.Domain} {D : Chart R.palette} {A : F.Rep R}
    (ha : A.Valid D)
    {H : Line S.X} {d : Val S.X} (hd : F.RegularUnit H d)
include ha hd

local notation "deg" U:max => Degree.d (D.d (Palette.Window.expr (A.on U))) ⊤

lemma eq_at_seed (p : H.Pencil) (U : VB S.X)
    (h : ∀ s, H.Section s →
      D.Integral (A.on U).expr (A.on U).expr (F.ratio s d U)) :
    deg (U.twist H) = deg U := by
  have surj : ((p.hs.act U).coprod (p.ht.act U)).Surj := by
    intro x y
    rcases p.gen x.x with hu | hu
    · obtain ⟨v,hv⟩ := (p.hs.act_bijective U hu).surjective y
      exact ⟨(VB.inl U U).fiber x v,by simpa using hv⟩
    · obtain ⟨v,hv⟩ := (p.ht.act_bijective U hu).surjective y
      exact ⟨(VB.inr U U).fiber x v,by simpa using hv⟩
  refine le_antisymm ?_ (hd.twist_le ha U)
  apply Chart.Integral.top_le (e := (hd.actIso U).symm)
  apply (ha.strictEpi_hom surj).integral_comp.mp
  simp only [VB.Hom.coprod,F.hom_add,F.hom_comp,Hom.comp_add, ← Hom.assoc]
  rw [← hd.ratio_def p.hs, ← hd.ratio_def p.ht]
  exact ((h p.s p.hs).comp (ha.integral_hom _)).add
    ((h p.t p.ht).comp (ha.integral_hom _))

lemma eq_all (hl : S.X.HasLines) (p : H.Pencil) (M : Line S.X)
    (h : ∀ s, H.Section s →
      D.Integral (A.sec M).expr (A.sec M).expr (F.ratio s d M.vb))
    (L : Line S.X) :
    deg (L + H).vb = deg L.vb := by
  have growth := VB.growth_rank_of_ses (v := fun V => deg (V.twist H) - deg V) hl
    (fun V => sub_nonneg.mpr (hd.twist_le ha V))
    (fun he => by rw [ha.d_ses (he.twist H),ha.d_ses he]; abel)
  rw [← VB.line_twist, ← sub_eq_zero, growth, Line.rank_vb,
    ← Line.rank_vb M, ← growth, eq_at_seed ha hd p M.vb h, sub_self]

lemma eq_from_two (hl : S.X.HasLines) (p : ((2:ℕ) • H).Pencil) (M : Line S.X)
    (h : ∀ s, ((2:ℕ) • H).Section s →
      D.Integral (A.sec M).expr (A.sec M).expr (F.ratio s (d ^ 2) M.vb))
    (L : Line S.X) :
    deg (L + H).vb = deg L.vb := by
  have e := eq_all ha (hd.pow 2) hl p M h L
  rw [two_smul,← add_assoc] at e
  exact le_antisymm ((hd.sec_le ha _).trans_eq e) (hd.sec_le ha L)

end Degree

variable [Serre] {ι : Type} [Fintype ι] [Nonempty ι]

def pencil {X : Shape} (f : Map X M) : Line.Pencil ((2:ℕ) • θ f) :=
  (Line.nsmul_pull _ f.raw 2) ▸ (Curve.pencil _).pull f.raw

lemma lift (D : QChart (ι × Fin 2) P) (F : LexMod (powChart (ι × Fin 2)) G)
    (L) (w : D.Win (F.sec L)) (h : LiftsAt D.win F L w) :
    ∃ A : F.Rep D.domain, TransverseRep D.win A ∧ A.sec L = w := by
  obtain ⟨A,ha,rfl⟩ := lift_valid D (hasLines _) L (fun b => loc h.regularUnit b)
    w (fun b => seed b L D w h)
  exact ⟨A, ⟨ha, h.regularUnit, fun i v hv z hz =>
    eq_from_two (ha z) (h.regularUnit i v hv) (hasLines _) (pencil _) L
      (fun _ hs => h.ratio i v hv 2 hs z hz)⟩, rfl⟩

public theorem finish : TransverseLift where
  lift := lift
  cuts := cuts

end OAI.NumberTheory.BSD.C11.TL
