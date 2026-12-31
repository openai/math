module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Opening
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Has

/-! Windowwise delineation by accessible cuts and fixed whispers. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

variable [HaveCompactRead] {Y : B.R.N}

open Cyc

/-- In the ticket at relative width `r`, cut `x` is the pullback of `a ∨ h`. -/
@[expose] def Line (r : ℝ) (x : (Choir d).pred X)
    (g : Mor X Y) (a h : (Choir d).pred Y) : Prop :=
  let m := row d (r*d.P)
  m.sp (floor d x) = m.pre g (m.sp (floor d a) ⊔ m.sp (floor d h))

/-- Windowwise crossing and access criterion. -/
@[expose] def Deck (w : Gig d F) (c : ℝ) (x y : (Choir d).pred X) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ s : ℝ, 0 ≤ s →
    ∃ (Y : B.R.N) (g : Mor X Y) (a b h : (Choir d).pred Y), Fixed h ∧ w.check.Has b ∧
      Line r x g a h ∧ Line s y g b h ∧ w.check.Crosses c a b

namespace Setlist

variable (b : w.Setlist) {c : ℝ} {x y : (Choir d).pred X} (D : w.Deck c x y)
    {f : Film d.p (Choir d) F}

include b

private lemma outline (hf : w.check.Shows f) {z t} (hz : Good z) (ht : 0 ≤ t)
    {g : Mor X Y} {a h : (Choir d).pred Y} (e : Line (t/v z) x g a h) :
    f.cut z t x = ((win t).map (F.map g)).pull (f.cut z t a ⊔ f.cut z t h) := by
  rw [← div_mul_cancel₀ t hz.vpos.ne']
  exact b.trial_eq hf hz (div_nonneg ht hz.vpos.le)
    (t := .cut x) (u := .pre g (.sup (.cut a) (.cut h))) e

include D

lemma deck_has : w.check.Has y := by
  refine Soundcheck.has b.valid fun r p => ?_
  obtain ⟨Y,g,-,a,h,k,⟨_,ha⟩,-,e,-⟩ := D r p r p
  have m := ((ha.mimes p).sup ((b.const k).mimes p) b.valid p).pre b.valid p g
  exact ⟨_,fun i => (m.sample i).trans (b.sample_eq
    (r := r) (t := .pre g (.sup (.cut a) (.cut h))) (u := .cut y) (Eq.symm e) i), m.mood⟩

lemma deck_cross : w.check.Crosses c x y := by
  intro f hf z z' hz hz' q t con ht h
  obtain ⟨Y,g,u,v,k,a,-,i,j,l⟩ := D _ (div_nonneg ht.le hz.vpos.le) _ (div_nonneg ht.le hz'.vpos.le)
  rw [b.outline hf hz ht.le i,b.outline hf hz' ht.le j,b.const_cut hf a hz hz']
  exact Mor.pull_mono _ (sup_le_sup_right (l hf hz hz' con ht h) _)

end Setlist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
