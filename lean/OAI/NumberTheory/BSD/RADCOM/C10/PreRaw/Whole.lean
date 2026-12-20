module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Engine
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.LetterObj
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Chart
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Ten

/-!
# Whole horizontal configurations, shifted

Functoriality on slots and on coefficients.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]
namespace Engine
variable [Pack.Theory.{1}] [Coh.ChartTheory]
variable {C C' J A : Type} [Fintype C] [Fintype C'] [Fintype J] [Fintype A]
variable (E : Engine)
open Cfg

theorem form (y : E.Φ.Link) (c : C → E.Mode) (t) :
    E.D.Form (E.whole y c t) (E.S.host C y) := by
  have h := E.seated.valid.letterForm c (E.ext y)
  rw [E.external.base] at h
  exact ⟨h.bundle.shift _ _, (Coh.Place.eta_shift ..).trans h.eta⟩

theorem packs_tgt (y : E.Φ.Link) {c : C → E.Mode} (hc : ∀ i, (c i).IsH) (t) :
    (E.packs y c t).tgt = E.whole y c t := by
  rw [packs, Pack.tgt_shift, E.r.letterPack_tgt hc]; rfl

theorem packs_base (y : E.Φ.Link) (c : C → E.Mode) (t) :
    (E.packs y c t).base = E.S.host C y := by
  rw [packs, Pack.base_shift, E.seated.valid.letterPack_base, E.external.base]

theorem packs_nl (C : Type) [Fintype C] (y) : (E.packs y (0 : C → E.Mode) 0).NL := by
  rw [packs, Pack.shift_zero]
  exact (E.seated.valid.wordPack_blank C).mul (E.external.nl y)

theorem rename (e : C ≃ J) (y : E.Φ.Link) (c : J → E.Mode) (t) :
    E.D.chart.Isom (E.whole y c t) (E.whole y (c ∘ e) t)
      (E.S.M.rename e y.tgt) := by
  have h := E.seated.valid.letterRename c e (E.ext y)
  rw [E.external.base] at h
  exact (E.D.chart_isom).mpr (h.shift _ _)

theorem packs_rename (e : C ≃ J) (y : E.Φ.Link) (c : J → E.Mode) (t) :
    (E.packs y c t).Isom (E.packs y (c ∘ e) t) (E.S.M.rename e y.tgt) := by
  have h := E.seated.valid.letterPackRename c e (E.ext y)
  rw [E.external.base] at h
  exact h.shift t

theorem peel (e : C ⊕ C' ≃ J) (y z : E.Φ.Link) (c : J → E.Mode) (t u) :
    E.D.chart.Isom (E.whole (y * z) c (t + u))
      (E.whole y (c ∘ e ∘ Sum.inl) t * E.whole z (c ∘ e ∘ Sum.inr) u)
      (E.S.M.peel e y.tgt z.tgt) := by
  have h := E.seated.valid.letterPeel c e (E.ext y) (E.ext z)
  rw [E.external.base, E.external.base] at h
  unfold whole
  rw [Coh.Place.shift_mul_shift, Realize.letterObj, (E.external.mul y z).eq]
  exact E.D.chart_isom.mpr (h.shift _ _)

theorem packs_peel (e : C ⊕ C' ≃ J) (y z : E.Φ.Link) (c : J → E.Mode) (t u) :
    (E.packs (y * z) c (t + u)).Isom
      (E.packs y (c ∘ e ∘ Sum.inl) t * E.packs z (c ∘ e ∘ Sum.inr) u)
      (E.S.M.peel e y.tgt z.tgt) := by
  have h := E.seated.valid.letterPackPeel c e (E.ext y) (E.ext z)
  rw [E.external.base, E.external.base] at h
  have s := (Pack.Same.refl (E.r.wordPack c)).mul (E.external.mul y z).symm
  exact (s.shift (t + u)).isom_congr (Pack.Same.shift_mul _ _ t u) (h.shift _)

theorem whole_amp (y z : E.Φ.Link) (c : C → E.Mode) (t) :
    E.whole (y * z) c t = E.whole y c t * (E.ext z).tgt := by
  unfold whole Realize.letterObj
  rw [← Coh.Place.shift_mul, (E.external.mul y z).eq, Pack.tgt_mul, mul_assoc]

theorem coeff {y z : E.Φ.Link} {f : E.N.Arr} (hf : f :ₒ y.src ⟶ z.src)
    (c : C → E.Mode) (t) :
    E.D.chart.Integral (E.whole y c t) (E.whole z c t) (E.S.M.withCoeff C (y.arr z f)) :=
  (Coh.chart_integral E.D).mpr
    ((E.seated.valid.letterCoeff c (E.external.graph y z hf).integral).shift _ _)

theorem packs_coeff {y z : E.Φ.Link} {f : E.N.Arr} (hf : f :ₒ y.src ⟶ z.src)
    (c : C → E.Mode) (t) :
    (E.packs y c t).Graph (E.packs z c t) (E.S.M.withCoeff C (y.arr z f)) :=
  (E.seated.valid.letterPackCoeff c (E.external.graph y z hf)).shift _

/-- Replacing blanks by H at zero allows witnessing from the pure H probes. -/
theorem packs_same (y : E.Φ.Link) {c : C → E.Mode} (hc : ∀ i, (c i).IsH) (t) :
    (E.packs y (allH (probe E.U c)) t).Same (E.packs y c t) := by
  refine (Pack.Same.mul (Pack.Same.ten ?_) (Pack.Same.refl (E.ext y))).shift _
  intro i _
  change (E.r.H (value E.U (c i))).Same (E.r.pack (c i))
  have h := hc i
  generalize c i = m at h
  cases m with
  | blank => exact E.seated.H_zero
  | H => exact Pack.Same.refl _
  | V => exact False.elim h

theorem packs_out [Nonempty C] {y : E.Φ.Link} {u}
    (hu : E.S.Vis C y u) (t) :
    (E.packs y (0 : C → E.Mode) t).Wit u :=
  (E.seated.out hu).shift _

theorem packs_wit [Nonempty C] [Nonempty A] {y : E.Φ.Link}
    {a : A ↪ C} {c : C → E.Mode} (hc : ∀ i, (c i).IsH) {x} (hx : E.At a c x)
    {u} (hu : (E.S.read a y).OK u) (t) :
    (E.packs y c t).Wit u := by
  apply (E.packs_same y hc t).wit
  rw [show probe _ _ = _ from hx]
  exact (E.seated.wit hu x).shift _

end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
