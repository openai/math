module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Add
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Boost
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Sat

/-!
SlideTheory service.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter Topology
namespace Diag
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G} [Φ.Optimal]

variable [FreeUl U] [Pack.Theory.{u}]


theorem mul_seed {P Q : Pack F L} {t : Seed F L G} {c d B C}
    (h : Bare Φ c P B) (k : t.Shows Φ d Q C) :
    Bare Φ (c+d) (P*Q) (B*C) := by
  obtain ⟨s, hs⟩ := h.exists_slide
  exact (hs.boost k).bare

theorem bare_seed {t : Seed F L G} {c P B} (k : t.Shows Φ c P B) : Bare Φ c P B := by
  have h : Bare Φ 0 (1 : Pack F L) 1 := Pack.NL.one.bare_blank
  simpa only [zero_add, one_mul] using mul_seed h k

end

public theorem provideSlide [Pack.Theory.{u}] [ChartTheory] : SlideTheory.{u} where
  ops _ _ _ _ _ _ := {
    plus := Slide.Shows.addDiag
    sat h hw w := ⟨h.bare_pre hw w, h.bare_post hw w⟩
    of_isom h n f e := h.isoDiag n f e
    move h k := h.moveDiag k
    bare := bare_seed
    mul_seed := mul_seed
  }

end Diag

end OAI.NumberTheory.BSD.RADCOM
