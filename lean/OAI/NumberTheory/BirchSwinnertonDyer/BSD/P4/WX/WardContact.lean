module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Touch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat LegTwist

variable {C : Context} (W : WX C)
variable {i j : W.I} (hne : i ≠ j)
include hne

theorem restr_thin (e : Cut W.S) (l r : Cut W.L)
    (h : ∀ k, ∃ (a b c d : ℝ) (m : ℕ), a ≤ b ∧ c ≤ d ∧
      l.val k = m • Leg.band a b ∧ r.val k = m • Leg.band c d ∧
      Leg.Thin (e.val k) a b c d) :
    W.station.Restr [legCut j r] [legCut i l, edgeCut i j e] := by
  intro s
  obtain ⟨a,b,c,d,m,ab,cd,el,er,F⟩ := h s.i
  have el' : (⟨_,l.prop s.i⟩ : Cut Leg) = m • Leg.strip ab := Subtype.ext el
  have er' : (⟨_,r.prop s.i⟩ : Cut Leg) = m • Leg.strip cd := Subtype.ext er
  simp only [Sonde.cuts,List.map_cons,List.map_nil,tw_legCut,tw_edgeCut,el',er',
    Sense.restr_iff,List.mem_singleton,forall_eq]
  exact Sense.killed_thin (hab := ab) hne cd F
    (s.sense.killed List.mem_cons_self)
    (s.sense.killed (List.mem_cons_of_mem _ List.mem_cons_self))

theorem restr_thick (e : Cut W.S) (l r : Cut W.L)
    (h : ∀ k, ∃ (a b c d : ℝ) (m n : ℕ), a ≤ b ∧ c ≤ d ∧
      l.val k = m • Leg.band a b ∧ r.val k = n • Leg.band c d ∧
      Leg.Thick (e.val k) a b c d m n) :
    W.station.Restr [edgeCut i j e] [legCut i l, legCut j r] := by
  intro s
  obtain ⟨a,b,c,d,m,n,ab,cd,el,er,F⟩ := h s.i
  have el' : (⟨_,l.prop s.i⟩ : Cut Leg) = m • Leg.strip ab := Subtype.ext el
  have er' : (⟨_,r.prop s.i⟩ : Cut Leg) = n • Leg.strip cd := Subtype.ext er
  simp only [Sonde.cuts,List.map_cons,List.map_nil,tw_legCut,tw_edgeCut,el',er',
    Sense.restr_iff,List.mem_singleton,forall_eq]
  exact Sense.killed_thick (hab := ab) (hcd := cd) hne F
    (s.sense.killed List.mem_cons_self)
    (s.sense.killed (List.mem_cons_of_mem _ List.mem_cons_self))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
