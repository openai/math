module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.Cells
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.LabelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible

/-!
# Regularity and separation of transported labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change

open Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L}
variable {t : Tape P L} {u : Tape Q L} {m : AddMap R S} {r} {x : Change m r t u}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {l' : u.Label G}

namespace Slots

variable (s : x.Slots l l')

include s

theorem regular {f} (h : l.Regular f) : l'.Regular f := by
  intro B w
  rw [s]
  exact AddMap.rational_subCmp _ _ _ (h B w)

theorem qdeg {f} (h : l.Regular f) (B w) :
    l'.qdeg B w f = l.qdeg B w f := by
  unfold Tape.Label.qdeg
  dsimp only
  rw [s, slot, x.scales.d_subCmp _ _ _ (h B w), x.scales.cmp_deg _ _ (x.j B w),
    EReal.toReal_mul, EReal.toReal_coe, ← mul_sub, x.mult]
  exact mul_div_mul_left _ _ x.scales.pos.ne'

theorem separation : l.Separation → l'.Separation := by
  intro h K U hk hu hku
  obtain ⟨δ,p,k⟩ := h K U hk hu hku
  refine ⟨δ,p,fun a p q => ?_⟩
  obtain ⟨c,t,j⟩ := k a p q
  refine ⟨c,t,fun B hb => ?_⟩
  obtain ⟨f,e⟩ := j B hb
  exact ⟨f, s.regular e.regular, e.lsc, e.le, e.upper,
    (s.qdeg e.regular ..).le.trans e.cost⟩

theorem of_separation (reg : ∀ f, l'.Regular f → l.Regular f) :
    l'.Separation → l.Separation := by
  intro h K U hk hu hku
  obtain ⟨δ,p,k⟩ := h K U hk hu hku
  refine ⟨δ,p,fun a p q => ?_⟩
  obtain ⟨c,t,j⟩ := k a p q
  refine ⟨c,t,fun B hb => ?_⟩
  obtain ⟨f,e⟩ := j B hb
  have hr := reg f e.regular
  exact ⟨f, hr, e.lsc, e.le, e.upper, (s.qdeg hr ..).ge.trans e.cost⟩

theorem preserves [Coherent R] [Coherent S] (e : x.Cells l l') (hl : l.Valid) :
    PreservesLabel l l' x.slot x.src where
  valid := e.valid_iff.mpr hl
  slotK := s
  mask := s.mask
  kernel := s.kernel
  regular := s.regular
  separation := s.separation

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change
