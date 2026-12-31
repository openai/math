module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.HomeMover
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Harbor

/-!
# Home movements for workspace kits

Resize first and then apply harbor law to the resized incidence.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open _root_.CategoryTheory LatticeModifications Emission

theorem HomeMover.proved [HarborLaw] [BareLaw] : HomeMover where
  incl _ a _ h _ _ v := ⟨_, HarborLaw.incl (h.incl a) _ v, ⟨Iso.refl _⟩⟩
  emit _ l a _ h _ _ v := ⟨_, HarborLaw.air (h.air l a) _ v, ⟨Iso.refl _⟩⟩
  scan _ a _ h _ _ v := by
    obtain ⟨u, e, w⟩ := HarborLaw.scan (h.choir a) _ v
    exact ⟨u, e, w.mono fun _ m => ⟨_, m, ⟨Iso.refl _⟩⟩⟩
  back _ a _ h _ _ v := by
    obtain ⟨_, _, i, j, r, s⟩ := a.speed
    refine ⟨_, HarborLaw.back (h.incl a.toIncl) (h.age i) (h.age j) r s ?_ _ v, ⟨Iso.refl _⟩⟩
    have e := h.iso (bareLaw _ _).toBasicLaw a
    change Kit.incl .. ≫ Kit.back .. = _
    rw [Kit.back_eq e, IsIso.hom_inv_id]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
