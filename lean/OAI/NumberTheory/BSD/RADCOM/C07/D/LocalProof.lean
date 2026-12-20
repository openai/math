module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations

/-!
# Phase projector specialization proofs

Use arrow specialization calculus. E.g. `im (pₘ)` specializes as
expected by two inequalities: one from image, reverse from rewriting
as a kernel using the complement.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
variable {F : PhaseRF W P G}

private theorem square {p : Nat.Primes} {d} {A B} {f g} {f' g'} {a : W.C.Arr}
    (sf : (W.place p).Specializes d A A f f')
    (sg : (W.place p).Specializes d B B g g')
    (ha : a :ₒ A ⟶ B)
    (sq : g ⊚ W.η.arr a = W.η.arr a ⊚ f) :
    g' ⊚ (W.place p).redArr d a = (W.place p).redArr d a ⊚ f' := by
  have sa := (W.place p).specializes_arr sf.nonneg sf.left sg.left ha
  apply (sg.comp sa (W.extended _)).unique
  rw [sq]
  exact sa.comp sf (W.extended _)

private theorem buildLocal (h : F.Valid) {p : Nat.Primes} {d} (hp : p ∈ P) (hd : 0 ≤ d) :
    F.Local p d := by
  have e := W.extended p
  have masks B w :
      Masks ((W.place p).red d (F.fam.S B w)) (F.loc p d B w) := by
    have s {m} (hm : MeasurableSet m) := h.specializes hp hd B w hm
    have sid := (W.place p).specializes_id hd (s .univ).left
    refine ⟨F.loc_on p d B w, ?_, ?_, ?_⟩
    · apply (s .univ).unique
      rw [h.proj_univ]
      exact sid
    · intro m hm
      apply (s hm.compl).unique
      rw [h.proj_compl B w hm]
      exact sid.sub (s hm) e
    · intro m n hm hn
      apply (s (hm.inter hn)).unique
      rw [h.proj_inter B w hm hn]
      exact (s hm).comp (s hn) e
  have im B w {m} (hm : MeasurableSet m) :
      (F.loc p d B w m).im =
      (W.place p).spec d (F.fam.S B w) (F.proj B w m).im := by
    apply le_antisymm ((h.specializes hp hd B w hm).im_le_spec e)
    rw [← (masks B w).ker_compl hm, ← (h.toBase.masks B w).ker_compl hm]
    exact (h.specializes hp hd B w hm.compl).spec_ker_le e
  exact {
    masks := masks
    im_spec := im
    ker_spec := fun B w m hm => by
      rw [← (masks B w).im_compl hm, ← (h.toBase.masks B w).im_compl hm]
      exact im B w hm.compl
    strip := fun B w => by
      have s := h.specializes hp hd B w B.band.measurableSet_strip
      apply s.unique
      rw [h.toBase.proj_strip]
      exact (W.place p).specializes_id hd s.left
    len_eval := fun ω B w m hm => by
      change ω.len (F.loc p d B w m).im = _
      rw [im B w hm]
      exact ω.len_spec hd (e.dom ⟨(h.specializes hp hd B w hm).left, by wt⟩)
    res := fun B A w m hm => square (h.specializes hp hd B w hm) (h.specializes hp hd A w hm)
      (h.rf.valid.res B A w) (h.proj_res B A w hm)
    rad := fun B q u v m hm => square (h.specializes hp hd B u hm) (h.specializes hp hd B v hm)
      ((h.rf.valid.slot B).rad q u v) (h.proj_rad B q u v hm)
    down := fun hk le B w m hm =>
      (h.specializes hp hd B w hm).down (h.specializes hp hk B w hm) e le
    hom := fun h' _ hf B w m hm =>
      square (h.specializes hp hd B w hm) (h'.specializes hp hd B w hm)
        (hf.fam.on _) (hf.proj B w hm)
  }

public theorem localTheory : LocalTheory :=
  ⟨fun h => buildLocal h⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
