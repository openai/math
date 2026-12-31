module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Room
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Tile
import OAI.NumberTheory.Langlands.BT.ExistsCompletion
import OAI.NumberTheory.Langlands.BT.CAT

/-! Completion of the specialization lattice. -/

open Set

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Scope

variable {L W X : Type} [CompleteLattice L] [Ranked L] [Lattice W] {R : Scope L W}
variable [Lattice X] [Ranked X] [Zero X] [BT X] {p : W → X}

omit [CompleteLattice L] [Ranked L] in
private theorem transport {Y : Type} [Lattice Y] [Ranked Y] [Zero Y] [BT Y] {f : X → Y}
    (e : BT.Embeds f) (hp : R.Stage p) : R.Stage (fun u => f (p u)) where
  inf hu hv := by rw [hp.inf hu hv, e.inf]
  sup hu hv := by rw [hp.sup hu hv, e.sup]
  height hu := by rw [e.rk, hp.height hu]
  mass := e.mass.trans hp.mass
  base t := by rw [hp.base, e.shift, e.zero]
  slide hu _ ht := by rw [hp.slide hu ht, e.shift]
  other hu := by rw [hp.other hu, e.zero]

private theorem finish [MetricSpace X] [BTMetric X] [CompleteSpace X]
    (h : R.Valid) (hp : R.Stage p) (hd : Dense (p '' {u | R.Sees u})) : R.HasHall := by
  have := BTMetric.rankCC X
  have z : rk (0 : X) = 0 := by
    simpa [hp.base, h.height_base] using hp.height (h.sees_base 0)
  obtain ⟨f,hf⟩ := exists_tiling h hp
  let c (w : PosReal) (x : L) := BTWin.clip (0 : X) w (f w x)
  have e w x : (c w x).val.val = f w x :=
    let b := hf.bounds w.property.le x
    BTWin.val_val_clip_of_mem b.1 b.2
  refine ⟨{ X := X, cat := BT.cat X, pt := p, color := c }, ?_⟩
  change R.FitsHall p c
  refine ⟨hp.base, hp.slide, hp.inf, hp.sup, hp.height, hd, hp.other, hp.mass, ?_, ?_, ?_, ?_⟩
  · exact fun w => (BTWin.monotone_clip ..).comp (hf.mono w.property.le)
  · intro w x
    apply mul_left_cancel₀ w.property.ne'
    rw [BTWin.len_eq, e, z, sub_zero, hf.rank w.property.le]
  · intro w a v hav x
    apply BTWin.ext
    rw [BTWin.layer, BTWin.val_val_clip, e, e]
    have he := congrArg (fun y => shift y (-a)) (hf.clip hav.nonneg v.property.le hav.end_le x)
    simpa [shift_sup, shift_inf, show a + v.val + -a = v.val by ring] using he
  · intro w a x hx
    rw [e, hf.strip hx _ w.property.le]

public theorem roomAPI : RoomAPI where
  hasHall h := by
    obtain ⟨X,_,_,_,_,p,hp,hs⟩ := exists_stage h
    obtain ⟨Y,_,f,e,d⟩ := BT.exists_completion X
    refine finish h (transport e hp) (Dense.mono ?_ d)
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hs x
    exact ⟨u,hu,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.Section.Scope
