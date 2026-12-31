module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Turning
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Flood
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Retime

/-!
# From an engine to a factory
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open LocalLaw

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [HasRoll] {S : Site K} (E : Engine S)
    {P : Pool K} (M : P.Layout) {I : Type} [Fintype I] (w : Shape I)

variable [T2Space K]

def factory (P : Pool K) : Factory S where
  lab := E.main P

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  (O : Outlet S D)

lemma pads {J : Type} [Fintype J] {w : Shape I} {v : Shape J}
    {f : I ↪ J} (hw : ∀ i, v (f i) = w i) :
    ((E.main P I).box O w).Pads ((E.lab M J).box O v) f (E.up M hw) where
  cube := E.up_cube M hw
  img p := E.up_img M hw p.i p.j (O.write p.f)
  pre p := E.up_pre M hw p.i p.j (O.write p.f)

lemma glue_lab : ((E.lab M I).box O w).Glue := by
  let d (n) (p : Label D I) := M.idx p.i p.j (O.write p.f).ray n
  have on {s : Set I} {l : List (Label D I)}
      (h : ∀ p ∈ l, p.i ∈ s ∧ p.j ∈ s ∧ p.i ≠ p.j) (n) :
      (M.tray I n).deck.On s (l.filterMap (d n)) := by
    intro k hk
    obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp hk
    have v := M.entry n e
    rw [v.src,v.tgt]; exact h p hp
  refine Menu.box_glue _ w.pos (fun m hw b hb s t h l r hl hr => ?_)
  apply m.glue_of_normed
  have ax : ((E.lab M I).box O w).axis = (E.reel M w).axis :=
    funext fun i => funext fun _ => (E.lab M I).box_axis ..
  rw [ax]
  exact (E.reel M w).glue d (fun _ => E.glue ..) m.normed hw m.normed_unit
    (div_nonneg hb (m.prices _).le) h (on hl) (on hr)

theorem sound (P : Pool K) : (E.factory P).Sound where
  illum _ _ w _ := E.lights w
  tracks _ _ := E.tracks
  glue O _ _ w := E.glue_lab _ w O
  pad O _ _ _ _ _ _ _ _ _ _ _ h :=
    ⟨⟨E.up (P.base 0) h.left, E.up (P.base 0) h.right, E.up_pair _ h⟩,
      E.pads _ O h.left, E.pads _ O h.right⟩

include E in
theorem exists_sound : ∃ F : Factory S, F.Sound :=
  ⟨_,E.sound Pool.exists_pool.some⟩

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
