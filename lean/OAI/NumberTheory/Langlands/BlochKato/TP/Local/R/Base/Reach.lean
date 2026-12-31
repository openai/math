module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Raise
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Firing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Choir

/-!
# Raising image relations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


theorem raises (reach : ∀ n, Reach (B.F n) B.S.bed.Wide _ (B.g.clock n).lit) :
    Raises B.firing := by
  intro a e he n t ht u v h d
  rintro _ ⟨x,rfl⟩
  obtain ⟨ι,_,k,f,y,wide,rfl,comm⟩ :=
    reach n (B.cuts a e t) (by simp [cuts]) (B.reg a he n ht) d x
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  have cx := comm j a.x ⟨t,ht,(B.F n).guard_mem (by simp [cuts]) (map_nonneg _ ht)⟩
  have cy := comm j a.y (B.xy _ a he _ ht)
  have comm' (z : Duet p) (w) : f j (B.op a he n (k j) ht z w) =
      (B.act a he n d ht z).f (f j w) := by
    induction z using Double.induction generalizing w with
    | left z => rw [op_def,act_L,act_L]; exact cx ..
    | right z => rw [op_def,act_R,act_R]; exact cy ..
    | add _ _ h k => simp [h,k]
    | mul _ _ h k => simp [h,k]
  obtain ⟨w,hw⟩ := h _ (Bed.Wrap.of_wide (wide j)) (LinearMap.mem_range_self _ (y j))
  rw [← comm',← hw,comm']
  exact ⟨_,rfl⟩

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
