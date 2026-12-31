module

public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Multi

/-! # Physical labels at one rate in a sky -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen

open EN Meters

variable {K : LabelKit} {B : Base} {N : Sky K B.R} {A : RateAtlas K} {S : Script finiteKit}

def slot (M : Screen B N (S.multi A)) (w : PosReal) : Screen B (N.pull (A w)) S where
  sample i := M.sample (w,i)
  shot i := M.shot (w,i)

theorem Valid.slot {M : Screen B N (S.multi A)} {E r}
    (h : M.Valid E r 1) (w : PosReal)
    {r' : Lab finiteKit → ℝ} (hr : ∀ L, r (A w L) = w * r' L) :
    (M.slot w).Valid E r' w where
  pos := w.property
  rate_eq L := by
    change N.gen.rate (A w L) = _
    rw [h.rate_eq, hr, one_mul]
  reg hp i := h.reg hp (w,i)
  height i b hb := by simpa only [one_mul] using! h.height (w,i) (w * b) ⟨b,hb,rfl⟩
  correct hp ω := by
    rw [Play.correct_iff]
    intro c hc
    have H := (Play.correct_iff ..).mp (h.correct hp ω) c hc
    have := H.slot w hr
    rw [one_mul] at this
    exact this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
