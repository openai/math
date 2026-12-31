module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Cutout
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Rect
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.SectorStream

/-!
# Arithmetic sector streaming gives a source
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

open _root_.Filter

variable [B.R.Ambient] [RectangleTheory] [JetLevelAPI]

def splice {e : Sector m.μ} (he : e.area ⊆ MulAction.orbit L.Z m.χ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    m.reel.Splice m.site (m.χ.read t) e s t where
  slit := m.cutout e s
  mono _ _ _ _ le := m.cutout_mono le
  press _ _ _ ha hf := m.cutout_press he hs ht hf ha
  pair {d} _ A _ hf _ := m.cutout_pair he hs ht hf ((m.hl d.tag).kernel d.width.toNNReal A.pr)
  slide {d} _ A F Y H _ _ h k := by
    have hf := m.fits he hs ht h
    rw [m.patch_add] at hf
    have t₀ := m.rect₂ e.tag d.tag d.width.toNNReal ht hf (m.second_patch e k)
    rw [← m.patch_add,m.cutout_slot he hs ht h] at t₀
    exact t₀
  reverse {d} _ A F Y _ _ h k := by
    have t₀ := m.rect₁ e.tag d.tag d.width.toNNReal ht (m.fits he hs ht h) (m.first_patch e k)
    rw [m.cutout_slot he hs ht h] at t₀
    exact le_sup_left.trans t₀

lemma streaming {e : ℕ → Sector m.μ} (h : m.Zoom e) :
    Reel.Streaming m.site m.χ.read m.reel e := by
  apply h.streaming
  intro s t hs ht
  refine ⟨fun n => m.splice (h.on n) hs ht, fun F hf => ?_⟩
  exact ((h.tendsto F).div_const s).congr fun n => (m.cutout_rank (h.on n) hs ht hf).symm

lemma source : Nonempty (Source (Ω := ℕ) atTop m.site) := by
  obtain ⟨e,h⟩ := m.exists_zoom
  have := independent (L := L)
  exact ⟨(m.streaming h).source⟩

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
