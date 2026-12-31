module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Patch
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
public import OAI.NumberTheory.Langlands.PlaceTower.Lens
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Words
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Factor
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Spool
import OAI.NumberTheory.Langlands.Fr.Clear

/-! Install each short piece at split sectors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open _root_.NumberField

open LatticeModifications Period Matrix Digit Real

lemma patches [PlaceTower.LensAPI] [PeriodAPI] : Patches := by
  intro ι _ _ E Λ L i T s W p v gd κ hk t ht
  let S := band L Λ i W
  obtain ⟨b₀,h₀⟩ : ∃ b₀, S.through T v b₀ t := by
    obtain ⟨n,h⟩ := (Fr.eventually_bounds (Λ.fin p.val) (S.step T v) t).exists
    exact ⟨_, h.step, lat_uniform_pow _ n, h.lower, gd.upper T t⟩
  obtain ⟨b, hb, d, hd⟩ := s.factor κ (exp (-W.l) * t) b₀
  refine ⟨b, h₀.widen le_rfl hb, d, ?_, fun x => ?_⟩
  · obtain ⟨l⟩ := PlaceTower.LensAPI.exists_lens T E v gd.unram
    obtain ⟨H, hs, row⟩ := words l gd.splits s κ hk _ b d hd
    refine path_single H hs d row (by simp) (by simp) (exp_pos _) ht.le ?_
    refine (sub_le_iff_le_add'.mpr W.small).trans ?_
    exact Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)
  · rw [hd, s.signal_rat]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
