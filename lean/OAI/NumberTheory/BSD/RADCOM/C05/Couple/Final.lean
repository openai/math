module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.VolumeCoupling
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Runs
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology

class Asymptote : Prop where
  extract {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {k pool} {p : Pairs} (hp : p.Valid k pool)
      {col : Color} (hc : ∀ i ∈ pool, k i = true → color i = col)
      {Y : PadGrid T C} (hy : Y.Trailing k p.pad)
      (h : GridOutput k p Y) {b : ℕ} (hb : 2 ≤ b)
      {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ (W : ℕ → PadGrid T C), (∀ n, (W n).Runs p.pad Y (p.run k 0 b)) ∧
      ∃ c > (0 : ℝ), ∀ s ⊆ p.pad, ∀ A, k.Valid (p.axes b ∪ s) false A →
        Tendsto
          (fun n => ((W n).grid s).vol (k.coord (p.axes b ∪ s)) ∅ A /
            (W n).ground.massAt (p.run k 0 b))
          (U : Filter ℕ)
          (𝓝 (((A + c • p.form b).restr (p.axes b ∪ s)).detP))

class Collapse : Prop where
  trail {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {Y : World T C} [Y.Good] {p : Pairs} (hp : p.Valid Y.k Y.pool) :
    Y.toPadGrid.Trailing Y.k p.pad
  padded {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
      {Y : World T C} [Y.Good] {p : Pairs} (hp : p.Valid Y.k Y.pool)
      {b : ℕ} {W : PadGrid T C} (h : W.Runs p.pad Y.toPadGrid (p.run Y.k 0 b)) :
    ∃ V : Padded T C,
      V.CoupledLaws Y.k p b ⟨fun s => (Y.grid s).wall ∅, fun s t => Y.mul s t ∅ ∅⟩ ∧
      ∀ s A, (V.X s A).rk = (W.grid s).vol (Y.k.coord (p.axes b ∪ s)) ∅ A

theorem finish [Asymptote] [Collapse] : VolumeCoupling where
  extract {T} _ {C} _ _ _ _ _ _ _ _ _ _ hC {Y} _ {p} hp _ hc h {b} hb _ hu := by
    let := ambient hC
    obtain ⟨W, hw, c, hc, he⟩ := Asymptote.extract hp hc (Collapse.trail hp) h hb hu
    choose V laws rk using fun n => Collapse.padded hp (hw n)
    refine ⟨V, fun n => ((W n).ground.massAt (p.run Y.k 0 b))⁻¹, c,
      laws, hc, fun n => inv_pos.mpr (hw n).pos, ?_⟩
    intro s A hs hA
    simpa only [rk, ← div_eq_inv_mul] using he s hs A hA

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
