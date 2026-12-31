module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.ViewBridge

/-!
# Lifting prescription triggers via pair matches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands.Script Spike ED
open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Abel D] [Measured C] [Measured D] [Scalar C] [Scalar D]
variable {P V α : Type} [AddCommGroup P] [Lattice P]

namespace Script.Board

def atPair (d : Board D α P V) (i : Bool → α) (j : (Bool → P) → α → P) :
    Layout P V d.grid.Space where
  W p := d.grid.wire (j p)
  Γ k l p := d.lineAt (i k) l (j p)

variable {b : Board C Bool P V} {d : Board D α P V}

variable [Division] [TorsionData]

lemma Linked.bridge {i : Bool → α} {j : (Bool → P) → α → P} {r : ℝ}
    (h : b.Linked d i j r)
    {a : Carpet K0 b.grid.Space} {e : Carpet K0 d.grid.Space}
    (ha : b.grid.Physical a) (he : d.grid.Physical e) :
    ∃ s : Bridge a e r, b.pairLayout.Full (d.atPair i j) s := by
  obtain ⟨F, hr, hf, v, hv⟩ := h
  obtain ⟨s, hs⟩ := v.exists_bridge hr hf ha he
  refine ⟨s, ?_, ?_⟩
  · intro p
    change s.Pair (b.grid.wire p) (d.grid.wire (j p))
    rw [Bridge.Pair, ←Grid.Physical.solo_top, ←Grid.Physical.solo_top,
      ←plot.solo_eq, ←plot.solo_eq]
    simpa [dotSolo, AF.colVia] using hs p (dotSolo ⊤)
  · intro k l hl p
    change s.Rel (b.lineAt k l p) (d.lineAt (i k) l (j p))
    rw [lineAt_plot, lineAt_plot, ←hv]
    exact hs _ _

variable [Module ℝ P] [Poles P]

lemma Valid.resonant_of_linked [IsOrderedAddMonoid P]
    [AddCommGroup V] [Module Torsion.P V]
    {h : V → ℝ} (hb : b.Valid h)
    {d : Board D Bool P V} (hd : d.Valid h) (hw : d.Witnessed)
    (hl : b.Linked d id id 1) :
    b.Resonant h := by
  obtain ⟨_, ha⟩ := b.grid.carpet
  obtain ⟨_, he⟩ := d.grid.carpet
  obtain ⟨_, hs⟩ := hl.bridge ha he
  obtain ⟨_, hw⟩ := hw
  exact hb.resonant ha (hd.donor_pair hw he) hs

lemma Valid.resonant_of_matches [IsOrderedAddMonoid P]
    [AddCommGroup V] [Module Torsion.P V]
    {h : V → ℝ} (hb : b.Valid h)
    {d : Board D Bool P V} (hd : d.Valid h) (hw : d.Witnessed)
    (hm : b.Matches d (Function.Embedding.refl _)) :
    b.Resonant h := by
  have e (p : Bool → P) : Function.extend (Function.Embedding.refl _) p 0 = p :=
    funext fun i => (Function.Embedding.refl Bool).injective.extend_apply p 0 i
  have hl := hm 0
  simp only [e, Poles.vol_eq_prod, Poles.width_H] at hl
  apply hb.resonant_of_linked hd hw
  simpa using! hl

end Script.Board

namespace Spike.Champ
open Script
variable [Module ℝ P] [Poles P] [Division] [TorsionData]

/-- Lift a triggered pair prescription to a padded solution on a larger board,
putting zero budgets on passive axes before padding. -/
theorem Triggered.lift [Fintype α] {b : Board C Bool P V} {d : Board D α P V}
    {c : Champ P V} (hc : c.Triggered b.grid.wire b.lineAt)
    {i : Bool ↪ α} (hm : b.Matches d i) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, c.Solves (fun B =>
      let w := Function.extend i B.pole 0 + fun _ => Poles.strip ε
      Block.constraint (d.grid.wire w) (fun l => d.lineAt (i B.axis) l w) B.col) x ∧
      x c.sel ≠ 0 := by
  let q : α → P := fun _ => Poles.strip ε
  have he (B : Block P V) :
      Function.extend i B.pole 0 + q = Function.extend i (B.pad ε) q := by
    funext j
    by_cases h : j ∈ Set.range i
    · obtain ⟨_, rfl⟩ := h
      rw [Pi.add_apply, i.injective.extend_apply, i.injective.extend_apply]
      rfl
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
      exact zero_add _
  obtain ⟨_, ha⟩ := b.grid.carpet
  obtain ⟨_, he'⟩ := d.grid.carpet
  obtain ⟨_, hs⟩ := (hm q).bridge ha he'
  dsimp [q] at he
  simp_rw [he]
  refine (hs.trigger (ne_of_gt ?_) hc).exists_sol ε hε
  rw [Poles.vol_eq_prod]
  apply Finset.prod_pos
  intro j _
  apply lt_max_of_lt_left
  by_cases h : j ∈ Set.range i
  · obtain ⟨_, rfl⟩ := h
    simp
  · rw [Function.extend_apply' _ _ _ h]
    simpa [q]

end Spike.Champ
end OAI.NumberTheory.Langlands.BlochKato.TP
