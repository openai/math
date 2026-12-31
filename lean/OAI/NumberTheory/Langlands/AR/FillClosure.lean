module

public import OAI.NumberTheory.Langlands.AR.Fill
import OAI.NumberTheory.Langlands.AR.Hom.CellExtend
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT

/-!
# Closure: filling 2-cells

Use generic density, and window density through pairwise common
windows (as packaged by `GuardedRow.extend_loc`).
-/

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} {R S : AR n} {F G : Hom R S}

private theorem dense (d : R.Filled) (v) : (R.win v).WinDense := by
  intro Y
  obtain ⟨X, a, b, _, q⟩ := d.loc v Y
  exact ⟨(X, a, b), q⟩

private theorem uniq (d : R.Filled) (f : F.Exact) (g : G.Exact)
    {c c' : F.Cell G} (h : c.row = c'.row) : c = c' := by
  have e : c.gen = c'.gen := by
    refine d.gen.at_ext f.gen g.gen (fun X => ?_)
    apply (G.genIso X).hom_isIso.cancel_right.mp
    rw [c.genIso_sq, c'.genIso_sq, h]
  have k : c.loc = c'.loc := by
    funext v
    apply (dense d v).at_ext (f.loc v) (g.loc v)
    rintro ⟨X, a, b⟩
    apply (G.winIso v X a b).hom_isIso.cancel_right.mp
    rw [c.winIso_sq, c'.winIso_sq, h]
  cases c; cases c'; cases h; cases e; cases k; rfl

private theorem cancel (c : F.Cell G) (c' : G.Cell F) (d : R.Filled) (f : F.Exact)
    (h : c.row.seq c'.row = .id _) :
    c.gen.seq c'.gen = .id _ ∧ ∀ v, (c.loc v).seq (c'.loc v) = .id _ := by
  have k (X) : c.row.app X ≫ₐ c'.row.app X = aid _ :=
    congrArg (AT.app · X) h
  constructor
  · refine d.gen.at_ext f.gen f.gen (fun X => ?_)
    apply (F.genIso X).hom_isIso.cancel_right.mp
    change (_ ≫ₐ _) ≫ₐ _ = aid _ ≫ₐ _
    rw [Mor.seq_assoc, c'.genIso_sq, ← Mor.seq_assoc, c.genIso_sq, Mor.seq_assoc,
      ← AF.map_seq, k, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  · intro v
    apply (dense d v).at_ext (f.loc v) (f.loc v)
    rintro ⟨X, a, b⟩
    apply (F.winIso v X a b).hom_isIso.cancel_right.mp
    change (_ ≫ₐ _) ≫ₐ _ = aid _ ≫ₐ _
    rw [Mor.seq_assoc, c'.winIso_sq, ← Mor.seq_assoc, c.winIso_sq, Mor.seq_assoc,
      ← Mor.seg_seq, ← AF.map_seq, k, AF.map_aid, Mor.aid_seq]
    exact Mor.seq_aid _

private theorem at_iso {C D : Ac} {H K : AF C D} (u : AT H K) (v : AT K H)
    (h : u.seq v = .id _) (k : v.seq u = .id _) (X) : (u.app X).IsIso :=
  ⟨v.app X, congrArg (AT.app · X) h, congrArg (AT.app · X) k⟩

private theorem extend {t : AT F.row G.row}
    (h : F.Sends G t) (d : R.Filled) (f : F.Exact) (g : G.Exact) :
    ∃ c : F.Cell G, c.row = t := by
  have p : Hom.GuardedRow (F := F) (G := G) t.app :=
    ⟨fun _ u => Mor.sends_iff_push.mpr (h.gen u),
     fun v _ _ _ u => Mor.sends_iff_push.mpr (h.loc v u)⟩
  obtain ⟨u, hu⟩ := p.extend_gen f.gen g.gen d.gen (.id _) (fun X => ⟨X, rfl⟩)
    (fun a => t.natural a)
  choose k hk using fun v => p.extend_loc v (f.loc v) (g.loc v) (dense d v) t.natural
  exact ⟨⟨t, u, k, hu, hk⟩, rfl⟩

public theorem fillTheorem : FillTheorem where
  sends c :=
    ⟨fun u => Mor.sends_iff_push.mp (c.sends_genSub u),
     fun _ _ _ _ u => Mor.sends_iff_push.mp (c.sends_winSub u)⟩
  cell_ext_row := uniq
  isIso_of_inverse_row c d f g c' h k := by
    obtain ⟨u, m⟩ := cancel c c' d f h
    obtain ⟨u', m'⟩ := cancel c' c d g k
    exact ⟨at_iso _ _ h k, at_iso _ _ u u', fun v => at_iso _ _ (m v) (m' v)⟩
  exists_cell := extend

end OAI.NumberTheory.Langlands.AR
