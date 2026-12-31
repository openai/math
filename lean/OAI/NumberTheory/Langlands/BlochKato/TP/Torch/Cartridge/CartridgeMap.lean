module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial
public import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Applying rank homomorphisms to cartridge data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge

variable {μ L M N : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

variable (c : Cartridge μ L) (f : RankHom L M)

def map : Cartridge μ M where
  site i x := f.mapScore (c.site i x)
  pin p := f.mapScore (c.pin p)

@[simp] theorem site_map (i x) : (c.map f).site i x = f.mapScore (c.site i x) := rfl
@[simp] theorem pin_map (p) : (c.map f).pin p = f.mapScore (c.pin p) := rfl

@[simp] theorem map_id : c.map (RankHom.id L) = c := rfl

theorem map_comp (g : RankHom M N) : c.map (g.comp f) = (c.map f).map g := rfl

@[simp] theorem eval_map (d : Dial μ) : (c.map f).eval d = f.mapScore (c.eval d) := by
  induction d with
  | const => simp
  | site | pin => rfl
  | shift _ _ h | scale _ _ h => simp [h]
  | min _ _ h k | plus _ _ h k => simp [h,k]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge
