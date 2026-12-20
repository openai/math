module

public import OAI.NumberTheory.BSD.C10.Studio.Spec
public import OAI.NumberTheory.BSD.C10.Top.Costume
public import OAI.NumberTheory.BSD.C10.Stage.System
import OAI.NumberTheory.BSD.C10.Local.Mass

/-!
# Preparation

After letter/spectator choice, prepare
* padded costume (normalize by inverse mass);
* extension system whose supply captures even the spectator-amplified
  seat coefficient.

No room (carrier or outer realization) needed yet!
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PairSeed

open ShaFiniteness Stage

variable [XSystem.Existence] {e : Engine} [e.Good] {d : PairSeed e}
variable {s : Sites e.L} {pos row : Type} [Fintype pos] [Fintype row]
variable {L : Letter e.L pos row}

local notation "dress" => Costume.standard L d.S.lim

public theorem prepare (h : d.Core) (hs : s.Good) (hL : L.Good) (G : e.L.Obj) :
    ∃ p : e.L.Obj, p.vol = (L.mass s)⁻¹ ∧
      ((dress).pad p).layout.LetterFit s.avg L.schedule ∧
      ∃ X : XSystem e d.noise.sample,
        X.supply.Allows (((dress).pad p).coeff ⊗ₒ G) ∧
        Nonempty (d.root.Emb (X.stage ⊥)) := by
  have hp := hL.mass_pos hs
  let p := (e.weight (L.mass s)⁻¹).lim
  have hv : p.vol = (L.mass s)⁻¹ := e.weight_lim_vol_of_nonneg (inv_nonneg_of_nonneg hp.le)
  obtain ⟨X,x,j⟩ := XSystem.exists_with (e := e) d.root fun _ : Unit =>
    .ofLim e.ultra (((dress).pad p).coeff ⊗ₒ G)
  refine ⟨p, hv, Costume.standard_fit _ hL h.vol_S _ _ ?_, X, (x ()).lim, j⟩
  rw [← L.mass_eq hs, hv, mul_inv_cancel₀ hp.ne']

end OAI.NumberTheory.BSD.C10.PairSeed
