module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Services
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.ReflectTilt
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Alias inputs from slope reflection and spectator-bound API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

theorem reflection : Reflection where
  reg F _ _ h := (F.reg_iff h.le).mp
  tilt F := F.tiltCompat

theorem spectators : Spectators where
  equiv F e := by
    intro _ _ _ _ _ _ _ _ _ test
    exact test.push F.g
  comp F G f g := by
    intro T P t p _ _ _ _ _ test
    have next := f (G.bundle t) (G.bundle p)
    rw [G.eta_ob, G.eta_ob] at next
    exact next (g t p test)
  iso := by
    intro W V _ _ F G α i m f T P t p n D K K' r test
    let x := W.η.ob T
    let y := W.η.ob P
    have b := (f t p test).iso (α.on x) (i x (by wt)) (α.on y) (i y (by wt))
    have masks (k : Fin n → W.G.Cut) (hk : ∀ j, k j ≤ x.full) :
        (fun j => (α.app x).map ((F.g.cut ∘ k) j)) = G.g.cut ∘ k :=
      funext fun j => i.respects.map_cut (by wt) (hk j)
    rw [← m.app_mul (by wt) (by wt), i.respects.map_cut (by wt) test.d_le,
      masks K test.k_le, masks K' test.k'_le] at b
    exact b

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
