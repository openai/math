module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Capacity
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.Lock

/-!
# Verdict from capacity
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Scene
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}

theorem verdict (runs : s.Runs) {C : ℝ} (hC : 0 < C) (cap : s.Capacity C)
    {e} (he : s.zone e) {t} (ht : 0 ≤ t) {d} (hd : s.wrap d)
    (sx : F.Seen s.tx (s.window e t) d) (sy : F.Seen s.ty (s.window e t) d) :
    Verdict e s.l s.h C t (s.lx.act sx) (s.ly.act sy) where
  jo no := by
    have h := support runs hC cap he no he hd ht
    rw [band,pane,run,Couple.act,map_mul,Couple.duetX,Couple.duetY,
      sing,sing,RingHom.comp_apply,RingHom.comp_apply,← map_mul] at h
    exact h
  adj := by
    intro I J i a L r u g hue f q cy j n big small c lift mask
    have pos : 0 < (p:ℝ)^n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    rw [div_mul_eq_mul_div,le_div_iff₀' pos]
    have h := cap he r u g hue hd ht q cy (token_id I J _ _ _) (token_tag ..)
      (lock runs hC cap he a r u g hue q cy hd ht) (show Lift (base p) L c from lift) big small
    rw [diff_pow, pow_add, X_eq,Y_eq,token,band,tag,pane,pane,run,Couple.act] at h
    simp only [map_mul,map_pow,map_sub,Couple.duetX,Couple.duetY,sing,RingHom.comp_apply] at h
    simp only [← map_pow (DC.End.cyclesRing _ 0), ← map_sub, ← map_mul] at h
    exact h

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
