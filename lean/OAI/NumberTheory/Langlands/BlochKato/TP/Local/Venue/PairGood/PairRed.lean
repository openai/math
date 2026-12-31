module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Fit
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Axle

/-!
# Regular multipliers on Venue caps
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.PairGood

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {V : Venue p W} (g : V.PairGood)
  {r : Light p}

include g

lemma red_L (hr : ∀ z, Light.red r z ≠ 0) (n d) :
    Injective (V.capL n d r).f :=
  (g.lxSpeed n).red_injective (K:={V.cut}) (S:=[]) (fun _ _ => g.lxReg n)
    ((W.F n).capSeen_of_mem (List.mem_cons_self ..)) hr (g.cap_kill n d)

lemma red_R (hr : ∀ z, Light.red r z ≠ 0) (n d) :
    Injective (g.Ract n d r).f := by
  let i := g.to_y n d
  let j := g.to_x n d
  have inj : Injective i.map.f := LeftInverse.injective (g:=j.map.f) fun x =>
    (i.map_trans j x).trans ((i.trans j).map_self x)
  have kill : (p : End ((W.F n).cap [V.ty] {V.cut} d))^n = 0 := by
    have h := g.cap_kill n d
    rw [← Nat.cast_pow, ← nsmul_one] at h ⊢
    ext x : 1
    have e := congrArg i.map.f (DFunLike.congr_fun (congrArg Hom.f h) (j.map.f x))
    simp only [Hom.nsmul_f,Hom.one_f,Hom.zero_f,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.zero_apply,map_nsmul,map_zero] at e
    rw [j.map_trans, Fabric.CapTo.map_self] at e
    exact e
  have seen : (W.F n).CapSeen V.ty [V.ty] {V.cut} d :=
    (W.F n).capSeen_of_mem (by simp)
  intro x y h
  apply inj
  apply (g.lySpeed n).red_injective (K:={V.cut}) (S:=[]) (fun _ _ => g.lyReg n) seen hr kill
  simp only [← (V.ly n).cap_nat (g.seenR n d) seen i r]
  exact congrArg i.map.f h

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.PairGood
