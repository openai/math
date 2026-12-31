module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Prints
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Zmat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMatch

/-!
# Movement on monochromatic seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Fabric Local Armor

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {x y m : ℕ} {E E' : Seam K} {d : Paint K}
  {V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d)}
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {D : Finset (Place ℚ)}
  {ax cx ay cy l h b : ℝ} {fee : Paint K} {Z : Matrix I I ℤ}

local notation "sp" => Fabric.powSpokes (X.F m) I

theorem etch_block (hd : 0 ≤ d) (v : Tinted m ρ V)
    (nn : 0 ≤ E') (le : E' ≤ E)
    (k : ∀ z, E' z ≠ 0 → Prints m Z (ρ (TimeGroup.gal K z))) :
    ((sp).block sp V).restrict (edgeCover _ _ _ nn le) =
      ((sp).zmat sp _ Z).pay hd := by
  rw [(sp).block_restrict _ _ (edgeCover _ _ _ nn le)
      (edgeCover _ _ _ nn le),Spokes.zmat,(sp).block_pay]
  refine congrArg ((sp).block sp) (Matrix.ext fun i j => ?_)
  exact ((v i j).paint nn le (Z i j) fun z h => k z h i j).trans
    (map_zsmul (Op.payAdd hd) (Z i j) _).symm


namespace Coat

theorem peekAt_res {L L'} (i : ((X.pow I).F m).Covers L L') :
    (O.peekAt y ay cy m L).restrict i = O.peekAt y ay cy m L' :=
  Op.restrict_restrict ..

theorem etch_peek (hd : 0 ≤ d) (v : Tinted m ρ V)
    (nn : 0 ≤ E') (le : E' ≤ E)
    (k : ∀ z, E' z ≠ 0 → Prints m Z (ρ (TimeGroup.gal K z))) :
    (((sp).block sp V).comp (O.peekAt y ay cy m _)).restrict (edgeCover _ _ _ nn le) =
      (((sp).zmat sp _ Z).putL (O.peekAt y ay cy m _)).pay
        (le_add_of_nonneg_right hd) := by
  rw [Op.restrict_comp _ _ (edgeCover _ _ _ nn le) (edgeCover _ _ _ nn le),
    etch_block hd v nn le k,peekAt_res,Op.pay_comp,Op.putL,Op.pay_pay]

theorem Crew.etch (c : O.Crew ρ D) (o : Orchestra X ρ D)
    (e : O.Price D x y E ax cx ay cy l h b fee)
    (nn : 0 ≤ E') (le : E' ≤ E)
    (k : ∀ z, E' z ≠ 0 → Prints m Z (ρ (TimeGroup.gal K z))) :
    (((O.peekAt x ax cx m _).comp ((T.move x y E ax cx ay cy fee).op m)).restrict
        (edgeCover _ _ _ nn le)).Matches
      (((sp).zmat sp _ Z).putL (O.peekAt y ay cy m _)) := by
  obtain ⟨d,V,g⟩ := o.music m e.ne e.neat
  have h := (c.move e g.nn g.tint).restrict (edgeCover _ _ _ nn le)
  rw [etch_peek g.nn g.tint nn le k] at h
  refine (h.symm.unpay_left ?_).symm
  rw [add_sub_cancel_left]
  exact (sp).silent (o.edge m e.ne (Armor.neat (e.sash.subedge nn le))) d g.snd

end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
