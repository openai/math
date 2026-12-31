module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Hyp
public import OAI.NumberTheory.Langlands.Tensor.Price.Translation
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! # Shift spectator placements in a ticket -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]

open scoped RealInnerProductSpace

variable {g : Price S F} {a : S} (geo : Geo a g)
    {W : Type} [Fintype W] [Nonempty W]

include geo

lemma priced_ticket [VolXAPI] [ScoreAPI] (τ : Equiv.Perm W)
    (x : Format S W) (J : ℝ) :
    g.eval ((runway a).fmt J x) (ticket F τ 0).entries =
      ↑((runway a).priced g x (ticket F τ 0) J) := by
  rw [← geo.vol.score _ (sound_ticket ..),
    show (ticket F τ 0).scores = fun _ ↦ 0 from by funext; simp [Tri.scores,ticket],
    geo.score.const]
  simp

omit [Nonempty W] [InnerProductSpace ℝ S] in
private lemma move_bit (x : Format S W) (w z : S) (t : W × W × Bool → F) :
    g.eval ((Format.single w).prod (x.prod (.single 0))) t ≤
      g.eval ((Format.single w).prod (x.prod (.single z))) t +
        ↑(‖z‖ * Real.log 2) := by
  let e := (Equiv.prodAssoc W W Bool).symm.trans (Equiv.prodComm ..)
  have k (v : S) :
      g.eval ((Format.single w).prod (x.prod (.single v))) t =
      g.eval ((Format.single v).prod ((Format.single w).prod x)) (t ∘ e.symm) :=
    g.eval_equiv e (by simp [e]; tauto) (by simp)
  rw [k,k]
  have m := geo.law.toLaw.move z 0 ((Format.single w).prod x) (t ∘ e.symm)
  simpa [geo.law.gap_eq, Nat.card_eq_fintype_card] using m

variable [VolXAPI] [ScoreAPI] [PlacementAPI]

private lemma move_ticket (τ : Equiv.Perm W) (x : Format S W) (z : S) (J : ℝ) :
    (runway a).net g (x.map (z+·)) (ticket F τ 0) (2*J) ≤
      (runway a).net g x (ticket F τ 0) J +
        (‖J • a + -z‖ - J) * Real.log (Fintype.card W) + ‖z‖ * Real.log 2 := by
  have m := geo.law.toLaw.eval_shift rfl (Price.flatGap_dist geo.law.gap_eq)
    z ((runway a).fmt J x) (ticket F τ 0).entries
  rw [priced_ticket geo] at m
  simp only [ Runway.fmt, center, Format.map_prod,
    Format.map_single, add_zero] at m
  have k := move_bit geo (x.map (z+·)) ((runway a).far (2*J)) z (ticket F τ 0).entries
  have h := k.trans (add_le_add_left (geo.law.toLaw.move (z+(runway a).far J) _ _ _) _)
  rw [m, geo.law.gap_eq, dist_comm, dist_eq_norm, Nat.card_eq_fintype_card,
    show (runway a).far (2*J) - (z+(runway a).far J) = J • a + -z by
      simp [runway, two_mul, add_smul]; abel, ← WithBot.coe_add, ← WithBot.coe_add,
    ← center a, ← Runway.fmt, priced_ticket geo, WithBot.coe_le_coe] at h
  simp only [Runway.net]
  linarith only [h]


private lemma one_way (τ : Equiv.Perm W) (x : Format S W)
    {z : S} (hz : ⟪a,z⟫ = 0) :
    cost a g (x.map (z+·)) τ 0 ≤ cost a g x τ 0 + ‖z‖ * Real.log 2 := by
  have lim := hyp_lim geo.unit (x := -z) (by simp [hz])
  have t := ((geo.vol.tendsto x (sound_ticket τ 0)).add
    (lim.mul_const (Real.log (Fintype.card W)))).add_const (‖z‖ * Real.log 2)
  rw [zero_mul, add_zero] at t
  exact le_of_tendsto_of_tendsto'
    ((geo.vol.tendsto _ (sound_ticket ..)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
    t (move_ticket geo τ x z)

lemma shift_ticket (τ : Equiv.Perm W) (x : Format S W) {z : S} (hz : ⟪a,z⟫ = 0) :
    |cost a g (x.map (z+·)) τ 0 - cost a g x τ 0| ≤ ‖z‖ * Real.log 2 := by
  have h := one_way geo τ (x.map (z+·)) (z := -z) (by simp [hz])
  rw [Format.map_map, show (-z+·) ∘ (z+·) = id from funext (by simp), Format.map_id,
    norm_neg] at h
  rw [abs_le]
  constructor <;> linarith [one_way geo τ x hz]

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
