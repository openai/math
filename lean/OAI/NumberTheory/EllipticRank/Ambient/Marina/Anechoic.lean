module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Baffle
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Sounding
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Fresh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open Flow (Ctx)

namespace Scenery
variable {z : Scenery} {T I : Type}

open Earshot Square.Tin

variable [Fintype T] [Finite I] [Laws z.theater.P] [Spectrum.WAPI]

/-- Fresh aperture chambers. -/
lemma anechoic (E : Estate z.desk) (s : z.Stops T) (w : ℝ) :
    ∃ (c : z.StageDoor) (x : c.Ω → T → z.Tape I),
      z.Focus s w c x ∧
      w * z.taper s I ≤ c.ent x ∧
      ∀ {p} (v : FinEmb z.K p) j, Baffled c v z.chart (s j) (fun a => x a j) := by
  classical
  have mem (j) {f} (m : f ∈ (s j).faces) : dual _ f ∈ (s j).normals := Finset.mem_image_of_mem _ m
  let I' := I × Arch z.K
  let A := I' → X w
  let g : A → z.Tape I := fun a i => put (a i)
  let d (j : T) : Desk z.theater.P A :=
    z.desk.box (sectorStation z.costs z.chart (s j) A)
  have chamber (j) : Chamber (d j) (frame z.chart) (s j).normals :=
    sectorChamber _ _ _ E
  let c : z.StageDoor := Ctx.ofFamily (fun j => (d j).bundle)
  let x : c.Ω → T → z.Tape I := fun a j => g (c.sym j a)
  have inj : Function.Injective x := fun _ _ h => funext fun j => funext fun i =>
    inj_put _ (congrFun (congrFun h j) i)
  refine ⟨c,x,⟨inj,(fun a j i => (in_put _).abs.le),?_⟩,?_,?_⟩
  · intro j
    have hh : Hue z.chart (Kit.item c j) (s j) id :=
      Hue.of_faces fun _ m => (chamber j).ray _ (mem j m)
    exact (hue_sym _ c j g).mpr (hh.by_eq fun _ _ => congrArg g)
  · rw [taper,stopMass,finsum_eq_sum_of_fintype, Finset.sum_mul,Finset.mul_sum,c.ent_inj inj]
    refine Finset.sum_le_sum (fun j _ => ?_)
    change w * ((s j).mass * Nat.card I') ≤ (d j).e
    rw [(chamber j).e,weight_eq_mass, show Nat.card A = side w ^ Nat.card I' by
      rw [show A = (I' → Fin (side w)) from rfl,Nat.card_fun,Nat.card_fin],
      Nat.cast_pow, Real.log_pow,mul_comm w, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
    exact mul_le_mul_of_nonneg_left (log_side_lo w) (by positivity)
  · intro p v j t r att U cu pos f m out u
    refine (att.carry j).zero (frame z.chart) U cu pos.hBd (u ∘ g) ?_
    refine (chamber j).wall _ (mem j m) ⟨p,v⟩ _ cu pos ?_ (u ∘ g)
    intro q hq
    exact (out q hq).le.trans_eq (dual_inner _ _).symm

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
