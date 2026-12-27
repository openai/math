module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Returns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Repay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Till
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ward.Price


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Log BSD.Bound
open scoped SharedCat.Cut

lemma restore {W : Store} {a b : Obj W.O} {u : Ward W a} {v : Ward W b}
    {f : a ⟶ b} {g : u.rep ⟶ v.rep}
    (p : u.PSM v f) (m : u.Match v f g)
    (e : IsIso ((Obj.change W.rinse).map f))
    (s : u.Shows) (t : v.Shows) :
    IsIso g := by
  obtain ⟨h,l,r⟩ := Rig.LSM.exists_ret p
  have j : u.rig.LIso v.rig (asIso ((Obj.change W.rinse).map f)) :=
    ⟨p.paid, l.congr (by rw [← cancel_epi ((Obj.change W.rinse).map f),r]; simp)⟩
  exact j.iso_lift (s.inj s) (t.inj t) m

variable {α : Type} {b : Budget α} {R : Realization} [R.World]
    {B : α → AxBlock ℝ Unit}
    {cash : Bool}

omit [R.World] in
private lemma melt (z : Toll b) (nz : ∀ i, z.val i ≠ 0)
    (key : cash = true → Cached b.u z.val) :
    IsUnit (z.center : CatCenter (Shed R b B cash)) := by
  refine .of_mul_eq_one (ration _ (fund_inv_tame R cash key)) ?_
  refine CatCenter.ext _ _ fun X => ?_
  rw [CatCenter.mul_app]
  refine VP.Hom.ext fun i => ?_
  simp
  rw [← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (by exact_mod_cast nz i)]

private lemma turn {X Y : Obj (House R b B)} {f : X ⟶ Y} (z : Toll b)
    (h : z.center.onObj.Invertible f) (unz : IsUnit (z.center : CatCenter (Shed R b B cash))) :
    IsIso ((Obj.change (step R b B cash)).map f) := by
  have k : z.center.Pairs z.center (step R b B cash) := by
    intro X
    refine VP.Hom.ext fun i => ?_
    simp [step]
  exact (h.map k.onObj).isIso (unz.map _)

variable {c c' : α → ℝ} {C : Context} {P : Primary}

/-- After rinse, jump is an isomorphism on the pin slot. -/
lemma key (u : Bill C P b B () c) (v : Bill C P b B () c') (le : c ≤ c')
    (p : PinPrime b.loose.u) (s)
    (h : P4.Affordable b.loose c c' s)
    (den : cash = true → Poly b.loose.u (fun i => (p.p i : ℝ)))
    (d) :
    IsIso ((Obj.change (booth C.R b B cash).rinse).map
      ((Γmap (QSlot.map [p.cut () s] (u.jump v))).app d)) := by
  let a := (Letter.plus P).height
  let z := h.toll p ^ a
  have k := (Fax.repay_cutoff u.table p (.plus P) () h le u.valid v.valid).inv
  apply turn z
  · exact (k.map z.center.onObj.onSh_pairs).map (F := (evaluation _ _).obj d) (fun _ => rfl)
  change IsUnit (Toll.center (h.toll p ^ a))
  rw [map_pow]
  refine IsUnit.pow _ (melt _ (fun i => (h.toll_pos p i).ne') (fun c => ?_))
  exact Cached.pair (b.loose_light.scaledModerate_iff.mp (h.toll p).prop) (den c)
    (poly_repay h.lin_c h.lin_d h.poly p.p) (by
      intro i j e k
      rw [h.toll_val,h.toll_val,k,show p.p i = _ from Subtype.ext e])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
