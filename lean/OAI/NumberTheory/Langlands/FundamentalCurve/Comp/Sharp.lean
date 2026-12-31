module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Descent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Truncate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.SharperGrid

import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.NeedleAPI.Needle

/-!
# The sharp derivative tool on every band and age prefix
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
open ArithmeticIntersections Audit MDS

lemma Mate.freeze_empty {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {X : C} {b : BaseGeo X} (m : Mate b) {i : Strip} (le : i.hi ≤ i.lo) (H t) :
    m.freeze i H t = ⊥ := by
  refine le_bot_iff.mp (m.freeze_box.trans (inf_le_right.trans ?_))
  rw [Line.bin_lit,le.antisymm i.ok,lit_inf_dim]

variable {B : Base} [Arith.Coherent B.R] {A C : B.R.Bundle}
  {b : BaseGeo A.gen} {a : MDS A.gen}

namespace Truncate
variable (r : Truncate b) (f : a.Fit b) (c : MDS C.gen)
local notation "m" => alloy A C f c
local notation "s" => alloy A C (r.fit f) c
local notation "g" => b.map (ambL A C)

lemma alloy_age (u) :
    (r.geo.map (ambL A C)).age u = (g).box r.i (r.native u) := (alloy_box ..).symm

lemma stamp (u P y z) :
    (s).reel.rect u ⟨P,y,z⟩ = (m).tile r.i (r.native u) P.s y z := by
  rw [Reel.rect_eq, inf_assoc, alloy_age]
  rfl

lemma diagonal (t) :
    (s).reel.diag t = (m).freeze r.i r.H t := by
  apply le_antisymm ((s).reel.diag_le ?_) ((m).freeze_le ?_)
  · rintro u n ⟨P,y,z⟩ fee
    change u+(r.i.hi*y+z)<t at fee
    rw [stamp]
    exact (m).freeze_tile ⟨r.time_nn n,min_le_right ..⟩ P
      (by linarith only [fee,r.charge_le u])
  · intro u n P y z fee
    rw [←r.native_charge n.2,←r.stamp]
    refine (s).reel.rect_diag (mul_nonneg r.pos.le n.1) ?_
    change r.i.hi*u + (r.i.hi*y+z)<t
    linarith only [fee]

lemma thread (p x) :
    Thread ((g).band.bin r.i).iris ((s).reel.weight p x) ((m).reel.weight p x) := by
  apply Reel.thread
  · intro y
    exact ((m).fv.bin r.i).flip p.finite y
  · intro z
    exact ((m).fh.bin r.i).flip p.finite z
  intro t
  let r' : Truncate (g) := ⟨r.i,r.band,r.wide,r.H,r.nn⟩
  obtain ⟨l,d⟩ := r'.pre t le_rfl
  let k := (g).band.bin_compat_pre r.i (r.endpoint t)
  exact ⟨k.1.cast_eq.le.trans (l.le.trans inf_le_right),
    k.2.cast_eq.le.trans (d.le.trans inf_le_right)⟩

end Truncate

theorem MDS.Hardy.sharp [B.Regular] [B.R.Excess] [B.R.Complete]
    [B.R.IsDense] [∀ v : B.R.Place, v.canSpec.Good]
    {c : MDS C.gen} (v : Hardy A a b) (h : Ready C c) :
    (alloy A C v.fit c).Sharp := by
  have := NeedleAPI.proved
  let m := alloy A C v.fit c
  constructor
  · simp [BaseGeo.map,v.zero]
  · intro i H hi nn p x t
    rcases le_or_gt i.hi i.lo with le|gt
    · rw [m.freeze_empty le]; exact keeps_le_lit bot_le
    let r : Truncate b := ⟨i,hi,gt,H,nn⟩
    have k := Reel.Thorough.homogeneous _ (thorough (r.hardy v) h) p x t
    rw [r.diagonal v.fit] at k
    have j := (r.thread v.fit c p x).keeps k
    rwa [←castOn,cast_eq_of_le (m.freeze_box.trans inf_le_right)] at j
  · intro i H hi nn t z hz low x gx high
    rcases le_or_gt i.hi i.lo with le|gt
    · exact Filter.Eventually.of_forall fun _ _ _ _ _ _ _ =>
        (m.freeze_empty le ..).le.trans bot_le
    let r : Truncate b := ⟨i,hi,gt,H,nn⟩
    let s := alloy A C (r.fit v.fit) c
    have cap (u) :
        (r.geo.map (ambL A C)).age u ≤ (r.geo.map (ambL A C)).age (i.hi * H) := by
      rw [r.alloy_age,r.alloy_age,r.native_charge (u:=r.H) le_rfl]
      exact BaseGeo.box_mono _ le_rfl (min_le_right ..)
    filter_upwards [s.reel.sharper_grid s.spreads (thorough (r.hardy v) h)
      (mul_nonneg r.pos.le nn) cap hz low gx high] with n g
    intro d T inj U base e take
    rw [←r.diagonal] at base ⊢
    refine g T inj U base e (fun j u y nu fee => ?_)
    rw [r.stamp]
    exact take j _ ⟨r.time_nn nu,min_le_right ..⟩ y ((add_le_add_left (r.charge_le u) _).trans_lt fee)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
