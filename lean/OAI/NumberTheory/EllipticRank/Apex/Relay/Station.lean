module
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Guard

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

open DeskTheory DeskTheory.Proof ANG Config

namespace Cabin
variable [NumberField K] {H : Config.Costs S K} {v : FinEmb K two}

variable [Fintype A.Wire]

abbrev fl (v : FinEmb K two) : Flavor K := .fin ⟨two,v⟩

/-- Pass the comparison from configurations to stations.
Include guard on both sides to apply radar in the trials; then remove since free. -/
lemma station_price (radar : Radar H v C) (kit : Kit H) (P : Cabin C α)
    (s : Station H α) (col : ∀ q, Hue a s (C.color q) (P.send q))
    (m : ℝ) {x : Config S K α} (good : x.Good)
    (held : ∀ q, x.Holds (S.core m) (P.send q)) :
    s.reel.price (fl v) (x + shift m (P.In K)) + (B.J.credit - B.toll)
      ≤ s.reel.price (fl v) (x + shift m (P.Out K)) := by
  rw [← le_sub_iff_add_le']
  refine le_of_forall_lt_imp_le_of_dense fun p hp => ?_
  rw [le_sub_iff_add_le']
  obtain ⟨d,t,hd,ht,k⟩ := radar p hp
  let plus y := x + shift m (P.guard K d t) + shift m y
  have gg := (good_shift m).mpr (P.good_guard K d t)
  have layer (y) (g : Config.Good y) : (x + shift m y).Good :=
    good.add ((good_shift m).mpr g)
  let b : Booth H α := ⟨s,some ⟨two,v⟩,kit.lab _,0⟩
  have price {u : Config S K α} (g : u.Good) : b.q u = s.reel.price (fl v) u := by
    simpa [b] using b.plain g (map_zero _)
  have swap (y) (g : Config.Good y) :
      s.reel.price (fl v) (x + shift m y) = s.reel.price (fl v) (plus y) := by
    have l := (P.offer_guard d t m hd ht (b := b) col held).le (layer y g)
    rw [price ((layer y g).add gg),price (layer y g),add_zero] at l
    unfold plus
    rw [add_right_comm x (shift m (P.guard K d t))]
    exact le_antisymm (s.ready.roll.mono _ (layer y g) gg) l
  rw [swap _ (P.good_In K),swap _ (P.good_Out K)]
  have gd (y) (g : Config.Good y) : (plus y).Good :=
    (good.add gg).add ((good_shift m).mpr g)
  refine le_of_tendsto_of_tendsto ((s.ready.roll.tendsto (fl v) (gd _ (P.good_In K))).add_const p)
    (s.ready.roll.tendsto _ (gd _ (P.good_Out K))) ?_
  filter_upwards [Clock.eventually_ge 0] with z hz
  rw [Shot.bill,Shot.bill,Reel.trial_q,Reel.trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right]
  let xp := shift (-m) (s.reel.trial x z).cfg
  let Q := P.comp s.reel.port
  have repr (y) (g : Config.Good y) :
      H.cost (fl v) (s.reel.trial (plus y) z).cfg =
      H.cost (fl v) (xp + Q.guard K d t + pull s.reel.port y) := by
    rw [← H.shift _ (s.ready.roll.trial_valid (gd y g) hz) (-m)]
    simp [Reel.trial_cfg,plus,xp,pull_shift,shift_shift,guard_comp,Q,add_assoc]
  rw [repr _ (P.good_In K),repr _ (P.good_Out K), pull_In,pull_Out]
  have vx : xp.Valid := (valid_shift _).mpr (s.ready.roll.trial_valid good hz)
  refine k Q _ (vx.add (Q.good_guard K d t))
    (Q.shield_guard d t (fun q => ?_)) (Q.back_guard d t xp)
  unfold Q xp
  rw [send_comp, Reel.trial_cfg, map_add]
  apply Config.Holds.add_left
  simpa using ((held q).pull s.reel.port).shift (-m)

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
