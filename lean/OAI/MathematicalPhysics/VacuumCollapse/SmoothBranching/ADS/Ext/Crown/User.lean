module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KBrokerTrial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair

/-!
# Cuts revealed by stacks

* At the end of a solve use the terminal grammar itself.
* At or beyond a mask axis use the thermal identification from the
  bonus of the corresponding pen. Thus only independence of the
  grammar *after* the packet, together with independence of the
  mast for this pen, is required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.User

set_option autoImplicit false

@[expose] public section
noncomputable section

open Score ZoomCalc Set Pen

variable [Request] [Design] [Forecast] [Press] [Chief] [Zoom]
  {p : Plan} {σ ρ : Type} [Finite σ] {a : Agency p σ ℕ ρ} {u : User a}
  {k : Plays p σ ℕ ρ}

theorem Quiet.reveals {plus} (q : u.Quiet) (st : u.Stereo k)
    (sv : a.Service plus) : u.Reveals univ where
  cut := isLowerSet_univ
  install _ hf := by
    obtain ⟨G, h⟩ := st.booking.install sv hf
    exact ⟨_, _, univ, h, fun _ => {
      packet := isLowerSet_univ
      cut := isLowerSet_univ
      sub := subset_univ _
      field hd he _ n := by
        rw [Board.cuts, h.last, Agency.read_last] at he
        obtain ⟨_, he, rfl⟩ := he
        exact funext fun _ => congrFun (q hd he n 0) _
      ether he n := funext fun _ => congrFun (st.ether he n 0) _ }⟩

theorem After.reveals {i s} (q : u.After i) (st : u.Stereo k)
    (sv : a.Service (fun f g j => (a.rig f j).Bonus (a.setup g j) a.board))
    (hs : IsLowerSet s) (hm : i.seat.mask ∈ s) : u.Reveals s where
  cut := hs
  install _ hf := by
    obtain ⟨G, h⟩ := st.booking.install sv hf
    have htile : Iio i.seat.tile ⊆ s := by
      rw [← i.seat.mask_tile]
      exact fun _ hx => hs hx hm
    refine ⟨_, _, Iio i.seat.packet, h, fun v => {
      packet := isLowerSet_Iio _
      cut := hs
      sub := fun _ hx => htile (Tune.Item.lt_of_packet hx)
      field := ?_
      ether he n := funext fun _ => congrFun (st.ether he n 0) _ }⟩
    intro d y hd hy hfree n
    have therm := ((h.pen i).thermal hd).mpr ⟨hy, fun _ => (hfree _).mono htile⟩
    funext ⟨θ,x⟩
    refine ((h.pen i).frame hd).agree (a := (n,v)) (b := (0,v)) (x := x)
      ?_ (fun _ hf _ => congrFun (q.quiet h hd hf n 0) _) therm θ
    intro _ _ k _
    exact congrArg (fun z => z.tile k x) (q.mast n 0 v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.User
