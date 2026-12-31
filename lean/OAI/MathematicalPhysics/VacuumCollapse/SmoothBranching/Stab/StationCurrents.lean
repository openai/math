module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStudio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationChannel

/-!
# Channels from the station factory

We have a press producing tickets by running the station solver
(`Studio`, `Master`). Approach the generic station by improving the
approximation while shrinking requests (`current`); also, approach
a fixed working station by shrinking requests (`future`).
See `Channel`.

For the benefit of users needing few observations of the station,
the channels were defined on an abstract type of stations. We build
them here from their counterparts `currentFlow` and `futureFlow`
on full console displays. This way we do not need any particular
encoding of displays as stations.

Also record what it means to be in the (absolute) halos on a
single press.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

section

open Filter
open Ultra Param

namespace Press

variable {θ : Turf} (p : Press θ)

def currentFlow : Filter (Console θ × Req) :=
  pure (p.base, p.center) ⊔
    p.roll.map (fun x => (p.ticket x.1 x.2, x.2))

def futureFlow (n : ℕ) : Filter (Console θ × Req) :=
  p.pulse.map (fun q => (p.ticket n q, q))

lemma base_current : pure (p.base, p.center) ≤ p.currentFlow :=
  le_sup_left

lemma base_future (n : ℕ) : pure (p.ticket n p.center, p.center) ≤ p.futureFlow n := by
  have h := map_mono (m := fun q => (p.ticket n q, q)) p.pure_le_pulse
  rwa [Filter.map_pure] at h

instance : p.currentFlow.IsCountablyGenerated := by
  unfold currentFlow; infer_instance

instance (n : ℕ) : (p.futureFlow n).IsCountablyGenerated := by
  unfold futureFlow; infer_instance

private lemma lift_near {α β : Type*} {L : Filter α} [L.IsCountablyGenerated]
    {f : α → β} {y : Hy β} (h : Near (L.map f) y) :
    ∃ x : Hy α, Near L x ∧ Ev (y = f x) := by
  by_contra! hn
  obtain ⟨s, hs, he⟩ := exists_set_of_near (fun x => y ≠ f x)
    (fun x hx => ev_not.mpr (hn x hx))
  have hm : Ev (y ∈ f '' s) := h.tendsto (image_mem_map hs)
  obtain ⟨_, he, x, hx, heq⟩ := (he.and hm).exists
  exact he x hx heq.symm

lemma near_current {x : Hy (Console θ × Req)} (h : Near p.currentFlow x) :
    Ev (x = (p.base, p.center)) ∨
    ∃ y : Hy (ℕ × Req), Near p.roll y ∧ Ev (x = (p.ticket y.1 y.2, y.2)) := by
  unfold currentFlow at h
  rcases (Ultrafilter.le_sup_iff (u := ultra.map @x)).mp h with h|h
  · left
    exact h (U := {(p.base, p.center)}) (Set.mem_singleton _)
  · right
    exact lift_near (f := fun y : ℕ × Req => (p.ticket y.1 y.2, y.2)) h

lemma near_future {x : Hy (Console θ × Req)} {n : ℕ} (h : Near (p.futureFlow n) x) :
    ∃ q : Hy Req, Near p.pulse q ∧ Ev (x = (p.ticket n q, q)) :=
  lift_near (f := fun q => (p.ticket n q, q)) h

end Press

private lemma map_nearAt {α β : Type*} {k : ℕ} {L : Hy (Filter α)}
    {M : Hy (Filter β)} {x : Hy α} {y : Hy β} (h : NearAt k L x)
    (rel : Hy (α → β → Prop)) (hs : Std k rel) (he : Ev (rel x y))
    (ht : Ev (∀ s ∈ M, ∀ᶠ a in L, ∀ b, rel a b → b ∈ s)) :
    NearAt k M y := by
  intro s hstd hm
  have : Std k (fun a => ∀ b, rel a b → b ∈ s) := by ustd [hs, hstd]
  filter_upwards [he, h.ev this ((ht.and hm).mono fun ⟨ht, hm⟩ => ht s hm)]
    with _ h g using g _ h

private lemma comap_rel {α β γ : Type*}
    {f : α → γ} {g : β → γ} {L : Filter α} {M : Filter γ}
    (h : L.map f ≤ M) {s : Set β} (hs : s ∈ comap g M) :
    ∀ᶠ a in L, ∀ b, g b = f a → b ∈ s := by
  obtain ⟨t, ht, hs⟩ := hs
  have : ∀ᶠ a in L, f a ∈ t := h ht
  filter_upwards [this] with a ha b hb
  exact hs (show g b ∈ t by rwa [hb])

private lemma yy_le_ticket : YY ≤ TicketLvl := by decide

variable [Studio] [Bench] [Scope] [Venue] [Display]

/-- Including the request in the display. -/
abbrev viewReq (θ : Turf) (x : Station × Req) : Console θ × Req :=
  (view x.1 θ, x.2)

/-- Channels of the press. -/
class ChannelMaster [Channel] : Prop where
  current_le : Ev (map (viewReq Param.turf) current ≤ press.currentFlow)
  future_le : Ev (map (viewReq Param.turf) future ≤ press.futureFlow Studio.issue)

@[instance_reducible] def makeChannel : Channel where
  current := comap (viewReq Param.turf) press.currentFlow
  future := comap (viewReq Param.turf) (press.futureFlow Studio.issue)

attribute [local instance] makeChannel

theorem makeChannelMaster : ChannelMaster where
  current_le := .of_forall (fun [_] => map_comap_le)
  future_le := .of_forall (fun [_] => map_comap_le)

variable [Cal.Device] [Cal.Program] [Stock] [Master]

private lemma near_current {q : Hy Req} (hq : IsTiny q) : NearAt YY current (factory q, q) := by
  apply map_nearAt (Master.tiny hq)
    (fun x y => viewReq Param.turf y = (press.ticket x.1 x.2, x.2))
  · unfold press
    ustd [Master.std_machine, Master.std_turf]
  · filter_upwards [Master.factory] with i hi
    exact Prod.ext (hi q) rfl
  · exact .of_forall (fun s hs => comap_rel
      (M := press.currentFlow) (f := fun x : ℕ × Req => (press.ticket x.1 x.2, x.2))
      (g := viewReq Param.turf) le_sup_right hs)

private lemma near_future {q : Hy Req} (hq : IsLate q) :
    NearAt TicketLvl future (factory q, q) := by
  apply map_nearAt (Master.late hq)
    (fun x y => viewReq Param.turf y = (press.ticket Studio.issue x, x))
  · unfold press
    ustd [Master.std_issue, Master.std_machine.mono yy_le_ticket, Master.std_turf.mono yy_le_ticket]
  · filter_upwards [Master.factory] with i hi
    exact Prod.ext (hi q) rfl
  · exact .of_forall (fun s hs => comap_rel
      (f := fun x => (press.ticket Studio.issue x, x)) (g := viewReq Param.turf) le_rfl hs)

theorem makeChannelOK : ChannelOK where
  current_std := by
    change Std YY (comap (viewReq Param.turf) (Studio.machine Param.turf).currentFlow)
    ustd [Master.std_machine, Master.std_turf]
  future_std := by
    change Std TicketLvl
      (comap (viewReq Param.turf) ((Studio.machine Param.turf).futureFlow Studio.issue))
    ustd [Master.std_issue, Master.std_machine.mono yy_le_ticket, Master.std_turf.mono yy_le_ticket]
  current_cg := .of_forall (inferInstanceAs
    (comap (viewReq Param.turf) press.currentFlow).IsCountablyGenerated)
  future_cg := .of_forall (inferInstanceAs
    (comap (viewReq Param.turf) (press.futureFlow Studio.issue)).IsCountablyGenerated)
  current_center := by
    filter_upwards [Master.generic, Master.center] with i hg hc
    change pure (generic, baseReq) ≤ comap (viewReq Param.turf) press.currentFlow
    rw [← map_le_iff_le_comap, Filter.map_pure]
    change pure (view generic Param.turf, baseReq) ≤ _
    rw [hg, ← hc]
    exact press.base_current
  future_center := by
    filter_upwards [Master.factory, Master.center] with i hf hc
    change pure (working, baseReq) ≤ comap (viewReq Param.turf) (press.futureFlow Studio.issue)
    rw [← map_le_iff_le_comap, Filter.map_pure]
    change pure (view (factory baseReq) Param.turf, baseReq) ≤ _
    rw [hf, ← hc]
    exact press.base_future _
  current_near := near_current
  future_near := near_future

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.makeChannel SmoothBranching.Stab.makeChannelMaster SmoothBranching.Stab.makeChannelOK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
