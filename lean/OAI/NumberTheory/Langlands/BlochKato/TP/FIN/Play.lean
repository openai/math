module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.BladeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill.Performance
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Interpolate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
## Preparing a bench mill

* Mayer–Vietoris squares: from CRT at the two dummy widths (one at
  ∞, one at a finite digit place).
* Interpolation: first heat enough for the west-edge blocker cap
  tails to be spanned modulo the east-local condition, by
  one fixed pin width at level 1. Then for any eligible wider
  hot width use flatness all the way up and eastward reflection.
* Ready from these, temperature, and naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Quad

def Cross (X : Quad) : Prop :=
  (X.d - X.h) ⊓ (X.d - X.s) = 0 ∧ X.h - X.w = X.d - X.s

private lemma cross_out {X : Quad} {w : VPlace} (hne : w ≠ arch)
    (h : ∀ v, v ≠ arch → X.h v = X.d v) (s : ∀ v, v ≠ w → X.s v = X.d v)
    (k : X.h - X.w = X.d - X.s) : X.Cross := by
  refine ⟨le_antisymm ?_ (le_inf (sub_nonneg.mpr X.dh) (sub_nonneg.mpr X.ds)), k⟩
  intro v
  change min (X.d v - X.h v) (X.d v - X.s v) ≤ 0
  rcases eq_or_ne v arch with rfl|hv
  · rw [s _ hne.symm, sub_self]
    exact min_le_right ..
  · rw [h _ hv, sub_self]
    exact min_le_left ..

lemma cross_frozen (ρ : Route) {w} (hne : w ≠ arch) (t) : (ρ.frozen w t).Cross :=
  cross_out hne (fun _ h => ρ.hot_ne h) (fun _ h => ρ.stake_ne h)
    (by simp only [Route.frozen, Route.wide, Route.stake, sub_sub_cancel])

lemma cross_thawed (ρ : Route) {w} (hne : w ≠ arch) (t) : (ρ.thawed w t).Cross :=
  cross_out hne (fun _ h => (ρ.hot_ne h).trans (ρ.day_ne h).symm)
    (fun _ h => ρ.sunStake_ne h) (by simp only [Route.thawed, Route.wide, Route.sunStake,
      sub_sub_cancel])

section
variable {E : Point} {N : Node K E.R} {X : Quad} {T : Finset ℕ}
omit [Fact p.Prime]

private lemma step_twist (d e : Holes) :
    N.twist e = N.twist d + drip K N.x (d - e) := by
  rw [N.twist_eq d e, sub_add_cancel]

lemma cart (h : N.Handle p T) (k : X.Cross) : (X.slot N).Cart := by
  intro n
  exact (drip_crt (h.covered n) N.x k.1).mv h.finite (h.reg n)
    (N.anti X.dh) (N.anti X.ds) (N.anti X.hw) (N.anti X.sw)
    (step_twist ..) (step_twist ..) (by rw [← k.2]; exact step_twist ..)

lemma sleek (h : N.Handle p T) (s : N.Shiny)
    {d} (hot : N.Focus d 0) : Sleek (N.Γ d) p :=
  ⟨h.thin s d, (h.Γflat hot).epi⟩

lemma tempered (h : N.Handle p T) (s : N.Shiny) (cold : N.Focus X.d 1)
    (hh : N.Focus X.h 0) (hs : N.Focus X.s 0) (hw : N.Focus X.w 0) :
    (X.slot N).Tempered p :=
  ⟨h.thin_H s cold, sleek h s hh, sleek h s hs, sleek h s hw⟩

end
end Quad

namespace Bench

open Quad

variable (Q : Bench A p I)

def Pitch (e : Edge Q.J) (d d' : Holes) : Prop :=
  ∀ n z u v, ((Q.y e).load d' (tuner p) e.x).f n z =
    ((Q.east e d').tail (tuner p) e.x).f n u +
      ((Q.west e d d').tail (tuner p) e.x).f n v →
    ∃ a b, (Q.east e d').Γ.f n a + (Q.west e d d').Γ.f n b = z

variable {Q} {ok : Holes → Holes → Prop} (tour : Q.Tour ok)
include tour

lemma pitch_eventually [Fabric.ForestTheorem] (e : Edge Q.J) :
    ∀ᶠ t in atTop, (Q.my e).Focus (Q.hot t) 0 → ∀ d', ok (Q.hot t) d' →
      Q.Pitch e (Q.hot t) d' := by
  obtain ⟨r,hr,block⟩ := tour.block e
  have hx : e.x.val ∈ ({e.x.val, e.y.val} : Finset ℕ) := by simp
  have hm := tour.handles.my e
  filter_upwards [hm.hot_window hx Q.toRoute (tuner p) r hr] with t span
  intro hot d' ok'
  obtain ⟨g,hg,hg'⟩ := block _ _ ok'
  refine interpolate (Q.east e d').Γ (Q.west e (Q.hot t) d').Γ
    ((Q.y e).load d' (tuner p) e.x) _ _
    ((Q.my e).load (Q.hot t) (tuner p) e.x) (hm.Γflat hot) (hm.tail_flat _ _ hx)
    ?_ ?_ g hg ?_
  · intro n z
    exact congrArg (fun f => f.f n z) ((Q.west e _ d').load _ _)
  · exact fun n y u h => tour.east e d' n y ⟨u,h.symm⟩
  · intro v
    obtain ⟨z,h⟩ := span 1 v
    obtain ⟨u,k⟩ := hg' (LinearMap.mem_ker.mpr h)
    refine ⟨z,-u,?_⟩
    rw [map_neg, k, neg_sub, add_sub_cancel]

variable {w : VPlace} {t t' : ℝ≥0}

lemma fits_quadWest (trip : LongTrip Q.toRoute ok w t t') (e : Edge Q.J) :
    Fits (Q.quadWest w t t' e) where
  dh := Q.fits_west e (tour.fits e tour.access.cold trip.hot)
  ds := Q.fits_west e (tour.fits e tour.access.cold trip.stake)
  hw := Q.fits_west e (tour.fits e trip.hot trip.wide)
  sw := Q.fits_west e (tour.fits e trip.stake trip.wide)

lemma ready
    (hne : w ≠ arch) (le : t ≤ t') (ht : Q.Hot w t) (ht' : Q.Hot w t')
    (trip : LongTrip Q.toRoute ok w t t') (pitch : ∀ e, Q.Pitch e (Q.hot t) (Q.hot t')) :
    (Q.mill w t t' le).Ready p where
  v_cart i := cart (tour.handles.vm i) (cross_frozen _ hne t)
  t_cart i := cart (tour.handles.vx i) (cross_frozen _ hne t)
  a_cart e := cart (tour.handles.mx e) (cross_frozen _ hne t')
  b_cart e := cart (tour.handles.my e) (cross_frozen _ hne t)
  surjH i n := ht.hot.vm i n 1 (by decide)
  surjS i n := ht.stake.vm i n 1 (by decide)
  out i := (fits_diag _ _ (Q.fits_restore i)).slot
  xa e := (fits_widen _ _ le _ (Q.fits_left e)).slot
  yb e := (fits_diag _ _ (Q.fits_right e)).slot
  aw e := (fits_diag _ _ (Q.fits_east e)).slot
  bw e := (fits_quadWest tour trip e).slot
  ca _ := eval_nat ..
  cb _ := eval_nat ..
  fa e := (fits_diag _ _ (Q.fits_east e)).cap _ _
  fb e := (fits_quadWest tour trip e).cap _ _
  ay e n x := ((Q.east e _).on_slot ..).symm
  by' e n x := ((Q.west e _ _).on_slot ..).symm
  lift e := pitch e
  v i := tempered (tour.handles.vm i) (tour.shiny.vm i) (tour.cold.vm i)
    (ht.hot.vm i) (ht.stake.vm i) (ht.wide.vm i)
  t i := tempered (tour.handles.vx i) (tour.shiny.vx i) (tour.cold.vx i)
    (ht.hot.vx i) (ht.stake.vx i) (ht.wide.vx i)
  a i := tempered (tour.handles.mx i) (tour.shiny.mx i) (tour.cold.mx i)
    (ht'.hot.mx i) (ht'.stake.mx i) (ht'.wide.mx i)
  b i := tempered (tour.handles.my i) (tour.shiny.my i) (tour.cold.my i)
    (ht.hot.my i) (ht.stake.my i) (ht.wide.my i)
  w i := tempered (tour.handles.y i) (tour.shiny.y i) (tour.cold.y i)
    (ht'.hot.y i) (ht'.stake.y i) (ht'.wide.y i)

theorem ready_eventually [Fabric.ForestTheorem] (hw : w ∈ Q.S) (hne : w ≠ arch) :
    ∀ᶠ t in atTop, ∀ᶠ t' in atTop,
      Q.Hot w t ∧ Q.Hot w t' ∧ LongTrip Q.toRoute ok w t t' ∧
      ∃ le : t ≤ t', (Q.mill w t t' le).Ready p := by
  filter_upwards [heat tour.handles w, eventually_all.mpr (pitch_eventually tour)]
    with t ht pitch
  filter_upwards [heat tour.handles w, tour.access.trips w hw hne t,
    eventually_ge_atTop t] with t' ht' trip le
  exact ⟨ht, ht', trip, le, ready tour hne le ht ht' trip
    (fun e => pitch e (ht.hot.my e) _ trip.hot)⟩

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
