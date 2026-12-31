module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSurvey -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Weather -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.MacroAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower

-- internal

/-!
# Compiling a subpower geometry certificate

A saturation in S to cover all selected low bounds at once.
* Prepare `File`, the conditions we need as a function of scale, after fixing
  the input deck supply. `store`: check at scales polynomially comparable to K;
  saturate to choose S.
* Build the `Atlas` by putting this together with the scale-independent data.
* `exists_scope`: compile the installation from Kit, Fill and Opt geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section
open scoped Price Tactic.Generic

-- begin internal

open Ep (K)

namespace Forecast
open scoped Dominance Sat.Tactic

structure Clear (S : Scale) (d : ℋ Deck) : Prop where
  easy : Deck.Easy S d
  cover : Ev (Metric.closedBall (d.host.y 0) S.val⁻¹ ⊆ d.host.patch ∩ d.act.patch)

variable [Epoch]

/-- S-dependent requirements (including a convenience inequality on the deck radius ρ).
Extract just these, since we don't claim e.g. registration as a `Sat` function of deck. -/
structure File (R : Region) (δ ρ : ℋ ℝ) (S : Scale) : Prop where
  inv : S.Bd 0 δ⁻¹
  isolated : Isolated R (0.25*δ) S
  weather (x : ℋ (X 4)) : Ev (R.safeAt (0.25*δ) x) → Weather R S x
  width : Ev (S.val⁻¹ < ρ)
  plain (p : ℋ (X 4)) (dir : ℋ (X 3))
      (hp : Ev (R.safeAt (0.5*δ) p)) (hdir : Ev (len dir = 1)) :
    Clear S (Opt.dummyDeck R ρ p dir)
  cross (l : ℋ Ruling) (s : ℋ ℝ)
      (hl : Ev (l ∈ R.rulings)) (hs : Ev (s ∈ l.times))
      (hp : Ev (R.safeAt (0.5*δ) (l.pt s))) :
    Clear S (Opt.macroDeck R ρ l s)

theorem sat (R : Region) (δ ρ : ℋ ℝ) (B : Scale) :
    Sat fun z : ℋ ℝ => File R δ ρ (B.enlarge z) := by sati

variable {R : Region} {δ ρ : ℋ ℝ} {S : Scale}

theorem sky {x : ℋ (X 4)} (h : Weather R K x)
    (l : K.Lift S) (le : Ev (S.val ≤ K.val)) :
    Weather R S x :=
  { h with
    le := le
    host := ⟨l.sym h.host.low, h.host.high⟩
    aux := ⟨l.sym h.aux.low, h.aux.high⟩
    size := l.bd h.size
    rho := l.sym h.rho
    rho_lo := l.lo h.rho_lo
    norms := l.sym h.norms
    norms_invX := l.bd h.norms_invX
    norms_invC := l.bd h.norms_invC
    size_actual := l.bd h.size_actual }

omit [Epoch] in
private theorem easy0 {d : ℋ Deck} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} (l : K.Lift S) (h : Opt.Low K.g d f)
    (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom)) : S.Bd 0 (f x) := by
  refine l.bd (Scale.Bd.zero_iff.mpr ?_)
  simpa only [List.map_nil, List.prod_nil, mul_one] using!
    (h x hx).bound [] (by decide) Opt.tang.nil'

theorem easy {p : ℋ (X 4)} {d : ℋ Deck} (h : Opt.At R ρ δ p d) (l : K.Lift S) :
    Deck.Easy S d where
  jac := easy0 l h.bounds.jac.low
  inv := easy0 l h.bounds.jac_inv.low
  djac x hx i := by
    refine l.bd (Scale.Bd.zero_iff.mpr ?_)
    have hi : [i.succ] ∈ Opt.tang := by
      change 0 ∉ [i.succ]
      simpa only [List.mem_singleton] using i.succ_ne_zero.symm
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_mul,
      Pi.one_apply] using!
      (h.bounds.jac.low x hx).bound [i.succ] (by norm_num) hi
  lapse := easy0 l h.lapse.low
  lapse_inv x hx := by
    simp only [Box.lapse, inv_inv]
    exact easy0 l h.lapse_inv.low x hx
  shift x hx i := easy0 l (h.shift i).low x hx
  v := easy0 l h.v.low
  gamma x hx i j := easy0 l (h.gamma i j).low x hx
  ell := by
    obtain ⟨c, hc, e⟩ := h.ell_host
    exact ⟨c, l.dom hc, e⟩

theorem cover {p q : ℋ (X 4)} {b : ℋ Box} (h : Opt.Room p b) (l : K.Lift S)
    (hq : K.g.Dom (q-p) Ep.shutter) :
    Ev (Metric.closedBall q S.val⁻¹ ⊆ b.patch) := by
  obtain ⟨c, hc, he⟩ := h
  have cp : Ev (0 < c) := he.mono And.left
  have h1 : Ev (2 * S.val⁻¹ < c⁻¹) := by
    dominance only [l.bd hc, cp]
  have h2 : Ev (2 * ‖q - p‖ < c⁻¹) := by
    dominance only [hq, hc, cp, shutter_mag, toll_pos]
  evt [he, h1, h2]
  refine (Metric.closedBall_subset_closedBall' ?_).trans he.2.1
  rw [dist_eq_norm]
  linarith only [h1, h2]

theorem clear {p : ℋ (X 4)} {d : ℋ Deck} (h : Opt.At R ρ δ p d) (l : K.Lift S)
    (hc : K.g.Dom (d.host.y 0 - p) Ep.shutter) :
    Clear S d := by
  refine ⟨easy h l, ?_⟩
  evt [cover h.room_host l hc, cover h.room_act l hc] with h₁ h₂
  exact Set.subset_inter h₁ h₂

theorem zero {p : ℋ (X 4)} {d : ℋ Deck} (h : Opt.At R ρ δ p d) (hp : Ev (0 < ρ)) :
    Ev (0 ∈ d.dom) := by
  evt [h.dom, hp] with hd hp
  rw [hd]
  exact Metric.mem_ball_self hp

/-- Simultaneous bounds at one geometry scale. -/
theorem store (hm : Margin δ)
    (hi : Isolated R (0.25*δ) K)
    (hw : ∀ x : ℋ (X 4), Ev (R.safeAt (0.25*δ) x) → Weather R K x)
    (sp : Opt.Supply R R.rulings (0.5*δ) ρ) :
    ∃ S : Scale, K.Bd 0 S.val ∧ File R δ ρ S := by
  apply K.exists_smaller _ (sat R δ ρ)
  intro S l le
  constructor
  · exact l.bd hm.inv
  · intro i j s t pi pj ps pt hne hp
    exact l.lo (hi pi pj ps pt hne hp)
  · exact fun x hx => sky (hw x hx) l le
  · dominance only [l.lo sp.size.lo, sp.pos]
  · intro p dir hp hdir
    have h := sp.dummy p dir hp hdir
    apply clear h.toAt l
    apply Gauge.Dom.zero.congr
    evt [h.exact] with e
    rw [e.1, sub_self]
  · intro i s pi ps hp
    have h := sp.real i s pi ps hp
    apply clear h.toAt l
    have he := (h.tracks_host 0 ?_ (Ev.all ⟨rfl, rfl⟩)).1
    · simpa only [Pi.zero_apply, zero_add] using he
    · evt [zero h.toAt sp.pos, h.valid] with z hv
      rwa [hv.same]

section Stages
/-! ## Compiling the deck stages -/

variable (sp : Opt.Supply R R.rulings (0.5*δ) ρ)
    (f : File R δ ρ S)
    {p : ℋ (X 4)} {d : ℋ Deck}

theorem home (h : Opt.At R ρ δ p d) (hp : Ev (0 < ρ)) :
    Ev (d.host.y 0 0 = p 0) := by
  evt [h.bounds.normal, zero h hp] with hn hz
  exact (hn 0 hz).2.2.1.trans (zero_add _)

include sp f

theorem stage (h : Opt.At R ρ (0.5*δ) p d) (hp : Ev (R.safeAt (0.5*δ) p))
    (c : Clear S d)
    {free : ℋ Bool}
    (act : Ev (free = false → Opt.Taken R (p 0) R.actual d.act))
    (same : Ev (free → d.act = d.host))
    (reg : Ev (free = false) → ∃ i, Opt.Registered R i d) :
    Deck.Stage R δ S free d := by
  have e := home h sp.pos
  refine {
    h with
    same := same
    registered := reg
    easy := c.easy
    cover := c.cover
    bounds := { h.bounds with normal := ?_ }
    host := ?_
    act := ?_
    safe := ?_
    room := ?_
    radius := ?_
  }
  · evt [h.bounds.normal, e] with hn e
    rwa [e]
  · evt [h.host, e] with hh e
    rwa [e]
  · evt [act, e]
    rwa [e]
  · evt [h.small, hp] with sm hp
    intro x hx
    have : dist x p ≤ (0.5*δ)/2 := sm hx
    exact hp.shift (by linarith only [this])
  · evt [h.dom, f.width] with e w
    rw [e]
    exact Metric.closedBall_subset_ball w
  · intro x hx
    apply sp.size.bd.mono_left
    evt [hx, h.dom] with hx e
    rw [e, Metric.mem_ball, dist_zero_right] at hx
    exact hx.le.trans (le_abs_self _)

theorem goodAtlas :
    ∃ a : ℋ Atlas, Atlas.Good R δ S a := by
  refine ⟨⟨Opt.dummyDeck R ρ, Opt.macroDeck R ρ⟩, ?_⟩
  constructor
  · intro p dir hp hdir
    have h := sp.dummy p dir hp hdir
    exact ⟨stage sp f h.toAt hp (f.plain p dir hp hdir)
      (Ev.all (fun he => nomatch he))
      (h.same.mono fun e _ => e)
      (fun e => nomatch Ev.const_iff.mp e),
      h.exact.mono fun e => ⟨e.1, e.2.1⟩⟩
  · intro l s hl hs hp
    have h := sp.real l s hl hs hp
    refine ⟨stage sp f h.toAt hp (f.cross l s hl hs hp)
      (h.act.mono fun e _ => e)
      (Ev.all (fun he => nomatch he))
      (fun _ => ⟨_, h.registered⟩),
      ?_, home h.toAt sp.pos, h.tracks_host⟩
    evt [h.around, f.width] with a w
    exact fun _ ht => a ⟨(sub_lt_sub_left w _).trans_le ht.left, ht.right.trans_lt (by gcongr)⟩

end Stages

end Forecast

-- end internal

/-- Given desired clearance, get a geometry scale as input to `Scope.clock`. -/
public theorem exists_scope : Usually (∀ (R : Region) (δ : ℋ ℝ), Margin δ →
    ∃ S : Scale, Scope R δ S) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Scan.Rates := demand% Scan.rates
    have actual := demand% Ep.Fill.localForecast
    have deck := demand% Opt.exists_supply
    have iso := demand% isolated
    intro R δ m
    have half : Margin (0.5*δ) := m.mul (by norm_num) (by norm_num)
    have quarter : Margin (0.25*δ) := m.mul (by norm_num) (by norm_num)
    obtain ⟨ρ, sp⟩ := deck R _ half.mag half.pos
    have view := actual R _ quarter
    have hi : Isolated R (0.25*δ) K := iso R _ quarter fun x hx => (view x hx).zone
    obtain ⟨S, hS, f⟩ := Forecast.store m hi (fun x hx => (view x hx).weather) sp
    change ∃ S, Forecast R δ S
    refine ⟨S, m, hS, f.inv, ?_, Forecast.goodAtlas sp f, f.isolated,
      Scan.Rates.reg R, f.weather, ?_⟩
    · cases R <;> simp only [Region.soft, Region.mesh, Region.base, Ep.dr] <;> price only
    · intro x hx
      obtain ⟨_, away, zone, shadow⟩ := view x hx
      refine ⟨fun h => (Ev.imp_iff.mp away h).mono (·.eq_of_nhds), zone, ?_⟩
      rw [← mul_neg]
      exact Ep.H_bd.mp shadow

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
