module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Sunny
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Fee
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Spans

/-!
# Central forecast at a trajectory

Sky entitles an agenda to favorable weather even as the years turn.
Dializes **the same tune** into an approval for each positive aperture,
also on nearby grounds (one fan for every task) with no need to change
speed to suit each site. In particular the coincidence of hub tags
persists at the limiting pose: we check this using depth separation.
Contact fee on these dials is the operational fee in `../../../LatticeModifications/ClockData/Fee`,
not requiring any issuance hypothesis.

Red qualification: two rays testing both sides, pigment agreement
via an explicit column correspondence, side as well as color.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Clearance Supply Oasis Stereo Latitude Mandate Filter

namespace Tune

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {T : I → Terrain l fun _ => a} {t : Terrain l fun _ => a} {f : Face}
  {D : Daylight S} {g : Tune l a}

namespace Sky

open ArithmeticGeometry.Langlands

variable (h : g.Sky D U f T t)
include h

lemma final_match : g.Match t := by
  constructor
  · exact tendsto_nhds_unique (h.climate.colors _ (h.sub g.left_mem))
      ((h.climate.colors _ (h.sub g.right_mem)).congr'
        (h.sync.mono fun _ hk => hk.1.symm))
  · show t.venue.tag g.pair.x = t.venue.tag g.pair.y
    funext i
    apply Tag.ext
    rw [← sub_eq_zero]
    suffices ∀ d, (t.venue.tag g.pair.x i).α - (t.venue.tag g.pair.y i).α ∈
        Tags.integralDepth p _ d by
      apply WittVector.ext_digit
      intro n
      rw [WittVector.zero_digit]
      apply eq_zero_of_forall_deep (p := p)
      intro d
      specialize this (d * Real.log p)
      have pos : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr p.2.one_lt)
      rw [Tags.integralDepth, mul_div_cancel_right₀ _ pos.ne'] at this
      exact Witt.mem_bracket.mp this n
    intro d
    have x : g.pair.x ∈ f.slots := Finset.mem_image.mpr ⟨_, h.sub g.left_mem,
      (congrArg Prod.fst (left_coord h.pair)).symm⟩
    have y : g.pair.y ∈ f.slots := Finset.mem_image.mpr ⟨_, h.sub g.right_mem,
      (congrArg Prod.fst (right_coord h.pair)).symm⟩
    obtain ⟨k, hk, l, r⟩ := (h.sync.and ((h.climate.venue _ x i d).and
      (h.climate.venue _ y i d))).exists
    have eq : (T k).venue.tag g.pair.x = (T k).venue.tag g.pair.y := hk.2
    rw [eq] at l
    simpa only [sub_sub_sub_cancel_left] using sub_mem r l

lemma spans : S.clock.Spans p (a.order false) (t.colors g.left) g.w :=
  h.velocity.1

private lemma good_of {v : Terrain l fun _ => a} (fit : v.Fits f) (m : g.Match v)
    (spans : S.clock.Spans p (a.order false) (v.colors g.left) g.w) : (g.site v).Good where
  panels := h.panels
  dim := h.dim
  sane := ⟨h.pair.ne, h.ordinary, spans.native⟩
  left := h.pair.left
  right := h.pair.right
  stays := ⟨rfl, congrArg (fun tag => (⟨a, tag⟩ : l.Quake)) m.2.symm⟩
  fits := fit.mono h.sub
  hub := m.1.symm
  spans := spans

lemma siteGood : (g.site t).Good := h.good_of h.fit h.final_match h.spans

end Sky

structure Outlook (g : Tune l a) (D : Daylight S) (t : Terrain l fun _ => a) : Prop where
  synced : g.Match t
  good : (g.site t).Good
  mild : Mild g.D g.pair.face t.colors
  strict : g.D.Strict p (a.order false)
  speed (i) : g.D.σ < g.w i
  spun : g.n.nest.Spun
  order : Ordered g.D g.card
  le : (g.card.g : ℝ) ≤ g.hi
  day : D.horizon g.n.ref g.D.K g.D.σ ≤ g.hi

namespace Outlook

variable (h : g.Outlook D t)
include h

lemma blue : (g.site t).Blue g.D := ⟨h.mild.mem _ g.left_mem, fun i => (h.speed i).le⟩

lemma opens {j} (pos : 0 < j) : (g.dial j).Open D t where
  good := h.good
  cradle := ⟨rfl, h.spun⟩
  day := ⟨h.order.domain.compact, h.strict⟩
  pos := h.order.domain.pos
  speed := h.blue.speed
  horizon := h.day
  aperture := pos
  ordered := h.le
  clear := h.order.clear h.good h.blue
  colors m := mem_interior_iff_mem_nhds.mpr (h.mild _ m).colors

lemma approval {j} (pos : 0 < j) (U : UFrame I) : (g.dial j).Approval D U (fun _ => t) t :=
  ⟨h.opens pos, h.good.fits.legal.climate (Eventually.of_forall fun _ => rfl),
    Eventually.of_forall fun _ => h.synced⟩

end Outlook

namespace Sky

variable (h : g.Sky D U f T t)
include h

lemma outlook : g.Outlook D t :=
  ⟨h.final_match, h.siteGood, h.mild, h.strict, h.speed_lower, h.spun, h.order, h.le, h.day⟩

lemma next : ∀ᶠ i in U.f, g.Outlook D (T i) := by
  filter_upwards [h.sync, h.fits, h.mild.next (h.climate.mono h.sub).colors,
    (h.climate.colors _ (h.sub g.left_mem)).eventually (spans_next h.spans)] with i eq fit mild spans
  exact ⟨eq, h.good_of fit eq spans, mild, h.strict, h.speed_lower, h.spun, h.order, h.le, h.day⟩

lemma approval {j} (pos : 0 < j) : (g.dial j).Approval D U T t :=
  ⟨h.outlook.opens pos, h.climate.mono h.sub, h.sync⟩

end Sky

variable (g t) in
lemma price_eq_fee (j : ℚ) (x : PIT.Qty) : (g.dial j).price t x =
    S.clock.fee g.pair.face t.colors g.w j (fun i => x i) := by
  have e : ((g.dial j).patch t x).polar =
      S.clock.polar (fun i : g.pair.face => t.colors i) (fun i => (x i : ℝ)) := by
    funext i
    rw [ClockData.polar_apply]
    exact (Finset.sum_attach g.pair.face (fun a => x a * S.clock.len (t.colors a) i)).symm
  rw [Dial.price, Link.Patch.volume, e]
  rfl

open scoped _root_.Topology in
lemma Sky.tendsto_price (h : g.Sky D U f T t) (j : ℚ)
    {x : PIT.Qty} {xs : I → PIT.Qty}
    (hy : ∀ a ∈ g.pair.face, Tendsto (fun i => (xs i a : ℝ)) U.f (𝓝 (x a : ℝ))) :
    Tendsto (fun i => (g.dial j).price (T i) (xs i)) U.f (𝓝 ((g.dial j).price t x)) := by
  simp only [price_eq_fee]
  exact S.clock.tendsto_fee (fun i => (h.order.domain.pos.trans (h.speed_lower i)).ne')
    (h.climate.mono h.sub).colors hy

section

variable (g) in
abbrev layout (X : g.pair.fx → ℚ) (Y : g.pair.fy → ℚ) (t : Terrain l fun _ => a) :
    Layout (g.site t) := ⟨X, Y, g.card.C⟩

variable {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ}

private lemma Outlook.sunny (h : g.Outlook D t)
    (left : Lush g.D g.pair.fx t.colors X) (right : Lush g.D g.pair.fy t.colors Y)
    (e : g.pair.fx ≃ g.pair.fy) (w : ∀ i, X i = Y (e i))
    (c : ∀ i : g.pair.fx, t.colors i = t.colors (e i) ∧ t.side i = t.side (e i)) :
    Sunny g.D (g.layout X Y t) where
  red := ⟨h.blue.speed, h.mild.mem, left.now, right.now⟩
  strict := h.strict
  pigment := by
    change S.clock.tint (fun i : g.pair.fx => t.side i) (fun i => t.colors i) (fun i => X i) =
      S.clock.tint (fun i : g.pair.fy => t.side i) (fun i => t.colors i) (fun i => Y i)
    rw [ClockData.tint_apply, ClockData.tint_apply]
    exact Fintype.sum_equiv e _ _ fun i => by rw [w i, (c i).1, (c i).2]

namespace Sky

variable (h : g.Sky D U f T t)
include h

private lemma fx_in : g.pair.fx ⊆ f := Finset.subset_union_left.trans h.sub
private lemma fy_in : g.pair.fy ⊆ f := Finset.subset_union_right.trans h.sub

lemma sunny_red (r : g.Red U T t X Y) : Sunny g.D (g.layout X Y t) := by
  obtain ⟨e, w, c⟩ := r.copies
  refine h.outlook.sunny r.left r.right e w ?_
  intro i
  have left := h.fx_in i.2
  have right := h.fy_in (e i).2
  refine ⟨tendsto_nhds_unique (h.climate.colors _ left) ((h.climate.colors _ right).congr'
    (c.mono fun _ u => (u i).1.symm)), ?_⟩
  obtain ⟨k, eq, lft, rgt⟩ := (c.and ((h.climate.side _ left).and (h.climate.side _ right))).exists
  rw [← lft, ← rgt]
  exact (eq i).2

lemma sunny_red_next (r : g.Red U T t X Y) :
    ∀ᶠ i in U.f, Sunny g.D (g.layout X Y (T i)) := by
  obtain ⟨e, w, c⟩ := r.copies
  filter_upwards [h.next, r.left.next (h.climate.mono h.fx_in).colors,
    r.right.next (h.climate.mono h.fy_in).colors, c] with k o left right ck
  exact o.sunny left right e w ck

end Sky
end

end Tune
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
