module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor.BHardPlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor.BHardTransport

/-!
# Calibration theorem for hard and mask algorithms

Proof of Armor.Theory: we combine the window estimates with
the hardware and its footprint properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

/-!
## Optical Flash and lamp prices

Aligned angular response at a posed spot. The rates account for
possible small longitudinal component of an optical virtual:
the angular aperture scaling compensates in transverse
directions, with power gain left over in the ruling direction.

-/

section

open PoseChart ZoomCalc Axis Focus DSL
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}
/-! ### Aperture compensation -/

namespace Flavor

variable (f : Flavor s)

def leverage (p : Snap s K) (i : Fin 4) : K :=
  Focus.S (p.scale * f.β p.mill) i / (f.conserved p.mill).a

variable {f}

/-- Safety margin even after paying for leverage in the lamp toll:
`speed` minus cost of leverage remains high. -/
structure Margin (k : Key) (p : Snap s K) (f : Flavor s) : Prop where
  cost (i) : Price (k.w 157000 - k.w 200000) (f.leverage p i)
  middle (i) : i ≠ 0 → i ≠ 3 → Price 0 (f.leverage p i) ∨ ∃ j, f = mask j
  ruling : Price (k.w 157000) (f.leverage p 3) ∨ ∃ j, f = mask j

def range (k : Key) (f : Flavor s) : ℝ :=
  (k.w 160000 - k.w 400000) + f.height k

theorem margin (H : p.mill.Fine k) (ha : f.allowed k) : Margin k p f := by
  have hm : Price (f.range k) (p.scale * f.β p.mill) :=
    ((H.dials.q.div H.dials.α.toExactPrice).mul (mass H f)).price
  have hd := (long H ha).low
  have hr : k.w 160000 - (k.w 200000 + k.w 120000) / 2 ≤ f.range k := by
    cases f <;> simp only [range, height] <;> penfee []
  have hf : k.w 160000 ≤ f.range k ∨ ∃ j, f = mask j := by
    cases f
    · left; simp only [range, height]; penfee []
    · exact .inr ⟨_, rfl⟩
  have hb := (depth_mem f p.mill (k := k)).2
  exact {
    cost i := by
      rw [leverage, Focus.S]
      split
      · exact (Price.one.div hd).mono (by penfee [hb])
      split
      · exact ((hm.pow 2).div hd).mono (by penfee [hr, hb])
      · exact (hm.div hd).mono (by penfee [hr, hb])
    middle i h0 h3 := hf.imp_left fun he => by
      rw [leverage, Focus.S, ite_eq_right h0, ite_eq_right h3]
      exact (hm.div hd).mono (by penfee [he, hb])
    ruling := hf.imp_left fun he => by
      rw [leverage, Focus.S, ite_eq_right (by decide), ite_eq_left rfl]
      exact ((hm.pow 2).div hd).mono (by penfee [he, hb])
  }

end Flavor

/-! ### Toll identity -/

namespace Aim.Job

variable {a : Aim s}

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q
local notation "A" => Moment.a (a.f.conserved p.mill)
local notation "τ" => toll p.scale (a.f.β p.mill) (lamp p.mill a.f)

variable (H : a.Job k r p)
include H

theorem low_A : Low (k.w 160000) A :=
  (Flavor.long H.built.fine H.allowed).low.mono (Flavor.depth_mem _ _).2

theorem margin : Flavor.Margin k p a.f :=
  Flavor.margin H.built.fine H.allowed

open ZoomCalc.KC (ofK)

omit H in
private theorem rule {t β n a : K} (hβ : β ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0)
    (i : Fin 4) :
    toll t β (ofK (β^2) / (2 * KC.I * ofK n * ofK a)) i * (KC.I * ofK n) =
      ofK (Focus.S (t * β) i / a) := by
  have hb : ofK β ≠ 0 := by simpa
  have h1 : ofK n ≠ 0 := by simpa
  have h2 : ofK a ≠ 0 := by simpa
  have h3 := ExactPrice.I.ne_zero
  unfold toll Focus.S Focus.D
  split_ifs <;>
    simp only [KC.ofK_mul, KC.ofK_pow, KC.ofK_one, KC.ofK_div] <;> field_simp

theorem toll_eq (i) :
    τ i * (KC.I * (W).n) = ofK (a.f.leverage p i) :=
  rule H.porch.boost.ne_zero (Aim.speed H.built.fine H.allowed).1.ne_zero H.low_A.ne_zero i

theorem cheap_toll (i) : Price (k.w 155000) (τ i) := by
  have hd := (ExactPrice.I.mul H.n_exact).low
  rw [(eq_div_iff hd.ne_zero).mpr (H.toll_eq i)]
  exact ((H.margin.cost i).ofK.div hd).mono (by penfee [H.speed_lb])

/-! ### Predicted lane -/

local notation "pred" => fun y i => a.f.leverage p i * Moment.press M' (G y) i

theorem main (y) : Price (k.w 155000) (pred y 0 - 1) := by
  change Price _ ((1 / A) * (M').a - 1)
  rw [div_mul_eq_mul_div, one_mul, div_sub_one H.low_A.ne_zero]
  exact ((H.funded.drift a.f).a.div H.low_A).mono (by penfee [])

omit H in
theorem press_middle {X : Moment} (h : X.Cheap) (g : Mat K)
    {i : Fin 4} (h0 : i ≠ 0) (h3 : i ≠ 3) : Price 0 (X.press g i) := by
  fin_cases i
  · contradiction
  · exact h.T.apply 0
  · exact h.T.apply 1
  · contradiction

omit H in
theorem mask_pred {y i} (hi : i ≠ 0) (h : ∃ j, a.f = .mask j) : pred y i = 0 := by
  obtain ⟨j, hj⟩ := h
  dsimp only
  rw [hj, mask_press, Pi.single_eq_of_ne hi.symm, mul_zero]

variable {y : K4}

theorem ruling (hy : y ∈ (C).yard k) : Price (k.w 155000) (pred y 3) := by
  rcases H.margin.ruling with h | h
  · have hp := (H.funded.adjusted a.f).press
      (neg_nonpos.mpr (k.pos _).le) (H.porch.screen hy).inv
    exact (h.mul (hp.apply 3)).mono (by penfee [])
  · rw [mask_pred (by decide) h]
    exact Price.zero

theorem moderate (hy : y ∈ (C).yard k) (i) : Price 0 (pred y i) := by
  by_cases h0 : i = 0
  · rw [h0, ← sub_add_cancel (pred y 0) 1]
    exact ((H.main y).mono (k.pos _).le).add Price.one
  by_cases h3 : i = 3
  · exact h3 ▸ (H.ruling hy).mono (k.pos _).le
  rcases H.margin.middle i h0 h3 with h | h
  · exact (h.mul (press_middle (H.funded.adjusted a.f) _ h0 h3)).mono (by simp)
  · rw [mask_pred h0 h]
    exact Price.zero

local notation "ℒ" => Focus.lane p.scale (a.f.β p.mill) (lamp p.mill a.f) W

theorem error (m : a.Mime k p) (hy : y ∈ (C).yard k) (i) :
    Price (k.w 155000) (ℒ y i - ofK (pred y i)) := by
  rw [Focus.lane, Focus.tone, ← mul_assoc, H.toll_eq]
  change Price _ (_ * ofK (a.waveK p y i) - ofK (_ * _))
  rw [← KC.ofK_mul, ← KC.ofK_sub, ← mul_sub]
  exact ((H.margin.cost i).mul ((m.close hy).apply i)).ofK.mono (by penfee [])

theorem lane_main (m : a.Mime k p) (hy : y ∈ (C).yard k) :
    Price (k.w 155000) (ℒ y 0 - 1) := by
  rw [← sub_add_sub_cancel _ (ofK (pred y 0)) 1]
  apply (H.error m hy 0).add
  simpa only [KC.ofK_sub, KC.ofK_one] using (H.main y).ofK

theorem lane_mod (m : a.Mime k p) (hy : y ∈ (C).yard k) (i) :
    Price 0 (ℒ y i) := by
  rw [← sub_add_cancel (ℒ y i) (ofK (pred y i))]
  exact ((H.error m hy i).mono (k.pos _).le).add (H.moderate hy i).ofK

theorem lane_rul (m : a.Mime k p) (hy : y ∈ (C).yard k) :
    Price (k.w 155000) (ℒ y 3) := by
  rw [← sub_add_cancel (ℒ y 3) (ofK (pred y 3))]
  exact (H.error m hy 3).add (H.ruling hy).ofK

/-! ### Flash at the anchor -/

theorem flash_band : a.q.z ∈ p.flashBand := by
  rw [Snap.flashBand_eq H.api.rich.tiled H.api.rich.port]
  have h := (H.api.face H.face).band
  unfold Stave.Gear.band at *
  split_ifs at *
  · obtain ⟨l, hl, h1, h2⟩ := h
    exact ⟨l, hl, by linarith only [h1, h2], by linarith only [h1, h2]⟩
  · exact h

omit H in
theorem leaf_clkT (p : Snap s K) (e : Bool) (q : Spot) :
    (p.wing e).leaf e (p.clkT e q) q.l = q.z := by
  cases e <;> simp [Wing.leaf, Snap.clkT, Wing.sign]

theorem anchor : axis a.q.r ∈ (W).S :=
  mem_domain_anchor _ _ _ H.face

omit H in
theorem pad {x : K} (h : High 0 (x - 1)) : 1 / 3 ≤ x := by
  have low : Low 0 (2⁻¹ : K) := by simpa using exact_two.inv.low
  have hx := (_root_.abs_lt.mp (h.abs_lt low)).1
  rw [abs_of_pos (by norm_num : (0 : K) < 2⁻¹)] at hx
  linarith only [hx]

local notation "y₀" => axis a.q.r

theorem flash_jac (i j) :
    (W).jac y₀ i j =
      ofK ((p.wing a.e).frame 0 a.q.z a.q.a i j * Focus.D (a.f.β p.mill) j) := by
  rw [H.hall.jac_exact (mem_yard H.anchor), PoseChart.jac, PoseChart.frame, Z_axis, a_axis,
    PoseChart.boost, KC.cmat_apply, Matrix.mul_diagonal]
  rfl

theorem flash [SW.Theory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    {kind : Which} (hn : kind ≠ .tile)
    {u : Bool → KC} (hl : ∀ o, u o = if o = a.e then lamp p.mill a.f else 0) :
    Flash k p kind (p.clkT a.e a.q) (p.hit a.e a.q) u W y₀ where
  good := H.good
  mem := H.anchor
  center := window_anchor ..
  rep := fun z _ => (price_e z).price
  rep_inv := fun z _ => by simpa only [neg_zero] using (price_e z).inv.price
  tile he := (hn he).elim
  hm _ := by
    have he : u a.e = lamp p.mill a.f := by rw [hl, ite_eq_left rfl]
    have h := H.api.face H.face
    have hy := mem_yard H.anchor
    have hr : (W).rate ≤ k.w 145000 := k.mono (by decide)
    exact ⟨a.e, a.q.z, a.q.a, a.f.β p.mill, {
      place := ⟨h.lit, leaf_clkT .., rfl⟩
      band := H.flash_band
      pad := pad h.pad
      other := by rw [hl]; simp
      ne := H.porch.boost.ne_zero
      rate := hr
      jac := fun _ hz =>
        (H.price_jac (mem_yard (H.wide _ H.anchor (disc_anti hr hz)))).mono (by penfee [])
      frame := H.flash_jac
      cheap i := by rw [he]; exact H.cheap_toll i
      moderate i := by rw [he]; exact H.lane_mod H.mime hy i
      main := by rw [he]; exact H.lane_main H.mime hy
      ruling := by rw [he]; exact H.lane_rul H.mime hy
    }⟩

end Aim.Job
end

/-!
## Calibrating an axis

A common criterion (`Concert`): windows equipped with apertures through
which we can play the response, and suitable windows illuminating
each point on the footprint. This suffices to prime the algorithm,
both the vacuum and optical parts. In this file we prove sufficiency.
-/

section

open ZoomCalc PoseChart Axis DSL
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

abbrev Pulses := Bool → K → Coord K → Pulse KC

/-- Aperture for a window (given pulses on slots). -/
structure Act (k : Key) (r : Stave.Gear) (p : Snap s K) (ct : K)
    (P : Pulses) (F : Set K4) (a : Aim s) (cut : Stave.Cut) : Prop where
  job : a.Job k r p
  ct_clk : IntK (ct - p.clkT a.e a.q)
  on_cut : Button.On ⟨p.stave, ct, P⟩ cut
  allows : ∀ y ∈ (a.window k p).S,
    p.stave.Allows ct cut a.e (a.move p y).z (a.move p y).a
  plays : Button.Plays ⟨p.stave, ct, P⟩ cut (a.window k p)
  subset : p.stave.box ct cut ⊆ F

variable {ct : K}
namespace Act
variable {P : Pulses} {F : Set K4} {a : Aim s} {cut : Stave.Cut} {y : K4}
variable (h : Act k r p ct P F a cut)
include h

theorem box (hy : y ∈ (a.window k p).S) :
    (a.window k p).chart y ∈ p.stave.box ct cut :=
  ⟨_, _, _, h.allows _ hy, a.window_chart ..⟩

end Act

variable {i : Type} [Finite i]

/-- Criterion for priming an axis. -/
structure Concert (k : Key) (r : Stave.Gear) (p : Snap s K) (ct : K)
    (P : Clock i → Pulses) (μ : Bool → Clock i → K4 → KC)
    (range : Set (Clock i)) (F : Clock i → Set K4) (W : Clock i → Set Window) : Prop where
  small : Nat.card i ≤ 23
  size : ∀ κ, (makePlan k range F W).Has κ → κ ≠ 0 ∧ Price (-k.w 101000) κ
  works : Button.Works fun κ => ⟨p.stave, ct, P κ⟩
  footprints (κ x) : NearZ x {z | x ∈ F κ ↔ z ∈ F κ}
  window {κ} : (makePlan k range F W).Has κ → ∀ w ∈ W κ,
    ∃ a cut, Act k r p ct (P κ) (F κ) a cut ∧ w = a.window k p
  illum {κ x} : (makePlan k range F W).Has κ → x ∈ F κ →
    ∃ a : Aim s, a.Job k r p ∧ a.window k p ∈ W κ ∧
      x = p.hit a.e a.q ∧ ct = p.clkT a.e a.q ∧
      ∀ o, μ o κ x = if o = a.e then lamp p.mill a.f else 0
  lifts (o) : Clock.LiftsSeq (μ o)
  dc (o) : μ o 0 = 0

namespace StripSoft
variable {w : Window} {f g : K4 → KC}

theorem zero : StripSoft k w 0 := by
  intro y _
  simp only [Pi.zero_apply, mul_zero]
  exact .const _

theorem sub (hf : StripSoft k w f) (hg : StripSoft k w g) : StripSoft k w (f - g) := by
  intro y hy
  simp only [Pi.sub_apply, mul_sub]
  exact (hf y hy).sub (hg y hy)

theorem smul (hf : StripSoft k w f) (c : KC) : StripSoft k w (c • f) := by
  intro y hy
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact (Hol.const c).mul (hf y hy)

end StripSoft

section

variable (s₀ : Stave K) (ct : K) (U : Set K4)

def unionCut : Stave.Cut :=
  fun e z l => ∃ cut, s₀.Saturated ct cut ∧ s₀.box ct cut ⊆ U ∧ cut e z l

variable {s₀ ct U} {x : K4}

theorem union_box :
    x ∈ s₀.box ct (unionCut s₀ ct U) ↔
      ∃ cut, s₀.Saturated ct cut ∧ s₀.box ct cut ⊆ U ∧ x ∈ s₀.box ct cut := by
  constructor
  · rintro ⟨e,z,a,⟨ht,c,hc,hs,h⟩,rfl⟩
    exact ⟨c,hc,hs,e,z,a,⟨ht,h⟩,rfl⟩
  · rintro ⟨c,hc,hs,e,z,a,⟨ht,h⟩,rfl⟩
    exact ⟨e,z,a,⟨ht,c,hc,hs,h⟩,rfl⟩

theorem union_sat : s₀.Saturated ct (unionCut s₀ ct U) := by
  intro e z a ht h
  obtain ⟨c,hc,hs,h⟩ := union_box.mp h
  exact ⟨c,hc,hs,hc _ _ _ ht h⟩

end

open Raw

variable {P : Clock i → Pulses} {μ : Bool → Clock i → K4 → KC}
    {range : Set (Clock i)} {F : Clock i → Set K4} {W : Clock i → Set Window}
    {κ : Clock i}

local notation "M" => (makePlan k range F W)
local notation "B" => (fun τ => Button.mk p.stave ct (P τ))
local notation "H" => (Hornet.mk (Focus.mk M μ) (Button.horn B))

theorem extra_zero : (M).extra 0 := by
  intro _ _ _ _ _
  rw [Clock.mode_zero]
  exact StripSoft.zero

theorem extra_sub {f g} (hf : (M).Fine f) (hg : (M).Fine g) :
    (M).extra (f - g) := by
  intro _ hr hκ _ hw
  rw [Clock.mode_sub]
  exact (hf.extra _ hr hκ _ hw).sub (hg.extra _ hr hκ _ hw)

theorem extra_smul {f} (hf : (M).Fine f) (c : KC) :
    (M).extra (c • f) := by
  intro _ hr hκ _ hw
  rw [Clock.mode_smul]
  exact (hf.extra _ hr hκ _ hw).smul c

theorem extraM {f} (hf : (M).FineM f) (hκ : (M).Has κ) {w} (hw : w ∈ W κ) :
    Aim.Job.StripM w k (Clock.mode f κ) := by
  intro a b
  simp only [Clock.mode_entry]
  exact (hf a b).extra _ hκ.2 hκ.1 _ hw

/-- Criterion for fine admission via strips. -/
theorem fine {f} (hb : Clock.Band range f)
    (hf : ∀ τ, (M).Has τ → (M).OnFace τ (Clock.mode f τ))
    (hu : ∃ t, UniformZ t f)
    (hw : ∀ τ, (M).Has τ → ∀ w ∈ W τ,
      ∃ a : Aim s, w = a.window k p ∧ StripSoft k w (Clock.mode f τ)) :
    (M).Fine f where
  band := hb
  face := hf
  regular := hu
  soft _ hτ _ h := by
    obtain ⟨_,rfl,hs⟩ := hw _ hτ _ h
    exact Aim.soft hs
  extra := by
    intro _ hr hτ _ h
    obtain ⟨_,_,hs⟩ := hw _ ⟨hτ,hr⟩ _ h
    exact hs

namespace Concert

variable (h : Concert k r p ct P μ range F W)
include h
variable {x : K4} {kind : Which}

theorem cover (hκ : (M).Has κ) (hx : x ∈ F κ) :
    ∃ w ∈ W κ, ∃ z ∈ w.S, w.chart z = x := by
  obtain ⟨a,j,hW,rfl,_⟩ := h.illum hκ hx
  exact ⟨_, hW, _, j.anchor, a.window_anchor ..⟩

theorem indices (hκ : (M).Has κ) (hx : x ∈ F κ) :
    ∃ cut, (B κ).On cut ∧ p.stave.box ct cut ⊆ F κ ∧ x ∈ p.stave.box ct cut := by
  obtain ⟨w,hw,z,hz,rfl⟩ := h.cover hκ hx
  obtain ⟨a,c,j,rfl⟩ := h.window hκ w hw
  exact ⟨c, j.on_cut, j.subset, j.box hz⟩

theorem single_box (hκ : (M).Has κ) :
    p.stave.box ct (unionCut p.stave ct (F κ)) = F κ := by
  ext z
  rw [union_box]
  constructor
  · rintro ⟨_,_,hs,hz⟩; exact hs hz
  · intro hz
    obtain ⟨c,hc,hs,hz'⟩ := h.indices hκ hz
    exact ⟨c,hc.saturated,hs,hz'⟩

theorem respects (hκ : (M).Has κ) {y : MF} (hf : (M).OnFace κ y) (o) :
    (M).OnFace κ ((B κ).op o y) := by
  have hiff : ∀ z, z ∈ (B κ).stave.box (B κ).clk (unionCut p.stave ct (F κ)) ↔ z ∈ F κ :=
    fun z => Set.ext_iff.mp (h.single_box hκ) z
  intro z hz
  refine (h.footprints κ z).mono fun t ht => ?_
  exact (h.works.law _ hκ.1).support union_sat
    (fun v hv => (hf v (mt (hiff v).mpr hv)).choose_spec mem_disc_self)
    o t (fun h' => hz (ht.mpr ((hiff t).mp h')))

theorem read (hκ : (M).Has κ) {y : MF} (hy : Lifts y) (hx : x ∈ F κ) (hz : y x = 0)
    (hr : ∀ z, p.Read ct x z → y z = 0) (o) :
    (B κ).op o y x = 0 := by
  obtain ⟨c,hc,_,e,w,v,hv,rfl⟩ := h.indices hκ hx
  have l := h.works.law _ hκ.1
  refine (l.locality hc hv hy (show Lifts (0 : MF) from .const _) ?_ o).trans ?_
  · intro t ht
    rcases read_or_eq hv.1 ht with rfl | hread
    · exact hz
    · exact hr _ hread
  · rw [(l.linear o).map_zero]
    rfl

theorem in_area (hκ : (M).Has κ) (hx : x ∈ F κ) : x ∈ p.area := by
  obtain ⟨w,hw,z,hz,rfl⟩ := h.cover hκ hx
  obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
  exact j.job.porch.area (Aim.mem_yard hz)

variable [SW.Theory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]

theorem align [ClockTheory] (hn : kind ≠ .tile) :
    (H).Align k p kind ct where
  entropy := Hornet.entropy_of_range k h.small h.size
  lifts := h.lifts
  dc := h.dc
  flash _ hκ x hx := by
    obtain ⟨_,j,hw,rfl,rfl,hl⟩ := h.illum hκ hx
    exact ⟨_, hw, _, j.flash hn hl⟩

theorem calibrated [Axis.Theory] :
    (M).Calibrated (Button.horn B) where
  nonempty := ⟨0, show Price (-k.w 0) (0 : KC) from .zero⟩
  bounded := ⟨_, fun _ hr hκ => (h.size _ ⟨hκ,hr⟩).2⟩
  good _ hκ _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact j.job.good
  cover _ hκ _ := h.cover hκ
  C_safe := Axis.Theory.good_safe h.works.C
  T_safe := Axis.Theory.good_safe h.works.T
  respects _ hκ _ hy _ := ⟨h.respects hκ hy .C, h.respects hκ hy .T⟩
  answers _ hκ _ _ _ hy _ hf _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact (h.works.law _ hκ.1).answers j.on_cut j.job.good j.plays hy hf
  extra_zero := extra_zero
  extra_sub := extra_sub

variable [Stave.ShadeTheory] [RingTheory] [ClockTheory] [Axis.Theory]

theorem driver {U : Set K4} (hu : Avg.Wide (k.w 0) U)
    (hs : ∀ x z, p.Read ct x z → x ∈ U → z ∈ U) :
    (M).Driver U := by
  intro f hf _ τ hτ w hw b hb
  obtain ⟨_,_,j,rfl⟩ := h.window hτ _ hw
  exact j.job.tracks hu (extraM hf hτ hw) hb j.job.good (j.job.closed j.ct_clk hs)
    (ClockTheory.lifts_mode (Axis.Theory.fineM_basic hf).lifts τ)

/-- Joint priming (vacuum, optics) of an axis. -/
theorem primed (hn : kind ≠ .tile) : (H).Primed k p kind ct where
  align := h.align hn
  cal := h.calibrated
  lam _ := id
  extra_smul _ := extra_smul
  weather g hr hs hneg ht := ⟨hr, hs, hneg, by
    intro _ hκ _ hw Λ hΛ
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact j.job.fits (fun x => ⟨_, hr.choose_spec.hol x⟩) hneg ht hΛ⟩
  range := h.size
  in_area _ hκ _ := h.in_area hκ
  maps _ hκ _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact fun _ hy => j.subset (j.box hy)
  read _ hκ _ _ hy _ hx hz hr :=
    ⟨h.read hκ hy hx hz (hr hn) .C, h.read hκ hy hx hz (hr hn) .T⟩
  bounds _ hκ _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact ⟨j.job.bounds, k.mono (by decide)⟩
  wide _ hu _ hκ _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact j.job.wide_local hu
  closed _ _ hs _ hκ _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact j.job.closed j.ct_clk (hs hn)
  driver _ hu hs := h.driver hu (hs hn)
  clean _ hκ _ hw := by
    obtain ⟨_,_,j,rfl⟩ := h.window hκ _ hw
    exact fun _ hz hc => j.job.clean hz (hc hn)

end Concert
end

/-!
## Calibration of the hard and mask axes

Here we apply the calibration criterion (`Concert`) to each
of the two algorithms described in Theory. This yields the priming
theorems and the strip-based admission rules.
-/

section

open ZoomCalc Axis PoseChart DSL
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}
variable {ct cm : K}

namespace Aim.Job
section

variable {a : Aim s} {P : Pulses} {F : Set K4} {cut : Stave.Cut}
local notation "W" => a.window k p
local notation "M" => a.move p

/-- Verify playability by matching the pulse at each spot.
`ref` is the reference tone on each ruling. -/
theorem plays (J : a.Job k r p)
    (allows : ∀ y ∈ (W).S, p.stave.Allows ct cut a.e (M y).z (M y).a)
    (virtual : ¬a.f.secular → ∀ y ∈ (W).S,
      P a.e (M y).z (M y).a = ((W).pixel y).virtual)
    {ref : K4 → KC}
    (along : a.f.secular → ∀ y ∈ (W).S,
      P a.e (M y).z (M y).a = (W).toned y (ref y))
    (hne : ∀ y, ref y ≠ 0)
    (constant : ∀ y t, ref (slide y t) = ref y) :
    Button.Plays ⟨p.stave, ct, P⟩ cut W where
  plugged _ _ _ h := (no_plug h).elim
  virtual hv y hy := by
    refine ⟨a.e, _, _, allows y hy, rfl, rfl, ?_, ?_⟩
    · exact congrArg Pulse.point (virtual (sec_false.mp hv) y hy)
    · exact congrArg Pulse.emit (virtual (sec_false.mp hv) y hy)
  along hv y hy _ h := by
    rw [rail_eq h]
    refine ⟨a.e, (M y).z, (M y).l, ?_,
      fun _ _ => curve_hit _, fun _ _ => curve_taper _,
      J.lined hy, ref y, hne _, ?_⟩
    · intro t ht
      have u := allows (slide y t) ((J.rail hy).maps ht)
      rw [move_slide] at u
      exact u
    · intro t ht
      have u := along (sec hv) (slide y t) ((J.rail hy).maps ht)
      rw [move_slide, constant] at u
      exact u

end

end Aim.Job

/-! ### Hard axis -/

/-- Index a window in play. -/
structure Cue (k : Key) (r : Stave.Gear) (p : Snap s K) (ct cm : K)
    (e : Bool) (i : s.Lane) (h : Label) (q : Spot) (pin : Bool → K) : Prop where
  job : Aim.Job k r p ⟨e, .hard i h, q, pin⟩
  active : Active p.mill.tests h
  clkT : IntK (ct - p.clkT e q)
  clkM : IntK (cm - p.clkM e q)

namespace Cue

variable {e : Bool} {i : s.Lane} {h : Label} {q : Spot} {pin : Bool → K}

local notation "a" => (Aim.mk e (Flavor.hard i h) q pin : Aim s)
local notation "W" => Aim.window a k p
local notation "C" => Aim.chart a p

local notation "M" => Aim.move a p

variable (c : Cue k r p ct cm e i h q pin)
include c

theorem takes : s.Takes i h := c.job.allowed.2

theorem mem : W ∈ (hPlan k p ct cm).windows h.band :=
  ⟨h, rfl, e, i, c.takes, q, c.job.live, c.clkT, c.clkM, pin, rfl⟩

theorem fit (y) : p.fit e ((W).chart y) ct cm (M y) := by
  refine ⟨rfl, ?_, ?_⟩
  · have eT : p.clkT e (M y) = p.clkT e q := (a).clkT_move p y
    rw [eT]
    exact c.clkT
  · have eM : p.clkM e (M y) = p.clkM e q := (a).clkM_move p y
    rw [eM]
    exact c.clkM

theorem allows (y) (hy : y ∈ (W).S) :
    p.stave.Allows ct (hCut p cm e i) e (M y).z (M y).a :=
  h_allows (c.fit y) (c.job.move_live hy)

theorem foot {y} (hy : y ∈ (W).S) :
    p.hardFoot e i ((W).chart y) ct cm :=
  ⟨_, c.fit y, c.job.move_live hy⟩

variable (hP : Plating k p)
include hP

theorem pulse {y} (hy : y ∈ (W).S) :
    (hButton p ct cm h.band).pulse e (M y).z (M y).a =
      oscillate ((W).pixel y) h ((W).e y) := by
  rw [c.job.pixel hy]
  exact hP.h_pulse c.active c.takes (c.fit y) (c.job.move_live hy)

theorem act :
    Act k r p ct (hButton p ct cm h.band).pulse ((hPlan k p ct cm).face h.band)
      a (hCut p cm e i) where
  job := c.job
  ct_clk := c.clkT
  on_cut := hP.h_on ct cm e c.active c.takes
  allows := c.allows
  plays := by
    refine c.job.plays c.allows ?_ (ref := fun _ => 1) ?_ (fun _ => one_ne_zero) (fun _ _ => rfl)
    · intro hv y hy
      exact (c.pulse hP hy).trans (ite_eq_right (show ¬h.Vertex from hv))
    · intro hv y hy
      simpa only [oscillate, ite_eq_left (show h.Vertex from hv), Window.toned, div_one, one_div]
        using c.pulse hP hy
  subset _ hx := ⟨h, rfl, e, i, c.takes, h_box.mp hx⟩

end Cue

namespace Arsenal

variable (H : Arsenal k r p)
include H

omit H in
theorem loop (t : K) : IntK (t - t) := by rw [sub_self]; exact .zero

variable {x : K4} {e : Bool}

theorem exact_hard {i} (h : p.hardFoot e i x ct cm) :
    ∃ q, p.live e i q ∧ x = p.hit e q ∧ ct = p.clkT e q ∧ cm = p.clkM e q := by
  obtain ⟨q,hf,hl⟩ := h
  obtain ⟨q',d,_,ht⟩ := H.api.exact_fit (H.api.face hl.1).lit hf
  exact ⟨_, (d.lane i).live.mp hl, ht⟩

theorem exact_mask (h : p.maskFoot e x ct) :
    ∃ q, p.face e q ∧ x = p.hit e q ∧ ct = p.clkT e q := by
  obtain ⟨q,hx,ht,hl⟩ := h
  obtain ⟨q',d,_,hx',ht',_⟩ := H.api.exact_fit (H.api.face hl).lit ⟨hx,ht,loop _⟩
  exact ⟨_, d.face.mp hl, hx', ht'⟩

local notation "M" => hPlan k p ct cm

variable [PorchTheory] [SpotTheory]

theorem cue {i q h} (pin) (ha : Active p.mill.tests h) (hs : s.Takes i h)
    (hl : p.live e i q) (ht : IntK (ct - p.clkT e q)) (hm : IntK (cm - p.clkM e q)) :
    Cue k r p ct cm e i h q pin :=
  ⟨Aim.job H.built ⟨⟨ha.1,hs⟩,hl⟩, ha, ht, hm⟩

theorem window_cue {κ w} (hκ : (M).Has κ) (hw : w ∈ (M).windows κ) :
    ∃ h e i q pin, Cue k r p ct cm e i h q pin ∧
      κ = h.band ∧ w = Aim.window ⟨e, .hard i h, q, pin⟩ k p := by
  obtain ⟨h, rfl, e, i, hs, q, hl, ht, hm, pin, rfl⟩ := hw
  exact ⟨_,_,_,_,_, H.cue pin ((hPlan_has_band ..).mp hκ) hs hl ht hm, rfl,rfl⟩

theorem h_fine {y} (hb : Clock.Band (M).range y)
    (hf : ∀ κ, (M).Has κ → (M).OnFace κ (Clock.mode y κ))
    (hu : ∃ t, UniformZ t y)
    (hs : ∀ h, Active p.mill.tests h → p.HSoft k ct cm h (Clock.mode y h.band)) :
    (M).Fine y :=
  fine (p := p) hb hf hu fun _ hκ _ hw => by
    obtain ⟨_,_,_,_,_,c,rfl,rfl⟩ := H.window_cue hκ hw
    exact ⟨_, rfl, c.job.hard_strip c.clkT c.clkM (hs _ c.active)⟩

variable [Stave.ShadeTheory]

theorem h_concert :
    Concert k r p ct (fun κ => (hButton p ct cm κ).pulse) (hLight p ct cm)
      (M).range (M).face (M).windows where
  small := by simp
  size _ hκ := by
    obtain ⟨h, ha, rfl⟩ := (hPlan_has k p ct cm _).mp hκ
    exact ⟨mt Label.band_eq_zero.mp ha.1, h.price_band.mono (by penfee [])⟩
  works := H.h_works ct cm
  footprints := h_face_near H.built.ready ct cm
  window hκ _ hw := by
    obtain ⟨_,_,_,_,_,c,rfl,rfl⟩ := H.window_cue hκ hw
    exact ⟨_, _, c.act H.plating, rfl⟩
  illum hκ hx := by
    obtain ⟨h, rfl, e, i, hs, hf⟩ := hx
    have ha := (hPlan_has_band k p ct cm _).mp hκ
    obtain ⟨q, hl, rfl, rfl, rfl⟩ := H.exact_hard hf
    have c := H.cue 0 ha hs hl (loop _) (loop _)
    exact ⟨_, c.job, c.mem, rfl, rfl, H.hard_light ha hs ⟨rfl,loop _,loop _⟩ hl⟩
  lifts := H.h_lamp ct cm
  dc := H.hard_dc ct cm

end Arsenal

/-! ### Mask axis -/

open ZoomCalc.KC

theorem m_speed (m : Mill s K) (j : K) :
    ofK ((Flavor.mask j).ν m) = ofK j * ofK ((Flavor.mask 1).ν m) := by
  rw [← KC.ofK_mul]
  unfold Flavor.ν
  congr 1
  ring

theorem m_lamp_shift (m : Mill s K) (j : K) :
    mLamp m / ofK j = lamp m (.mask j) := by
  unfold mLamp lamp
  rw [div_div, m_speed m j]
  simp only [Flavor.β, Flavor.conserved]
  congr 1
  ring

theorem Sheet.pixel_shift (d : Sheet) (δ β ν ν' vel m shadow)
    (j : KC) (h : ofK ν' = j * ofK ν) :
    (d.pixel δ β ν vel m shadow).shift j⁻¹ = d.pixel δ β ν' vel m shadow := by
  unfold Sheet.pixel Pixel.shift
  rw [h]
  congr 1
  · simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [mul_pow, mul_inv, inv_pow]

theorem m_along (p : Snap s K) (j : K) (e q) :
    (mPixel p e q).along.shift (ofK j)⁻¹ = ((Flavor.mask j).pixel p 0 e q).along := by
  rw [← Pixel.shift_along, mPixel]
  simp only [Flavor.pixel, Flavor.model_mask]
  exact congrArg Pixel.along (Sheet.pixel_shift _ _ _ _ _ _ _ _ _ (m_speed p.mill j))

namespace Aim.Job

variable {κ : Clock (Fin 1)} {e : Bool} {q : Spot} {pin : Bool → K}
local notation "a" => (Aim.mk e (Flavor.mask (κ 0)) q pin : Aim s)
local notation "W" => Aim.window a k p
local notation "M" => Aim.move a p

variable (J : Job k r p ⟨e, .mask (κ 0), q, pin⟩)
variable (ht : IntK (ct - p.clkT e q))
include J ht

theorem mask_allows (y) (hy : y ∈ (W).S) :
    p.stave.Allows ct (mCut e) e (M y).z (M y).a :=
  ⟨J.through ht hy, rfl⟩

theorem mask_toned (hP : Plating k p) (y) (hy : y ∈ (W).S) :
    (mButton p ct κ).pulse e (M y).z (M y).a = (W).toned y ((W).e y) := by
  have he : (W).e y ≠ 0 := (price_e y).ne_zero
  rw [Window.toned, div_self he, Pulse.tone_one, J.pixel hy]
  have hy' := J.through ht hy
  exact (hP.m_pulse (q := M y) J.allowed hy'.2 hy'.1).trans (m_along ..)

theorem mask_act (hP : Plating k p) :
    Act k r p ct (mButton p ct κ).pulse ((mPlan k p ct).face κ) a (mCut e) where
  job := J
  ct_clk := ht
  on_cut := hP.m_on ct e J.allowed
  allows := J.mask_allows ht
  plays := by
    refine J.plays (J.mask_allows ht) (fun hv => (hv trivial).elim)
      (fun _ => J.mask_toned ht hP) (fun y => (price_e y).ne_zero) ?_
    intro y t
    change KC.wave (κ 0 * (a).mask p (slide y t)) = KC.wave (κ 0 * (a).mask p y)
    rw [mask, trans_slide]
    rfl
  subset _ hx := ⟨e, m_box.mp hx⟩

end Aim.Job

namespace Arsenal

variable (H : Arsenal k r p)
include H
local notation "M" => mPlan k p ct

variable [PorchTheory] [SpotTheory]

theorem m_job {κ w} (hκ : (M).Has κ) (hw : w ∈ (M).windows κ) :
    ∃ e q pin,
      IntK (ct - p.clkT e q) ∧ Aim.Job k r p ⟨e, .mask (κ 0), q, pin⟩ ∧
        w = Aim.window ⟨e, .mask (κ 0), q, pin⟩ k p := by
  obtain ⟨e,q,hf,ht,pin,rfl⟩ := hw
  exact ⟨_, _, _, ht, Aim.job H.built ⟨hκ.2, hf⟩, rfl⟩

theorem m_fine {y} (hb : Clock.Band (M).range y)
    (hf : ∀ κ, (M).Has κ → (M).OnFace κ (Clock.mode y κ))
    (hu : ∃ t, UniformZ t y)
    (hs : ∀ j, Alive k j → p.MSoft k ct j (Clock.mode y (fun _ => j))) :
    (M).Fine y :=
  fine (p := p) hb hf hu fun κ hκ _ hw => by
    obtain ⟨_,_,_,ht,j,rfl⟩ := H.m_job hκ hw
    have h := hs _ hκ.2
    rw [show (fun _ => κ 0) = κ from funext fun _ => congrArg κ (Subsingleton.elim ..)] at h
    exact ⟨_, rfl, j.mask_strip ht h⟩

variable [Stave.ShadeTheory]

theorem m_concert :
    Concert k r p ct (fun κ => (mButton p ct κ).pulse) (mLight p ct)
      (M).range (M).face (M).windows where
  small := by simp
  size κ hκ := by
    have ha : Alive k (κ 0) := hκ.2
    refine ⟨fun h => ha.1 (congrFun h 0), price_pi_iff.mpr fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact ha.2.2
  works := H.m_works ct
  footprints := m_face_near H.built.ready ct
  window hκ _ hw := by
    obtain ⟨_,_,_,ht,j,rfl⟩ := H.m_job (ct := ct) hκ hw
    exact ⟨_, _, j.mask_act ht H.plating, rfl⟩
  illum {κ} _ hκ hx := by
    obtain ⟨e,hf⟩ := hx
    obtain ⟨q,hq,rfl,rfl⟩ := H.exact_mask hf
    refine ⟨⟨e, .mask (κ 0), q, 0⟩, Aim.job H.built ⟨hκ.2,hq⟩,
      ⟨e,q,hq,loop _,0,rfl⟩, rfl, rfl, fun o => ?_⟩
    rw [H.mask_light κ (loop _) hq o, m_lamp_shift]
  lifts := H.m_lamp ct
  dc := H.mask_dc ct

end Arsenal

/-! ### Priming -/

namespace Arsenal

variable (H : Arsenal k r p)
include H
variable [PorchTheory] [SpotTheory] [Stave.ShadeTheory]
  [SW.Theory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
  [RingTheory] [ClockTheory] [Axis.Theory]

theorem h_primed (ct cm) : (hard k p ct cm).Primed k p .hard ct :=
  (H.h_concert (ct := ct) (cm := cm)).primed (kind := .hard) (by nofun)

theorem m_primed (ct) : (mask k p ct).Primed k p .mask ct :=
  (H.m_concert (ct := ct)).primed (kind := .mask) (by nofun)

end Arsenal
end

/-!
## Hard waves: calibration of the data

Strip off carrier, taper and frame. The resulting stroke is
*constant along each ruling*, up to the optional solo drive.
This enables the `Pale` test on clean apertures. We also
verify the field slice for these inputs.
-/

section

open ZoomCalc PoseChart DSL Axis Filter
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

section
variable (p) (f : Fog s) (d : Drum KC) (u : Ink K KC) (n : Nib s) (j : Bool → ℕ)

def beam (q : Spot) : KC :=
  KC.ofK (p.stave.glow n.wing q.z q.l * (p.badge n.wing n.lane q).glow)

def stroke (q : Spot) : KC :=
  let g := p.record n.wing n.lane q
  beam p n q * (g.dial f n d * g.extra f n u j)

end

variable {ct cm : K} {f : Fog s} {d : Drum KC} {u : Ink K KC} {n : Nib s} {j : Bool → ℕ}

namespace Stroke

theorem beam_slide (q : Spot) (t : K) : beam p n (q.slide t) = beam p n q := rfl

theorem price_beam (hp : p.SpotAPI k r) (n : Nib s) (q) : Price 0 (beam p n q) := by
  have bg := SlotAperture.price_of_mem (hp.badge n.wing n.lane q).glow
  have gg := p.stave.price_glow n.wing q.z q.l
  simpa only [beam, zero_add] using (gg.mul bg).ofK

theorem constant (hs : n.solo ≠ true) (q : Spot) (t : K) :
    stroke p f d u n j (q.slide t) = stroke p f d u n j q := by
  simp only [stroke, Snap.record, Snap.sample, ite_eq_right (show s.solo n.lane ≠ true from hs)]
  rfl

theorem solo_dial (hs : n.solo = true) (g : Glyph) :
    g.dial f n d =
      d n.lane n.wing n.i n.neg * f.char n.lane n.label := by
  simp [Glyph.dial, hs, Glyph.twist, show s.solo n.lane = true from hs]

theorem blank (hs : n.solo = true) (q : Spot) (t : K) :
    stroke p f d u n 0 (q.slide t) = stroke p f d u n 0 q := by
  simp [stroke, solo_dial hs, Glyph.extra, beam_slide]

theorem unit (g : Glyph) (o) : g.extra f n u (MI.basis o) = g.spot f n u o := by
  rw [Glyph.extra, Finset.prod_eq_single o]
  · simp
  · intro o' _ ho'
    rw [MI.basis_ne ho']
    simp
  · simp

theorem solo_spot (hp : p.SpotAPI k r) (hs : n.solo = true) {q : Spot}
    (hf : p.face n.wing q) (o) :
    (p.record n.wing n.lane q).spot f n u o = p.drive u n.lane n.wing o q.z q.l q.r := by
  rw [Glyph.spot, ite_eq_left hs]
  simp only [Snap.record, Snap.sample, ite_eq_left (show s.solo n.lane = true from hs),
    (hp.face hf).light, flare]
  rw [K.smoothTransition.one_of_one_le (by norm_num)]
  simp only [KC.ofK_one, KC.one_re, one_mul]
  rfl

variable [ArcTheory]

theorem along (hp : p.SpotAPI k r) (hn : n.Takes j) {q : Spot}
    (hf : p.face n.wing q) (hq : ∀ᶠ t in nhdsZ q.r, p.face n.wing (q.slide t))
    {b} (hb : p.Pale b u d (p.hit n.wing q)) :
    ∃ v, HasDifZ (fun t => stroke p f d u n j (q.slide t)) q.r 1 v ∧ Price b v := by
  by_cases hs : n.solo = true
  swap
  · simp only [constant hs]
    exact ⟨0, .const _, .zero⟩
  rcases hn.2.2 hs with rfl | ⟨rfl,-⟩
  swap
  · simp only [blank hs]
    exact ⟨0, .const _, .zero⟩
  -- Solo drive.
  let drive := p.drive u n.lane n.wing n.neg q.z q.l
  let dial := d n.lane n.wing 0 n.neg
  let lit := beam p n q * f.char n.lane n.label
  obtain ⟨hd,hbill⟩ := hb.test n.wing q.z q.a rfl hf n.lane hs n.neg
  have hd' := (show HolAt drive q.r from hd).hasDifZ 1
  have hl : Price 0 lit := by
    have hchar : Price 0 (f.char n.lane n.label) := Price.wave _
    simpa only [lit,zero_add] using (price_beam hp n q).mul hchar
  refine ⟨lit * (dial * difZ drive q.r 1), ?_, (hl.mul hbill).mono (by rw [zero_add])⟩
  have h := (HasDifZ.const (lit * dial)).mul hd'
  rw [zero_mul, zero_add, mul_assoc lit dial (difZ drive q.r 1)] at h
  refine h.congr (hq.mono fun t ht => ?_)
  simp only [stroke, beam_slide, solo_dial hs, unit, solo_spot hp hs ht, hn.1 hs]
  change beam p n q * f.char _ _ * dial * drive t =
    beam p n q * (dial * f.char _ _ * drive t)
  rw [mul_comm dial _, ← mul_assoc, ← mul_assoc]

end Stroke

/-- Conditions on seed at a window. -/
def Dyed (k : Key) (p : Snap s K) (d : Drum KC) (u : Ink K KC)
    (w : Window) (s₀ : MF) : Prop :=
  w.Sliced s₀ ∧ ∀ b, ∀ y ∈ w.S,
    p.Pale (b + k.w 900000) u d (w.chart y) → w.Pale y s₀ b

namespace Aim.Job

variable {a : Aim s}
local notation "W" => a.window k p
local notation "C" => a.chart p
variable {s₀ : MF}
variable (H : a.Job k r p)
include H

theorem slide_near {y} (hy : y ∈ (W).S) :
    ∀ᶠ t in nhdsZ (y 3), slide y t ∈ (W).S :=
  (H.rail hy).near.mono fun _ ht => (H.rail hy).maps ht

theorem dyed_zero [ArcTheory] (hz : ∀ y ∈ (W).S, s₀ ((W).chart y) = 0) :
    Dyed k p d u W s₀ := by
  have hy0 : ∀ y ∈ (W).S, (W).Y s₀ y = 0 := by
    intro y hy
    simp only [Window.Y, Window.metric, hz y hy, mul_zero, zero_mul, smul_zero]
  have hl (y) (hy : y ∈ (W).S) : (W).label s₀ y = 0 := by
    rw [Window.label, hy0 y hy, (SW.lin_readTT ..).map_zero, smul_zero]
  constructor
  · intro y hy
    rw [hy0 y hy]
    exact SW.slice_zero _
  intro b y hy hb
  apply Window.Chroma.pale
  have hc := hb.clean
  refine ⟨H.clean_taper hy hc, ?_, fun _ h => (no_plug h).elim, ?_⟩
  · rw [Window.rest, hy0 y hy, hl y hy, Window.render, (SW.lin_writeTT ..).map_zero]
    simp
  · intro _ _ h
    rw [rail_eq h]
    exact ⟨H.clean_curve hy hc,
      (HasDifZ.const 0).congr ((H.slide_near hy).mono fun _ ht => (hl _ ht).symm)⟩

theorem dyed_render [SW.Theory] [ArcTheory] (hv : a.f.secular)
    {t : K4 → SW.Lane KC}
    (he : ∀ y ∈ (W).S, (W).Y s₀ y = (W).render y (t y))
    (along : ∀ b, ∀ y ∈ (W).S, p.Pale b u d ((W).chart y) →
      ∃ v, HasDifZ (fun z => t (slide y z)) (y 3) 1 v ∧ Price b v) :
    Dyed k p d u W s₀ := by
  have hl (y) (hy : y ∈ (W).S) : (W).label s₀ y = t y := by
    rw [Window.label, he y hy, Window.render, (SW.lin_readTT ..).map_smul,
      (H.frame hv (mem_yard hy)).read_write, inv_smul_smul₀ (H.amp_ne (mem_yard hy))]
  constructor
  · intro y hy
    rw [he y hy]
    exact ((H.frame hv (mem_yard hy)).tt_writeTT _).slice.smul _
  intro b y hy hb
  obtain ⟨v,hd,hv'⟩ := along _ _ hy hb
  refine ⟨v, ⟨H.clean_taper hy hb.clean, ?_, fun _ h => (no_plug h).elim, ?_⟩, ?_⟩
  · rw [Window.rest, ite_eq_left ((a.window_secular ..).mpr hv), hl y hy, he y hy, sub_self]
  · intro _ _ h
    rw [rail_eq h]
    exact ⟨H.clean_curve hy hb.clean,
      hd.congr ((H.slide_near hy).mono fun _ ht => (hl _ ht).symm)⟩
  · exact ((H.exact_b hv).inv.price.smul hv').mono (by penfee [H.speed_ub])

end Aim.Job

section

variable {w : Window} {y : K4}

def unit (i : Fin 2) : SW.Lane KC :=
  fun j => if j = i then 1 else 0

theorem price_unit (i : Fin 2) : Price 0 (unit i) :=
  price_pi_iff.mpr fun j => by
    unfold unit
    split
    · exact .one
    · exact .zero

theorem render_unit (x : KC) (i : Fin 2) :
    w.render y (x • unit i) = x • w.amp y • w.h y i := by
  rw [Window.render, (SW.lin_writeTT _).map_smul, smul_comm]
  simp [SW.writeTT, unit]

theorem Y_back (hj : (w.jac y).det ≠ 0) (hs : w.scale ≠ 0) (m : KM) :
    (w.pixel y).Y ((w.pixel y).back m) = m := by
  have hm := Matrix.nonsing_inv_mul (w.jac y) (isUnit_iff_ne_zero.mpr hj)
  simp only [Pixel.Y, Pixel.back, Window.pixel]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ hs, mul_assoc, mul_assoc,
    hm, mul_one, ← mul_assoc, ← Matrix.transpose_mul, hm, Matrix.transpose_one,
    one_mul]

theorem thread_render {s₀ : MF} {x : KC} {i : Fin 2}
    (hj : (w.jac y).det ≠ 0) (hs : w.scale ≠ 0) (he : w.e y ≠ 0)
    (h : s₀ (w.chart y) = (w.e y * x) • thread (w.pixel y) i) :
    w.Y s₀ y = w.render y (x • unit i) := by
  change (w.e y)⁻¹ • (w.pixel y).Y (s₀ (w.chart y)) = _
  rw [h, (Pixel.linear_Y _).map_smul, thread, Y_back hj hs, render_unit, mul_smul,
    inv_smul_smul₀ he]
  rfl

end

/-! ### Writing a spot -/

namespace Cue

variable {q : Spot} {pin : Bool → K}
variable (c : Cue k r p ct cm n.wing n.lane n.label q pin)

local notation "a" => (Aim.mk n.wing (Flavor.hard n.lane n.label) q pin : Aim s)
local notation "W" => Aim.window a k p
local notation "M" => Aim.move a p
local notation "wrt" => write p ct cm f d u n j
local notation "σ" => fun y => Window.taper W y * stroke p f d u n j (M y)
local notation "pol" => Paint.pol (p.mill.paint n.lane) n.i

include c

theorem ribbon_eq {y} (hy : y ∈ (W).S) :
    ribbon p n (M y) = thread ((W).pixel y) pol := by
  rw [c.job.pixel hy]
  rfl

omit c in
theorem scalar_eq (y) :
    p.baseScalar n.wing n.lane n.label 0 (M y) =
      (W).e y * (W).taper y * beam p n (M y) := by
  rw [Snap.baseScalar, dotProduct_zero, KC.wave_zero, one_mul,
    mul_assoc ((p.wing n.wing).fringe _), KC.ofK_mul, beam, mul_assoc ((W).e _)]
  rfl

theorem aligned (h : Loom k p) (hn : n.Active)
    (hf : p.Periodic f.trial) (hu : p.Periodic u)
    {y} (hy : y ∈ (W).S) :
    wrt (0, (W).chart y) =
      ((W).e y * σ y) • thread ((W).pixel y) pol := by
  rw [h.read hn hf hu (c.fit y) (c.job.move_live hy), scalar_eq, c.ribbon_eq hy]
  dsimp only [stroke]
  rw [← mul_smul, mul_comm (_ * Glyph.extra ..), mul_assoc, mul_assoc]

variable [ArcTheory]

theorem along (hn : n.Takes j) {y} (hy : y ∈ (W).S)
    {b} (hp : p.Pale b u d ((W).chart y)) :
    ∃ v, HasDifZ (fun t => σ (slide y t)) (y 3) 1 v ∧ Price b v := by
  have hnear : ∀ᶠ t in nhdsZ (y 3), p.face n.wing ((M y).slide t) :=
    (c.job.slide_near hy).mono fun t ht => by
      rw [← Aim.move_slide]
      exact (c.job.move_live ht).1
  obtain ⟨v,hv,hp'⟩ := Stroke.along (f := f) c.job.api hn (c.job.move_live hy).1 hnear hp
  have ht : ∀ᶠ t in nhdsZ (y 3), (W).taper (slide y t) = 1 :=
    c.job.clean_curve hy hp.clean
  change HasDifZ _ (y 3) 1 v at hv
  refine ⟨v,hv.congr (ht.mono fun t ht => ?_),hp'⟩
  simp only [Aim.move_slide,ht,one_mul]

theorem dyed_aligned [FourierTheory] [SW.Theory] (h : Loom k p) (hn : n.Takes j)
    (hf : p.Periodic f.trial) (hu : p.Periodic u) :
    Dyed k p d u W (Clock.mode wrt n.label.band) := by
  classical
  apply c.job.dyed_render (t := fun y => σ y • unit pol) (nib_vertex n)
  · intro y hy
    apply thread_render (c.job.jac_ne (Aim.mem_yard hy)) c.job.exact_scale.ne_zero
      (Aim.price_e _).ne_zero
    rw [mode_write n.label.whole_band, ite_eq_left rfl]
    exact c.aligned h hn.1 hf hu hy
  · intro b y hy hb
    obtain ⟨v,hv,hp⟩ := c.along (f := f) hn hy hb
    refine ⟨v • unit pol, (hv.smul' (.const _)).congr_value ?_,
      (hp.smul (price_unit _)).mono (by rw [add_zero])⟩
    simp

end Cue

namespace Arsenal

variable (H : Arsenal k r p)
include H

variable [SW.Theory] [ArcTheory] [FourierTheory] [Stave.ShadeTheory]
  [SpotTheory] [PorchTheory]

theorem dyed (hn : n.Takes j) (hf : p.Periodic f.trial) (hu : p.Periodic u)
    {κ w} (hκ : (hPlan k p ct cm).Has κ) (hw : w ∈ (hPlan k p ct cm).windows κ) :
    Dyed k p d u w (Clock.mode (write p ct cm f d u n j) κ) := by
  obtain ⟨h,e,i,q,pin,c,rfl,rfl⟩ := H.window_cue hκ hw
  by_cases ha : h = n.label ∧ e = n.wing ∧ i = n.lane
  · obtain ⟨rfl,rfl,rfl⟩ := ha
    exact c.dyed_aligned H.loom hn hf hu
  refine c.job.dyed_zero fun y hy => ?_
  rw [mode_write hκ.1]
  split
  · rename_i he
    by_contra hne
    exact ha ⟨Label.band_injective he, H.lane_unique (c.foot hy) (write_foot hne)⟩
  · rfl

variable [TransferTheory] [FilterTheory] [ElemTheory]
    [RingTheory] [ClockTheory] [Axis.Theory]

theorem jacket : Jacket k p where
  toPlating := H.plating
  toLoom := H.loom
  h_primed := H.h_primed
  m_primed := H.m_primed
  h_fine _ _ := H.h_fine
  m_fine _ := H.m_fine
  sliced := by
    intro _ _ _ _ _ _ hn hf hu _ _ hκ _ hw
    exact (H.dyed hn hf hu hκ hw).1
  pale := by
    intro _ _ _ _ _ _ _ _ hn hf hu _ hκ _ hw _ hy
    exact (H.dyed hn hf hu hκ hw).2 _ _ hy

end Arsenal

/-! ### Assembly -/

omit [Zoom] in
theorem provide
    [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    [FourierTheory] [ClockTheory] [SW.Theory] [Axis.Theory]
    [RingTheory] [Stave.ShadeTheory] [ButtonTheory]
    [SpotTheory] [PorchTheory] : Theory where
  jacket hp := by
    obtain ⟨_, hb⟩ := hp.built
    exact (arsenal hb).jacket
  lantern hp := Metal.lantern hp
  jewelry hp hm := Jewelry.build hp hm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Armor.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor
