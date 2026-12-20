module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.SoloLane
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.CoverCharge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

local instance : (⊤ : Obs z.G).q.Small Quota := inferInstanceAs (z.G.Small Quota)

abbrev castBox (x : ℝˢ) := Πₕ _ : Quota, z.V x

/-- Relation given by cart zone (expected mask realization). -/
def castCart (c : Quote) (f : z.cfg.Cart) : (z.castBox c.x ×ₕ z.V c.y).Sub :=
  (z.castBox c.x ×ₕ z.V c.y).hull (z.cartzone c f)

omit [Spectrum.WAPI] [z.Starry] in
lemma den_box (x y) : (z.castBox x ×ₕ z.V y).den = ⊥ := by
  apply den_prod _ rfl
  exact Zone.pi_bot

omit [Spectrum.WAPI] in
lemma box_dim (h : z.cfg.Strip x) : (z.castBox x).dim =
    z.G.res (hcard Quota) * (z.base.unit * z.G.res x) := by
  rw [castBox,HX.Obj.dim_pi (fun _ : Quota => z.V x),Scale.sum_const,z.sheet_dim h]

variable (sale : z.NilSale) {c : Quote} {f : z.cfg.Cart}
    (hc : z.cfg.Client c) (hf : z.cfg.Filled c f)
include sale hc hf

omit [Spectrum.WAPI] in
lemma castCart_zone : (z.castCart c f).zone = z.cartzone c f := by
  obtain ⟨x,y⟩ := hc.wide rfl
  apply hull_eq (z.den_box ..)
  have en : (z.castBox c.x).num = Zone.pi (fun _ : Quota => z.sheets.v c.x) :=
    HX.Obj.pi_num
  refine (z.cartzone_le sale hc hf).trans (le_of_eq ?_)
  exact (congrArg₂ Zone.prod
    (en.trans (by rw [z.axis_width x.1]))
    (z.axis_width y.1)).symm

omit [Spectrum.WAPI] in
lemma castCart_dim :
    (z.castBox c.x).dim + (z.V c.y).dim - (z.X c.s).dim ≤ (z.castCart c f).dim := by
  obtain ⟨x,y⟩ := hc.wide rfl
  rw [z.box_dim x.1.strip,z.sheet_dim y.1.strip,z.sheet_dim (z.lamp_live hc.live).mu,
    mul_left_comm, ←mul_add,←mul_sub,
    Sub.dim,z.castCart_zone sale hc hf,z.den_box,Zone.dim_bot,sub_zero]
  exact z.cartzone_dim sale hc hf

/-- Mask law on sample pairs from cable. -/
lemma castCart_lane (a : (z.castBox c.x).El ⊤) (b : (z.V c.y).El ⊤)
    (m : a.pair b ∈ₕ z.castCart c f)
    (i : Quota) (mute : ∀ j, j ≠ i → a.eval j = 0) :
    z.br c.s (f i) (z.ev c.s c.x (a.eval i)) = z.ev c.s c.y b := by
  obtain ⟨x,y⟩ := hc.wide rfl
  apply z.sold_one (z.lamp_live hc.live) x.1.strip y.1.strip
    (z.cheap_handy z.v ((hf i).cheap hc y))
  induction a using El.ind with | view p h =>
  induction b using El.ind with | view q k =>
  rw [El.pair_view, Sub.view_mem,z.castCart_zone sale hc hf] at m
  have e j (ne : j ≠ i) : (p.pair q).fst.eval j = 0 := by
    have t := mute j ne
    rw [El.eval_view] at t
    rw [Pin.fst_pair]; exact congrArg (z.note (x := c.x)) t
  have r := z.cart_playback sale hc hf m i e
  simp only [Pin.fst_pair,Pin.snd_pair] at r
  simp only [El.eval_view]
  exact r
