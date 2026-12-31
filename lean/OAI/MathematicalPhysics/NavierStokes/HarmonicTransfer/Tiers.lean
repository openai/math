module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WindowsAndMomentsInQuietIteration
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Late profile in the quiet iteration

Approximate the heights by the compact populations with taper.
Work on a time neighborhood much larger than the emission interval;
up to tiny errors even the tier mass (strip integral) is then
constant in t and z locally in the horizontal rectangles.
This gives sharper slope estimates by horizontal promotion.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale]
open Set

/-! ## Approximation of complex by real values -/

/-- For approximating the mask: `w` the window, `1+j` the Jacobian. -/
theorem mask_near {w t : 𝓡} {j : 𝓒} {r : ℝ}
    (hw : ‖w‖ ≤ 1) (hj : ‖j‖ ≤ r) (ht : ‖w - t‖ ≤ r) :
    ‖(w : 𝓒) * (1 + j) - t‖ ≤ r := by
  rw [mul_add, mul_one, add_sub_right_comm, ← map_sub]
  exact um_add (by rwa [norm_algebraMap']) (um_mul_left (by rwa [norm_algebraMap']) hj)

theorem fast_nonneg : 0 ≤ fastMass := by tfast

def Near (x : 𝓒) (r : 𝓡) : Prop := ‖x - r‖ ≤ fastMass

namespace Near

variable {x y : 𝓒} {r s : 𝓡}

theorem exactVal (r : 𝓡) : Near r r := by
  rw [Near, sub_self, norm_zero]; exact fast_nonneg

theorem zero : Near 0 0 := by simpa using exactVal 0

theorem near_zero (hx : ‖x‖ ≤ fastMass) : Near x 0 := by rwa [Near, map_zero, sub_zero]

theorem change (hx : Near x r) (hy : ‖y - x‖ ≤ fastMass) : Near y r := um_trans hy hx

theorem add (hx : Near x r) (hy : Near y s) : Near (x + y) (r + s) := by
  rw [Near, map_add, add_sub_add_comm]
  exact um_add hx hy

theorem sum {ι : Type} (s : Finset ι) {x : ι → 𝓒} {f : ι → 𝓡}
    (hx : ∀ i, Near (x i) (f i)) : Near (∑ i ∈ s, x i) (∑ i ∈ s, f i) := by
  rw [Near, map_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg fast_nonneg fun i _ => hx i

theorem band {f : 𝓡 → 𝓒} {g : 𝓡 → 𝓡} {a b : 𝓡} (k : Band)
    (ha : a ∈ k.dom) (hb : b ∈ k.dom)
    (hf : NearlyInternalOn f (uIcc a b)) (hg : NearlyInternalOn g (uIcc a b))
    (h : ∀ x ∈ k.dom, Near (f x) (g x)) : Near (intervalIntegral a b f) (intervalIntegral a b g) := by
  rw [Near, ← intervalIntegral_ofReal hg, ← intervalIntegral_sub hf hg.ofReal]
  exact norm_intervalIntegral_le_short (hf.sub hg.ofReal) (k.diam ha hb)
    (fun x hx => h x (k.ordConnected.uIcc_subset ha hb hx))

end Near

variable [Challenge]

def NearEnd (c : Clock) := ‖c.scale‖ ≤ Real.exp (0.6 * Ex.L0)

omit [Challenge] in
theorem Recent.nearEnd {c : Clock} (h : Recent c) : NearEnd c := h.trans (by tfast)

def Beside (z₀ : 𝓡) (x : TZ) := NearEnd (tick x.1) ∧ ‖x.2 - z₀‖ ≤ (tick x.1).k⁻¹

variable [KPop] [DPop]

/-! ## Ideal profile -/

section Stock
omit [Challenge]

def lot : Block → 𝓡 → 𝓡
  | .core => n0 .core
  | .spin => n0 .spin
  | _ => fun _ => 0

def stock (b : Block) := intervalIntegral (1 / 2) 4 (lot b)

theorem stock_eq (b : Block) :
    stock b = (if b = .core then nMass .core else 0) +
      (if b = .spin then nMass .spin else 0) := by
  cases b <;> simp [stock, lot, nMass, intervalIntegral_const]

theorem stock_len (b : Block) : b.len * stock b = stock b := by
  rw [stock_eq]
  cases b <;> simp [Block.len]

theorem stock_edge {b} (he : Block.edge b) : stock b = 0 := by
  rw [stock_eq]
  cases b <;> cases he <;> simp

def grade : Option Block → 𝓡 → 𝓡
  | none => fun _ => topLevel
  | some b => level b

theorem sum_stock (s : Finset Block) :
    ∑ b ∈ s, stock b = (if .core ∈ s then nMass .core else 0) +
      (if .spin ∈ s then nMass .spin else 0) := by
  simp [stock_eq, Finset.sum_add_distrib]

theorem grade_all (y) : grade none y = ∑ b, stock b := by simp [grade, topLevel, sum_stock]

theorem grade_to (b y) :
    grade (some b) y = (∑ c with c < b, stock c) + y * stock b := by
  rw [sum_stock, stock_eq]
  cases b <;> simp +decide [grade, level, nHeight, topLevel]

variable [BankPopBounds]
open BankPopBounds

theorem lot_regular (b) : Regular (lot b) := by
  cases b <;> unfold lot
  all_goals first | exact (is_n0 _).reg | exact RegularOn.const _

theorem lot_live (b q) : ‖bankPop b q - lot b q‖ ≤ ‖blanketScale‖ := by
  have hh (c) := (nLive_n0 c q).trans (mul_le_of_le_one_right (norm_nonneg _)
    (((is_nMax c).norm_le q).trans (by tfast)))
  cases b <;> simp only [bankPop, lot, sub_self, norm_zero]
  all_goals first | exact hh _ | exact norm_nonneg _

theorem topLevel_le : ‖topLevel‖ ≤ ‖hM‖ :=
  um_add (nMass_le _) (nMass_le _)

theorem grade_regular (o) : Regular (grade o) := by
  rcases o with _|b
  · exact RegularOn.const _
  cases b <;> simp only [grade, level] <;> first | exact nHeight_regular _ | exact RegularOn.const _

theorem grade_jet (o) {y} (hy : y ∈ yBand.dom) :
    JetBound {v | ‖v‖ ≤ 1} (grade o) y ‖hM‖ := by
  have top := ((JetBound.const (P := {v | ‖v‖ ≤ 1}) (x := y) topLevel).mono topLevel_le)
  rcases o with _|b
  · exact top
  cases b <;> simp only [grade, level]
  · exact (JetBound.const _).mono (by tfast)
  · exact nHeight_cjet _ hy
  · exact nHeight_cjet _ hy
  all_goals exact top

end Stock

/-! ## Tier packets

Indexed by block (or top). They omit within-cell partials,
so use only horizontal and block-height variables.
-/

variable {w : Span}

/-- Ideal height with frozen taper value. -/
def frozen (z : 𝓡) (o : Option Block) (x : TZY) : 𝓡 :=
  1 / 2 + grade o x.2 * sail z

section Frozen

variable [BankPopBounds] (z : 𝓡) (o : Option Block)

theorem frozen_jet {x} (hy : x.2 ∈ yBand.dom) :
    JetBound (whenAt x).dirY (frozen z o) x 1 := by
  have hj := PositiveOrderJetBound.id (x := x) (whenAt x).dirY_zero subset_rfl
  refine ((JetBound.const _).add (((grade_jet o hy).comp (hj.snd.mono ?_)).mul (.const _))).mono ?_
  · exact fun _ hv => le_trans hv (show ‖P‖⁻¹ ≤ 1 by tfast)
  · cost_le [norm_sail z]

variable (w)

theorem frozen_fits : w.slab.ySlab.RealFits w.slab.ySlab.cap (frozen z o) 1 :=
  .pack subset_rfl
    (.add (.const _) (.mul ((grade_regular o).comp (by fun_prop) (mapsTo_univ ..)) (.const _)))
    (fun x hx => (frozen_jet z o hx.2).mono_set ((whenAt x).cap_dirY w))

theorem frozen_price : Price (realPkt w.slab.ySlab (frozen z o)) (fun _ => 1) :=
  priceReal (frozen_fits w z o) (fun _ hx => frozen_jet z o hx.2)

theorem frozen_pd (v : TZY) (hv : v.2 = 0) :
    pd v (realPkt w.slab.ySlab (frozen z o)) = 0 :=
  (frozen_fits w z o).pd_zero fun _ _ _ => by simp [frozen, hv]

end Frozen

variable [CellCap w.slab]

def tier (d : Sheet w.tile) : Option Block → w.slab.Ypk
  | none => liftY d.oY
  | some b => liftY d.iY + startY (a := w.slab) b (sectionMass d.m)

/-! ## Mass at recent times -/

variable {b : Block} {i : Strip}

namespace Loaded

variable [PadPop] [Layout] [LayoutBounds] [Scope w]
  {δ j h m : w.slab.Qpkt} (s : Loaded b i δ j h m)
  {z : 𝓡} {x : TZYQ}

include s

theorem h_banked (hx : x ∈ w.slab.qSlab.dom) (hz : Beside z x.1.1) (hb : banked b i) :
    ‖h 0 x - sail z‖ ≤ ‖P‖⁻¹ ^ 2 := by
  rw [s.h_eq hx]
  refine mask_near (norm_paint ..) (s.j_price.apply hx 0) ?_
  rw [paint, window, ite_eq_left hb]
  refine (sail_lip ..).trans ?_
  have hn : ‖ξ b i x + cre (δ 0 x) - z‖ ≤ Real.exp (0.9 * Ex.L0) := by
    rw [add_sub_right_comm, ξ, Atlas.A, Itin.cyl_v, LayoutBounds.design_banked hb,
      sub_right_comm]
    exact um_add
      (um_sub (hz.2.trans (by cost_le [hz.1]))
        (um_mul_right ((time_le hx.1.1.1).trans (by cost_le [hz.1]))
          (norm_of_mem_qBand hx.2).le))
      ((s.δ_small hx).trans (by tfast))
  cost_le [hn]

variable [BankPopBounds] [PadPopBounds] [FilmPopBounds]

private theorem peel_mass (hx : x ∈ w.slab.qSlab.dom) (hz : Beside z x.1.1) :
    Near (m 0 x) (if i = .rc then sail z * lot b x.2 else 0) := by
  by_cases hb : banked b i
  · have he := (banked_iff.mp hb).2
    rw [ite_eq_left he, mul_comm, Near, s.m_eq hx, map_mul]
    refine um_via ((amp b i x : 𝓒) * sail z) ?_ ?_
    · rw [← mul_sub]
      exact um_mul_left (by rw [norm_algebraMap']; exact amp_le _ _ hx.1.2)
        ((s.h_banked hx hz hb).trans (by tfast))
    rw [← sub_mul, ← map_sub, ← map_mul, norm_algebraMap']
    refine um_mul_right ?_ (norm_sail z)
    rw [amp, amplitude, he, add_sub_right_comm]
    exact um_add ((lot_live _ _).trans (by tfast)) (norm_dust.trans (by tfast))
  · have hm := Near.near_zero ((s.m_le hx).trans ((wash_le ..).trans (amp_fast hb hx.1.2)))
    split
    · rename_i he
      have hl : lot b x.2 = 0 := by
        rw [he] at hb
        cases b <;> first | rfl | exact (hb rfl).elim
      rw [hl, mul_zero]
      exact hm
    · exact hm

theorem peel_strip {y : TZY} (hy : y ∈ w.slab.ySlab.dom) (hz : Beside z y.1) :
    Near (intQ m 0 y) (if i = .rc then stock b * sail z else 0) := by
  let k := w.slab.qBand
  rw [intQ, Pack.map_apply, k.total_apply _ hy]
  have hn := k.ni_interval (m 0) hy k.lo_mem k.hi_mem
  split
  · rename_i he
    have hg := (lot_regular b).ni.mono (subset_univ (uIcc k.lo k.hi))
    rw [mul_comm, show stock b = intervalIntegral k.lo k.hi (lot b) from rfl,
      ← smul_eq_mul, ← intervalIntegral_smul hg]
    refine Near.band k k.lo_mem k.hi_mem hn ((NearlyInternalOn.const _).mul hg) (fun q hq => ?_)
    simpa only [ite_eq_left he, smul_eq_mul] using s.peel_mass (x := (y, q)) ⟨hy, hq⟩ hz
  · rename_i he
    have he0 : intervalIntegral k.lo k.hi (fun _ => (0 : 𝓡)) =
      0 := by rw [intervalIntegral_const, smul_zero]
    rw [← he0]
    refine Near.band k k.lo_mem k.hi_mem hn (.const _) (fun q hq => ?_)
    simpa only [ite_eq_right he] using s.peel_mass (x := (y, q)) ⟨hy, hq⟩ hz

end Loaded

/-! ## Peeling -/

variable [PadPop] [Layout] [LayoutBounds] [Scope w] [BankPopBounds]
  [PadPopBounds] [FilmPopBounds] [Vacuum]

/-- Pair with the ingredient for extended slabs. -/
structure Result (a : Basis w) (d : Sheet w.tile) : Prop extends Forged a d where
  theory : Challenge.goal = .wide → Theory

namespace Result

variable {a : Basis w} {d : Sheet w.tile} (hd : Result a d)

include hd

theorem stack : Stack d.m (fun _ => 1) := hd.toPrimed.stack hd.theory

theorem tier_price (o) : Price (tier d o) (fun _ => 1) := by
  cases o with
  | none => exact hd.oY.liftY
  | some b =>
    exact hd.iY.liftY.add_same (prefixY hd.stack.nonneg hd.stack.sectionMass b)

omit [Scope w] [BankPopBounds] [PadPopBounds] [FilmPopBounds] [LayoutBounds] in
theorem tier_eq (b i) : d.Y b i =
    liftQ (a := w.slab) (tier d (some b)) + eta • fragment d.m b i := by
  rw [hd.Y_eq, Pi.add_apply, Pi.add_apply, column_eq, liftV_apply, ← add_assoc, ← map_add]
  rfl

variable {z : 𝓡}

private theorem peel_section (b) {x : TZY} (hx : x ∈ w.slab.ySlab.dom) (hz : Beside z x.1) :
    Near (sectionMass d.m b 0 x) (stock b * sail z) := by
  have he : Near (cells d.m b 0 x) (stock b * sail z) := by
    rw [cells_apply, totalQ_apply, Pack.sum_apply, TrigonometricField.sum_apply]
    simpa using Near.sum Finset.univ (fun i => (hd.loaded b i).peel_strip hx hz)
  rw [sectionMass_eq]
  split
  · exact he
  have hm := (hd.stack.cells b).em_sub.apply hx 0
  rw [Pack.sub_apply, TrigonometricField.sub_apply] at hm
  exact he.change (hm.trans (by tfast))

private theorem peel_intervalIntegral {x : TZ} (hx : x ∈ w.slab.dom) (hz : Beside z x)
    (b) {y} (hy : y ∈ yBand.dom) :
    Near (intervalIntegral 0 y (fun v => sectionMass d.m b 0 (x, v))) (y * stock b * sail z) := by
  have he : intervalIntegral 0 y (fun _ => stock b * sail z) = y * stock b * sail z := by
    rw [intervalIntegral_const, sub_zero, smul_eq_mul, mul_assoc]
  rw [← he]
  exact Near.band _ zero_mem_yBand hy (yBand.ni_interval _ hx zero_mem_yBand hy)
    (.const _) (fun _ hv => hd.peel_section b ⟨hx, hv⟩ hz)

private theorem peel_sum {x : TZ} (hx : x ∈ w.slab.dom) (hz : Beside z x)
    (u : Finset Block) :
    Near ((∑ b ∈ u, intY b (sectionMass d.m b)) 0 x)
      ((∑ b ∈ u, stock b) * sail z) := by
  rw [Pack.sum_apply, TrigonometricField.sum_apply, Finset.sum_mul]
  refine Near.sum _ fun b => ?_
  rw [intY, Pack.map_apply, yBand.integ_apply _ zero_mem_yBand b.len_mem hx]
  exact stock_len b ▸ hd.peel_intervalIntegral hx hz b b.len_mem

private theorem peel_low (b) {x : TZY} (hx : x ∈ w.slab.ySlab.dom) (hz : Beside z x.1) :
    Near (lowY b (sectionMass d.m b) 0 x) (x.2 * stock b * sail z) := by
  rw [lowY_apply]
  split
  · rename_i he
    rw [stock_edge he, mul_zero, zero_mul]; exact Near.zero
  · rcases x with ⟨x, y⟩
    rw [priY, Pack.map_apply, yBand.prim_apply _ hx.1 hx.2]
    exact hd.peel_intervalIntegral hx.1 hz b hx.2

omit [Scope w] [BankPopBounds] [PadPopBounds] [FilmPopBounds] [LayoutBounds] in
private theorem peel_i {x} (hx : x ∈ w.slab.dom) : Near (d.iY 0 x) (1 / 2) := by
  have hh := hd.height.apply hx 0
  rw [Pack.sub_apply, TrigonometricField.sub_apply,
    ExteriorPotential.half, Pack.smul_apply, ← Pack.single_zero_one,
    Pack.single_self, TrigonometricField.smul_apply,
      TrigonometricField.one_apply, smul_eq_mul, mul_one] at hh
  rw [Near, one_div, map_inv₀, map_ofNat]
  exact hh.trans (by cost_le)

theorem peel_o {x : TZ} (hx : x ∈ w.slab.dom) (hz : Beside z x) :
    Near (d.oY 0 x) (1 / 2 + topLevel * sail z) := by
  rw [hd.oY_eq, Sheet.N, total_eq, totalY_apply, Pack.add_apply, TrigonometricField.add_apply,
    show topLevel = ∑ b, stock b from grade_all 0]
  exact (hd.peel_i hx).add (hd.peel_sum hx hz _)

theorem peel_tier (o) {x : TZY} (hx : x ∈ w.slab.ySlab.dom) (hz : Beside z x.1) :
    Near (tier d o 0 x) (frozen z o x) := by
  cases o with
  | none =>
    rw [tier, liftY_apply _ _ hx]
    exact hd.peel_o hx.1 hz
  | some b =>
    simp only [tier, startY_apply, Pack.add_apply, TrigonometricField.add_apply,
      liftY_apply _ _ hx]
    rw [frozen, grade_to, add_mul]
    exact (hd.peel_i hx.1).add ((hd.peel_sum hx.1 hz _).add (hd.peel_low b hx hz))

theorem peel_Y (b i) {x} (hx : x ∈ w.slab.qSlab.dom) (hz : Beside z x.1.1) :
    Near (d.Y b i 0 x) (1 / 2 + level b x.1.2 * sail z) := by
  rw [hd.tier_eq b i, Pack.add_apply, TrigonometricField.add_apply, liftQ_apply _ _ hx]
  refine (hd.peel_tier (some b) hx.1 hz).change ?_
  rw [add_sub_cancel_left]
  exact (((hd.stack.fragment b i).smul eta).apply hx 0).trans (by tfast)

end Result

/-! ## Slope gain -/

namespace Clock

def tweakY (c : Clock) := c.dir ×ˢ yBand.tile.cap
def tweakQ (c : Clock) := c.tweakY ×ˢ {d : 𝓡 | ‖d‖ ≤ ‖B‖⁻¹}

section

omit [Challenge] [KPop] [DPop] [PadPop] [Layout] [LayoutBounds]
  [BankPopBounds] [PadPopBounds] [FilmPopBounds] [Vacuum]

variable (c : Clock)

theorem tweakY_zero : 0 ∈ c.tweakY := ⟨c.dir_zero, yBand.tile.zero_mem_cap⟩

theorem tweakQ_zero : 0 ∈ c.tweakQ := ⟨c.tweakY_zero, by simp [Real.exp_nonneg]⟩

theorem tweakY_sub : c.tweakY ⊆ c.dirY :=
  fun _ h => ⟨h.1, le_trans h.2 (by tfast : yBand.radius ≤ ‖P‖⁻¹)⟩

theorem tweakQ_sub : c.tweakQ ⊆ c.dirQ := fun _ h => ⟨c.tweakY_sub h.1, h.2⟩

end
end Clock

namespace Result

variable {a : Basis w} {d : Sheet w.tile} (hd : Result a d)

include hd

theorem promote (o) {x : TZY} (hx : x ∈ w.slab.ySlab.dom) (hl : NearEnd (whenAt x)) :
    Pays (.box (w.slab.ySlab.square (rateT ∘ Prod.fst) (rateZ ∘ Prod.fst) x) x)
      (tier d o - realPkt w.slab.ySlab (frozen x.1.2 o)) fastMass := by
  have hf := (hd.tier_price o).sub (frozen_price w x.1.2 o)
  have ok : w.slab.ySlab.SquareOK (rateT ∘ Prod.fst) (rateZ ∘ Prod.fst) :=
    (square w).prod yBand.tile
  refine (Horizontal.of_pays (a := max 1 1) ok hf.single.real ?_).promote ok hx ?_
  · intro y hy
    rw [Tile.square_prod, square_eq]
    exact (hf.pays hy).mono_box (Clock.dirY_zero _) (Clock.tweakY_sub _)
  · intro y hy ht hz
    rw [hf.single.sole.norm_ev, Pack.sub_apply,
      TrigonometricField.sub_apply, (frozen_fits w _ o).val hy]
    refine hd.peel_tier o hy ?_
    have he : tick y.1.1 = tick x.1.1 := stable ht.le
    unfold Beside
    rw [he]
    exact ⟨hl, hz.le⟩

theorem slope_tier (o) {x : TZY} (hx : x ∈ w.slab.ySlab.dom) (hl : NearEnd (whenAt x)) :
    Pays (.box (whenAt x).tweakY x) (dt (tier d o)) (Real.exp (-1.8 * Ex.P)) ∧
    Pays (.box (whenAt x).tweakY x) (dz (tier d o)) (Real.exp (-2.8 * Ex.P)) := by
  have ok : w.slab.ySlab.SquareOK (rateT ∘ Prod.fst) (rateZ ∘ Prod.fst) :=
    (square w).prod yBand.tile
  have ht := (hd.promote o hx hl).pd_cost (ok.zero_mem hx) (whenAt x).σ_pos
    (fun _ => ok.et_mem hx)
  have hz := (hd.promote o hx hl).pd_cost (ok.zero_mem hx) (whenAt x).k_pos
    (fun _ => ok.ez_mem hx)
  rw [Tile.square_prod, square_eq, map_sub, frozen_pd _ _ _ _ rfl, sub_zero] at ht hz
  exact ⟨ht.mono (by cost_le), hz.mono (by cost_le)⟩

theorem dt_oY {x} (hx : x ∈ w.slab.dom) (hl : NearEnd (whenAt x)) :
    ‖dt d.oY 0 x‖ ≤ Real.exp (-1.8 * Ex.P) := by
  have hy : (x, 0) ∈ w.slab.ySlab.dom := ⟨hx, zero_mem_yBand⟩
  have h := (hd.slope_tier none hy hl).1.norm 0
  change ‖dt (tier d none) 0 (x, 0)‖ ≤ _ at h
  rwa [tier, ← vert_liftY.dt, liftY_apply _ _ hy] at h

theorem slope_Y (b i) {x : TZYQ} (hx : x ∈ w.slab.qSlab.dom) (hl : NearEnd (whenAt x)) :
    Pays (.box (whenAt x).tweakQ x) (dt (d.Y b i)) (Real.exp (-1.8 * Ex.P)) ∧
    Pays (.box (whenAt x).tweakQ x) (dz (d.Y b i)) (Real.exp (-2.8 * Ex.P)) := by
  have lift {f : w.slab.Ypk} {r} (h : Pays (.box (whenAt x).tweakY x.1) f r) :
      Pays (.box (whenAt x).tweakQ x) (liftQ f) r :=
    h.fst_box (whenAt x).tweakY_zero hx fun _ hv => hv.1
  obtain ⟨ht, hz⟩ := hd.slope_tier (some b) hx.1 hl
  have fr := (hd.stack.fragment b i).smul eta
  rw [hd.tier_eq, map_add, map_add, ← vert_liftQ.dt, ← vert_liftQ.dz]
  have mono {f : w.slab.Qpkt} {p r} (h : Price f p) (hl : p (whenAt x) ≤ r) :
      Pays (.box (whenAt x).tweakQ x) f r :=
    ((h.pays hx).mono_box (Clock.dirQ_zero _) (Clock.tweakQ_sub _)).mono hl
  exact ⟨(lift ht).add_same (mono fr.dt (by cost_le)),
    (lift hz).add_same (mono fr.dz (by cost_le))⟩

end Result
end HarmonicTransfer.AxisymmetricTransport.Forge

end

end OAI.MathematicalPhysics.NavierStokes
