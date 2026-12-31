module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.TimeDuringRest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Transmit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Physical

/-!
# Layout

Binning before programming and then the full layout of scripts,
combining channels, both inclinations on each side and both types
of coefficients. Incorporate the bypass needed for the external
pins. Verify the resource conditions on the book.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.RibbonResponse

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Binning lens slopes

One date per source column and bin. The desired slope can depend on
position; we assign a coefficient share to each bin using a
smooth partition of unity. Share support fits inside the mask
aperture (subject also to collar). The appointed slope
approximates the desired one and agrees with the bin slope on that
aperture. We choose bins and masks with unit transition width in mesh units
and use the slow variation of the desired slope to pay also
for their spatial derivatives.
-/

namespace Bins

open Lift Index

/-- At radius 1, a difference of steps; wider, the aperture mask. -/
abbrev window (r : 𝓡) := cgate (-r) r 1

lemma window_step (t : 𝓡) : window 1 t = cstep (t + 1) - cstep t := by
  rw [window, cgate, cramp, cramp, sub_neg_eq_add, div_one, div_neg, div_one, neg_sub,
    cstep_one_sub]
  rcases le_total t 0 with h | h
  · rw [cstep_zero_of_nonpos h, sub_zero, sub_zero, mul_one]
  · rw [cstep_one_of_one_le (le_add_of_nonneg_left h), one_mul]

lemma window_tab (r) : Tab (Box.jet univ (band 1)) (window r) 1 :=
  .of_jet (cgate.reg _ _ _) zero_le_one fun _ _ => cgate.jetNorm norm_one.ge

abbrev clip := cclip (-3) (-2) 2 3

lemma clip_tab : Tab (Box.jet univ (band 1)) clip 1 := by
  have n : max ‖(-3 : 𝓡)‖ ‖(3 : 𝓡)‖ = 1 := by rw [norm_neg, norm_ofNat_col, max_self]
  refine .of_jet (cclip.reg _ _ _ _) zero_le_one fun _ _ =>
    (cclip.jetNorm (by norm_num) (by norm_num) (by norm_num) zero_lt_one ?_ ?_ n.ge).mono n.le
  all_goals norm_num

lemma partition (n : StepCount) {a : 𝓡} (lo : 0 ≤ a) (hi : 1 + a ≤ n.n) :
    (total fun i : Range n => window 1 (encode i - a)) = 1 := by
  rw [ShearTransfer.total_range n (fun z => window 1 (z - a)),
    n.sum_of_primitive (regular_cstep.ni.after (NearlyInternalOn.id.sub (.const a))) ?_,
    cstep_one_of_one_le (le_sub_iff_add_le.mpr hi), cstep_zero_of_nonpos (sub_nonpos.mpr lo),
    sub_zero]
  intro i _
  rw [window_step, add_sub_right_comm]

variable [p : Params]

abbrev count := grid (p.B 700.8)
abbrev Bin := Range count
abbrev mesh := cpowN (p.B 800 * 0.82 + p.B 700 * (-1))
abbrev origin := cpowN (p.B 700.7)
abbrev pitch (i : Bin) := (encode i - origin) * mesh
abbrev dirs := steps 0.016 800.32

variable {J : Type} [Index J]

/-- The issued grid also carries a partition per column. -/
structure Cover (c : Chart) (g : Grid (J × Bin))
    (share : J × Bin → AsymptoticVector3 → 𝓡) : Prop where
  price : Bill (Book.box c) share 1
  cover : ∀ j, ∀ x ∈ c.U, (total fun k => share (j, k) x) = 1
  mask : ∀ i, ∀ x ∈ c.U, 0.9 ≤ c.collar x → share i x ≠ 0 → g.mask i x = 1

variable [Separated p] {c : Chart}

lemma size : ‖count.n‖ = cost 700.8 := grid_size _ (by tfast)

lemma pitch_rim (i : Bin) : ‖pitch i‖ ≤ rim := by
  have h : ‖encode i‖ ≤ ‖count.n‖ := norm_mono (Index.mem i).2.1 (Index.less i).le
  unfold pitch
  trop [size, h]

lemma sub : dirs ⊆ steps 0.013 800.28 :=
  steps_subset (by tfast) (by tfast)

/-- Rate of movement compared with the mesh width. -/
lemma offset {b x} (h : JetBound (steps 0.013 800.28) b x bank) :
    CJetOffset dirs (fun y => b y * mesh⁻¹) x 1 := by
  refine ((h.toOffset.shrink (cpowN_pos (p.B 701)).ne' sub ?_).mul_const _).mono (by tfast)
  intro v hv
  refine ⟨?_, ?_⟩
  · rw [norm_smul]; trop [hv.1]
  · change ‖_ * v 2‖ ≤ _
    trop [hv.2]

lemma cover {z : 𝓡} (hz : ‖z‖ ≤ bank) :
    (total fun i : Bin => window 1 (encode i - (origin + z * mesh⁻¹))) = 1 := by
  apply partition
  · exact neg_le_iff_add_nonneg.mp
      (col_lt (cpowN_pos _).le (by trop [hz])).le
  · exact (col_lt count.pos.le (by trop [size, hz])).le

/-- Lens bins. -/
theorem issue {f : J → 𝓡} {b}
    (hc : c.Patch) (hf : Timing f) (hb : Target c b) :
    ∃ g : Grid (J × Bin), g.Issued c f b ∧ ∃ v, Cover c g v := by
  -- Distance (in mesh units) from the desired slope to the bin.
  let tag (i : J × Bin) (x : AsymptoticVector3) := encode i.2 - (origin + b i.1 x * mesh⁻¹)
  let mask x := cramp 0.4 2⁻¹ (c.collar x)
  let adj i x := clip (tag i x) * mesh
  let box := c.box 0.016 800.32
  -- Adjust the slope into a plateau around each bin.
  let g : Grid (J × Bin) := {
    focus := fun i => f i.1
    aim := fun i => pitch i.2
    b := fun i x => adj i x + b i.1 x
    mask := fun i x => window 2 (tag i x) * mask x
  }

  have tagStore : Store c.U tag :=
    (Varies.encode.pull Change.id.snd).store.sub ((Varies.const _).store.add
      ((hb.pull Change.id.fst).store.mul (Varies.const _).store))
  have tagOffset (i) : ∀ x ∈ c.U, CJetOffset dirs (tag i) x 1 := fun _ hx =>
    ((offset ((hb.tab _).jet_cjet hx)).const_add _).const_sub _
  have w (r) := bill_after (window_tab r) tagStore tagOffset
  have adjust : Bill box adj error :=
    ((bill_after clip_tab tagStore tagOffset).mul (.const (.const mesh))).mono (by tfast)
  have price : Bill box (fun _ : J × Bin => mask) 1 := by
    have s : dirs ⊆ steps 0.01 800.2 := steps_subset (by tfast) (by tfast)
    exact bill_after
      (.of_jet (cramp.reg _ _) zero_le_one fun _ _ => cramp.jetNorm (by tfast))
      (.const hc.collar.reg) fun _ _ hx => (hc.collar.jet_cjet hx).toOffset.mono_set s

  refine ⟨g, {
    size := ?_
    timing := hf.varies.pull Change.id.fst
    mem := fun i => hf.mem i.1
    call := ((Varies.encode.pull Change.id.snd).sub (.const _)).mul (.const _)
    rim := fun i => pitch_rim i.2
    price := (adjust.add ((hb.pull Change.id.fst).restrict (.jet Subset.rfl sub))).mono (by tfast)
    mask := ((w 2).mul price).mono (one_mul _).le
    values := ?_
    collar := ?_
    plateau := ?_
    focus := fun _ => rfl
    error := ?_
  }, fun i x => window 1 (tag i x), ?_⟩
  · rw [size_prod, norm_mul]
    change _ * ‖count.n‖ ≤ _
    trop [hf.size, size]
  · intro i x _
    obtain ⟨l, u⟩ := cgate.mem (-2) 2 1 (tag i x)
    exact ⟨mul_nonneg l (cstep_nonneg _), ProductBound.le_one u (cstep_nonneg _) (cstep_le_one _)⟩
  · intro i x _ nz
    exact le_of_not_gt fun h => right_ne_zero_of_mul nz (cramp.left (by norm_num) h.le)
  · intro i x _ nz
    have a := cgate.support zero_lt_one (left_ne_zero_of_mul nz)
    change adj i x + _ = pitch i.2
    dsimp only [adj]
    rw [clip, cclip.fix (by norm_num) (by norm_num) (Ioo_subset_Icc_self a)]
    unfold pitch tag
    rw [← sub_sub, sub_mul, inv_mul_cancel_right₀ (cpowN_pos _).ne', sub_add_cancel]
  · change Bill box (fun i x => adj i x + b i.1 x - b i.1 x) _
    simp only [add_sub_cancel_right]
    exact adjust

  · refine ⟨(w 1).restrict (.jet Subset.rfl (steps_subset (by tfast) (by tfast))),
      fun j x hx => cover (z := b j x) ((hb.tab j).jet_cjet hx).norm, ?_⟩
    intro i x _ h nz
    change window 2 (tag i x) * mask x = 1
    have e := (cgate.abs_lt zero_lt_one nz).le
    rw [window, cgate.one_of_abs_le zero_lt_one (e.trans (by norm_num)), one_mul]
    exact cramp.right (by norm_num) (le_trans (by norm_num) h)

end Bins

/-!
## Laying out the scripts
-/

open Index Lift ShearTransfer

/-- Our unit bump. -/
def bump := cgate 1 2 4⁻¹

lemma toot : Toot bump where
  reg := cgate.reg _ _ _
  unit _ := cgate.jetNorm (by tfast)
  values := cgate.mem _ _ _
  support _ nz := Ioo_subset_Icc_self (cgate.support (by norm_num) nz)
  plateau _ hz := cgate.one (by norm_num) ((by norm_num : (1 : 𝓡) + 4⁻¹ ≤ 1.4).trans hz.1)
    (hz.2.trans (by norm_num))

variable [p : Params]

attribute [local instance] Slope.organ
abbrev Flags := Fin 2 × Fin 2

/-- Concrete kit. -/
abbrev kit : Kit where
  Bin := Bins.Bin
  Code := Flags × FourSteps
  bump := bump
  binIndex := inferInstance
  codeIndex := inferInstance

attribute [local instance] kit

/-- Patch inputs with the wave pair. -/
structure Desk (J σ : Type) [Index J] [Index σ] where
  c : Chart
  I : Set 𝓡
  stage : Stage c I
  f : J → 𝓡
  g : Grid (Date J)
  share : Date J → AsymptoticVector3 → 𝓡
  S : Source J σ
  O : Oracle (Date J)
  left : Wave J
  right : Wave J
  grid : g.OK c
  cover : Bins.Cover c g share
  aim : ∀ i, f i.1 = g.focus i
  source : S.OK c f
  oracle : O.OK c bump g
  hear : left.OK c false f (S.microphone c)
  sound : right.OK c true f (fun j => c.extend start (S.actor j))

variable {J σ : Type} [Index J] [Index σ]

namespace Desk
variable (d : Desk J σ)

abbrev station (k : Fin 2) : Station := ⟨d.c, d.I, d.stage, k⟩
abbrev place (x : AsymptoticVector3) (hx : x ∈ d.c.U) : Place := ⟨d.c, d.I, d.stage, x, hx⟩

/-- Two channel arrays (each an array of two-triple coefficients).
All pairs have working scripts. -/
structure Programming where
  v : Fin 2 → Date J → AsymptoticVector3 → StepPair → 𝓡
  w : Fin 2 → Date J → AsymptoticVector3 → StepPair → 𝓡
  sensor : ∀ k, (d.station k).Safe (v k)
  actor : ∀ k, (d.station k).Safe (w k)
  transcript : ∀ i k j, ∀ x (hx : x ∈ d.c.U),
    (d.place x hx).Transcript (d.O i x false) (d.O i x true)
      k j (d.left.wave k i.1 x) (d.right.wave j i.1 x) (v k i x) (w j i x)

lemma sends [Separated p] {W : Wave J} {b M} (w : W.OK d.c b d.f M) (k : Fin 2) :
    (d.station k).Sends b (fun i => guard b (d.g.focus i))
      (fun i x => d.O i x b) (fun i => W.wave k i.1) :=
  let h : Horn (Date J) := ⟨d.station k, b, bump, d.g.focus, toot, d.grid.timing, d.grid.mem⟩
  h.transmit w d.aim Change.id.fst (d.oracle.signal k b) fun i x hx =>
    letI : Physical.Focus := ⟨d.place x hx⟩
    Physical.meter (d.oracle.hearing i x hx b) k

lemma programming [Separated p] : Nonempty d.Programming := by
  choose v hv tv using d.sends d.hear
  choose w hw tw using d.sends d.sound
  refine ⟨v, w, hv, hw, fun i k j x hx => ?_⟩
  let P := d.place x hx
  have a : 0 ≤ gap 698 := (cpowN_pos _).le
  let : Physical.Focus := ⟨P⟩
  refine Physical.transcript (P.fits _ _) (P.fits _ _)
    (d.oracle.hearing i x hx _) (d.oracle.hearing i x hx _)
    ((sub_le_self _ a).trans (le_add_of_nonneg_right a)) ?_ (tv k i x hx) (tw j i x hx)
  intro v w e
  have end_ := (d.grid.mem i).2.trans (sub_le_self _ (cpowN_pos _).le)
  exact d.oracle.sensor i x hx (fun t ht =>
    e t ⟨ht.1, ht.2.trans end_⟩ (ht.2.trans (le_add_of_nonneg_right a)))

/-- Per-date factor: weighted bin. -/
def pay (i : Date J) (x) := d.share i x * d.S.weight i.1 x

variable {d}

namespace Programming
variable (q : d.Programming)

/-- Channel tensor uses both inclinations on both sides.
For external pins, bypass the first pair of triples, averaging
over both choices of the bypassed inclination. -/
def book : Book (Branch J) (Date J) σ where
  date := Prod.fst
  script := fun (_, (k, j), p) => script k j p
  weak := fun (_, (k, j), p) => quad (fun t => (d.station t).mask) k j p
  coeff := fun (i, (k, j), p) x => d.pay i x * tensor (q.v k i x) (q.w j i x) p
  pin := fun (i, (_, j), p) z x => d.pay i x * (d.S.pin i.1 z x * 2⁻¹) *
    tensor hold (q.w j i x) p

variable [Separated p]

lemma branch_count (d : Desk J σ) :
    ‖size (Branch J)‖ ≤ Book.budget := by
  rw [size_prod]
  change ‖_ * size ((Fin 2 × Fin 2) × FourSteps)‖ ≤ _
  rw [size_prod (κ := FourSteps), size_prod (κ := Fin 2), size_fin, Nat.cast_ofNat]
  rw [size_prod (κ := StepPair), size_prod (κ := Step), size_prod (κ := Asymptotic.Quad.Node rack)]
  have n : ‖size (Asymptotic.Quad.Node rack)‖ = 1 := rack.norm_count
  trop [d.grid.size, Slope.key_count, n]

/-- Price and weak eligibility, for a column of the four-triple script array. -/
structure ScriptCost (d : Desk J σ) (r : Branch J → Triple)
    (m : Branch J → AsymptoticVector3 → 𝓡) : Prop where
  list : Triple.ListOK r
  bill : Bill (d.c.box 0.92 800.6) m 1
  values : ∀ i x, m i x ∈ Icc 0 1
  low : ∀ i, ∀ x ∈ d.c.U, m i x ≠ 0 → (r i).Low d.c x

lemma scripts (j) : ScriptCost d (fun i => q.book.script i j) (fun i => q.book.weak i j) := by
  have one {k : Branch J → Fin 2} {r} (hk : Select k) (hr : Change r) :
      ScriptCost d (fun i => triple (k i) (r i)) (fun i => (d.station (k i)).mask (r i)) :=
    ⟨triple_list hk hr,
      hk.bill (f := fun j i => (d.station j).mask (r i)) (fun j => (d.station j).mask_bill hr),
      fun i => (d.station _).mask_mem _, fun i _ hx => (d.station _).mask_low hx⟩
  have h : Change (fun i : Branch J => i.2.1) := Change.id.snd.fst
  have a := h.fst.select
  have b := h.snd.select
  have e : Change (fun i : Branch J => i.2.2) := Change.id.snd.snd
  fin_cases j
  · exact one a e.fst.fst
  · exact one a e.fst.snd
  · exact one b e.snd.fst
  · exact one b e.snd.snd

lemma aperture (i : Branch J) (x) (hx : x ∈ d.c.U) (h : q.book.Used i x) :
    d.g.mask i.1 x = 1 ∧ ∀ j, q.book.weak i j x = 1 := by
  obtain ⟨i, ⟨k, j⟩, p, r⟩ := i
  let l := d.station k
  have act := q.actor j
  have e : d.pay i x ≠ 0 ∧ l.Both x p ∧ (d.station j).Both x r := by
    rcases h with h | ⟨_, h⟩
    · have s := right_ne_zero_of_mul h
      exact ⟨left_ne_zero_of_mul h, (q.sensor _).full hx (left_ne_zero_of_mul s),
        act.full hx (right_ne_zero_of_mul s)⟩
    · have s := right_ne_zero_of_mul h
      exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
        l.hold.full (j := i) hx (left_ne_zero_of_mul s),
        act.full hx (right_ne_zero_of_mul s)⟩
  refine ⟨d.cover.mask i x hx (d.source.aperture _ _ hx (right_ne_zero_of_mul e.1))
    (left_ne_zero_of_mul e.1), fun j => ?_⟩
  fin_cases j
  · exact e.2.1.1
  · exact e.2.1.2
  · exact e.2.2.1
  · exact e.2.2.2

lemma ok : q.book.OK d.c d.g := by
  let b := Book.box d.c
  have restr : (Source.spec.spatial d.c.U).Gives b :=
    Box.Gives.jet Subset.rfl (steps_subset (by tfast) (by tfast))
  have date : Change (fun i : Branch J => i.1) := Change.id.fst
  have pay := (d.cover.price.mul ((d.source.weight.restrict restr).pull
    (show Change (fun i : Date J => i.1) from Change.id.fst))).pull date
  have h : Change (fun i : Branch J => i.2.1) := Change.id.snd.fst
  have left := h.fst.select.bill
    (f := fun k i x => q.v k i.1 x i.2.2.1) (b := b)
    (fun k => (q.sensor k).price.pull (date.prod Change.id.snd.snd.fst))
  have right := h.snd.select.bill
    (f := fun k i x => q.w k i.1 x i.2.2.2) (b := b)
    (fun k => (q.actor k).price.pull (date.prod Change.id.snd.snd.snd))
  have pad := (d.station 0).hold.price.pull (date.prod Change.id.snd.snd.fst)
  have proj : Change (fun i : Branch J × σ => i.1) := Change.id.fst
  have pin := (d.source.pin.restrict restr).pull (proj.fst.fst.prod Change.id.snd)
  exact ⟨branch_count d, date, fun j => (q.scripts j).list, fun j => (q.scripts j).bill,
    fun i j x _ => (q.scripts j).values i x, fun i j => (q.scripts j).low i,
    (pay.mul (left.mul right)).mono (by tfast),
    (((pay.pull proj).mul (pin.mul (.const (.const 2⁻¹)))).mul ((pad.mul right).pull proj)).mono
      (by tfast),
    q.aperture⟩

end Programming
end Desk
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
