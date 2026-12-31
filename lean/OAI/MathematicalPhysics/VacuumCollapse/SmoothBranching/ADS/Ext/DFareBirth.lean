module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API

/-!
# Plate edits during passage over L

Local plate tools for PL in ADS dann/dstations.

* `Dent` and `Skein`: changes with one and two births, respectively.
  Keep the new frames ordered in strict intervals. The plate keeps
  their marks because subsequent changes are strictly further
  forward (lower level).
* `Moor`: controlling the mixed generator through edits. We may
  have certain very local control at high price, yet not want to
  use as high a window in our solver. For the plate, we use a
  more uniform strategy: valid at a global width, control movement
  with much better price throughout the deck (a large region).
  Thus when we work on some part of the deck we can localize there,
  even when learning something about the plate off that part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace D.Purse

open ZoomCalc
open Plate (Badge Rule Date Birth Marked Pt slit)

variable [Zoom] [Request] [Design] [Forecast]
  {r : Purse}
  {p q s : Plate K} {hi lo mid : K} {z : Pt K}

section
variable [Block] {rule : Rule} {d : Date} {a b : Badge}

def Dent (r : Purse) (rule : Rule) (d : Date) (hi lo : K) (p q : Plate K) : Prop :=
  r.Patch hi p q ∧
  ∃ b, Birth rule d r.h r.z b ∧ Marked b q.H ∧
    lo < b.frame.lo ∧ b.frame.hi < hi ∧
    ∀ z ∈ slit, z.1 ∈ r.box hi → b.g.cover z ≠ 1 → Plate.AxialAt q.H z

def Skein (r : Purse) (rule : Rule) (d : Date) (hi lo : K) (p q : Plate K) : Prop :=
  r.Patch hi p q ∧
  ∃ a b, Birth rule d r.h r.z a ∧ Marked a q.H ∧
    Birth rule d r.h r.z b ∧ Marked b q.H ∧
    lo < a.frame.lo ∧ a.frame.hi < b.frame.lo ∧ b.frame.hi < hi ∧
    ∀ z ∈ slit, z.1 ∈ r.box hi → a.g.cover z ≠ 1 → b.g.cover z ≠ 1 → Plate.AxialAt q.H z

/-! ## Movement ahead of a frame -/

theorem ordered (h : Birth rule d r.h r.z b) : b.frame.lo ≤ b.frame.hi :=
  h.link.lo.le h.link.hi (h.dated.mono (fun hd => hd.ordered))

theorem bottom (h : Birth rule d r.h r.z b) {x} (i : b.frame.Inside x) : b.frame.lo ≤ x := by
  have t : 1 ≤ b.frame.q :=
    Reads.one.le h.link.q (h.dated.mono (fun hd => hd.q))
  exact (le_add_of_nonneg_right (inv_nonneg.mpr (zero_le_one.trans t))).trans i.1

theorem ahead (h : Birth rule d r.h r.z b) (lead : lo < b.frame.lo)
    (hz : z ∈ slit) (low : z.1 ∈ r.box lo) : b.g.cover z ≠ 1 := by
  intro e
  have used := h.ok.support z hz (fun u => one_ne_zero (e.symm.trans u.1))
  exact lead.not_ge ((bottom h used.1).trans low.2)

theorem Patch.marked (k : r.Patch lo p q) (h : Birth rule d r.h r.z b)
    (mark : Marked b p.H) (lead : lo < b.frame.lo) :
    Marked b q.H :=
  mark.congr h fun z hz i _ =>
    (k z hz (fun u => lead.not_ge ((bottom h i).trans u.2))).2

theorem Dent.lt (h : r.Dent rule d hi lo p q) : lo < hi := by
  obtain ⟨_, _, b, _, start, stop, _⟩ := h
  exact start.trans ((ordered b).trans_lt stop)

theorem Dent.patch (h : r.Dent rule d hi lo p q) : r.Patch hi p q :=
  h.1

theorem Dent.axis (h : r.Dent rule d hi lo p q) : r.Axis lo q := by
  have e := h.lt
  obtain ⟨_, _, b, _, start, _, a⟩ := h
  exact fun z hz i => a z hz (box_mono e.le i) (ahead b start hz i)

theorem Skein.patch (h : r.Skein rule d hi lo p q) : r.Patch hi p q :=
  h.1

theorem Skein.lt (h : r.Skein rule d hi lo p q) : lo < hi := by
  obtain ⟨_, _, _, a, _, b, _, l, m, u, _⟩ := h
  exact (l.trans_le (ordered a)).trans ((m.trans_le (ordered b)).trans u)

theorem Skein.axis (h : r.Skein rule d hi lo p q) : r.Axis lo q := by
  have e := h.lt
  obtain ⟨_, _, _, a, _, b, _, l, m, _, ax⟩ := h
  exact fun z hz i => ax z hz (box_mono e.le i)
    (ahead a l hz i) (ahead b ((l.trans_le (ordered a)).trans m) hz i)

end

/-! ## Keeping the marks -/

open Rotate (Iso)

omit [Zoom] [Request] [Design] [Forecast] in
private theorem four {A : Type} (a b c d : A) : ![a,b,c,d] = vec4 a b c d := by
  funext i; fin_cases i <;> rfl

omit [Request] [Design] [Forecast] in
theorem rot_slit (hz : z ∈ slit) (θ : K) : Plate.rot θ z ∈ slit := by
  intro h
  have e : AxK.rot θ (ktx 0 z.2) = 0 :=
    ktx_ext rfl h
  let i := Iso.az 0 θ
  have m : i.m.mulVec (ktx 0 z.2) = 0 := by
    rw [Iso.m_az, Iso.azMat_mulVec, four]
    exact e
  have k : ktx 0 z.2 = 0 := by
    have := congrArg i.m.transpose.mulVec m
    rwa [Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  apply hz
  rw [← ksp_ktx 0 z.2, k]; rfl

theorem Valid.level_rot (v : r.Valid) (θ : K) (z : Pt K) :
    r.h.level (Plate.rot θ z).1 = r.h.level z.1 := by
  have e := v.level_turn ![0,θ,0] z.1
  rw [Sky.turn, Iso.pos_az, Matrix.cons_val_zero, add_zero, four] at e
  exact e

theorem Patch.axis (h : r.Patch lo p q) (v : r.Valid)
    (hz : z ∈ slit) (i : z.1 ∉ r.box lo) (a : Plate.AxialAt p.H z) :
    Plate.AxialAt q.H z := by
  intro θ
  have j : (Plate.rot θ z).1 ∉ r.box lo := by
    simpa only [box, Set.mem_ofPred_eq, v.level_rot] using i
  rw [← (h _ hz i).2, ← (h _ (rot_slit hz θ) j).2, a θ]

section
variable [Block] {rule : Rule} {d : Date}

/-- Compose two dents. -/
theorem Dent.trans (h : r.Dent rule d hi mid p q) (k : r.Dent rule d mid lo q s)
    (v : r.Valid) : r.Skein rule d hi lo p s := by
  have le := h.lt.le
  obtain ⟨pq, b, hb, mb, start, stop, ab⟩ := h
  obtain ⟨qs, a, ha, ma, start', stop', aa⟩ := k
  refine ⟨pq.trans (qs.mono le), a, b, ha, ma, hb, qs.marked hb mb start, start',
    stop'.trans start, stop, ?_⟩
  intro z hz i x y
  by_cases l : z.1 ∈ r.box mid
  · exact aa _ hz l x
  · exact qs.axis v hz l (ab _ hz i y)

/-- Keep both marks after an axial change ahead of them. -/
theorem Skein.finish (h : r.Skein rule d hi lo p q) (k : r.Patch lo q s)
    (e : r.Axis lo s) (v : r.Valid) : r.Skein rule d hi lo p s := by
  have le := h.lt.le
  obtain ⟨pq, a, b, ha, ma, hb, mb, start, gap, stop, ax⟩ := h
  refine ⟨pq.trans (k.mono le), a, b, ha, k.marked ha ma start, hb,
    k.marked hb mb ((start.trans_le (ordered ha)).trans gap), start, gap, stop, ?_⟩
  intro z hz i x y
  by_cases l : z.1 ∈ r.box lo
  · exact e _ hz l
  · exact k.axis v hz l (ax _ hz i x y)

/-- An edit in the same box before the births. -/
theorem Skein.before (h : r.Skein rule d hi lo q s)
    (k : r.Patch hi p q) : r.Skein rule d hi lo p s :=
  ⟨k.trans h.1, h.2⟩

theorem Dent.before (h : r.Dent rule d hi lo q s)
    (k : r.Patch hi p q) : r.Dent rule d hi lo p s :=
  ⟨k.trans h.1, h.2⟩

/-- If the box is sufficiently low and the plate started with enough
axial symmetry off the box, these births give the Finale. -/
theorem Skein.finale (h : r.Skein rule d hi lo p q)
    (low : hi ≤ Plate.floorLevel r.y.X)
    (axis : ∀ z ∈ slit, z.1 ∉ r.box hi → r.h.R z.1 ≤ Plate.seam r.z.X →
      ¬ Plate.Zone r.h r.y.X z.1 → Plate.AxialAt p.H z)
    (v : r.Valid) : Plate.Finale rule d r.h r.y r.z q.H := by
  obtain ⟨pq, a, b, ha, ma, hb, mb, _, gap, stop, ax⟩ := h
  refine ⟨a, b, ha, ma, hb, mb, gap, stop.trans_le low, ?_⟩
  intro z hz rad zone x y
  by_cases i : z.1 ∈ r.box hi
  · exact ax _ hz i x y
  · exact pq.axis v hz i (axis _ hz i rad zone)

end

end D.Purse
end

/-! ## Movement of mixed generators

Use `Plate.Moor b l p U` for plate width b and higher price l on the mixed
generator over a wide region U. This allows localization on U (`keep`)
or away from U (`off`). Its specialization `Purse.Moor l p U` uses
width 78 and stipend at l.
-/

section
namespace Plate

open ZoomCalc

variable [Zoom] {p q : Plate K} {z : Pt K} {b l b' : ℝ} {U V : Set K4}

/-- Width we use to localize plate statements. -/
def MoorWide (b : ℝ) (U : Set K4) : Prop :=
  ∀ x ∈ U, disc b x ⊆ U

theorem MoorWide.compl (h : MoorWide b U) : MoorWide b Uᶜ :=
  fun _ hx y hy i => hx (h y i (High.sub_symm hy))

theorem MoorWide.inter (h : MoorWide b U) (k : MoorWide b V) : MoorWide b (U ∩ V) :=
  fun x hx _ hy => ⟨h x hx.1 hy, k x hx.2 hy⟩

theorem MoorWide.over (h : MoorWide b U)
    (hx : z.1 ∈ U) {y} (hy : y ∈ disc b z) : y.1 ∈ U :=
  h _ hx (by rw [disc_prod] at hy; exact hy.1)

/-- Good mooring on a region (an edit calculation will often use
the whole deck). No symmetry data needed. -/
structure Moor (b : ℝ) (l : ℝ) (p : Plate K) (U : Set K4) : Prop where
  wide : MoorWide b U
  valid : p.Valid b
  slack : 2*b < l
  small : ∀ z ∈ Plate.band, z.1 ∈ U → Price l (p.S z)

namespace Moor

variable (m : Moor b l p U)
include m

theorem mono (h : MoorWide b V) (sub : V ⊆ U) : Moor b l p V :=
  ⟨h, m.valid, m.slack, fun z hz i => m.small z hz (sub i)⟩

theorem nonneg : 0 ≤ b := m.valid.mix.nonneg

theorem gap : b < l - b := by linarith only [m.slack]

variable [ArcTheory]

theorem dif (hz : z ∈ Plate.band) (i : z.1 ∈ U) {v} (hv : Price 0 v) :
    Price (l - b) (difZ p.S z v) := by
  simpa only [add_zero] using (m.valid.mix.hol z hz).price_difZ_disc
    (fun y hy => m.small y (Plate.disc_subset_band hz m.nonneg hy) (m.wide.over i hy))
    (by simp) hv

omit m [ArcTheory] in
private theorem unit {n} (i : Fin n) : Price 0 (Pi.single i (1:K) : Fin n → K) := by
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem src (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    Price (l - b) (Plate.src p.S z - z) := by
  have h : Price (l - b) (Plate.dx p.S z) :=
    price_pi_iff.mpr fun _ => m.dif hz i ((unit _).pair Price.zero)
  change Price _ (z.1 - z.1, z.2 + Plate.dx p.S z - z.2)
  rw [sub_self, add_sub_cancel_left]
  exact Price.zero.pair h

theorem dst (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    Price (l - b) (Plate.dst p.S z - z) := by
  change Price _ (z.1 + Fin.cons 0 (Plate.dp p.S z) - z.1, z.2 - z.2)
  rw [sub_self, add_sub_cancel_left]
  refine Price.pair (price_pi_iff.mpr ?_) Price.zero
  intro j
  cases j using Fin.cases with
  | zero => exact Price.zero
  | succ j =>
    rw [Fin.cons_succ]
    exact m.dif hz i (Price.zero.pair (unit _))

omit [ArcTheory] in
private theorem preserve {f} (g : Plate.ShiftMap b f)
    (hz : z ∈ Plate.band) {x} (h : Price (l - b) (x - z)) :
    Price (l - b) (f x - f z) :=
  Prices.close fun a ha => by
    have u : High (max a b) (f x - f z) :=
      g.preserves hz (m.nonneg.trans (le_max_right ..)) (h.high (max_lt ha m.gap))
    exact u.price.mono (le_max_left ..)

variable [Plate.Theory]

theorem ofSrc (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    Price (l - b) (Plate.ofSrc p.S z - z) := by
  have h := m.preserve m.valid.read.ofSrc_map hz (m.src hz i)
  rw [m.valid.read.ofSrc_src (Plate.band_subset_slit hz)] at h
  exact h.sub_symm

theorem ofDst (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    Price (l - b) (Plate.ofDst p.S z - z) := by
  have h := m.preserve m.valid.read.ofDst_map hz (m.dst hz i)
  rw [m.valid.read.ofDst_dst (Plate.band_subset_slit hz)] at h
  exact h.sub_symm

theorem pos_price (hz : z ∈ Plate.band) (i : z.1 ∈ U) : Price (l-b) (p.pos z - z) :=
  (m.preserve m.valid.read.dst_map hz (m.ofSrc hz i)).sub_trans (m.dst hz i)

theorem back_price (hz : z ∈ Plate.band) (i : z.1 ∈ U) : Price (l-b) (p.back z - z) :=
  (m.preserve m.valid.read.src_map hz (m.ofDst hz i)).sub_trans (m.src hz i)

theorem pos (hz : z ∈ Plate.band) (i : z.1 ∈ U) : (p.pos z).1 ∈ U :=
  m.wide.over i ((m.pos_price hz i).high m.gap)

theorem back (hz : z ∈ Plate.band) (i : z.1 ∈ U) : (p.back z).1 ∈ U :=
  m.wide.over i ((m.back_price hz i).high m.gap)

theorem back_iff (hz : z ∈ Plate.band) : (p.back z).1 ∈ U ↔ z.1 ∈ U :=
  ⟨fun i => by
    have h := m.pos (m.valid.read.back_map.band_mem hz) i
    rwa [m.valid.read.pos_back (Plate.band_subset_slit hz)] at h, m.back hz⟩

theorem ofDst_iff (hz : z ∈ Plate.band) : (Plate.ofDst p.S z).1 ∈ U ↔ z.1 ∈ U :=
  (m.valid.read.ofDst_fst z).symm ▸ m.back_iff hz

/-! ## Local plate equality -/

omit [ArcTheory] in
private theorem localized (hq : q.Valid b') (w : MoorWide b V)
    (e : ∀ z ∈ Plate.band, z.1 ∈ V → p.S z = q.S z)
    (hz : z ∈ Plate.band) (j : (p.back z).1 ∈ V) :
    q.target z - p.target z = q.H (p.back z) - p.H (p.back z) := by
  apply m.valid.read.local_eq hq (Plate.band_subset_slit hz)
  have hb := m.valid.read.ofDst_map.band_mem hz
  rw [← m.valid.read.ofDst_fst] at j
  exact Filter.mem_of_superset (disc_mem_nhdsZ b) fun x hx =>
    e x (Plate.disc_subset_band hb m.nonneg hx) (w.over j hx)

omit [ArcTheory] in
private theorem fixed (hq : q.Valid b') (w : MoorWide b V)
    (e : ∀ z ∈ Plate.band, z.1 ∈ V → p.S z = q.S z ∧ p.H z = q.H z)
    (hz : z ∈ Plate.band) (j : (p.back z).1 ∈ V) :
    p.target z = q.target z := by
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [m.localized hq w (fun y hy i => (e y hy i).1) hz j,
    (e _ (m.valid.read.back_map.band_mem hz) j).2, sub_self]

theorem diff (hq : q.Valid b')
    (e : ∀ z ∈ Plate.band, z.1 ∈ U → p.S z = q.S z)
    (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    q.target z - p.target z = q.H (p.back z) - p.H (p.back z) :=
  m.localized hq m.wide e hz (m.back hz i)

theorem diff_off (hq : q.Valid b')
    (e : ∀ z ∈ Plate.band, z.1 ∉ U → p.S z = q.S z)
    (hz : z ∈ Plate.band) (i : z.1 ∉ U) :
    q.target z - p.target z = q.H (p.back z) - p.H (p.back z) :=
  m.localized hq m.wide.compl e hz ((m.back_iff hz).not.mpr i)

theorem keep (hq : q.Valid b')
    (e : ∀ z ∈ Plate.band, z.1 ∈ U → p.S z = q.S z ∧ p.H z = q.H z)
    (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    p.target z = q.target z :=
  m.fixed hq m.wide e hz (m.back hz i)

/-- Keep the plate equation off the mooring region when its inputs
are preserved there. In this direction there's no stipend hypothesis
off the region. -/
theorem off (hq : q.Valid b')
    (e : ∀ z ∈ Plate.band, z.1 ∉ U → p.S z = q.S z ∧ p.H z = q.H z)
    (hz : z ∈ Plate.band) (i : z.1 ∉ U) :
    p.target z = q.target z :=
  m.fixed hq m.wide.compl e hz ((m.back_iff hz).not.mpr i)

end Moor
end Plate
end

namespace D.Purse

open ZoomCalc
variable [Zoom] [Request] [Design] [Forecast] {r : Purse}
    {p q : Plate K} {z : Plate.Pt K} {l b b' : ℝ} {U : Set K4}

abbrev Wide (r : Purse) := Plate.MoorWide (r.width 78)
abbrev Moor (r : Purse) (l : ℝ) := Plate.Moor (r.width 78) (r.stipend l)

theorem wide (h : doorWide r.z.year U) : r.Wide U :=
  fun x hx => (disc_anti r.width_le_78).trans (h x hx)

theorem Keel.moor (h : r.Keel l b p) (lo : 0 ≤ l) (width : b ≤ r.width 78)
    (w : r.Wide r.deck) : r.Moor l p r.deck :=
  ⟨w, h.valid.mono width, by rw [two_mul]; exact lt_sub_iff_add_lt.mp (r.width_lt_slack lo), h.small⟩

theorem Moor.drift [ArcTheory] [Plate.Theory] (m : r.Moor l p U)
    (hz : z ∈ Plate.band) (i : z.1 ∈ U) : r.Drift l p z :=
  ⟨m.ofSrc hz i, m.ofDst hz i, m.pos_price hz i, m.back_price hz i⟩

theorem Keel.drift [ArcTheory] [Plate.Theory]
    (h : r.Keel l b p) (lo : 0 ≤ l) (width : b ≤ r.width 78)
    (w : r.Wide r.deck)
    (hz : z ∈ Plate.band) (i : z.1 ∈ r.deck) :
    r.Drift l p z :=
  (h.moor lo width w).drift hz i

theorem Keel.keep [ArcTheory] [Plate.Theory]
    (h : r.Keel l b p) (lo : 0 ≤ l) (width : b ≤ r.width 78)
    (w : r.Wide r.deck) (v : r.Wide U) (sub : U ⊆ r.deck)
    (hq : q.Valid b')
    (e : ∀ z ∈ Plate.band, z.1 ∈ U → p.S z = q.S z ∧ p.H z = q.H z)
    (hz : z ∈ Plate.band) (i : z.1 ∈ U) :
    p.target z = q.target z :=
  ((h.moor lo width w).mono v sub).keep hq e hz i

theorem Keel.off [ArcTheory] [Plate.Theory]
    (h : r.Keel l b p) (lo : 0 ≤ l) (width : b ≤ r.width 78)
    (w : r.Wide r.deck) (v : r.Wide U) (sub : U ⊆ r.deck)
    (hq : q.Valid b')
    (e : ∀ z ∈ Plate.band, z.1 ∉ U → p.S z = q.S z ∧ p.H z = q.H z)
    (hz : z ∈ Plate.band) (i : z.1 ∉ U) :
    p.target z = q.target z :=
  ((h.moor lo width w).mono v sub).off hq e hz i

end D.Purse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
