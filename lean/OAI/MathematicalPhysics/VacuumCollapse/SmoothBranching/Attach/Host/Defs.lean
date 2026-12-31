module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
public import Mathlib.Basic.Real.Sign

/-!
# Complete the chambers in the exterior

We attach quiet legs to the two chamber layers at cylinder seams, and unfold
the outer static shelf to spatial infinity. The chart is in quiet marking:
`p=(s,y)`, with time *outward*. Each layer reaches from a lower graph, Σ on
the past side or rounded fold on the future side, up to `s=0`.

The past layer is reset vertically to give another quiet leg on Σ.
On the future side:
* Closed case: follow the marked optical sheet down through the layer.
  Reset to obtain a quiet leg on F.
* Crease case: the layer can extend *past* the marked seam, up to a stop.
  Preserve it (including any excess), as well as the coordinates.
  Before evolving, trim to the seam from below.

`Layer` is a chamber layer. `Kite`: geometry for a quiet future leg, shelf
and optionally a chamber layer (crease). `Graft`: side trim specification
prior to constructing the temporal Deck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cartan Quiet Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ## Shelf -/

def wedge (m R : ℝ) : Set (V 4) :=
  {p | R ≤ rad (sp p) ∧ p 0 ≤ 0 ∧ Static.B m R (sp p) - Static.F m (sp p) ≤ p 0 ∧
    p 0 ≤ Static.B m R (sp p)}

structure Shelf (k : ℕ) (m R : ℝ) (c : Cap) : Prop where
  vacuum {p} : p ∈ wedge m R → ∀ᶠ q in 𝓝 p, c.Vacuum k q
  edge {p} : p ∈ wedge m R → ∀ᶠ q in 𝓝 p,
    c.g q = (edge m R).g q ∧ c.Ω q = (edge m R).Ω q

lemma closed_wedge [Static.API] {m R : ℝ} (hm : 0 ≤ m) (hR : 20000 * m < R) :
    IsClosed (wedge m R) := by
  have d : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp
  apply isClosed_iff_frequently.mpr
  intro p hp
  have hr : R ≤ rad (sp p) :=
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds d.continuousAt
      (hp.mono fun _ h => h.1)
  have facts := Static.API.outerFacts (x := sp p) (m := m) ⟨hm, hR.trans_le hr⟩
  have hsp : ContinuousAt sp p := continuous_sp.continuousAt
  have b := (facts.B_cd R).continuousAt.comp hsp
  have f := facts.F_smooth.cd.continuousAt.comp hsp
  have cp : ContinuousAt (fun p => p 0) p := (continuous_apply _).continuousAt
  exact ⟨hr, le_of_tendsto_of_tendsto_of_frequently cp tendsto_const_nhds
    (hp.mono fun _ h => h.2.1), le_of_tendsto_of_tendsto_of_frequently (b.sub f) cp
    (hp.mono fun _ h => h.2.2.1), le_of_tendsto_of_tendsto_of_frequently cp b
    (hp.mono fun _ h => h.2.2.2)⟩

/-! ## Chamber layer -/

structure Layer where
  /-- Outer seam radius. Negative for empty layer. -/
  D : ℝ
  b : V 3 → ℝ
  /-- Side function, e.g. negative of the radial gap. -/
  χ : V 4 → ℝ
  /-- Chamber metric. -/
  g : V 4 → Mat 4 4

def Sign (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

namespace Layer
variable (L : Layer)

def slab : Set (V 4) :=
  {p | rad (sp p) ≤ L.D ∧ p 0 ∈ Icc (L.b (sp p)) 0}

def U : Set (V 4) := {p | p ∈ L.slab ∧ 0 ≤ L.χ p}

def base (y : V 3) : V 4 := tx (L.b y) y

def floorTime (p : V 4) : ℝ := p 0 - L.b (sp p)

def slice : Data :=
  Coord.sliceData
    (Coord.pullback (fun p => tx (p 0 + L.b (sp p)) (sp p)) L.g) 0

/-- Layer geometry, with data before and after prepending it.
We give both in cap spatial marking, i.e. with y as label.
`d` is at the seam, `e` at the lower graph. -/
structure Fine (k : ℕ) (R : ℝ) (d e : Data) : Prop where
  small : L.D < R
  nonpos : ∀ y, L.b y ≤ 0
  cd : ContDiff ℝ k L.b
  outside {y} : L.D ≤ rad y →
    ∀ᶠ x in 𝓝 y, L.b x = 0 ∧ e x = d x ∧ 0 < L.χ (L.base x)
  positive {p} : p ∈ L.slab → 0 < L.χ p → ∀ᶠ q in 𝓝 p, 0 < L.χ q
  negative {p} : p ∈ L.slab → L.χ p < 0 → ∀ᶠ q in 𝓝 p, L.χ q < 0
  vacuum {p} : p ∈ L.U →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k L.g q ∧ Sliced (L.g q) ∧ Coord.ricci L.g q = 0
  temporal {y} : L.base y ∈ L.U →
    (Cone.ofSlice (L.g (L.base y))).temporal (fun j => pd j L.floorTime (L.base y))
  data {y} : L.base y ∈ L.U → ∀ᶠ x in 𝓝 y, e x = L.slice x

def Meets (c : Cap) (K : Set (V 4)) : Prop :=
  ∀ y, rad y ≤ L.D → tx 0 y ∈ K → 0 ≤ L.χ (tx 0 y) ∧
    ∀ᶠ p in 𝓝 (tx 0 y), c.g p = L.g p ∧ c.Ω p = 1

structure Horizon (k : ℕ) (α : V 3 → ℝ) : Prop where
  sign : ∀ y, Sign (L.χ (tx 0 y)) (α y)
  sheet {p} : p ∈ L.U → L.χ p = 0 →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k L.χ q ∧ (L.χ q = 0 →
      let v := Coord.gradUp L.g L.χ q
      0 < v 0 ∧ bil (L.g q) v v = 0)

structure ResetMark (β : V 3 → ℝ) : Prop where
  sign : ∀ y, Sign (β y) (L.χ (L.base y))
  grad {y} : β y = 0 →
    ∃ a : ℝ, 0 < a ∧ fderiv ℝ β y = a • fderiv ℝ (L.χ ∘ L.base) y

def empty : Layer := ⟨-1, fun _ => 0, fun _ => 1, fun _ => 0⟩
end Layer

structure Marking (x : V 3 ≃ₜ V 3) : Prop where
  zero : x 0 = 0
  cd : ContDiff ℝ ∞ x
  cd_inv : ContDiff ℝ ∞ x.symm
  tail : ∃ r, ∀ z, r ≤ rad z → x z = z

/-! ## Kite -/

structure Kite where
  /-- Future chamber. Empty in the reset version. -/
  L : Layer
  /-- Aperture parameter; level `a/2` centers the spanning sheet. -/
  a : ℝ
  /-- Mass parameter. -/
  m : ℝ
  /-- Quiet shelf radius. -/
  R : ℝ
  c : Cap
  K : Set (V 4)
  h : V 4 → ℝ
  α : V 3 → ℝ
  /-- Seam data. -/
  d : Data
  /-- Lower graph data. -/
  e : Data
  /-- Marking change z → y at the lower graph. -/
  x : V 3 ≃ₜ V 3

namespace Kite
variable (v : Kite)

structure Start (k : ℕ) : Prop where
  fine : v.L.Fine k v.R v.d v.e
  meets : v.L.Meets v.c v.K
  future : Future k v.m v.R v.d v.α v.a v.c v.K v.h
  aligned : Aligned v.m v.R v.c
  tail : v.d.StaticEnd v.m v.R
  mark : Marking v.x
  width : v.a ∈ Ioo 0 1
  large : 1 < v.R
  small : v.L.D ≤ v.R / 2

def core : Set (V 4) := v.K ∪ v.L.U
def W : Set (V 4) := v.core ∪ wedge v.m v.R

structure Ok (k : ℕ) : Prop extends v.Start k where
  shelf : Shelf k v.m v.R v.c
  chamber {p} : p ∈ v.L.U → ∀ᶠ q in 𝓝 p, v.c.g q = v.L.g q ∧ v.c.Ω q = 1
  vacuum {p} : p ∈ v.W → ∀ᶠ q in 𝓝 p, v.c.Vacuum k q

def mark (z : V 3) : V 4 := v.L.base (v.x z)
end Kite

/-! ## Completing up to the pocket

For future prepend the band width is zero, and `ResetMark` records the sign
and transverse differential relative to the chamber side coordinate.
`finish`: obtain a kite metric that agrees already in one chart; no further
patching is needed after reaching `Ok`.
-/

class CapAPI : Prop where
  past {L : Layer} {k : ℕ} (hk : 10 ≤ k) {m R : ℝ} {d e : Data} {c K v}
      (layer : L.Fine (k + 10) R d e) (full : ∀ p, 0 < L.χ p)
      (quiet : Past (k + 10 : ℕ) m R d c K v) (edge : Aligned m R c)
      (seam : L.Meets c K) :
    ∃ c' K' v', Past k m R e c' K' v' ∧ Aligned m R c'
  future {L : Layer} {k : ℕ} (hk : 10 ≤ k) {m R : ℝ} {d e : Data} {c K h α}
      (layer : L.Fine (k + 100) R d e) (side : L.Horizon (k + 100) α)
      (quiet : Future (k + 100 : ℕ) m R d α 0 c K h) (edge : Aligned m R c)
      (seam : L.Meets c K) :
    ∃ c' K' h' β, Future k m R e β 0 c' K' h' ∧ Aligned m R c' ∧ L.ResetMark β
  finish_joint {k : ℕ} (hk : 10 ≤ k) {v : Kite} (hv : v.Start (k + 2)) :
    ∃ c', Kite.Ok { v with c := c' } k ∧
      ∀ p ∈ v.K, ∀ᶠ q in 𝓝 p, c'.g q = v.c.g q ∧ c'.Ω q = v.c.Ω q

theorem CapAPI.finish [CapAPI] {k : ℕ} (hk : 10 ≤ k) {v : Kite} (hv : v.Start (k + 2)) :
    ∃ c', Kite.Ok { v with c := c' } k := by
  obtain ⟨c, hc, -⟩ := CapAPI.finish_joint hk hv
  exact ⟨c, hc⟩

/-! ## Graft: where to trim the side

Here `l` is a provisional label of outgoing cuts.
Use it on the *compact* core only. Keep `l ≤ hi`. Out by the static end
we'll automatically be low, on the retained side.
-/

structure Graft where
  low : ℝ
  lo : ℝ
  last : ℝ
  hi : ℝ
  l : V 4 → ℝ
  /-- Tilt mask -/
  P : V 4 → ℝ
  /-- Keep zero optical, warp above zero; `false` for the crease. -/
  closed : Bool

namespace Graft
variable (G : Graft) (v : Kite)

def pocket : Set (V 4) :=
  {p | p ∈ v.core ∧ G.l p ≤ G.hi}

structure Ok (k : ℕ) : Prop where
  /-- Width hierarchy; room below `lo` for extending the bottom label. -/
  order : -(v.a / 2) < G.low ∧ G.low < G.lo ∧ G.lo < G.last ∧
    0 < G.last ∧ G.last < G.hi ∧ G.hi < v.a / 2
  neg : G.closed = true → G.lo < 0
  cont {p} : p ∈ v.core → ∀ᶠ q in 𝓝 p, ContinuousAt G.l q
  cd {p} : p ∈ G.pocket v → G.low ≤ G.l p → ContDiffAt ℝ k G.l p
  -- Don't see the raw chamber side or quiet edge; seams align.
  off_layer {p} : p ∈ G.pocket v → p ∈ v.L.U →
    0 < v.L.χ p ∧ (p 0 = 0 → p ∈ v.K)
  off_quiet {p} : p ∈ G.pocket v → p ∈ v.K → 0 < v.h p
  shelf {y} : tx 0 y ∈ v.K → v.R ≤ rad y → G.l (tx 0 y) < G.low
  scri {p} : p ∈ v.K → v.c.Ω p = 0 →
    ∀ᶠ q in 𝓝 p,
      (G.low ≤ G.l q ∨ G.low ≤ v.a / 2 - v.h q) →
        (G.l q ≤ G.hi ∨ v.a / 2 - v.h q ≤ G.hi) →
      ∀ᶠ r in 𝓝 q, G.l r = v.a / 2 - v.h r
  -- Radial order in fold marking
  zero : v.mark 0 ∉ G.pocket v
  radial {z} : v.mark z ∈ G.pocket v → G.low ≤ G.l (v.mark z) →
    fderiv ℝ (G.l ∘ v.mark) z z < 0
  -- Conditions for tilting
  speed {p} : p ∈ G.pocket v → G.lo ≤ G.l p →
    (Cone.ofSlice (v.c.g p)).mono (fun j => pd j G.l p) ∧
    sp (fun j => pd j G.l p) ≠ 0
  mask {p} : p ∈ G.pocket v → G.lo ≤ G.l p →
    ContDiffAt ℝ k G.P p ∧ G.P p ∈ Icc 0 1 ∧
    ((Cone.ofSlice (v.c.g p)).temporal (fun j => pd j G.l p) ∨
      (∀ᶠ q in 𝓝 p, G.P q = 1))
  stop {y} : G.closed = false → v.L.base y ∈ G.pocket v → G.lo ≤ G.l (v.L.base y) →
    (∀ᶠ x in 𝓝 y, v.L.b x = v.L.b y) ∧ ∀ᶠ q in 𝓝 (v.L.base y), G.P q = 0
  optical : G.closed = true → (∀ p, G.P p = 1) ∧
    ∀ p ∈ G.pocket v, G.lo ≤ G.l p → ∀ᶠ q in 𝓝 p, Outflow v.c (-G.l) q

end Graft

/-! ## Layer facts -/

namespace Layer
open Extensions

variable {L : Layer} {k k' : ℕ} {R : ℝ} {d e : Data} {p : V 4}

@[simp] lemma base_zero (L : Layer) (y) : L.base y 0 = L.b y := rfl
@[simp] lemma sp_base (L : Layer) (y) : sp (L.base y) = y := sp_tx ..

lemma Fine.of_le (hf : L.Fine k R d e) (hk : k' ≤ k) : L.Fine k' R d e := { hf with
  cd := hf.cd.of_le (by exact_mod_cast hk)
  vacuum := fun h => (hf.vacuum h).mono fun _ he =>
    ⟨he.1.of_le (by exact_mod_cast hk), he.2⟩ }

lemma Horizon.of_le {α} (hs : L.Horizon k α) (hk : k' ≤ k) : L.Horizon k' α := { hs with
  sheet := fun h hz => (hs.sheet h hz).mono fun _ he =>
    ⟨he.1.of_le (by exact_mod_cast hk), he.2⟩ }

@[simp] lemma empty_U : empty.U = ∅ :=
  eq_empty_of_forall_notMem fun _ h => (by norm_num : (-1 : ℝ) < 0).not_ge
    ((rad_nonneg _).trans h.1.1)

lemma empty_meets (c K) : empty.Meets c K :=
  fun _ h => False.elim ((by norm_num : (-1 : ℝ) < 0).not_ge ((rad_nonneg _).trans h))

lemma empty_fine (hR : 0 < R) : empty.Fine k R d d where
  small := (by norm_num : (-1 : ℝ) < 0).trans hR
  nonpos _ := le_rfl
  cd := contDiff_const
  outside _ := Eventually.of_forall fun _ => ⟨rfl, rfl, zero_lt_one⟩
  positive _ h := Eventually.of_forall fun _ => h
  negative _ h := Eventually.of_forall fun _ => h
  vacuum := by simp
  temporal := by simp
  data := by simp

lemma Fine.base_slab (hf : L.Fine k R d e) {y} (hy : rad y ≤ L.D) :
    L.base y ∈ L.slab := by
  rw [slab, mem_ofPred, sp_base, base_zero]
  exact ⟨hy, le_rfl, hf.nonpos y⟩

lemma Fine.seam_slab (hf : L.Fine k R d e) {y} (hy : rad y ≤ L.D) :
    tx 0 y ∈ L.slab := by
  rw [slab, mem_ofPred, sp_tx, tx_zero]
  exact ⟨hy, hf.nonpos y, le_rfl⟩

lemma Fine.compact_slab (hf : L.Fine k R d e) : IsCompact L.slab := by
  have cs : Continuous (sp (n := 3)) := continuous_sp
  have c : IsClosed L.slab :=
    (isClosed_le (continuous_rad.comp cs) continuous_const).inter
      ((isClosed_le (hf.cd.continuous.comp cs) (continuous_apply _)).inter
        (isClosed_le (continuous_apply _) continuous_const))
  have k := isCompact_rad_le (n := 3) L.D
  obtain ⟨a, ha⟩ := k.bddBelow_image hf.cd.continuous.continuousOn
  refine (((isCompact_Icc (a := a) (b := 0)).prod k).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset c ?_
  intro p hp
  exact ⟨(p 0, sp p), ⟨⟨(ha ⟨_, hp.1, rfl⟩).trans hp.2.1, hp.2.2⟩, hp.1⟩, tx_sp p⟩

lemma Fine.compact (hf : L.Fine k R d e) : IsCompact L.U := by
  have h := hf.compact_slab
  refine h.of_isClosed_subset (isClosed_iff_frequently.mpr fun p hp => ?_) (fun _ h => h.1)
  have hps := h.isClosed.mem_of_frequently_of_tendsto (hp.mono fun _ h => h.1) tendsto_id
  exact ⟨hps, le_of_not_gt fun hl =>
    ((hp.and_eventually (hf.negative hps hl)).exists).elim fun _ h => h.2.not_ge h.1.2⟩

end Layer

namespace Kite

variable {v : Kite} {k : ℕ}

lemma Start.compact_core (hv : v.Start k) : IsCompact v.core :=
  hv.future.compact.union hv.fine.compact

lemma Start.closed [Static.API] (hv : v.Start k) : IsClosed v.W :=
  hv.compact_core.isClosed.union (closed_wedge hv.future.mass hv.future.radius)

end Kite

lemma Graft.Ok.compact {v : Kite} {G : Graft} {k : ℕ}
    (h : G.Ok v k) (hv : v.Start k) : IsCompact (G.pocket v) := by
  have c : ContinuousOn G.l v.core :=
    fun _ hp => (h.cont hp).self_of_nhds.continuousWithinAt
  exact hv.compact_core.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed hv.compact_core.isClosed
      (isClosed_Iic (a := G.hi))) inter_subset_left

/-! ## Utilities -/

namespace Sign
variable {a b c : ℝ}

lemma refl (a : ℝ) : Sign a a := ⟨Iff.rfl, Iff.rfl⟩
lemma symm (h : Sign a b) : Sign b a := ⟨h.1.symm, h.2.symm⟩

lemma trans (h : Sign a b) (g : Sign b c) : Sign a c :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

lemma nonneg (h : Sign a b) : 0 ≤ a ↔ 0 ≤ b := by
  rw [← not_lt, ← not_lt, h.2]

lemma nonpos (h : Sign a b) : a ≤ 0 ↔ b ≤ 0 := by
  rw [← not_lt, ← not_lt, h.1]

lemma zero (h : Sign a b) : a = 0 ↔ b = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, h.nonneg, h.nonpos]

lemma neg (h : Sign a b) : Sign (-a) (-b) := by
  simpa only [Sign, neg_pos, neg_lt_zero] using And.intro h.2 h.1

lemma of_pos (ha : 0 < a) (hb : 0 < b) : Sign a b :=
  ⟨iff_of_true ha hb, iff_of_false ha.not_gt hb.not_gt⟩

lemma of_neg (ha : a < 0) (hb : b < 0) : Sign a b :=
  ⟨iff_of_false ha.not_gt hb.not_gt, iff_of_true ha hb⟩

lemma sign_real (a : ℝ) : Sign (Real.sign a) a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; exact of_neg (by norm_num) h
  · rw [Real.sign_zero]; exact refl _
  · rw [Real.sign_of_pos h]; exact of_pos zero_lt_one h

lemma iff_sign : Sign a b ↔ Real.sign a = Real.sign b where
  mp h := by simp only [Real.sign, h.1, h.2]
  mpr h := (sign_real a).symm.trans (h.symm ▸ sign_real b)

end Sign

lemma joint_closed {X Y : Type*} [TopologicalSpace X] [RegularSpace X]
    [SecondCountableTopology X] [Nonempty Y] {K L : Set X} {f g : X → Y}
    (hK : IsClosed K) (hL : IsClosed L) (h : ∀ x ∈ K ∩ L, f =ᶠ[𝓝 x] g) :
    ∃ u : X → Y, (∀ x ∈ K, u =ᶠ[𝓝 x] f) ∧ (∀ x ∈ L, u =ᶠ[𝓝 x] g) := by
  let P (x : X) (v : X → Y) :=
    (x ∈ K → v =ᶠ[𝓝 x] f) ∧ (x ∈ L → v =ᶠ[𝓝 x] g)
  refine (glue_germs (S := K ∪ L) P ?_ ?_).elim (fun u hu => ?_)
  · intro x _
    by_cases hx : x ∈ K
    · refine ⟨f, ?_⟩
      by_cases hx' : x ∈ L
      · filter_upwards [eventually_eventually_nhds.mpr (h x ⟨hx, hx'⟩)] with _ he _
        exact ⟨fun _ => .rfl, fun _ => he⟩
      · filter_upwards [hL.isOpen_compl.mem_nhds hx'] with _ hn _
        exact ⟨fun _ => .rfl, fun hy => False.elim (hn hy)⟩
    · refine ⟨g, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with _ hn _
      exact ⟨fun hy => False.elim (hn hy), fun _ => .rfl⟩
  · rintro x (hx|hx) _ _ p q
    · exact (p.1 hx).trans (q.1 hx).symm
    · exact (p.2 hx).trans (q.2 hx).symm
  · refine ⟨u, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨_, hp, he⟩ := hu x (Or.inl hx)
      exact he.trans (hp.1 hx)
    · obtain ⟨_, hp, he⟩ := hu x (Or.inr hx)
      exact he.trans (hp.2 hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host
