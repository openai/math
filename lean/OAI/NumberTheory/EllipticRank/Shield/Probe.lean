module

public import OAI.NumberTheory.EllipticRank.Shield.Triangle
public import OAI.NumberTheory.EllipticRank.Shield.Spin
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev out (a : Stencil) (i : a.I) := t.cut (a.atTime i)
abbrev spot (a : Stencil) (i : a.I) := t.can (t.out a i)

abbrev twist := t.lane t.s .sep t.B
abbrev pull := t.twist.comp (t.hw t.s)
abbrev push := (t.gw t.s).comp t.encode

variable (a : Stencil)

abbrev row (f : t.Can.End) (i : a.I) : t.Can ⟶ₕ t.spot a i :=
  (t.trim (a.atTime i)).comp ((t.P a t.s .canon i).comp f)

@[legal] lemma legal_out : Legal (t.out a) := by unfold out; legal
@[legal] lemma legal_spot : Legal (t.spot a) := by unfold spot; legal
@[legal] lemma legal_row : Legal (t.row a) := by unfold row; legal

variable [z.G.Small a.I]

/-- Canonical probe. -/
def K : t.Can.Sub := (Hom.pi (t.row a 1)).ker

/-- Separated probe. -/
def Q : t.Sep.Sub := (t.R t.s).preimage (t.K a)

/-- Probe rank. -/
def scan (f : t.Can.End) : z.G.R := f.range.leak (t.K a)

abbrev vol := t.scan a 1
abbrev cost := t.scan a (t.walk t.s)

abbrev gated (s) := (t.lane s .canon t.B).comp (t.tilt s)

abbrev fee := t.scan a (t.gated t.s)

lemma mem_K {x : t.Can.El ⊤} :
    x ∈ₕ t.K a ↔ ∀ i, t.P a t.s .canon i x ∈ₕ t.tail (a.atTime i) := by
  rw [K, mem_pi_ker]
  simp [row, tail, Plates.tailY, trim, cut]

lemma scan_rank (f) : t.scan a f = (Hom.pi (t.row a f)).rank := by
  have ker : (Hom.pi (t.row a f)).ker = f.preimage (t.K a) := by
    ext
    rw [mem_pi_ker, Hom.mem_preimage, t.mem_K]
    simp [row, tail, Plates.tailY, trim, cut]
  rw [scan, Hom.range, Hom.leak_image, ← ker, Obj.Sub.top_leak]
  exact sub_eq_of_eq_add' (ker_rank _).symm

lemma dim_K : (t.K a).dim + t.vol a = t.Can.dim := by
  rw [vol,t.scan_rank]
  exact ker_rank _

variable [Pages z]

lemma mem_Q {x : t.Sep.El ⊤} :
    x ∈ₕ t.Q a ↔ ∀ i,
      t.R t.s (t.P a t.s .sep i x) ∈ₕ t.tail (a.atTime i) := by
  rw [Q, Hom.mem_preimage, t.mem_K]
  refine forall_congr' fun i => ?_
  rw [← Hom.comp_apply, ← t.R_lane le_rfl, Hom.comp_apply]

lemma K_mono {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k) :
    t.K b ≤ t.K a := by
  rw [Obj.Sub.le_iff]
  intro x hx
  rw [t.mem_K] at hx ⊢
  intro i
  apply t.map_mem_of_P b t.live z.valid_canon
  intro j
  rcases le_or_gt (a.atTime i) (b.atTime j) with le | gt
  · exact t.tail_anti le (t.lane_tail _ (hx j))
  suffices (t.P a t.s .canon i).comp (t.P b t.s .canon j) = 0 by
    rw [← Hom.comp_apply, this]; simp
  have disj (k) : t.tile a i k = std true → t.tile b j k ≠ std true := by
    intro r l
    rw [← t.depth a r, ← t.depth b l] at gt
    exact gt.not_ge (h _)
  unfold P proj
  rw [← t.lane_mul t.live z.valid_canon, ← t.lane_zero t.live z.valid_canon]
  congr 1
  standardize with disj; ext; simp [Matrix.diagonal_apply]; grind

lemma Q_mono {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k) :
    t.Q b ≤ t.Q a :=
  Hom.preimage_mono _ (t.K_mono a h)

lemma scan_mono {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k)
    (f) : t.scan a f ≤ t.scan b f :=
  Obj.Sub.leak_anti_right _ (t.K_mono a h)

lemma dim_gap {b : Stencil} [z.G.Small b.I] (h : ∀ k, a.depth k ≤ b.depth k) :
    (t.Q a).dim - (t.Q b).dim ≤ t.vol b - t.vol a := by
  have d : (t.Q a).leak (t.Q b) ≤ (t.K a).leak (t.K b) :=
    Hom.leak_preimage_le ..
  rw [Obj.Sub.leak, Obj.Sub.leak, inf_eq_right.mpr (t.Q_mono a h),
    inf_eq_right.mpr (t.K_mono a h)] at d
  linarith only [d, t.dim_K a, t.dim_K b]

lemma vert_Q {M} (g : z.k.IntegralAt t.p M) (h : (t.vert M).Bijective)
    (cross : ∀ i, (t.P a t.s .canon i).comp (t.vv t.s .canon M) =
      (t.vv t.s .canon M).comp (t.P a t.s .canon i)) :
    (t.vert M).image (t.Q a) = t.Q a := by
  refine invariant_set h ?_
  rw [Hom.image_le_iff]
  intro x
  rw [Q, Hom.mem_preimage, Hom.mem_preimage, t.mem_K, t.mem_K,
    ← Hom.comp_apply (t.R t.s), t.R_v le_rfl g, Hom.comp_apply]
  intro hx i
  rw [← Hom.comp_apply, cross, Hom.comp_apply]
  exact t.v_tail _ g (hx i)

lemma W_Q : (t.lane t.s .sep t.W).image (t.Q a) = t.Q a :=
  t.vert_Q a ((z.ok_fromInt _).integralAt _) (t.W_bij t.live z.valid_sep)
    (fun _ => (t.W_lane t.live z.valid_canon _).symm)

lemma U_Q : (t.lane t.s .sep t.U).image (t.Q a) = t.Q a := by
  refine invariant_set (t.U_bij t.live z.valid_sep) ?_
  rw [Hom.image_le_iff]
  intro x
  rw [Q, Hom.mem_preimage, Hom.mem_preimage, t.mem_K, t.mem_K,
    ← Hom.comp_apply (t.R t.s), t.R_lane le_rfl, Hom.comp_apply]
  intro hx i
  rw [← Hom.comp_apply]
  apply t.map_mem_of_P a t.live z.valid_canon
  intro j
  rcases lt_or_ge (hval j) (hval i) with d | d
  · rw [← Hom.comp_apply, Hom.comp_assoc, t.U_zero t.live z.valid_canon a d]
    simp
  · rw [Hom.comp_apply]
    exact t.lane_tail _ (t.lane_tail _ (t.tail_anti (a.at_mono d) (hx j)))

lemma pull_push : t.pull.image (t.push.image (t.Q a)) = t.Q a := by
  nth_rw 1 [← t.U_Q a]
  change ((t.lane _ _ _).comp _).image (((t.gw _).comp (t.lane _ _ _)).image _) = _
  rw [Hom.image_comp (t.gw _), ← Hom.image_comp (t.lane ..), t.EU t.live z.valid_sep,
    ← Hom.image_comp _ (t.gw _), Hom.comp_assoc, t.hw_gw t.live, Hom.comp_id,
    ← Hom.image_comp, t.BN t.live z.valid_sep, t.W_Q a]

lemma cost_eq : t.cost a = t.wall.leak (t.Q a) := by
  rw [cost, scan, ← t.R_change le_rfl, Hom.range, Hom.image_comp, Hom.leak_image]
  rfl

lemma fee_eq : t.fee a = (t.pull.image t.wall).leak (t.Q a) := by
  have e : t.gated t.s = (t.R t.s).comp (t.pull.comp (t.change t.s)) := by
    rw [gated, tilt, ← Hom.comp_assoc, ← t.R_lane le_rfl, Hom.comp_assoc, pull, Hom.comp_assoc]
  rw [fee, scan, e, Hom.range, Hom.image_comp, Hom.image_comp, Hom.leak_image]
  rfl

lemma plain_loss :
    (t.Q a).leak t.wall = t.cost a + (t.Q a).dim - t.wall.dim := by
  rw [t.cost_eq, Obj.Sub.leak, Obj.Sub.leak, inf_comm]
  ring

lemma gated_loss :
    (t.push.image (t.Q a)).leak t.wall = t.fee a + (t.Q a).dim - t.wall.dim := by
  have h : t.pull.Injective :=
    (t.B_bij t.live z.valid_sep).1.comp (t.hw_bij t.live).1
  rw [t.fee_eq, ← h.leak_image, t.pull_push, Obj.Sub.leak, Obj.Sub.leak, inf_comm,
    h.dim_image]
  ring
