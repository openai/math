module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.API
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core

import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.CellAnalysis
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD

/-!
# Chamber event ranks on diagonal widths

The event on `q` is the meet of the constant-price cone events on
`q`; here `q` is any subset of the positions (allowing in particular
the full set and singleton or pair subsets). We estimate its net
codimension through the given chamber.

The paired-cut rank formula applies on the whole net. Fraction for
the meet event is a product of single-price fractions, bounded above
by a fixed-width target and below by a power of `press` times that
target. Thus the same bounds apply to normalized codimensions
after including the volume factor. In the shrinking limit the two
bounds coincide even on the boundary of the arena.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Stage

open HMat SF Cones OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {h : Color} {W : Coh} {P : GoodSet}
  [W.Coords] [W.RRegular P] {v : VMark T h W P} {K : ℝ}
  {p q : Finset Pos} {k : Chamber} {A C : HMat ℕ}

/-- Loom at scaled diagonal widths. -/
abbrev loom (v : VMark T h W P) (k : Chamber) (A C : HMat ℕ) :=
  v.loom (k.s • A) (k.c • C)

abbrev net (v : VMark T h W P) (k : Chamber) (A C : HMat ℕ) :=
  (loom v k A C).net k.B 1

def shape (k : Chamber) (p : Finset Pos) (A C : HMat ℕ) : Shape :=
  .diag (yAxes p) (zAxes p) (k.s • A) (k.c • C)

/-- Ambient net object. -/
abbrev obj (v : VMark T h W P) (k : Chamber) (A C : HMat ℕ) :=
  W.η.ob ((loom v k A C).obj k.B 1)

/-- Event cut. -/
abbrev cut (v : VMark T h W P) (k : Chamber) (p q : Finset Pos) (A C : HMat ℕ) :=
  (net v k A C).event k.B (pairing p) (k.event q)

lemma loomLaw [W.TorComplete] [LoomTheory] (S : Session v p K)
    (a : A.DP (yAxes p)) (c : C.DP (zAxes p)) :
    (v.loom A C).Law P (.diag (yAxes p) (zAxes p) A C) (pairing p) :=
  LoomTheory.law T.E h S.strong.full S.goodE (fun _ => S.room.color) a c
    (pairing_valid p) (pairing_signed p)

lemma law [W.TorComplete] [LoomTheory] (S : Session v p K) (g : k.Good)
    (f : Split p A C) :
    (net v k A C).Law k.B (shape k p A C) len (loom v k A C).mult (pairing p) :=
  (loomLaw S (f.y_scaled g) (f.z_scaled g)).generic ..

lemma rho (S : Session v p K) (a : A.DP (yAxes p)) :
    (v.q.rf A).ρ = volY p A := by
  rw [PacketRF.rf, W.rho_rf, S.strong.full.wall.rk a.wallPD.valid,
    a.pd.restr.detP_eq, det_y a, one_mul]

section
variable [Coh.HorizontalAPI]

lemma mult (S : Session v p K) (a : A.DP (yAxes p)) (c : C.DP (zAxes p)) :
    (v.loom A C).mult = volY p A * volZ p C := by
  change (v.q.rf A).ρ * W.r (W.horiz T.E C) = _
  rw [rho S a, W.r_horiz T.E c.toPD, det_z c]

lemma mult_mass (S : Session v p K) (g : k.Good) (f : Split p A C) :
    (loom v k A C).mult * k.B.mass = k.unit p * volume p (A+C) := by
  rw [loom, mult S (f.y_scaled g) (f.z_scaled g), volY_rat_smul, volZ_rat_smul,
    Chamber.unit, f.volume_eq]
  ring

lemma mult_pos (S : Session v p K) (g : k.Good) (f : Split p A C) :
    0 < (loom v k A C).mult := by
  rw [loom, mult S (f.y_scaled g) (f.z_scaled g)]
  exact mul_pos (volY_pos (f.y_scaled g)) (volZ_pos (f.z_scaled g))

omit [Coh.HorizontalAPI] in
lemma rank (v : VMark T h W P) (A C : HMat ℕ) (B : Box) (w : ℝ) :
    W.r ((v.loom A C).obj B w) = (v.loom A C).mult * B.mass := by
  change W.r (v.q.S A B w * W.horiz T.E C) =
    (v.q.rf A).ρ * W.r (W.horiz T.E C) * B.mass
  rw [W.r_mul, mul_right_comm]
  congr 1
  exact (W.isRF _).rank_S ..

lemma obj_rank (S : Session v p K) (g : k.Good) (f : Split p A C) :
    (obj v k A C).rk = k.unit p * volume p (A+C) :=
  (rank v _ _ _ _).trans (mult_mass S g f)

end

/-- Limiting per-index occupancy. -/
def occ (A C : HMat ℕ) (x : Pos) : ℝ :=
  (A.diagonal x.b + C.diagonal x.a) / (A.diagonal x.b * C.diagonal x.a)

def target (p q : Finset Pos) (A C : HMat ℕ) : ℝ :=
  volume p (A+C) * ∏ x ∈ q, occ A C x

lemma occ_pos (f : Split p A C) {x} (hx : x ∈ p) : 0 < occ A C x :=
  div_pos (add_pos (f.balance hx).left (f.balance hx).right)
    (mul_pos (f.balance hx).left (f.balance hx).right)

lemma target_eq (sub : q ⊆ p) (f : Split p A C) (full : Full (p \ q) (A+C)) :
    target p q A C = weight p (A+C) := by
  have pos {x} (hx : x ∈ p) := mul_pos (f.balance hx).left (f.balance hx).right
  have eq : ∏ x ∈ q, occ A C x = ∏ x ∈ p, occ A C x := by
    apply Finset.prod_subset sub
    intro x hx hn
    have e := full x (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
    rw [f.diag_y, f.diag_z] at e
    rw [occ, e, div_self (pos hx).ne']
  rw [target, volume, weight, eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [f.diag_y, f.diag_z, occ, mul_div_cancel₀ _ (pos hx).ne']

lemma area_cell (B : Box) : B.cell.area = B.mass := by
  simp [Cell.area, Box.cell, Box.mass, mul_comm]

section Prob
open MeasureTheory Set

private lemma intervalLaw_real (t : ℝ) :
    intervalLaw.real (Iic t) = min 1 (max t 0) := by
  rw [Measure.real, intervalLaw, Measure.restrict_apply measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, Real.volume_Ioc, ENNReal.toReal_ofReal', sub_zero]
  simp [max_min_distrib_right]

private lemma product_region (s : Finset ℕ) (H : ℕ → ℝ) (t : ℝ)
    (pos : ∀ i ∈ s, 0 < H i) :
    noise.real {u | ∀ i ∈ s, u i * H i ≤ t} =
      ∏ i ∈ s, min 1 (max t 0 / H i) := by
  have e : {u : ℕ → ℝ | ∀ i ∈ s, u i * H i ≤ t} =
      (s : Set ℕ).pi (fun i => Iic (t / H i)) := by
    ext u
    exact ⟨fun h i hi => (le_div_iff₀ (pos i hi)).mpr (h i hi),
      fun h i hi => (le_div_iff₀ (pos i hi)).mp (h i hi)⟩
  rw [e, Measure.real, noise, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Measure.real_def, intervalLaw_real, ← max_div_div_right (pos i hi).le,
    zero_div]

variable (Λ : Type*)

private abbrev caps (k : Chamber) (p : Finset Pos) (A C : HMat ℕ) :=
  (shape k p A C).cap (pairing (Λ := Λ) p)

private lemma caps_eq (k : Chamber) (p : Finset Pos) (A C : HMat ℕ) (x : Pos) :
    caps Λ k p A C x.b = cap (k.s * A.diagonal x.b) (k.c * C.diagonal x.a) := by
  simp [caps, Shape.cap, shape, Shape.diag, diagonal_rat_smul]

variable (g : k.Good) (sub : q ⊆ p) (f : Split p A C)
include g sub f

private lemma frac_eq {z} (hz : z ∈ k.B.cell.closed) :
    (k.event q).frac (caps Λ k p A C) z =
      ∏ x ∈ q, k.price.frac (k.s * A.diagonal x.b) (k.c * C.diagonal x.a) z := by
  unfold Event.frac Event.share Event.region
  simp_rw [k.event_holds]
  rw [product_region]
  · rw [yAxes, Finset.prod_image Pos.b_injective.injOn]
    simp only [caps_eq]; rfl
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    rw [caps_eq]
    exact g.level_pos.trans (g.legal (f.balance (sub hx)) hz.1)

private lemma integral_bounds :
    k.B.cell.integral ((k.event q).frac (caps Λ k p A C)) ∈
      Icc (k.B.mass * (k.press ^ q.card * ∏ x ∈ q, occ A C x))
          (k.B.mass * ∏ x ∈ q, occ A C x) := by
  have int : IntegrableOn ((k.event q).frac (caps Λ k p A C)) k.B.cell.half :=
    (k.valid_event sub).integrableOn_half ..
  constructor
  · rw [← area_cell, ← Cell.integral_const]
    refine setIntegral_mono_on (Cell.integrableOn_half continuousOn_const)
      int Cell.measurableSet_half ?_
    intro z hz
    rw [frac_eq Λ g sub f (Cell.half_subset hz), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · exact fun x hx => (mul_pos g.press_pos (occ_pos f (sub hx))).le
    · exact fun x hx => g.lower_frac (f.balance (sub hx)) (Cell.half_subset hz)
  · rw [← area_cell, ← Cell.integral_const]
    refine setIntegral_mono_on int (Cell.integrableOn_half continuousOn_const)
      Cell.measurableSet_half ?_
    intro z hz
    rw [frac_eq Λ g sub f (Cell.half_subset hz)]
    apply Finset.prod_le_prod₀
    · exact fun x hx => le_trans (mul_pos g.press_pos (occ_pos f (sub hx))).le
        (g.lower_frac (f.balance (sub hx)) (Cell.half_subset hz))
    · exact fun x hx => g.upper_frac (f.balance (sub hx)) (Cell.half_subset hz)

end Prob

variable [W.TorComplete] [LoomTheory] [Coh.HorizontalAPI] [PairedThm.{0,1}]

lemma estimates (S : Session v p K) (g : k.Good) (f : Split p A C) (sub : q ⊆ p) :
    (obj v k A C).codim (cut v k p q A C) / k.unit p ∈
      Set.Icc (k.press ^ q.card * target p q A C) (target p q A C) := by
  have pos := g.unit_pos p
  change (len (net v k A C).hi - len (cut v k p q A C)) / _ ∈ _
  rw [cut, (law S g f).paired.event_rank (k.valid_event sub)]
  obtain ⟨lo, hi⟩ := integral_bounds (h.curve T.E).dyadic g sub f
  constructor
  · rw [le_div_iff₀' pos]
    apply le_trans _ (mul_le_mul_of_nonneg_left lo (mult_pos S g f).le)
    rw [← mul_assoc (loom v k A C).mult, mult_mass S g f, target]
    exact le_of_eq (by ring)
  · rw [div_le_iff₀' pos]
    apply le_trans (mul_le_mul_of_nonneg_left hi (mult_pos S g f).le)
    rw [← mul_assoc, mult_mass S g f, target, mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.Paired.Stage
