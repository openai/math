module

public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.C03.Tiles.Wall
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C15.Propagation.Bounds
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C03.Form.LatSub
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C15.Propagation
open BSD.AC ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {B : A.Bundle} {v : A.Place}

/-! ### Fees and tiles -/

variable {L M : v.Lat B} {U : B.DCut}

private theorem dgood (L : v.Lat B) (U : B.DCut) :
    L.bundle.DGood U ↔ B.DGood U :=
  L.bundle_good _

private theorem qfee (L : v.Lat B) (h : B.DGood U) :
    (L.quot (ofDual U) h.good).form.mass = L.bundle.fee U := by
  rw [BarePlace.Lat.form_quot, Form.mass_quot]
  rfl

private theorem fee_zeroLat (U : B.DCut) :
    (0 : v.Lat B).bundle.fee U = B.fee U := by
  change B.form.mass - B.form.price (ofDual U) = _
  rw [B.form_mass, B.form_price]
  rfl

private theorem fee_mono (h : L ≤ M) (hu : B.DGood U) :
    L.bundle.fee U ≤ M.bundle.fee U := by
  rw [← qfee L hu, ← qfee M hu]
  exact Form.mass_mono (BarePlace.Lat.quot_mono (ofDual U) hu.good h)

private theorem price_tile (v : A.Place) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (J : B.Cut) {X : B.Cut} (hx : B.Good X) :
    (v.tile B a (a+t) J).bundle.price X = B.price X +
      v.n * (len (v.specL t B X ⊓ v.specL t B J) + a * len X) := by
  change (v.tile B a (a+t) J).form.price X = _
  rw [v.tile_eq_of_le B (le_add_of_nonneg_right ht), add_sub_cancel_left,
      v.price_shift_embed _ _ _ _ hx, max_eq_left ht, add_sub_cancel_right,
      Place.specL, Place.specL, ← map_inf, BarePlace.len_wrapR,
      BarePlace.ord_len, v.spec_eq_sp t hx]

private theorem fee_tile (v : A.Place) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (J : B.DCut) (hu : B.DGood U) :
    (v.tile B a (a+t) (ofDual J)).bundle.fee U = B.fee U +
      v.n * (gap (v.dspec t B U) (v.dspec t B J) + a * len U) := by
  have total := price_tile v a ht (ofDual J) B.good_top
  rw [Bundle.price_top, Bundle.price_top, v.specL_top, top_inf_eq, Obj.len_top] at total
  rw [Bundle.fee, Bundle.fee, total, price_tile v a ht (ofDual J) hu.good,
      DCut.gap_def, v.ofDual_dspec, v.ofDual_dspec, gap_eq,
      inf_comm (v.specL t B (ofDual J)), DCut.len_def U]
  ring

@[expose] public section

/-- Data of one width and marker; a lattice change and its book balance. -/
structure Shop (R w : ℝ) (L : v.Lat B) : Prop where
  rate : 0 < R
  width : 0 < w
  neutral : B.Neutral
  rank : B.rank = w
  norm : v.n = 1
  nonneg : 0 ≤ L
  mass : L.bundle.mass = R * w^2 / 2

/-- Dual prefix (of low prices) in sale lattice. -/
def shelf (L : v.Lat B) (R s : ℝ) : B.DCut :=
  toDual (L.bundle.strict (R*s))

end

private theorem put_ge (L : v.Lat B) (hu : B.DGood U) (p : ℝ) :
    p * len U - L.bundle.fee U ≤ L.bundle.put p :=
  L.bundle.le_put ((dgood L U).mpr hu).good p

private theorem value (L : v.Lat B) (R s : ℝ) :
    L.bundle.put (R*s) = R*s*len (shelf L R s) - L.bundle.fee (shelf L R s :) := by
  rw [Bundle.put_eq]
  change _ = R*s*(L.bundle.rank-len (L.bundle.strict (R*s))) -
    (L.bundle.mass - L.bundle.price (L.bundle.strict (R*s)))
  rw [Bundle.price_strict]
  ring

private theorem sale_le (L : v.Lat B) (R s : ℝ) :
    L.bundle.fee (shelf L R s :) ≤ R*s*len (shelf L R s) :=
  sub_nonneg.mp ((L.bundle.put_nonneg _).trans_eq (value L R s))

omit [A.Tensor] in
private theorem len_pos {X : A.G.Obj} {U : X.DCut} (hne : U ≠ ⊥) :
    0 < len U :=
  lt_of_le_of_ne U.len_nonneg (Ne.symm (mt len_eq_zero.mp hne))

namespace Shop

-- All theorems stated as methods of S for convenience.
set_option linter.unusedSectionVars false

variable {R w : ℝ} (S : Shop R w L)
include S

public theorem mono : Monotone (shelf L R) :=
  fun _ _ h => L.bundle.antitone_strict (mul_le_mul_of_nonneg_left h S.rate.le)

public theorem good (s : ℝ) : B.DGood (shelf L R s) :=
  (dgood L _).mp (L.bundle.good_strict _)

private theorem fee_le_sale (hu : B.DGood U) :
    B.fee U ≤ L.bundle.fee U :=
  (fee_zeroLat _).symm.trans_le (fee_mono S.nonneg hu)

/-! ### Book bounds -/

public theorem fee_le {s t : ℝ} (hst : R*s ≤ t) :
    B.fee (shelf L R s) ≤ t * len (shelf L R s) :=
  ((S.fee_le_sale (S.good s)).trans (sale_le L R s)).trans
    (mul_le_mul_of_nonneg_right hst (len_nonneg _))

public theorem floor {s : ℝ} (hne : shelf L R s ≠ ⊥) : 0 ≤ s := by
  have z := (S.neutral.fee_nonneg (S.good s)).trans (S.fee_le le_rfl)
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left z (len_pos hne)) S.rate

public theorem bound (s : ℝ) : len (shelf L R s) ≤ w :=
  (shelf L R s).len_le_vol.trans_eq S.rank

public theorem slopes {s : ℝ} (h : shelf L R s = ⊥) :
    L.bundle.SlopesGE (R*s) :=
  L.bundle.weak_eq_top.mp <| top_unique <|
    (show L.bundle.strict (R*s) = ⊤ from h).ge.trans (L.bundle.strict_le_weak _)

public theorem floorSlopes : L.bundle.SlopesGE (R*0) := by
  rw [mul_zero, Bundle.slope_lower_iff]
  intro X hx
  have hu : B.DGood (toDual X) := (dgood L _).mp hx
  rw [zero_mul]
  exact (S.neutral.fee_nonneg hu).trans (S.fee_le_sale hu)

public theorem initial : L.bundle.put (R*0) ≤ 0 :=
  S.floorSlopes.put_eq.le

public theorem mean : R * w^2 / 2 ≤ L.bundle.put (R*w) := by
  rw [Bundle.put_eq, S.mass, BarePlace.Lat.bundle_rank, S.rank]
  cash only [L.bundle.call_nonneg (R*w)]

public theorem subgrad (a b : ℝ) :
    L.bundle.put (R*b) - L.bundle.put (R*a) ≤ R*(b-a)*len (shelf L R b) := by
  rw [value]
  cash only [put_ge L (S.good b) (R*a)]

/-! ### Return and comparison -/

/-- A cheap return with tiny loss gives a nonzero sale prefix at the
slightly higher threshold. -/
public theorem occupied (J : B.DCut)
    (hi : L ≤ v.tile B (R*(ε*w)) (R*w) (ofDual J))
    (hu : B.DGood U) (hne : U ≠ ⊥)
    (hf : B.fee U ≤ ε*(R*w)*len U)
    (hg : gap (v.dspec (R*w) B U) (v.dspec (R*w) B J) ≤ ε*((R*w)*len U)) :
    shelf L R (4*ε*w) ≠ ⊥ := by
  intro h
  have rw_pos := mul_pos S.rate S.width
  have stretch : R*w ≤ R*(ε*w)+R*w := by cash only [rw_pos] unfold [ε]
  have bound := fee_mono (hi.trans ((v.isSpec B).tile_mono_right _ stretch)) hu
  rw [fee_tile v _ rw_pos.le J hu, S.norm] at bound
  have k := (put_ge L hu _).trans_eq (S.slopes h).put_eq
  cash only [mul_pos rw_pos (len_pos hne), bound, k, hf, hg] unfold [ε]

/-- Through a short reduction duration, the gap to a target is
paid for by the sale fee as long as the sale lattice dominates
the corresponding tile. -/
private theorem payment (J : B.DCut) {t : ℝ} (ht : 0 ≤ t)
    (lo : v.tile B 0 t (ofDual J) ≤ L)
    (hu : B.DGood U) :
    gap (v.dspec t B U) (v.dspec t B J) ≤ L.bundle.fee U := by
  apply le_trans _ (fee_mono lo hu)
  have eq := fee_tile v 0 ht J hu
  rw [zero_add, S.norm] at eq
  rw [eq, zero_mul, add_zero, one_mul]
  exact le_add_of_nonneg_left (S.neutral.fee_nonneg hu)

/-- The relative local gap for admissibility. -/
public theorem gap_le (J : B.DCut)
    (lo : v.tile B 0 (R*(1e-8*w)) (ofDual J) ≤ L)
    (t : ℝ) (eq : t = 1e-13*R*w) :
    gap (v.dspec t B (shelf L R (β*w))) (v.dspec t B J)
      ≤ 1e-27 * (t * len (shelf L R (β*w))) := by
  have ht : 0 ≤ t := by cash only [eq, S.rate, S.width]
  have small : t ≤ R*(1e-8*w) := by cash only [eq, ht]
  apply le_trans <| S.payment J ht (((v.isSpec B).tile_mono_right _ small).trans lo) (S.good _)
  apply (sale_le L R _).trans_eq
  rw [eq]
  cash only [] unfold [β]

end Shop
end OAI.NumberTheory.BSD.C15.Propagation
