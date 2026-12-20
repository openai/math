module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.PaintProof
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Sound
import OAI.NumberTheory.HeckeWeil.G.Latitude

/-!
# Distance on boxes

In any matched printer we recover the book valuation at each box.
Thus raw calls agree with the book, giving the distance function by
cube amplification.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print.Printer

open OAI.NumberTheory.HeckeWeil G T AR
open Stamp Moment Filter Layout
open scoped Topology Classical

variable {τ : Type} {D : Decor τ} {I : Type 1} [Nonempty I]
  {K : Type} [Field K] [CharZero K] {S : Setup K I}
  {F : Printer S D} {b : Book D} {s : Spec S} {r : Ribbon s D}

private theorem tends {f : ℝ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun J => J * (Real.exp (f J / J) - 1)) atTop (𝓝 c) := by
  have hup : Tendsto (fun J => f J * Real.exp (f J / J)) atTop (𝓝 c) := by
    simpa using hf.mul (hf.div_atTop tendsto_id).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [mul_comm, ← div_le_iff₀ hJ, le_sub_iff_add_le]
    exact Real.add_one_le_exp _
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    have h := Real.add_one_le_exp (-(f J / J))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    rw [mul_comm, ← le_div_iff₀ hJ, mul_div_right_comm]
    linarith

variable [F.Ink] (hm : r.Matches b) (ht : F.Tested r)
include hm ht

public theorem weigh_tint (L : Layout τ) (i : Slots) {x : QBox i (D.Let L)} (hx : x.Good) :
    b.weigh L i x = (F.desk (Rows.copy I i) L).rev.v (F.tint L i x) + b.tax L := by
  obtain ⟨f,hf,hq⟩ := hm.v ⟨L,i,x,hx⟩
  rw [b.weigh_good _ _ hx, Book.vol]
  refine congrArg (· + b.tax L) (Tendsto.limUnder_eq ?_).symm
  refine (tends hf).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  have ho : Near S.u (fun _ => Gen.wire K i 0) := by
    refine fun ε hε => .of_forall fun _ p hp => ?_
    obtain ⟨a,b,h⟩ := hp
    have hp : p = 0 := by
      by_contra hn
      exact h fun e => (hn e).elim
    rw [hp, norm_zero]; exact hε.le
  rw [Desk.T, Desk.R, Desk.rev_Q, ← Ink.deck_wire, tint,
    ht.Q hJ ho (x.near_toGen _ _)]
  rw [show (r.hand J).q J (fun _ => Gen.wire K i 0) (fun _ => x.toGen K) =
      ↑(Money.cast s.u (f J)) from hq J hJ,
    Money.ruler_cast hJ, ENNReal.toReal_ofReal (Real.exp_pos _).le]

variable [Gen.GetsRules] [WidthRules]

private theorem strike_eq (L : Layout τ) (i : Slots) {x : QBox i (D.Let L)}
    (hx : x.Good) (y : QBox i (D.Let L)) (t : ℝ) :
    b.strike L i x y t =
      (F.desk (Rows.copy I i) L).rev.rawCall (F.tint L i x) (F.tint L i y) t := by
  rw [Book.strike, weigh_tint hm ht _ _ (hx.concat _), weigh_tint hm ht _ _ hx,
    add_sub_add_right_eq_sub, tint_concat, tint_shift]
  rfl

private theorem cube_eq (n : ℕ) (L : Layout τ) (i : Slots)
    {x y : QBox i (D.Let L)} (hx : x.Good) (hy : y.Good) :
    b.cube n L i x y = cube (F := book I τ)
      (X := fun a => F.Y a.1 a.2) (Y := fun a => F.X a.1)
      (fun _ => (F.desk ..).rev) (fun _ => F.prodY) n
      (A := shelf (Rows.copy I i) L) (F.tint L i x) (F.tint L i y) := by
  induction n generalizing L i with
  | zero =>
    rw [Book.cube, cube]
    simp_rw [strike_eq hm ht _ _ hx, strike_eq hm ht _ _ hy]
    rfl
  | succ n ih =>
    rw [Book.cube, cube, ih _ _ (good_double hx hx) (good_double hy hy),
      ih _ _ (good_double hx hy) (good_double hy hx)]
    simp_rw [Stamp.double, tint_prod]

variable [F.Core] [F.Warm]

public theorem tends_cube (L : Layout τ) (i : Slots)
    {x y : QBox i (D.Let L)} (hx : x.Good) (hy : y.Good) :
    Tendsto (fun n => b.cube n L i x y) atTop (𝓝 (F.paintDist L i x y ^ 2 / 2)) := by
  simp_rw [fun n => cube_eq hm ht n _ _ hx hy]
  exact Core.cubeLimit (F := F) (A := shelf (Rows.copy I i) L)
    (F.tint_hot _ _ _ hx) (F.tint_hot _ _ _ hy)

omit [Gen.GetsRules] [WidthRules] in
public theorem weigh_paint (L : Layout τ) (i : Slots) {x : QBox i (D.Let L)} (hx : x.Good) :
    b.weigh L i x = len (F.paint L i x) + b.tax L := by
  rw [weigh_tint hm ht _ _ hx, ← Core.len_pt (F.tint_hot _ _ _ hx)]
  rfl

public theorem paint_sound
    (hd : ∀ L, b.tax (L ++ₗ L) = b.tax L + b.tax L) :
    b.Sound F.paintDist where
  tends _ _ _ _ hx hy := tends_cube hm ht _ _ hx hy
  mono _ _ _ _ hx hy h := by
    rw [weigh_paint hm ht _ _ hx, weigh_paint hm ht _ _ hy]
    exact add_le_add_left (len_mono (F.paintLaws.mono _ _ _ _ hx hy h)) _
  shift _ _ _ hx _ := by
    rw [weigh_paint hm ht _ _ (hx.shift _), weigh_paint hm ht _ _ hx,
      F.paintLaws.shift _ _ _ _ hx, len_shift, Lat.rate_one]
    ring
  perm _ _ _ hx _ := by
    rw [weigh_paint hm ht _ _ (hx.perm _), weigh_paint hm ht _ _ hx,
      F.paintLaws.perm _ _ _ _ _ hx, len_act]
  axial _ _ _ hx := by
    rw [weigh_paint hm ht _ _ hx]
    unfold paintDist
    rw [F.paintLaws.shift _ _ _ _ hx, F.paintLaws.units, dist_sq_shift, len_zero, Lat.rate_one]
    ring
  double _ _ _ _ hx hy := by
    rw [weigh_paint hm ht _ _ (good_double hx hy), weigh_paint hm ht _ _ hx,
      weigh_paint hm ht _ _ hy, hd, Stamp.double,
      F.paintLaws.prod _ _ _ _ _ _ hx hy, len_act, len_ten]
    ring

end OAI.NumberTheory.BSD.RADCOM.Print.Printer

namespace OAI.NumberTheory.BSD.RADCOM.Print

open OAI.NumberTheory.HeckeWeil.T Filter

public theorem paintDistAPI [GetsAPI] [WidthAPI] : PaintDistAPI where
  dist b := by
    refine ⟨fun L i x y => Real.sqrt (limUnder atTop (fun n => b.cube n L i x y) * 2), ?_⟩
    intro I _ K _ _ S F _ _ _ s r hm ht L i x y hx hy
    dsimp only
    rw [(Printer.tends_cube hm ht L i hx hy).limUnder_eq,
      div_mul_cancel₀ _ (by norm_num), Printer.paintDist, Real.sqrt_sq dist_nonneg]

end OAI.NumberTheory.BSD.RADCOM.Print
