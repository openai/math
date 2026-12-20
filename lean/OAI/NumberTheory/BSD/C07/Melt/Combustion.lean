module

public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C07.Pair.Mean.Slopes
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# Fuel calculations and connecting trivialities
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open AC

variable {S : ArithSys} {E : Geo} {d : Dial}

theorem Dial.Good.quarter_scaled {B : Box} {e a c : ℝ} (h : d.Good B e)
    (ha : d.a/2 ≤ a) (hc : d.c/2 ≤ c) :
    e ≤ harm (B.band.lower * a) c / 4 := by
  have lb := min_half_le_harm
    (mul_pos B.band.lower_pos ((half_pos d.a_pos).trans_le ha))
    ((half_pos d.c_pos).trans_le hc)
  have := mul_pos B.band.upper_pos B.pos
  have := mul_le_mul_of_nonneg_left ha B.band.lower_pos.le
  cash [h.vert, h.horiz, h.pos]

theorem Dial.Good.quarter {B : Box} {e : ℝ} (h : d.Good B e) :
    e ≤ harm (B.band.lower * d.a) d.c / 4 :=
  h.quarter_scaled (half_le_self d.a_pos.le) (half_le_self d.c_pos.le)

theorem Dial.Good.half_harm {B : Box} {e : ℝ} (h : d.Good B e) :
    e ≤ harm (B.band.lower * (↑(d.aq/2 : ℚ))) (↑(d.cq/2 : ℚ)) := by
  push_cast
  have hs := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (h.quarter_scaled le_rfl le_rfl)
  exact (le_mul_of_one_le_right h.pos.le (by norm_num : (1:ℝ) ≤ 4)).trans hs

theorem Dial.neutral_water (d : Dial) (S : ArithSys) :
    (d.water S).Neutral := neutral_horizObj _ _

theorem Dial.rank_water [RFClosed] [BoardAPI] (d : Dial) (S : ArithSys) :
    (d.water S).rank = d.c := by
  rw [Dial.water, rank_horizObj S (fun _ => d.cq_pos)]
  simp [Dial.c]

namespace Recipe.Valid

variable {R : Recipe S E d} (h : R.Valid)
include h

theorem neutral_aux : R.aux.Neutral :=
  Bundle.Neutral.pi fun _ => h.neutral _

theorem rank_aux : R.aux.rank = 64 := by
  rw [Recipe.aux, Bundle.rank_pi]
  norm_num [Recipe.spices, h.rank, Sig, Colr]

theorem neutral_fuel : R.fuel.Neutral :=
  (d.neutral_water S).tens h.neutral_aux

variable [RFClosed] [BoardAPI]

theorem rank_fuel : R.fuel.rank = 64 * d.c := by
  rw [Recipe.fuel, Bundle.rank_tens, h.rank_aux, Dial.rank_water, mul_comm]

theorem rank_fuel_pos : 0 < R.fuel.rank :=
  h.rank_fuel.symm ▸ mul_pos (by norm_num) d.c_pos

end Recipe.Valid

variable {ι κ : Type} [Finite ι] [Finite κ] {m : PktMode}
  {c K : ℝ} {a : ι → ℚ}

private theorem span_axis (ha : ∀ i, 0 < a i) (i) :
    (Herm.diag a).span ((Col.axis i).vec ℚ) = a i := by
  classical
  rw [Herm.span, Herm.inv_diag (fun i => (ha i).ne'), Col.vec_axis, Herm.quad_single,
    Herm.diag_diag, inv_inv]

variable [RFClosed]
variable {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}

theorem Thermos.full (T : Thermos S E ι) (a) :
    (T.X a).Full (S.goodEnv E) :=
  T.pkt.full _

theorem Thermos.pre (T : Thermos S E ι) (a) :
    (T.X a).Pre (S.goodEnv E) :=
  T.pkt.pre _

theorem Thermos.Valid.axes (h : T.Valid m c K) (ha : ∀ i, 0 < a i) :
    PacketLaw (S.goodEnv E) (S.relabel E) ι (T.X a) (fun i => a i) (T.pktCut a) := by
  have fr : m.Frame (.diag a) Col.axis :=
    .axes _ (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr ha) (.refl ι)
  simpa only [span_axis ha] using h.pkt.packets fr

theorem Thermos.Valid.board (h : T.Valid m c K) (ha : ∀ i, 0 < a i) (B w d) :
    (Recipe.board T a B w d).Valid m where
  packets := ⟨_, _, h.pkt⟩
  pd := m.pd (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr ha)
  pos _ := d.cq_pos

namespace Nook.Basic

variable {n : Nook T R X} (h : n.Basic m c K)
include h

theorem board (B w) : (Recipe.board T n.a B w d).Valid m :=
  h.therm.board h.pos ..

theorem span (B w) : (Recipe.board T n.a B w d).span (.axis n.i) = d.a :=
  congrArg (fun s : ℚ => (s : ℝ)) ((span_axis h.pos n.i).trans h.val)

theorem crit (B w) : (Recipe.board T n.a B w d).crit (.axis n.i) () =
    harm (B.band.lower * d.a) d.c := by
  rw [Board.crit, h.span]
  rfl

theorem full : X.Full (S.goodEnv E) :=
  ((T.full n.a).rten h.recipe.neutral_fuel).of_iso n.iso.symm

theorem pre : X.Pre (S.goodEnv E) :=
  h.full.toPre

end Nook.Basic

theorem Nook.bare_basic (ht : T.Valid m c K) (hr : R.Valid) {i}
    (ha : ∀ j, 0 < a j) (hi : a i = d.aq) (τ) :
    (Nook.bare T R i τ a).Basic m c K :=
  ⟨ht,hr,ha,hi⟩

theorem Ice.nook_basic {U : Thermos S E κ} {p : Plug ι κ}
    (ice : Ice T U p d.aq R.fuel) (hu : U.Valid m c K) (hr : R.Valid)
    (ha : ∀ j, 0 < a j) (τ) :
    (ice.nook R τ a).Basic m c K :=
  ⟨hu,hr,p.pos d.aq_pos ha,p.pad_peg ..⟩

end OAI.NumberTheory.BSD.C07.Trial
