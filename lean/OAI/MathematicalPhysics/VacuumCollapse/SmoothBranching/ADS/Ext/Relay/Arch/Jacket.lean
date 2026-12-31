module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Arch sleeves, calendar margins, meridian location

Sleeve renderings for the arch and their valuations. The deep
score is paced slowly enough to supply cost control at renewal
(`Wallet.jacket`). Also give supporting facts about the meridian
folds as used in comparisons on these sleeves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open Ultra Set ZoomCalc Geod DSL Silo Wallet

/-! ## The score -/

section
variable [Zoom]

private theorem max_cut (t a b : K) : |max t a - max t b| ≤ |a-b| := by
  rw [max_comm t, max_comm t]
  exact abs_max_sub_max_le_abs ..

private theorem min_cut (t a b : K) : |min t a - min t b| ≤ |a-b| := by
  exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)

theorem shut_diff (a b : K) : |shut a - shut b| ≤ |a-b| :=
  (max_cut ..).trans (min_cut ..)

theorem score_diff (a b : K) {d} (hd : 0 < d) :
    |score d a - score d b| ≤ |a-b| / d :=
  (min_cut ..).trans ((max_cut ..).trans (by
    rw [sub_sub_sub_cancel_right, ←sub_div, abs_div, abs_of_pos hd]))

theorem reads_score {d x : K} {r y : Hy ℝ}
    (h : Reads d r) (k : Reads x y) (hd : d ≠ 0) :
    Reads (score d x) (score r y) :=
  (Reads.ofNat 30).min ((Reads.ofNat 70).neg.max ((k.div h hd).sub (.ofNat 50)))

theorem blank_link : Glimpse.blank.Link Glimpse.blank where
  depth := fun _ _ _ _ => Reads.zero
  retreat := fun _ _ _ _ => Reads.one
  eye := fun _ _ _ _ => Reads.zero
  normal := fun _ _ _ _ => Reads.zero

variable [Request] [Design] [Forecast]

theorem blank_visible (b) : Visible b (fun _ => .blank) where
  eye _ _ := ⟨le_rfl, zero_le_one⟩
  retreat _ _ := zero_lt_one
  lifts_eye := ⟨fun _ => 0, fun _ _ _ _ => Reads.zero⟩
  lifts_depth := ⟨fun _ => 0, fun _ _ _ _ => Reads.zero⟩
  lifts_retreat := ⟨fun _ => 1, fun _ _ _ _ => Reads.one⟩
  lifts_normal := ⟨fun _ => 0, fun _ _ _ _ => Reads.zero⟩
  echo_eye _ _ := rfl
  echo_depth _ _ := rfl
  echo_retreat _ _ := rfl
  echo_normal _ _ := rfl

variable [Block] [PiecerAll] [Fit] {p : Province}

theorem sleeve_eq {b : Brochure}
    (h : shadowCard b.print = ⟨p.hall, b.slip.toAlmanac, p.venue⟩) (n v) :
    silk .arc b n v = sleeve b.slip.width.deep ((base p).dust (beam n) (b.nom v)) := by
  unfold silk
  rw [Fit.eq]
  simp only [showPiece, h]
  rfl

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-! ## Fees in play -/

variable [Forecast.Ready]
variable {p : Province} {C : Ceiling} {y : Stagebill}

namespace Matinee

omit [Rider] [Forecast.Ready] in
theorem run (hy : y.OK p) : Calendar.Run y.i :=
  Calendar.run (by rcases hy.index with h|h <;> rw [h]; decide)

variable (hp : p.OK) (hy : y.OK p)
include hp hy

theorem tailored : y.b.slip.Tailored := by
  let := hp.compact
  rw [hy.edition.slip]
  exact Calendar.tailored hp.main (run hy)

theorem patterns : y.b.slip.Patterns Calendar.dw := by
  let := hp.compact
  rw [hy.edition.slip]
  exact Calendar.patterns hp.main (run hy)

theorem reserve :
    y.b.slip.fee.deep + s 623 * Calendar.dw < y.b.slip.old := by
  have h := tailored hp hy
  have l : s 623 * Calendar.dw < y.b.slip.fee.deep := by
    price [(patterns hp hy).deep_lb, Calendar.dw_nonneg]
  eprice [l, h.deep_finer, h.finer_old, h.deep_pos]

open Room (Pin)

theorem in_jacket {z x : Pin} (h : jacket y.b .arc x z) :
    Price y.b.slip.old (z-x) := by
  have t := tailored hp hy
  rcases h with l|⟨eq, l, _⟩
  · exact l.mono (by eprice [t.old_mul, t.old_pos])
  rw [ite_eq_right (by decide)] at l
  have zero : Price y.b.slip.old (z.1-x.1) := by rw [eq, sub_self]; exact Price.zero
  refine zero.pair (l.mono ?_)
  unfold awl
  split <;> eprice [t.old_mul, t.old_pos]

end Matinee

/-! ## Sleeve renderings -/

open Room (Pin)

theorem Service.score_quote [GenericTheory] (u : Service p C y) {x z : Pin}
    (j : jacket y.b .arc x z) (i) :
    let r := fun q => score y.b.slip.width.deep ((base p).seat i y.b.nom q)
    High 0 (r z - r x) := by
  have ps := Cart.price_size.mpr (Matinee.in_jacket u.ok u.event j)
  have d := (Matinee.tailored u.ok u.event).stamps.deep
  have cost := (ps.div (u.ok.conditions.coins.d.low.pow (s 623))).div d.low
  apply (cost.high (by price [Matinee.reserve u.ok u.event])).of_abs_le
  exact (score_diff _ _ d.pos).trans ((div_le_div_of_nonneg_right
    ((u.booth i).lip z x) d.pos.le).trans (le_abs_self _))

namespace Service

variable (u : Service p C y)
include u

theorem deep_stamp : Calendar.Stamp y.b.slip.fee.deep y.b.slip.width.deep :=
  (Matinee.tailored u.ok u.event).stamps.deep

theorem lifts_score (i) :
    Lifts (fun x => score y.b.slip.width.deep ((base p).seat i y.b.nom x)) := by
  obtain ⟨f, m⟩ := (u.booth i).dust.lifts
  exact ⟨fun x => score y.b.print.year.width.deep (f x),
    fun _ hx _ hr => reads_score u.event.edition.date.width.deep (m hx hr) u.deep_stamp.pos.ne'⟩

open Playback AxK

section
omit [Forecast.Ready]
variable [AxK.Theory]

theorem rotate (h : Still y.b) (i v z x) :
    Replay (base p) i i (y.b.nom v) (y.b.nom v) x (rot z x) := by
  rw [←shiftT_zero (rot z x)]
  apply Playback.spin u.tickets u.usable (u.season v) (u.season v)
  intro q
  rw [shiftT_zero, (h.toric _ _).axial, transpose_rotM]
  have inv : rotM (-z) * rotM z = 1 := by rw [←rotM_add, neg_add_cancel, rotM_zero]
  rw [←mul_assoc, ←mul_assoc, inv, one_mul, mul_assoc, inv, mul_one]

def BeamRev (i : Beam) : Beam := ⟨i.copy, !i.south⟩

theorem reverse (h : Still y.b) (i : Beam) (v x) :
    Replay (base p) (BeamRev i) i (y.b.nom v) (y.b.nom v) x (rev x) := by
  obtain ⟨k, e⟩ := i
  nth_rw 2 [←Bool.not_not e]
  apply mirror u.tickets u.usable (u.season v) (u.season v)
  intro q
  rw [transpose_revM, h.rev, ←mul_assoc, ←mul_assoc, revM_mul_self, one_mul,
    mul_assoc, revM_mul_self, mul_one]

end

end Service

variable [PiecerAll] [Fit]

section
omit [Rider] [Forecast.Ready]

theorem silk_eq (h : y.OK p) (n v) :
    silk .arc y.b n v =
      sleeve y.b.slip.width.deep ((base p).dust (beam n) (y.b.nom v)) :=
  sleeve_eq h.card n v

theorem silk_num (h : y.OK p) (i : Beam) (v) :
    silk .arc y.b i.num v =
      sleeve y.b.slip.width.deep ((base p).dust i (y.b.nom v)) := by
  rw [silk_eq h, beam_num]

end

namespace Service

variable (u : Service p C y)
include u

omit [Forecast.Ready] in
theorem cache (i : Beam) (v x) :
    cached .arc y.b v x (score y.b.slip.width.deep ((base p).dust i (y.b.nom v) x)) :=
  ⟨i.num, Fit.slots.symm ▸ i.slot, by rw [silk_num u.event]; rfl⟩

theorem sleeve_link {v} {l : Hy (Ledger ℝ)}
    (h : (y.b.ledger v).Link l) (n) :
    (silk .arc y.b n v).Link ((Piecer.piece .arc).sleeveRaw y.b.print l n) := by
  rw [silk_eq u.event, Fit.eq]
  refine ⟨fun _ => ?m, ?m, fun _ => blank_link⟩
  exact fun _ hx _ hr => reads_score u.event.edition.date.width.deep
    (u.render (beam n) h hx hr) u.deep_stamp.pos.ne'

theorem well [GenericTheory] [AxK.Theory] (n) : Well .arc y.b n where
  panel P := by
    simp only [silk_eq u.event]
    exact blank_visible _
  lifts _ := by
    simp only [silk_eq u.event]
    exact u.lifts_score (beam n)
  link_panel h := (u.sleeve_link h n).panel
  link_val h := (u.sleeve_link h n).val
  minor _ _ _ _ := by
    rw [silk_eq u.event]
    show (0 : K) < 0.3
    karith
  pole := by intro h; cases h
  echo h _ x := by
    simp only [silk_eq u.event, sleeve]
    rw [(u.tick h.nom _ x).dust]
  rot _ h v z x := by
    simp only [silk_eq u.event, sleeve]
    rw [(u.rotate h _ _ _ _).dust]
    exact u.cache _ _ _
  rev _ h v x := by
    simp only [silk_eq u.event, sleeve]
    rw [(u.reverse h _ _ _).dust]
    exact u.cache _ _ _
  width j _ := by
    rw [silk_eq u.event, silk_eq u.event]
    exact (u.score_quote j (beam n)).of_abs_le (shut_diff ..)

end Service

omit [AlmanacTables] [Zoom] [Desk] [Calendar] in
theorem jacketKey [House] [GenericTheory] [AxK.Theory] : ArcKey where
  well hp hy n _ := by
    obtain ⟨_, v⟩ := House.hire hp
    exact (v.serve hy).well n

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.jacketKey

end

open scoped KSolve

open Ultra Set ZoomCalc Geod DSL Silo AxK
open ZoomCalc.Cart (size)

/-! ## Meridian location -/

variable [Zoom]

theorem radius_eq (x : K4) : Hall.radius x = srad x := by
  simp only [Hall.radius, Hall.length, dotProduct, Fin.sum_univ_three,
    Hall.spatialPart, srad]
  rfl

def sign (i : Beam) : K := if i.south then -1 else 1

theorem abs_sign (i) : |sign i| = 1 := by unfold sign; split <;> simp

theorem sided_three (i : Beam) (x : K4) :
    sided i.south x 3 = sign i * x 3 := by
  rcases i with ⟨_, (_|_)⟩ <;> simp only [sign, Bool.false_eq_true, ite_true, ite_false,
    one_mul, neg_one_mul] <;> rfl

variable [AxK.Theory] {x : K4}

theorem round_srad (b : 2.9 ≤ srad x) : HolAt srad x :=
  ⟨0, hol_srad (by zprice +sign [b])⟩

theorem three_le_srad (x : K4) : |x 3| ≤ srad x :=
  sq_le_sq.mp (by karith [srad_sq' x, sq_nonneg (cylrad x)]) |>.trans
    (abs_of_nonneg (srad_nonneg _)).le

theorem round_R (p : Province) (b : 2.9 ≤ srad x) : HolAt p.hall.R x := by
  unfold Hall.R
  simp only [radius_eq, div_eq_mul_inv]
  exact ((round_srad b).sub (.const _)).mul (.const _)

section
variable [GenericTheory]

theorem dr_size (b : 2.9 ≤ srad x) : size (dr x) ≤ 1 := by
  apply BigZ.size_pi_le zero_le_one
  intro i
  rw [Cart.size_k]
  cases i using Fin.cases
  · exact abs_zero.le.trans zero_le_one
  · rename_i i
    have l : |x i.succ| ≤ srad x := by
      rw [←abs_of_nonneg (srad_nonneg _), ← sq_le_sq]
      have w := srad_sq x
      fin_cases i
      · change x 1 ^ _ ≤ _
        karith [w, sq_nonneg (x 2), sq_nonneg (x 3)]
      · change x 2 ^ _ ≤ _
        karith [w, sq_nonneg (x 1), sq_nonneg (x 3)]
      · change x 3 ^ _ ≤ _
        karith [w, sq_nonneg (x 1), sq_nonneg (x 2)]
    change |(srad x)⁻¹ * x i.succ| ≤ 1
    ksolve [l, b]

theorem dr_bound (b : 2.9 ≤ srad x) (v) : |dr x ⬝ᵥ v| ≤ 4 * size v := by
  simpa using BigZ.abs_dotProduct_le_of_le (dr_size b) (le_refl (size v))

end

section
variable [ArcTheory]

theorem round_lat (b : 2.9 ≤ srad x) : HolAt lat x :=
  (HolAt.id.apply _).div (round_srad b) (by karith [b])

theorem zinc (b : 2.9 ≤ srad x) : Zinc.lat =ᶠ[nhdsZ x] lat := by
  filter_upwards [(round_srad b).contAtZ.tendsto (disc_mem_nhdsZ 0)] with y hy
  change High 0 (srad y - srad x) at hy
  have g : -(0.5) ≤ srad y - srad x := by zprice +sign [hy]
  rw [Zinc.lat, radius_eq, max_eq_right (by karith [b, g])]; rfl

theorem difZ_lat (b : 2.9 ≤ srad x) (v) :
    difZ Zinc.lat x v = (v 3 * srad x - x 3 * (dr x ⬝ᵥ v)) / srad x ^ 2 := by
  rw [difZ_congr (zinc b)]
  unfold lat
  rw [(HolAt.id.apply 3).difZ_div (round_srad b) (by karith [b]),
      HolAt.id.difZ_apply, difZ_id, difZ_srad (by karith [b])]

theorem difZ_R (p : Province) (b : 2.9 ≤ srad x) (v) :
    difZ p.hall.R x v = dr x ⬝ᵥ v / p.hall.s := by
  unfold Hall.R
  simp only [radius_eq, div_eq_mul_inv]
  rw [((round_srad b).sub (.const _)).difZ_mul (.const _), difZ_const, mul_zero, add_zero,
    (round_srad b).difZ_sub (.const _), difZ_const, sub_zero, difZ_srad (by karith [b])]

variable [GenericTheory]

theorem difZ_lat_bound (b : 2.9 ≤ srad x) (v) :
    |difZ Zinc.lat x v| ≤ 2 * size v := by
  rw [difZ_lat b]
  have t : 0 < srad x := by karith [b]
  rw [abs_div, abs_of_pos (sq_pos_of_pos t), div_le_iff₀ (sq_pos_of_pos t)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos t]
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (BigZ.abs_apply_le_size v 3) t.le)
    (mul_le_mul (three_le_srad x) (dr_bound b v) (abs_nonneg _) t.le)).trans
    (by ksolve [b, Cart.size_nonneg v])

end

variable [Request] [Design] [Block] {p : Province} {i : Beam}

theorem folds_eq (p : Province) (i : Beam) (x : K4) :
    (base p).folds i x = (sign i * lat x, p.hall.R x) := by
  rw [Forge.folds, Forge.meridian, Round.R, Hall.R, radius_eq]
  have a : srad (sided i.south x) = srad x := by
    cases i.south
    · rfl
    · exact srad_rev x
  unfold lat
  rw [a, sided_three, mul_div_assoc]; rfl

section
variable [GenericTheory] [ArcTheory]

omit [GenericTheory] in
theorem difZ_folds (p : Province) (i : Beam) (b : 2.9 ≤ srad x) (v) :
    difZ ((base p).folds i) x v =
      (sign i * difZ Zinc.lat x v, difZ p.hall.R x v) := by
  rw [funext (folds_eq p i),
    ((HolAt.const _).mul (round_lat b)).difZ_pair (round_R p b),
    (HolAt.const _).difZ_mul (round_lat b), difZ_const, zero_mul, zero_add,
    difZ_congr (zinc b)]

theorem difZ_folds_bound (p : Province) (i) (b : 2.9 ≤ srad x)
    (S : p.hall.s ∈ Ioc 0 1) (v) :
    size (difZ ((base p).folds i) x v) ≤ 4 * size v / p.hall.s := by
  rw [difZ_folds _ _ b, difZ_R p b, BigZ.size_prod]
  simp only [Cart.size_k, abs_mul, abs_sign, one_mul, abs_div, abs_of_pos S.1]
  refine max_le ((difZ_lat_bound b v).trans ((le_div_iff₀ S.1).mpr ?_))
    (div_le_div_of_nonneg_right (dr_bound b v) S.1.le)
  ksolve [S.2, Cart.size_nonneg v]

end

structure Place (p : Province) (i : Beam) (x : K4) : Prop where
  R : p.hall.R x ∈ Icc 0.004 0.051
  lat : |((base p).folds i x).1| ≤ 0.998
  radius : 2.9 ≤ srad x
  side : 0 < sign i * x 3

theorem Place.lat_eq (h : Place p i x) : ((base p).folds i x).1 = |Zinc.lat x| := by
  have t := h.radius
  rw [folds_eq, Zinc.lat, radius_eq, max_eq_right (by karith [t])]
  show sign i * (x 3 / srad x) = _
  ksolve [abs_sign i, h.side, t]

omit [AxK.Theory] in
theorem Place.unique {j} (h : Place p i x) (k : Place p j x) : i.south = j.south := by
  have a := h.side
  have b := k.side
  unfold sign at a b
  cases hi : i.south <;> cases hj : j.south <;> try rfl
  all_goals
    rw [hi] at a
    rw [hj] at b
    simp at a b
    exfalso
    karith [a, b]

omit [AxK.Theory] in
theorem Forge.Tiny.m_pos {f : Forge K} {dw} (h : f.Tiny dw) : 0 < f.m :=
  let ⟨_, _, p, _, _, e, _⟩ := h.dial
  e.symm ▸ p _

variable [Forecast] [GenericTheory]
variable [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar] {C : Ceiling}

theorem Theatre.place (u : Theatre p C)
    {g} (hg : (base p).Season C.C C.E g) {a}
    (ha : (base p).reads i g x a) : Place p i x := by
  let f := base p
  have b := u.tickets.plain (i := i) hg
  let z := f.lineSpot i.copy (a.1 2) a.2
  have h : size (f.folds i x - z) ≤ 0.0001 := by
    rw [←ha.2]
    exact (b.merid ha.1).2.1.trans (by ksolve (dial := u.tiny.dialSeed) [])
  rw [BigZ.size_prod, max_le_iff, Cart.size_k, Cart.size_k,
    Prod.fst_sub, Prod.snd_sub, abs_le, abs_le] at h
  have eq : (f.folds i x).2 = p.hall.R x := congrArg Prod.snd (folds_eq ..)
  rw [eq] at h
  have needle := u.needle i ha.1
  have r : z.2 ∈ Icc 0.00499 0.05012 := needle.r_range
  have y : 0 ≤ z.1 ∧ z.1 ≤ 0.997 :=
    ⟨(pow_nonneg u.tiny.m_pos.le _).trans needle.y_range.1, needle.y_range.2⟩
  have l : 0.004 ≤ p.hall.R x := by karith [h.2, r.1]
  refine ⟨⟨l, by karith [h.2, r.2]⟩, ?_, ?_, ?_⟩
  · show |(f.folds i x).1| ≤ _
    rw [abs_le]
    exact ⟨by karith [h.1, y], by karith [h.1, y]⟩
  · have s := u.ok.conditions.coins.s.pos
    rw [Hall.R, radius_eq, le_div_iff₀ s] at l
    karith [s, l]
  · rw [←sided_three, ←ha.2]
    exact (pow_pos u.tiny.m_pos _).trans_le (b.side ha.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
