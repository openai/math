module

public import OAI.NumberTheory.BSD.C10.Top.Costume
public import OAI.NumberTheory.BSD.C10.Top.Spectator
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSq
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Seat of a dressed letter

From a costume (after scaling volume via a padding factor), we have
row intervals. Denote their objects by `b`. Use their direct sum for the
bare seat, over a chosen centering form q.
We extend this seat along an exterior spectator G, getting the final
seat on the correct object.

Here we prove the basic geometric compatibilities with layout intervals,
mask integrality, and the local readout estimates assuming a lensing.
We leave to later steps the construction of the lensing, and the atlas
and its numerical properties on the seat including words.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Costume

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {N M : Stage} [N.Tensor] [M.Tensor]
variable {pos row : Type} {L : Letter N pos row} {D : N.Obj}

variable (d : Costume L D)

theorem mask_sector [Fintype row] (r : row) :
    d.F.map (maskHom L.coeff {r}) = d.layout.sector r := by
  classical
  change _ = ((Direct.pi L.coeff).map d.F).e r
  rw [Direct.e, Direct.inj_map, Direct.proj_map, Direct.inj_pi, Direct.proj_pi,
    maskHom_singleton, AddFun.map_comp]

variable [M.Full] [Fintype pos] [DecidableEq pos]
variable {c : Carrier N M}
local notation "ax" => Idx.of (pos × Bool)
variable (pair : Span (c.cube (.of Bool) D))

abbrev b (r : row) := (d.part pair r).obj

def sub (r : row) :
    ((d.ambient c).obj (L.coeff r)).Subquot (d.b pair r) :=
  Subquot.interval (d.part pair r).lo (d.part pair r).hi

theorem pull_bot (r : row) :
    (d.sub pair r).pull ⊥ = (d.part pair r).lo := by
  rw [sub, Subquot.pull_interval, Cut.pre_bot, inf_eq_right.mpr (d.part pair r).le]

theorem pull_top (r : row) :
    (d.sub pair r).pull ⊤ = (d.part pair r).hi := by
  rw [sub, Subquot.pull_interval, Cut.pre_top]

variable [Fintype row]

abbrev tab := Test.table (d.ambient c) (d.sub pair)

theorem tab_bot :
    (d.tab pair).pull ⊥ = (d.interval pair).lo := by
  simp only [tab, Test.table_pull_bot, pull_bot, interval_lo]

theorem tab_top :
    (d.tab pair).pull ⊤ = (d.interval pair).hi := by
  simp only [tab, Test.table_pull_top, pull_top, interval_hi]

variable [M.TensorFlat]
variable (G : N.Obj) (q : QHerm (pos × Bool))

abbrev base := M.pi (d.b pair)
abbrev X := d.base pair ⊗ₒ c.F.obj G

@[implicit_reducible] def bare : c.Seat ax (d.base pair) where
  coeff := d.coeff
  sub := d.tab pair
  q := q

/-- The letter seat, after spectator. -/
abbrev seat : c.Seat ax (d.X pair G) :=
  (d.bare pair q).pad G

variable [N.Full] [N.TensorVol] [N.TensorFlat] [M.TensorVol] [CubeAPI]

theorem seat_mask (S : Set row) :
    (d.seat pair G q).sub.Sq (d.seat pair G q).sub
      (c.map ax ((d.pad G).F.map (maskHom L.coeff S)))
      (maskHom (d.b pair) S ⊗ₕ (c.F.obj G).id) :=
  (d.bare pair q).sq_pad G c.ops (f := d.F.map (maskHom L.coeff S))
    (Test.table_sq_mask _ _ _)

variable [c.Good]

theorem seat_pull (u : (d.base pair).Cut) :
    (d.seat pair G q).sub.pull (u ⊗ₛ ⊤) =
      (c.bst ax d.coeff G).left ((d.tab pair).pull u) := by
  rw [Carrier.Seat.pull_pad (d.bare pair q) _ c.ops, c.ops.slot_boost, Slot.comp_cut,
    Slot.iso_cut, Slot.left_cut, Carrier.bst_left_eq]
  rfl

theorem seat_pull_bot :
    (d.seat pair G q).sub.pull ⊥ =
      (c.bst ax d.coeff G).left ((d.tab pair).pull ⊥) := by
  rw [← seat_pull d pair G q, Cut.bot_tens]

theorem seat_pull_top :
    (d.seat pair G q).sub.pull ⊤ =
      (c.bst ax d.coeff G).left ((d.tab pair).pull ⊤) := by
  rw [← seat_pull d pair G q, Cut.top_tens_top]

theorem seat_bot :
    (d.seat pair G q).sub.pull ⊥ = ((d.pad G).interval pair).lo := by
  rw [seat_pull_bot, tab_bot, interval_pad_lo]

theorem seat_top :
    (d.seat pair G q).sub.pull ⊤ = ((d.pad G).interval pair).hi := by
  rw [seat_pull_top, tab_top, interval_pad_hi]

theorem seat_zone (r : row) :
    (d.seat pair G q).sub.pull (Play.sector _ _ r) =
      (d.pad G).layout.zone c pair r := by
  have h := (d.seat_mask pair G q {r}).pull_range
  rw [seat_bot, seat_top, mask_sector, Hom.range_tens, Hom.range_id] at h
  rw [Play.sector, sectors_block]
  exact h

variable {d pair G q}
variable [Nonempty pos] {π : c.Profile}
variable {a : C11.Atlas (d.X pair G) (pos × Bool)}

omit [c.Good] in
theorem integral_mask (m : (d.seat pair G q).Matches π a) (S : Set row) :
    a.toScript.base.Integral (maskHom (d.b pair) S ⊗ₕ (c.F.obj G).id) :=
  m.integral_one _ _ (d.seat_mask pair G q S)

variable {s : Sites N} (l : d.Lensing pair s π (L.mass s)⁻¹)

omit [N.TensorVol] [N.TensorFlat] [M.TensorVol] [M.TensorFlat] [c.Good] [CubeAPI] in
theorem Lensing.fits : l.m.Fits (d.sub pair) where
  k r := by rw [pull_bot]; exact l.k r
  t r := by rw [pull_top]; exact l.t r

theorem Lensing.estimates (m : (d.seat pair G q).Matches π a) (v : π.Vertical)
    (hX : (d.X pair G).vol = 1) (hG : G.vol = 1) :
    l.fits.readout.Estimates (c.F.obj G) a.toScript.base.base := by
  let D := π.D ax d.coeff
  let T := d.tab pair
  have hr {U u} (h : l.m.reads (d.sub pair) U u) : a.toScript.base.base.reg (u ⊗ₛ ⊤) := by
    apply (m.one.reg _).mpr
    rw [seat_pull]
    exact v.reg_bst_left G (l.reg h)
  refine l.fits.estimates _ (fun i u => (D.d (T.pull u)).diag i) (@hr) ?_ ?_ ?_ ?_
  · intro i U u h
    rw [div_eq_mul_inv]
    exact l.lower h i
  · intro i
    dsimp only [T]
    rw [tab_bot, div_eq_mul_inv]
    exact l.lo i
  · intro i
    dsimp only [T]
    rw [tab_top, div_eq_mul_inv]
    exact l.hi i
  intro i U u h
  have dg {U u} (h : l.m.reads (d.sub pair) U u) :
      (π.D ax (d.seat pair G q).coeff).d ((c.bst ax d.coeff G).left (T.pull u)) =
        D.d (T.pull u) := by
    have k := v.d_bst_left G (l.reg h)
    rw [hG, one_smul] at k
    exact k
  have g : (c.F.obj G).vol = 1 := by simpa
  have e := m.one.centered
  rw [hX, one_smul] at e
  refine (congrArg (fun Q : QHerm _ => Q.diag i) (m.one.d (hr h))).trans ?_
  rw [← e,
    seat_pull, seat_pull_top, seat_pull_bot, dg h, dg l.fits.top, dg l.fits.bot,
    Cut.len_tens_top, g, mul_one]
  simp only [QHerm.diag_sub, QHerm.diag_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]

end OAI.NumberTheory.BSD.C10.Costume
