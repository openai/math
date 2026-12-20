module

public import OAI.NumberTheory.BSD.C10.Top.Audit
public import OAI.NumberTheory.BSD.C10.Top.LetterSeat
public import OAI.NumberTheory.BSD.C10.Seat.Spec
import OAI.NumberTheory.BSD.C10.Top.Numbers

/-!
# Playing

Play and its estimates from an audit and local lensing, with spectator.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Audit

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR C11

variable {N M : Stage}
variable [N.Full] [N.Tensor] [N.TensorFlat] [N.TensorVol]
variable [M.Full] [M.Tensor] [M.TensorFlat] [M.TensorVol]
variable [CubeAPI] [SeatAPI]
variable {c : Carrier N M} [c.Good] {D : N.Obj} {pair : Span (c.cube (.of Bool) D)}
variable {π : c.Profile} {tiny a ε : ℝ} {P : Patch}
variable {pos row : Type} [Fintype pos] [DecidableEq pos] [Nonempty pos]
variable [Fintype row] [DecidableEq row]
variable {s : Sites N} {L : Letter N pos row} {d : Costume L D}
variable {G : N.Obj}

local notation "S" => d.seat pair G (L.schedule.center P.q)

public theorem playing (h : Audit π pair tiny P a ε)
    (v : π.Good)
    (l : d.Lensing pair s π (L.mass s)⁻¹)
    (f : d.layout.LetterFit tiny L.schedule)
    (g : G.vol = 1) :
    ∃ p : Play s L (d.b pair) (c.F.obj G), p.Good P a ε ∧
      Honors p.A.toScript c.F (c.F.root G) ∧
      (S).Matches π p.A ∧ p.A.Horizontal ∧ p.A.toScript.Warps := by
  let u := (d.pad G).layout
  have fit : u.LetterFit tiny L.schedule := by
    rw [show u = _ from Costume.layout_pad d G]
    exact f.pad G g
  have fr : (S).sub.frame = u.interval c pair :=
    Span.ext (d.seat_bot ..) (d.seat_top ..)
  have st := h.stats u
  have rdy : (S).Ready π :=
    st.ready (s := S) (fit.center h.ready.nonneg h.ready.upper) fr
  obtain ⟨A,m,b,w⟩ := SeatAPI.exists_atlas S π rdy v
  have hn := h.numbers (s := S) fr fit rfl m b.toBase
  refine ⟨⟨l.fits.readout, A⟩, ?_, Carrier.Seat.honors_pad _ _ c.ops m, m, b, w⟩
  have xv : (d.X pair G).vol = 1 := (st.vol (s := S) fr).trans fit.mass
  have gv : (c.F.obj G).vol = 1 := by simpa
  have z := d.seat_zone pair G (L.schedule.center P.q)
  have reg r : A.toScript.base.base.reg (Play.sector _ _ r) :=
    st.reg_cut (s := S) m.one (z r)
  have law r x :
      (A.bLaw (.one ..) x ⊥ (Play.sector _ _ r)).Concentrated
        (u.weight tiny r) ((((u.ribbon r).mu P.q) - (S).q).eval x)
        (ε * ∑ i, ‖x i ()‖ ^ 4) := by
    rw [m.law_one x A.toScript.base.base.reg_bot (reg r) bot_le]
    exact st.law_cut (s := S) fr (z r) x
  refine
    { width := hn.1
      dual := hn.2
      vol_g := gv
      vol_b := ?_
      integral_mask := Costume.integral_mask m
      reg_sector := reg
      d_sector := ?_
      law_sq := fun r x => (law r x).sq
      variance := ?_
      estimates := l.estimates m v.toVertical xv g }
  · intro r
    have := st.len_cut (s := S) fr (z r)
    rwa [Play.sector, Cut.len_tens_top, gv, mul_one, len_sectors_block, fit.weight] at this
  · intro r
    have := st.d_cut (s := S) fr m.one (z r)
    rwa [fit.weight, fit.mu] at this
  · intro r x
    have := (law r x).second_shift
    rwa [fit.weight, fit.mu, ← mul_assoc] at this

end OAI.NumberTheory.BSD.C10.Audit
