module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- internal

/-!
# Regularity for repeated law coefficients

In particular, smooth response fields for arbitrary input give
settings regularity on top of that of the base fields. When there
are no scale channels, we also record the simple formulas for the
auxiliary settings.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings

set_option autoImplicit false

open Set

variable {s : Settings} {a P d : ℝ} {W D : Set (X 4)} {k l : ℕ∞}

local notation "S" => (s.repeated a P)

theorem Channels.rep_ia (h : s.Channels l W d) (hs : s.scale = []) (u : TenF) (x : X 4) :
    (S).ia u x = Raw.aux 0 0 0 (responseRep a P s.gauge u x) := by
  have hz (x : X 4) : grad4 (0 : ScalF) x = 0 := by ext; simp [grad4, pd]
  simp only [repeated, responseRep, shift, h.auxCh_formula, hs, response_nil, hz]

theorem Channels.rep_a (h : s.Channels l W d) (hs : s.scale = []) (u : TenF) (x : X 4) :
    ((S).freeze u).a x =
      Raw.aux (grad4 s.ell x) (s.conn x) (s.T x) (s.b x + responseRep a P s.gauge u x) := by
  change s.base.a x + (S).ia u x = _
  rw [h.rep_ia hs]
  ext i
  cases i with
  | b => rfl
  | _ => exact add_zero _

theorem Periodic.rep_lam (h : s.Periodic P) (g : TenF) :
    ((S).freeze g).lam = 0 := by
  funext x
  exact (congrArg (· * _) (congrFun (lam_zero h.Lambda) x)).trans (zero_mul _)

namespace Seamed

variable (h : s.Seamed ⊤ W d a P)
include h

theorem ia_reg (g : TenF) (x : X 4) : CAt k ((S).ia g) x :=
  (h.aux.cd g).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem ic_reg (c : VecF) (x : X 4) : CAt k ((S).ic c) x :=
  (h.constraint.cd c).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem cap_reg (g : TenF) (x : X 4) : CAt k ((S).cap g) x :=
  (h.cap.cd g).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem a_reg (hr : s.RegBase k D) (g : TenF) : COn k ((S).freeze g).a D :=
  fun x hx => (Ports.base_a hr hx).add (h.ia_reg g x)

theorem f_reg (hr : s.RegBase k D) (g : TenF) : COn k ((S).freeze g).f D :=
  fun x hx => ((hr.f x hx).add (h.cap_reg g x)).sub (h.ic_reg _ x)

theorem data_reg (hp : s.Periodic P) (hr : s.RegBase (k+1) D) (g : TenF) :
    COn k ((S).freeze g).data D := /-impl-/
  fun x hx => Frozen.data_cAt (h.a_reg hr _ x hx)
    (by rw [hp.rep_lam]; exact contDiffAt_const)
    ((h.f_reg hr _ x hx).lower le_self_add)

end Seamed

theorem Periodic.rep_link (h : s.Periodic P) (a : ℝ) (hp : 0 < P) :
    LawLink univ P (s.repeated a P) (s.repeated a P) := by
  simpa only [Int.cast_one, one_mul] using h.move a hp 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings
