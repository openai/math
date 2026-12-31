module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Weakening regularity and channel bounds
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

variable {k l : ℕ∞} {D W : Set (X 4)} {d d' : ℝ}

theorem Channel.Good.weaken {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Channel ι E}
    (h : c.Good k D d) (hk : l ≤ k) (hw : D ⊆ W) (hd : d' ≤ d) :
    c.Good l W d' :=
  { h with
    sensorCD := h.sensorCD.of_le (WithTop.coe_le_coe.mpr hk)
    actCD := h.actCD.of_le (WithTop.coe_le_coe.mpr hk)
    sensorSupp := h.sensorSupp.trans hw
    actSupp := h.actSupp.trans hw
    delay := fun x hx y hy => (add_le_add le_rfl hd).trans (h.delay x hx y hy) }

theorem Channel.GoodScale.weaken {c : Channel IdS ℝ}
    (h : c.GoodScale k D d) (hk : l ≤ k) (hw : D ⊆ W) (hd : d' ≤ d) :
    c.GoodScale l W d' :=
  { h with
    sensorCD := h.sensorCD.of_le (WithTop.coe_le_coe.mpr hk)
    actCD := h.actCD.of_le (WithTop.coe_le_coe.mpr (add_le_add hk le_rfl))
    sensorSupp := h.sensorSupp.trans hw
    delay := fun x hx y hy => (add_le_add le_rfl hd).trans (h.delay x hx y hy) }

namespace Settings
variable {s : Settings}

theorem RegBase.mono (h : s.RegBase k D) (hw : W ⊆ D) : s.RegBase k W :=
  ⟨fun x hx => h.ell x (hw hx), fun x hx => h.conn x (hw hx), fun x hx => h.T x (hw hx),
    fun x hx => h.b x (hw hx), fun x hx => h.f x (hw hx)⟩

theorem RegBase.lower (h : s.RegBase k D) (hk : l ≤ k) : s.RegBase l D :=
  ⟨h.ell.lower (add_le_add hk le_rfl), h.conn.lower hk, h.T.lower hk, h.b.lower hk, h.f.lower hk⟩

namespace Channels
variable (h : s.Channels k D d)
include h

theorem weaken (hk : l ≤ k) (hw : D ⊆ W) (hd : d' ≤ d) : s.Channels l W d' :=
  ⟨fun c hc => (h.gauge c hc).weaken hk hw hd,
   fun c hc => (h.constraint c hc).weaken hk hw hd,
   fun c hc => (h.cap c hc).weaken hk hw hd,
   fun c hc => (h.scale c hc).weaken hk hw hd⟩

theorem enlarge (hw : D ⊆ W) : s.Channels k W d :=
  h.weaken le_rfl hw le_rfl

theorem lower (hk : l ≤ k) : s.Channels l D d :=
  h.weaken hk (fun _ => id) le_rfl

theorem delay (hd : d' ≤ d) : s.Channels k D d' :=
  h.weaken le_rfl (fun _ => id) hd

end Channels
end Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
