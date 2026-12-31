module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetsCv

-- internal

/-!
# Convergence of settings on a block

For fixed channel lists, varying base. No assumptions on regularity
or support of channels here; use together with separate `Channels` or
`BlockOK`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Wave

structure SameChannels (s t : Settings) : Prop where
  gauge : s.gauge = t.gauge
  constraint : s.constraint = t.constraint
  cap : s.cap = t.cap
  scale : s.scale = t.scale

structure SettingsCv (k : ℕ∞) (D : Set (X 4)) (s : ℋ Settings) (t : Settings) : Prop where
  same : Ev (SameChannels s t)
  Lambda : Cv s.Lambda t.Lambda
  ell : JetsCv (k + 1) D s.ell t.ell
  conn : JetsCv k D s.conn t.conn
  T : JetsCv k D s.T t.T
  b : JetsCv k D s.b t.b
  f : JetsCv k D s.f t.f

lemma SettingsCv.fixed {k : ℕ∞} {D : Set (X 4)} {s : Settings}
    (h : s.RegBase k D) : SettingsCv k D s s := /-impl-/
  ⟨Ev.all ⟨rfl, rfl, rfl, rfl⟩, tendsto_const_nhds, .fixed h.ell, .fixed h.conn, .fixed h.T,
    .fixed h.b, .fixed h.f⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
