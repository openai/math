module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore
public import OAI.MathematicalPhysics.NewtonianGravity.Setting

/-!
# Physical ranges in the encounter theorem

See §T.1 (admissible reference data), §T.2(iii) (precision of local words).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology

/-- Physical parameters at size index n. -/
abbrev Dim.physical (D : Dim) (n : ℕ) : D.Weights → ℝ → D.Inputs :=
  D.phys (scaleL n)⁻¹

/-- State as a function of parameters (weights and energy), base and offset. -/
abbrev Dim.Dock (D : Dim) := ℕ → Setting D → Side → D.WArgs → D.State

variable {D : Dim}

/-- Proper format and mass accuracy requirement. -/
structure Setting.Good (s : Setting D) (S : Setup D) (k : Knobs) (n : ℕ) : Prop where
  fits : s.Fits k n
  mass : dist (s.mass k n) S.w.1 ≤ scaleL n ^ (-1.0399 * k.A)

/-- Basic base neighborhood condition for an installation of spin j, also with
triple weights near their installation values. The energy and sticking and frame variables
are not required to be near given values; their range is controlled by a compact
environment K (see `Dim.Bounded`). -/
structure Setup.Near (S : Setup D) (j : ℝ) (K : D.Env)
    (n : ℕ) (r : ℝ) (w : D.Weights) (e : ℝ) (b : D.Base) : Prop where
  mem : (D.physical n w e, b) ∈ K
  mass : dist w.1 S.w.1 ≤ r
  spin : dist ((D.physical n w e).j S.idx b) j ≤ r

end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

/-! Labels for observation are finite; we may choose an arbitrary encoding. -/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Prony
open NC

instance {p : ℕ} : Encode (Labels p) := .finite

end OAI.MathematicalPhysics.NewtonianGravity.Three.Prony

end
end

/-! The computation context with admissible settings. -/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Setting

open NC Filter

variable {D : Dim} {α : Type*} {C : Ctx α} {S : Setup D} {k : Knobs}

/-- Size n supplied by default, input word is the code of the setting,
good settings only. -/
def ctx (S : Setup D) (k : Knobs) : Ctx (ℕ × Setting D) where
  n := Prod.fst
  l := comap Prod.fst atTop ⊓ principal {p | p.2.Good S k p.1}
  inp p := code p.2
  small := by exact Setting.poly (k := k) (eventually_inf_principal.mpr
    (Eventually.of_forall fun _ h => Good.fits h))

theorem eventually_ctx {P : ℕ × Setting D → Prop} :
    (∀ᶠ p in (ctx S k).l, P p) ↔ ∀ᶠ n in atTop, ∀ s : Setting D, s.Good S k n → P (n, s) :=
  eventually_inf_principal.trans <| eventually_comap.trans
    ⟨fun h => h.mono fun n h s => h (n, s) rfl, fun h => h.mono (by rintro n h ⟨_, _⟩ rfl; apply h)⟩

theorem tendsto_ctx (S : Setup D) (k : Knobs) :
    Tendsto Prod.fst (ctx S k).l atTop :=
  tendsto_comap.mono_left inf_le_left

theorem good_ctx (S : Setup D) (k : Knobs) :
    ∀ᶠ p in (ctx S k).l, p.2.Good S k p.1 :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ => id)

theorem ext_ctx {s : α → Setting D} (hn : Tendsto C.n C.l atTop) (hs : Runs .nc C s)
    (good : ∀ᶠ a in C.l, (s a).Good S k (C.n a)) :
    Ext (ctx S k) C (fun a => (C.n a, s a)) where
  n _ := rfl
  tendsto := tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hn, tendsto_principal.mpr good⟩
  inp := hs

end OAI.MathematicalPhysics.NewtonianGravity.Three.Setting
