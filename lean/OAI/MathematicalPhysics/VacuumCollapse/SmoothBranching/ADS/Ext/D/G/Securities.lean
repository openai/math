module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Prize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI

/-!
# Carrying G operators and seed to an annular solve

To cash in the receipts from guest work, we have to connect two different
oscillator configurations. One is restricted (band zero only, etc.); one
is the full configuration with an extra clock, in a larger rig.

We transfer exactly what we need, such as:

* compatibility of the operators (a direct calculation on modes);
* a single set of seeds for kick-starting the new solve with the same
  financial outcome (on the relevant cold region).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc E.Engine Lyre

variable [Request] [Design] [Forecast] [E.Size] [Head.Flute] [Zoom] {i : Issue} {e : EChi}

theorem Issue.extension [Axis.Theory] [Office] [Entry] {r : Rig (Fin (dim i.menu))} {U}
    (hr : r.dock.Safe) (hs : Dock.Sector (i.alter e).dock r.dock)
    (h : (i.alter e).Upgrade i.base i.cold) (ha : i.base.Issued) (hb : (i.alter e).Issued)
    (hu : U ⊆ i.cold) :
    r.Extension .full U (Office.pilot i) := by
  rw [Entry.pilot]
  constructor
  · intro y hy
    have hf := i.base.plan.basic_of_sane hy
    rw [hr.ops_full, hs.C (h.saneF hf)]
    exact ⟨hs.saneY (h.saneY ha hb hy), fun _ hx => h.C hf (hu hx)⟩
  · intro f hf _
    rw [hr.ops_full, hs.T (h.saneF hf)]
    exact ⟨hs.basic (h.saneF hf), fun _ hx => h.T hf (hu hx)⟩

namespace Wharf

variable (g : Wharf i)

/-- The baton in yard order. -/
abbrev lit : Mode i.menu K × KV 3 × K4 → KM :=
  fun z => i.baton g.e z.2.1 (z.1, z.2.2)

theorem lit_eq : g.lit = ∑ h, g.yard.bell i.post i.parity h := by
  funext z
  rw [lit, Issue.baton, Issue.parade, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun h _ => i.pile_apply g.yard _ rfl rfl h _

section

variable [Bank]
open Reel Geo Head

theorem Certified.baton_admit [Camera] {g} (h : Certified g) (e : g.idle = true) :
    Admit g.Good (Function.uncurry (i.baton g.e)) := by
  intro j k
  let P (f : Mode i.menu K × KV 3 × K4 → KM) :=
    g.Good (fun z => f (z.2.1, z.1, z.2.2) j k)
  have z : P 0 := h.stable.zero
  have add {f g} (hf : P f) (hg : P g) : P (f + g) :=
    h.stable.add (f := fun _ x => f (x.2.1, x.1, x.2.2) j k)
      (g := fun _ x => g (x.2.1, x.1, x.2.2) j k) hf hg
  have smul {f} (c : KC) (hf : P f) : P (c • f) :=
    h.stable.smul (f := fun _ x => f (x.2.1, x.1, x.2.2) j k) _ hf
  change P g.lit
  rw [lit_eq]
  refine Finset.sum_induction _ P (fun _ _ => add) z fun b _ =>
    Finset.sum_induction _ P (fun _ _ => add) z fun l hl => ?_
  obtain ⟨hf, hc⟩ := h.marker e (.initial (Leaf.mem_batch.mp hl).2)
  exact smul _ (add (hf j k) (hc k j))

end
end Wharf

omit [Head.Flute] in
/-- After freezing auxiliary coordinates: the slice constraint
everywhere, not just on the plateau. -/
theorem Yard.Quiet.sliced {m : Menu} {ρ : Type} {y : Yard m ρ} {f}
    (h : y.Quiet f) (hi : y.skin.Issued) (v) :
    y.skin.plan.Sliced (fun z => f (z.1, v, z.2)) :=
  hi.sliced fun k hk => h.buzz k hk.1 v

namespace Issue.Warranty

variable (w : i.Warranty (some e))
include w

/-- Cold-region match with the guest receipt seed. -/
theorem baton_cold [Office] [Entry] (a : KV 3) (θ) {x} (hx : x ∈ i.cold) :
    i.baton e a (θ, x) = (i.receipt (a 0) (a 1)).seed (θ, x) := by
  rw [Entry.receipt, Finset.sum_apply]
  exact w.cold rfl _ _ θ x hx

theorem baton_shift {t z} {a a' : KV 3}
    (h : i.Returns t z (a 0) (a 1) (a' 0) (a' 1)) (star) :
    let φ : Rotate.Map := ⟨.az t z, star⟩
    ∀ θ x, i.baton e a' (θ, φ.iso.pos x) = φ.mat (i.baton e a (θ, x)) := by
  intro _ θ x
  simp only [baton, parade, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => w.pile_shift j (.inl rfl) h _ _ _

theorem baton_support {a θ x} (h : i.baton e a (θ, x) ≠ 0) :
    x ∈ (i.alter e).site := by
  by_contra h'
  apply h
  rw [baton, parade, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => Classical.byContradiction fun hj => h' ?_
  obtain ⟨p, q⟩ := w.pile_support _ _ j (.inl rfl) θ x hj
  exact ⟨p, j, .inl rfl, q⟩

end Issue.Warranty

namespace Wharf

theorem baton_struck (g : Wharf i) (w : i.Warranty (some g.e))
    (p : i.Permit (some g.e) g.yard) (l : g.yard.Law) :
    g.yard.Struck i.postage g.lit := by
  rw [lit_eq]
  exact Yard.Struck.sum l fun h _ => w.bell p h (.inl rfl)

open Geo

theorem Valid.baton_struck [Camera] [Quay] [Lawn] [Marker]
    {g : Wharf i} (h : g.Valid) (e : g.idle = true) :
    g.yard.Struck i.postage g.lit :=
  let p := h.scene.proper
  g.baton_struck (h.credible.warranty h.usage) ⟨p, rfl, h.fixed e⟩ p.law

end Wharf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
