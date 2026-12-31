module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Radial zones

In the annulus work of ADS (`dann`, `dstations`), the footprint
arguments for dropping waves use radial regions, possibly with the
heart of the mouth removed. Here we set notation. For example:

* `above a b` asks that depth be at least `b`, allowing relative
  infinitesimal error.
* `strip` adds an upper bound (similarly, with tolerance).
* `shady` then removes an aperture; `outer` is the case used when
  carrying the most expensive vacuum and optical earnings through a
  change in the L layer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Zoom]

/-- Above a lower radial threshold. -/
abbrev above (a : Ann K) (b : K) : Set (Fin 4 → K) :=
  {x | Fuzzy b (a.level x)}

/-- Below an upper radial threshold. -/
abbrev below (a : Ann K) (t : K) : Set (Fin 4 → K) :=
  {x | Fuzzy (a.level x) t}

/-- Between radial thresholds. -/
abbrev strip (a : Ann K) (b t : K) : Set (Fin 4 → K) :=
  above a b ∩ below a t

/-- A strip without an aperture. -/
abbrev shady (a : Ann K) (d : Dial K) (b t j : K) : Set (Fin 4 → K) :=
  strip a b t ∩ {x | ¬ d.Admit a j x}

/-- High-payment zone for L. -/
abbrev outer (a : Ann K) (d : Dial K) (b : K) : Set (Fin 4 → K) :=
  shady a d b (2 * d.Ldiam) 240

variable {a : Ann K} {d : Dial K} {b b' t t' j j' : K}

theorem above_anti (h : Fuzzy b' b) : above a b ⊆ above a b' :=
  fun _ hx => h.trans hx

theorem below_mono (h : Fuzzy t t') : below a t ⊆ below a t' :=
  fun _ hx => Fuzzy.trans hx h

theorem strip_subset (h : Fuzzy b' b) (k : Fuzzy t t') :
    strip a b t ⊆ strip a b' t' :=
  Set.inter_subset_inter (above_anti h) (below_mono k)

theorem shady_subset (h : Fuzzy b' b) (k : Fuzzy t t') (g : 0 ≤ d.Δ) (e : j ≤ j') :
    shady a d b t j ⊆ shady a d b' t' j' :=
  fun _ hx => ⟨strip_subset h k hx.1, fun m => hx.2 (m.mono g e)⟩

theorem outer_anti (h : Fuzzy b' b) : outer a d b ⊆ outer a d b' :=
  Set.inter_subset_inter (strip_subset h (.refl _)) Set.Subset.rfl

theorem outer_subset_door : outer a d b ⊆ d.door a b :=
  Set.inter_subset_left

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
