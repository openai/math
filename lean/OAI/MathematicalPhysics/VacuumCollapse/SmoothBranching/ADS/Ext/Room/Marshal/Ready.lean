module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Syntax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Award
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby

/-!
# Credentials for synthetic WKB calls

The data from geometry, needed to set up WKB calls in the preparatory
solves. See `Syntax` also.

* Basic eligibility `Ready`: the nominal, angular and terrain checks. For
  the terrain check use width air; `Roster.air` is the supply of ground
  coefficients available for assembling and interlacing the geometries.
  As usual a stronger check (with fewer coefficients) will also do.
* `Windy`: eligibility for estimates on weather probes. Includes the
  stronger terrain check.
* `Glides`: extra angular condition for probing the Hamiltonian.
* `Faces`: equivariance.
* `EchoFrame`: arrangement with an auxiliary call, for extra symmetries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crown Counter

variable [Request] [Design] [Forecast] [Zoom]

abbrev Scenes (ρ : Type) := Stand → Crown.Scene Unit ρ

variable {ρ : Type}

/-- Phase region with just the moderate, substantial momenta. -/
def phase : Set (K4 × K4) := {z | ExactPrice 0 z.2}

namespace Docket

variable (d : Docket)

abbrev map := d.terrain d.scene

structure Ready : Prop extends d.Valid where
  nom (s) : d.occupied s → UniformZ d.top (d.nom s)
  firm : d.map.Firm d.m d.toll d.air
  aura : d.map.Aura d.toll
  deserves : d.map.Deserves d.m d.toll

def weatherAir (w : Zones.Weather) (f : DSL.Ground Unit Unit) : Prop :=
  d.air f ∧ Zones.feeds (w.probes 0) f

/-- Eligibility for weather probes. -/
structure Windy (w : Zones.Weather) : Prop where
  ok : w.OK
  firm : d.map.Firm d.m d.toll (d.weatherAir w)
  boost (s a) : ∀ ha : a ∈ d.cells s, ∀ b,
    let i := Cells.leaf (cs := d.cells) (s := s) (a := a) ha
    Zones.passes w ((d.map.soil i).palette (i.band d.toll) b)

abbrev glass (s : Stand) (a : Year.Cell) (v : K) := (d.lobby s v).glass a

open Filter in
/-- Angular check, for probes of the Hamiltonian. -/
def Glides (x : K → Spot) (p : K → K4) : Prop :=
  ∀ s, ∀ a ∈ d.cells s, ∀ j, ∀ᶠ h in nhdsZ (0 : K4 × K4),
    Arc (fun t => (d.glass s a (x t).1).χ j (((x t).2, p t) + h)) ∧
    Arc (fun t => (d.glass s a (x t).1).I j (((x t).2, p t) + h))

variable {d} {cs : Cells}

theorem Ready.sparse (r : d.Ready) (hs : cs ≤ d.cells) : (d.sparse cs).Ready where
  toValid := r.toValid.sparse hs
  nom s h := r.nom s (h.mono (hs _))
  firm := Roster.firm_sparse r.firm hs
  aura := Roster.aura_sparse r.aura hs
  deserves i := r.deserves (Cells.includeLeaf hs i)

theorem Windy.sparse {w} (r : d.Windy w) (hs : cs ≤ d.cells) : (d.sparse cs).Windy w where
  ok := r.ok
  firm := Roster.firm_sparse r.firm hs
  boost s a ha b := r.boost s a (hs s ha) b

theorem Glides.sparse {x p} (r : d.Glides x p) (hs : cs ≤ d.cells) :
    (d.sparse cs).Glides x p :=
  fun s a ha => r s a (hs s ha)

theorem Ready.empty (r : d.Ready) : d.Windy .empty where
  ok := Zones.Weather.empty_ok
  firm := r.firm.mono fun _ h => ⟨h, fun _ _ hx => hx.elim⟩
  boost _ _ _ _ _ := .empty

theorem Windy.passes {w} (r : d.Windy w) (c) : Zones.passes w (d.map.palette d.toll c) := by
  cases c using d.plan.colorCases with
  | pen i b => rw [Terrain.palette_pen]; exact r.boost _ _ (Cells.active i) b
  | guest j => exact Fin.elim0 j

end Docket

/-! ## Symmetry tests -/

namespace Scenes

variable (e : Scenes ρ)

abbrev lobby (s : Stand) (z : ρ → K) := (e s).lobby ((), z)

abbrev stave (s : Stand) (a : Year.Cell) (z : ρ → K) :=
  (e.lobby s z).stave a

abbrev glass (s : Stand) (a : Year.Cell) (z : ρ → K) :=
  (e.lobby s z).glass a

def nom (s : Stand) (zx : (ρ → K) × K4) :=
  (e.lobby s zx.1).base zx.2

end Scenes

namespace Roster
variable (r : Roster) {ρ' : Type}

/-- Match geometry, globally, with a possible reversal. -/
structure Faces (e : Scenes ρ) (z : ρ → K) (e' : Scenes ρ') (z' : ρ' → K)
    (iso : Rotate.Iso) (flip : Stand → Year.Cell → Bool) : Prop where
  leaflet (s) : r.occupied s → (e s).leaflet = (e' s).leaflet
  cell (s) : ∀ a ∈ r.cells s,
    Rotate.CellMatch ⟨iso, false⟩ Set.univ phase 1 (r.year s) (e s).leaflet a
      (flip s a) false (e.lobby s z) (e'.lobby s z')

def echoAir (z z' : ρ → K) (f : DSL.Ground Unit ρ) : Prop :=
  r.air f ∧ ∀ x, f () (z, x) = f () (z', x)

/-- Auxiliary eligibility. In particular, both scenarios agree
on the ground inputs; `TwinDeck` will make this condition stable
under movement along rulings. -/
structure Echo (e : Scenes ρ) (z z' : ρ → K) : Prop where
  nom (s) : r.occupied s → UniformZ r.top (e.nom s)
  symm (s) : r.occupied s → ∀ x, (e.nom s x).IsSymm
  bound (s) : r.occupied s → Price 0 (e.nom s)
  det_neg (s) : r.occupied s → ∀ x, (e.nom s x).det < 0
  det_price (s) : r.occupied s → ∀ x, ExactPrice 0 (e.nom s x).det
  both : r.occupied .now → r.occupied .ahead → Price r.y.tol (e.nom .now - e.nom .ahead)

  firm : (r.terrain e).Firm r.m r.toll (r.echoAir z z')
  aura : (r.terrain e).Aura r.toll
  deserves : (r.terrain e).Deserves r.m r.toll
  eqNom (s) : r.occupied s → (e.lobby s z).base = (e.lobby s z').base
  eqGlass (s) : ∀ a ∈ r.cells s, ∀ j, ∀ w ∈ phase,
    (e.glass s a z).χ j w = (e.glass s a z').χ j w ∧
    (e.glass s a z).I j w = (e.glass s a z').I j w
  twin (s) : ∀ a ∈ r.cells s, ∀ b, TwinDeck ((e.stave s a z).wing b) ((e.stave s a z').wing b)

variable {r} {cs : Cells} {e : Scenes ρ} {z : ρ → K}

theorem Faces.sparse {e' : Scenes ρ'} {z' iso flip} (h : r.Faces e z e' z' iso flip)
    (hs : cs ≤ r.cells) : (r.sparse cs).Faces e z e' z' iso flip where
  leaflet s ho := h.leaflet s (ho.mono (hs _))
  cell s a ha := h.cell s a (hs s ha)

theorem Echo.sparse {z'} (h : r.Echo e z z') (hs : cs ≤ r.cells) :
    (r.sparse cs).Echo e z z' where
  nom s ho := h.nom s (ho.mono (hs _))
  symm s ho := h.symm s (ho.mono (hs _))
  bound s ho := h.bound s (ho.mono (hs _))
  det_neg s ho := h.det_neg s (ho.mono (hs _))
  det_price s ho := h.det_price s (ho.mono (hs _))
  both hl hr := h.both (hl.mono (hs _)) (hr.mono (hs _))
  firm := firm_sparse h.firm hs
  aura := aura_sparse h.aura hs
  deserves i := h.deserves (Cells.includeLeaf hs i)
  eqNom s ho := h.eqNom s (ho.mono (hs _))
  eqGlass s a ha := h.eqGlass s a (hs s ha)
  twin s a ha := h.twin s a (hs s ha)

end Roster

namespace Docket
variable (d : Docket)

/-- Ordinary symmetry test. -/
abbrev Facing (v v' : K) (iso : Rotate.Iso) (flip : Stand → Year.Cell → Bool) : Prop :=
  d.Faces d.scene (fun _ => v) d.scene (fun _ => v') iso flip

/-- Extra symmetry via a bridge. The activation pattern itself
need not respect the symmetry. Instead one can rotate to an
auxiliary call, where we can match the two scenarios already in the
effective algebra (`Roster.Echo`). -/
def EchoFrame (v v' : K) (iso : Rotate.Iso) : Prop :=
  ∃ sky : Scenes (Fin 3), ∃ z z',
    d.Echo sky z z' ∧
    d.Faces d.scene (fun _ => v) sky z .ident (fun _ _ => false) ∧
    d.Faces sky z' d.scene (fun _ => v') iso (fun _ _ => false)

/-- Ink invariance. -/
def Turns (i : Ink) (v v' : K) (iso : Rotate.Iso) (flip : Stand → Year.Cell → Bool) : Prop :=
  ∀ s, ∀ a ∈ d.cells s, ∀ (l : (d.staff s).Lane) e n z x,
    i v' s a l (xor e (flip s a)) n (z, iso.pos x) = i v s a l e n (z, x)

theorem Turns.zero (v v' iso flip) : d.Turns 0 v v' iso flip :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Symmetry certificate. -/
def Aligned (i : Ink) (v v' : K) (iso : Rotate.Iso) : Prop :=
  (∃ flip, d.Facing v v' iso flip ∧ d.Turns i v v' iso flip) ∨
  (d.EchoFrame v v' iso ∧ d.Turns i v v' iso (fun _ _ => false))

variable {d} {cs : Cells} {v v' : K} {iso : Rotate.Iso} {i : Ink}

theorem Turns.sparse {flip} (h : d.Turns i v v' iso flip) (hs : cs ≤ d.cells) :
    (d.sparse cs).Turns i v v' iso flip :=
  fun s a ha => h s a (hs s ha)

theorem EchoFrame.sparse (h : d.EchoFrame v v' iso) (hs : cs ≤ d.cells) :
    (d.sparse cs).EchoFrame v v' iso := by
  obtain ⟨_, _, _, e, l, r⟩ := h
  exact ⟨_, _, _, e.sparse hs, l.sparse hs, r.sparse hs⟩

theorem Aligned.sparse (h : d.Aligned i v v' iso) (hs : cs ≤ d.cells) :
    (d.sparse cs).Aligned i v v' iso := by
  rcases h with ⟨_, f, t⟩|⟨e, t⟩
  · exact .inl ⟨_, f.sparse hs, t.sparse hs⟩
  · exact .inr ⟨e.sparse hs, t.sparse hs⟩

end Docket

abbrev pose (t : Turn) (v : K) : Rotate.Iso :=
  ⟨t.O, Pi.single 0 (t.time v), t.orth⟩

namespace Docket

/-- Symmetry certificate for an entire patched operator. One need
only apply it to generators. -/
structure Rotary (d : Docket) (i : Ink) (group : Set Turn) : Prop where
  aligned (t) : t ∈ group → ∀ v, d.Aligned i v (t.spectator v) (pose t v)
  patch (g) : invariant group g → invariant group (d.patch g)

variable {d : Docket} {i : Ink} {group : Set Turn}

theorem Rotary.sparse {cs} (h : d.Rotary i group) (hs : cs ≤ d.cells) :
    (d.sparse cs).Rotary i group where
  aligned t ht v := (h.aligned t ht v).sparse hs
  patch := h.patch

open scoped Matrix in
theorem patch_invariant
    (ha : ∀ t ∈ group, ∀ x, d.alpha (t.act x) = d.alpha x)
    (hw : ∀ t ∈ group, ∀ x, d.alpha x ≠ 1 →
      d.wall (t.act x) = t.O * d.wall x * t.Oᵀ)
    (g) (hg : invariant group g) :
    invariant group (d.patch g) := by
  intro t ht x
  by_cases e : d.alpha x = 1
  · rw [patch_eq ((ha t ht x).trans e), patch_eq e]
    exact hg t ht x
  change d.wall _ + d.alpha _ • (g _ - d.wall _) =
    t.O * (d.wall _ + d.alpha _ • (g _ - d.wall _)) * _
  rw [hw t ht x e, ha t ht, hg t ht]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

end Docket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
