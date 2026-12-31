module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Guarantees for synthetic WKB calls

The `Theory` here is for a single call setup. We get width estimates
for the solver, also price, symmetry and weather estimates.

We also give derived lemmas to use at the level of operators: e.g.
`Ready.strong`, `Ready.spin`, `Ready.feels`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crown
open scoped Matrix

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

section
variable [Zoom]

/-- Mileage allowance for sharp probes. -/
abbrev Roster.travel (r : Roster) : ℕ :=
  c 51 * (2 * r.y.depth) + 1

def Black (s : Stave K) (U : Set K4) : Prop :=
  ∀ e a, Rotate.Flash (s.wing e) a → ∀ z ∈ Rotate.offsets s, (s.wing e).hit z a ∉ U

namespace Docket

variable (d : Docket) (i : Ink) (g : Sheet)

structure Width (w : ℝ) : Prop where
  estate : UniformZ w (d.estate i g)
  hol (z : K × K4 × K4) :
    z.2 ∈ phase → Hol (Function.uncurry (d.energy i g)) (disc w z)

structure Breeze (P : Roger) : Prop where
  estate : On P (d.estate i g)
  energy {x : K → Spot} {p : K → K4} :
    x ∈ P → Arc p → (∀ t ∈ delta, ExactPrice 0 (p t)) → d.Glides x p →
    Arc (fun t => d.energy i g (x t).1 ((x t).2, p t))

structure Symmetry (v v' : K) (iso : Rotate.Iso) : Prop where
  estate (x) :
    d.estate i g (v', iso.pos x) = iso.m * d.estate i g (v, x) * iso.mᵀ
  energy (x p) :
    ExactPrice 0 p →
    d.energy i g v' (iso.pos x, iso.m *ᵥ p) = d.energy i g v (x, p)

/-- Results on a charged call. -/
structure Paid : Prop where
  /-- The wave solve is real. -/
  film_estate (v) : (d.film i g v).1 = Crew.complexify (slice (d.estate i g) v)
  film_energy (v z) : z ∈ phase → (d.film i g v).2 z = d.energy i g v z
  symm : symmetric (d.estate i g)
  load : Price d.y.crewFund (d.load i g)
  price (v z) : z ∈ phase → Price d.y.crewFund (d.energy i g v z - quadForm (g (v, z.1)) z.2)
  lifts : LiftsOn (Function.uncurry (d.energy i g)) {z | z.2 ∈ phase}
  width {w} : d.Band w → d.Thin i w → UniformZ w g → d.Width i g (w + d.fee)
  breeze {W} : d.Windy W → d.Worn i (W.probes 0) → On (W.probes 0) g →
    d.Breeze i g (W.probes d.travel)
  dilate (v x p a) :
    ExactPrice 0 p → High 0 (a - 1) →
    d.energy i g v (x, a • p) = a ^ 2 * d.energy i g v (x, p)

  aligned {v v' iso} : d.Aligned i v v' iso →
    Rotate.NomMatch iso Set.univ (slice g v) (slice g v') →
    d.Symmetry i g v v' iso
  blackout (v U) : Avg.Wide d.top U →
    (∀ s, ∀ a ∈ d.cells s, Black (d.stave s a v) U) →
    (∀ x ∈ U, d.load i g (v, x) = 0) ∧
    (∀ x ∈ U, ∀ p, ExactPrice 0 p → d.energy i g v (x, p) = quadForm (g (v, x)) p)
  lip {g'} : d.Trusted g' → ∀ v p, Price p (slice g v - slice g' v) →
    Price (min d.y.crewCut (p + d.y.crewWin)) (slice (d.load i g) v - slice (d.load i g') v)

end Docket
end

class Theory : Prop where
  paid [Zoom] {d : Docket} {i : Ink} {g : Sheet} :
    d.Ready → d.Charged i → d.Trusted g → d.Paid i g

/-! ## Operator consequences -/

variable [Zoom]

omit [Pen.Press] [Pen.Chief] in
theorem Roster.Valid.band_top {r : Roster} (h : r.Valid) : r.Band r.top :=
  ⟨by eprice [r.y.pos, h.toll.charge_max], le_rfl⟩

omit [Pen.Press] [Pen.Chief] in
theorem Roster.fee_pos (r : Roster) : 0 < r.fee := by eprice [r.y.pos]

namespace Docket
variable {d : Docket} {i : Ink} {g : Sheet} {w : ℝ} {W : Zones.Weather}

section
omit [Pen.Press] [Pen.Chief]

theorem patch_width (ha : UniformZ w d.alpha) (hw : UniformZ w d.wall) (hg : UniformZ w g) :
    UniformZ w (d.patch g) :=
  { lifts := hw.lifts.add (ha.lifts.smul (hg.lifts.sub hw.lifts))
    hol x _ h e :=
      (hw.hol x h e).add ((ha.hol x h e).smul ((hg.hol x h e).sub (hw.hol x h e))) }

/-- A way of checking the patch for probes. -/
def Sheltered (d : Docket) (P : Roger) : Prop :=
  ∀ a ∈ P,
    (∀ t ∈ delta, d.alpha (a t) = 1) ∨
    (Arc (fun t => d.alpha (a t)) ∧ Arc (fun t => d.wall (a t)))

theorem Sheltered.patch {P} (h : d.Sheltered P) (hg : On P g) : On P (d.patch g) := by
  intro a ha
  rcases h a ha with one|⟨u,v⟩
  · exact (hg a ha).congr fun _ ht => (patch_eq (one _ ht) _).symm
  · exact v.add (u.smul ((hg a ha).sub v))

end

variable [Theory]

namespace Ready
export Marshal.Theory (paid)
end Ready

variable [Crew.Theory]

theorem Ready.eff_width (hd : d.Ready) (b : d.Bedside) (hi : d.Charged i)
    (hb : d.Band w) (ha : UniformZ w d.alpha) (hwall : UniformZ w d.wall)
    (ht : d.Thin i w)
    (hg : (d.office i).Standing g) (hw : UniformZ w g) :
    UniformZ (w + d.fee) ((d.office i).eff g) := by
  have wp := patch_width ha hwall hw
  have we := ((hd.paid hi (b.patch hg)).width hb ht wp).estate
  have le := le_add_of_nonneg_right (a := w) d.fee_pos.le
  have w₁ := (Crew.vacuum_width d.lam { hg.toFit with width := hw }).mono' le
  have w₂ := (Crew.vacuum_width d.lam { (b.patch hg).toFit with width := wp }).mono' le
  rw [eff_eq]
  exact w₁.add' (we.sub' w₂)

theorem Ready.eff_on (hd : d.Ready) (b : d.Bedside) (hi : d.Charged i)
    (hW : d.Windy W) (hi' : d.Worn i (W.probes 0)) (hs : d.Sheltered (W.probes 0))
    (hg : (d.office i).Standing g) (hon : On (W.probes 0) g) :
    On (W.probes d.travel) ((d.office i).eff g) := by
  have p := hs.patch hon
  have u := Crew.vacuum_on d.lam hg.toFit (hW.ok.test 0) hon
  have v := Crew.vacuum_on d.lam (b.patch hg).toFit (hW.ok.test 0) p
  rw [eff_eq]
  intro a ha
  have ha₀ := hW.ok.antitone (Nat.zero_le _) ha
  exact (u a ha₀).add ((((hd.paid hi (b.patch hg)).breeze hW hi' p).estate a ha).sub (v a ha₀))

theorem Ready.feels (hd : d.Ready) (b : d.Bedside) (hi : d.Charged i)
    (hb : d.Band w) (ha : UniformZ w d.alpha) (hwall : UniformZ w d.wall)
    (ht : d.Thin i w)
    (hW : d.Windy W) (hi' : d.Worn i (W.probes 0)) (hs : d.Sheltered (W.probes 0)) :
    (d.office i).Feels w (W.probes 0) (w + d.fee) (W.probes d.travel) :=
  fun _ hg hw hon =>
    ⟨hd.eff_width b hi hb ha hwall ht hg hw, hd.eff_on b hi hW hi' hs hg hon⟩

theorem Ready.strong (hd : d.Ready) (b : d.Bedside) (hi : d.Charged i) :
    (d.office i).Strong where
  lam := hd.lam
  width {g} hg := by
    change UniformZ d.y.crewTax _
    exact (hd.eff_width b hi hd.toValid.band_top b.width b.wall hi.toUsable.thin hg
      (hg.width.mono' (show d.y.crewWidth ≤ d.top by eprice [d.y.pos]))).mono' (by eprice [d.y.pos])
  symm hg := by
    rw [eff_eq]
    intro x
    exact (Crew.vacuum_symmetric d.lam hg.toFit x).add
      (((hd.paid hi (b.patch hg)).symm x).sub (Crew.vacuum_symmetric d.lam (b.patch hg).toFit x))
  bound hg := by
    rw [load_eq]
    exact (hd.paid hi (b.patch hg)).load
  lip v := by
    intro g g' p hg hg' hp x _
    rw [load_eq, load_eq]
    refine (hd.paid hi (b.patch hg)).lip (b.patch hg') v p ?_ x
    intro y
    change Price p (d.patch g (v, y) - d.patch g' (v, y))
    rw [patch_sub]
    simpa only [zero_add] using (b.alpha (v, y)).smul (hp y (Set.mem_univ _))

omit [Crew.Theory] in
theorem Ready.rotary (hd : d.Ready) (b : d.Bedside) (hi : d.Charged i)
    {group} (r : d.Rotary i group) (hg : (d.office i).Standing g) (inv : invariant group g)
    {t} (ht : t ∈ group) (v : K) :
    d.Symmetry i (d.patch g) v (t.spectator v) (pose t v) :=
  (hd.paid hi (b.patch hg)).aligned (r.aligned t ht v) fun x _ =>
    r.patch g inv t ht (v, x)

theorem Ready.spin (hd : d.Ready) (b : d.Bedside) (hi : d.Charged i)
    {group} (r : d.Rotary i group) : (d.office i).Spin group := by
  intro g hg inv
  rw [eff_eq]
  intro t ht x
  have e : d.estate i (d.patch g) (t.act x) = t.O * d.estate i (d.patch g) x * t.Oᵀ :=
    (hd.rotary b hi r hg inv ht x.1).estate x.2
  simp only [load, Pi.add_apply, Pi.sub_apply]
  rw [Crew.vacuum_invariant _ hg.toFit inv t ht,
      Crew.vacuum_invariant _ (b.patch hg).toFit (r.patch g inv) t ht, e]
  simp only [mul_add, add_mul, mul_sub, sub_mul]

end Docket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
