module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat.Admit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainVacancy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# The divided station operator

Reflecting proof, especially ADS imech, iprice.

Remove powers of dormant amplitudes to get the satellite-divided
station equations. This works even at zero occupation, and even for
extension to small negative occupations. It gives us actual equations
(not e.g. solutions modulo a power) and actual analytic continuation
of identities such as Ward and Green. Reinflation also lets us compare
errors of approximate formulas, even at the degenerate configurations.

Usage:
* `Boat.Deck` for divided data. Gives `Boat.Port` via reinflation.
* `Boat.Divide` for admissibility of the operator. This includes
  reinstating satellites to various degrees of extent (according to aperture).
  A deck automatically has this for the regular operator.
* `Boat.divG` for divided gradient.
* Results packaged with `Degree.DivisionTheory`, which is proved separately.
  Most results under e.g. `Boat.Divide` namespace, for dot notation.
* For error comparison, e.g. with an explicit approximation:
  `h.bankFits.compare`, or `h.bankFits.compare_site` if the
  error margin is site-dependent. On differentiated equations,
  `Degree.price_of_inflate`.

Divided sensors and invariance in another file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom]

/-! ## Divided inputs to the station operator -/

namespace Boat

/-- Packet profile in divided variables. A deck has room to reinflate:
at full width we can reinstate all dormant satellites. For narrower tiers,
we may need to suppress some of them (the `Stays` condition on occupations). -/
structure Deck (v : Boat) (plate : Tray) (ext : Bool) (p : ℝ) : Prop where
  tier : Tier p
  nosat : (plate 0).flag 0 = 0
  valid : v.grid.Valid plate 1.1
  full (i) : (plate i).Fits 1.1
  drop (i) : (plate i).drop.Fits p
  fits : Bank.Fits plate ext p v.x
  absent (i) : v.grid.u i = 0 → v.x i = 0
  reg : v.grid.Reg (c 112)
  x_price : Price (-(c 112 : ℝ)) v.x
  speed_price : Price (-(c 112 : ℝ)) v.speed
  primary : v.grid.u 0 ≠ 0
  start : v.grid.q 0 = 0

omit [Block] [Loom] in
set_option exponentiation.threshold 4096 in
private theorem portLower : 10 * Jj ≤ c 112 := by
  have bound (m : ℕ) : 10*m ≤ Slot.step m := by
    rcases le_total m 10 with hm | hm
    · exact (Nat.mul_le_mul_left _ hm).trans ((show 10*10 ≤ 2^4096 from
        (show 10*10 ≤ 2^7 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))).trans
        (Slot.base_step m).le)
    calc
      _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
      _ ≤ m^(m + 2^4096) := Nat.pow_le_pow_right ((show 0 < 10 by decide).trans_le hm)
        (((show 2 ≤ 10 by decide).trans hm).trans (Nat.le_add_right _ _))
      _ ≤ _ := (Slot.pow_step m).le
  unfold Jj
  exact_mod_cast (bound (c 80)).trans (c_step (q := 112) (by decide) (by decide) (by decide))

namespace Deck

variable {v : Boat} {plate : Tray} {e e' : Bool} {p q : ℝ} (h : v.Deck plate e p)
include h

theorem stays_full (z : Dose) : plate.Stays 1.1 z :=
  Tray.stays_of_fits h.full z

theorem trim_full : plate.trim 1.1 = plate :=
  Tray.trim_of_fits h.full

theorem inflate_primary (z : Dose) : (v.inflate z).x 0 = v.x 0 :=
  (h.fits.site 0).inflate_inactive h.nosat _

theorem mono (hq : p ≤ q) (ht : q ≤ 1.1) : v.Deck plate e q :=
  { h with
    tier := ⟨h.tier.1.trans hq, ht⟩
    drop := fun i => (h.drop i).mono hq
    fits := h.fits.mono hq }

theorem buffered (i : Site) (hi : v.grid.u i ≠ 0) :
    (plate i).Buffered (e && decide (i = 0)) p :=
  ⟨h.tier,
   ⟨_, (h.valid i hi).basic, by cases e <;> cases decide (i = 0) <;> decide⟩,
   h.full i, h.drop i⟩

theorem matchGrid : Bank.MatchGrid v.grid plate e 1.1 v.x :=
  ⟨⟨h.tier.1.trans h.tier.2, le_rfl⟩, h.valid, h.absent, (h.fits.mono h.tier.2).tight h.full⟩

variable [FitTheory]

theorem extend (he : e ≤ e') : v.Deck plate e' p :=
  { h with fits := h.fits.extend he }

theorem plain : Bank.Plain v.x := h.matchGrid.plain

theorem act (r : KS3) (φ : Phase) :
    Deck {v with x := v.x.act r φ} (plate.rotate r) e p :=
  let hw := h.matchGrid.act r φ
  { h with
    valid := hw.valid
    full := fun i => (h.full i).rotate r
    drop := fun i => (h.drop i).rotate r
    absent := hw.absent
    x_price := Bank.price_act h.x_price r φ
    fits := ⟨fun i => by
      by_cases hi : v.grid.u i = 0
      · dsimp
        rw [hw.absent i hi]
        exact .zero
      · exact (h.fits.site i).act (h.buffered i hi) r (φ i), hw.tight.lifts⟩ }

theorem rotate (θ : K) : Deck (v.rotate θ) (plate.rotate (KS3.az θ)) e p :=
  h.act _ 0

theorem phase (φ : Phase) : Deck (v.phase φ) plate e p := by
  have he : plate.rotate 1 = plate := by
    funext i
    simp only [Tray.rotate, Canopy.rotate, one_mul]
  simpa only [he, Bank.act_one, Boat.phase] using h.act 1 φ

theorem port {z} (hz : z ∈ ampPool) (hq : p ≤ q) (ht : q ≤ 1.1)
    (hs : plate.Stays q z) :
    (v.inflate z).Port (plate.trim q) e q where
  tier := (h.mono hq ht).tier
  valid := h.valid.trim (fun i _ => (h.mono hq ht).drop i)
  absent i hi := by
    dsimp only [inflate]; rw [Bank.inflate_apply, h.absent i hi, Sheaf.inflate_zero]
  tight := (h.fits.mono hq).inflate_trim hz.lifts hs
  lower := portLower
  reg := h.reg
  x_price := Bank.price_inflate (hz.price.mono (Nat.cast_nonneg _)) h.x_price
  speed_price := h.speed_price
  primary := h.primary
  start := h.start

theorem port_full {z} (hz : z ∈ ampPool) : (v.inflate z).Port plate e 1.1 :=
  h.trim_full ▸ h.port hz h.tier.2 le_rfl (h.stays_full z)

end Deck

end Boat

section
variable [OptNorm] [SecNorm] [Tidy]

namespace Boat

/-- Eligibility of divided data for the station operator.
We require admissibility even for trimmed reinflations; this lets
us control the output widths of *each row*, according to when it
can first become active. -/
structure Divide (v : Boat) (d : Helm) (plate : Tray) (ext : Bool) (p : ℝ) : Prop
    extends v.Deck plate ext p where
  admit {z q} :
    z ∈ ampPool → p ≤ q → q ≤ 1.1 → plate.Stays q z →
    (v.inflate z).Admit d (plate.trim q) ext q

variable {v : Boat} {d : Helm} {plate : Tray} {e e' : Bool} {p q : ℝ}

theorem Deck.natural [FitTheory] (h : v.Deck plate e p) : v.Divide .natural plate e p where
  toDeck := h
  admit hz hq ht hs := ⟨h.port hz hq ht hs, fun _ => rfl, fun h => nomatch h⟩

namespace Divide
variable (h : v.Divide d plate e p)
include h

theorem admit_full {z} (hz : z ∈ ampPool) : (v.inflate z).Admit d plate e 1.1 :=
  h.trim_full ▸ h.admit hz h.tier.2 le_rfl (h.stays_full z)

theorem mono (hq : p ≤ q) (ht : q ≤ 1.1) : v.Divide d plate e q :=
  ⟨h.toDeck.mono hq ht, fun hz hq' => h.admit hz (hq.trans hq')⟩

theorem extend [FitTheory] (he : e ≤ e') : v.Divide d plate e' p where
  toDeck := h.toDeck.extend he
  admit hz hq ht hs :=
    let hw := h.admit hz hq ht hs
    { hw with
      tight := hw.tight.extend he
      enabled := fun {_} hp {_} hl hu {_} he' => hw.enabled hp hl hu (he.trans he') }

theorem divide_plain {q : Pilot} (hq : d.pilot = some q) :
    v.Divide (.plain q) plate e p where
  toDeck := h.toDeck
  admit hz hq' ht hs := by
    have hw := h.admit hz hq' ht hs
    refine ⟨hw.toPort, (fun he => nomatch he), ?_⟩
    intro r hr _ hl hu _ he _ hv
    have he' := hw.enabled (hq.trans hr) hl hu he hv
    have heff : (Helm.plain q).effective = 0 := smul_zero _
    rw [heff]
    exact he'.unmarked

end Divide
end Boat

/-! ## Divided gradient -/

variable [Portal]

/-- Divide out satellite powers from the station gradient and continue. -/
def Boat.divG (v : Boat) (d : Helm) (lam : Dose) : Bank :=
  Degree.bank (fun z => (v.inflate z).G d) lam

namespace Degree

/-- First part; for usage ask for `DivisionTheory`, not this class. -/
class DivisionCore : Prop where
  bankFits {v : Boat} {d plate e p} : v.Divide d plate e p →
    BankFits (fun z => (v.inflate z).G d) (v.divG d)
  arc {V : K → Boat} {plate e p pilot marks} {χ : K → Signal} {lam : K → Dose} :
    Boat.Move V →
    (∀ t ∈ delta, (V t).Divide ⟨pilot, marks, χ t⟩ plate e p) →
    (marks ≠ none → ∀ t ∈ delta, Price (c 134) ((V t).grid.q - (V 0).grid.q)) →
    Arc χ → Arc lam → (∀ t ∈ delta, lam t ∈ occPool) →
    Arc (fun t => (V t).divG ⟨pilot, marks, χ t⟩ (lam t))
  joint {X R : Type} [Reps X R] {V : X → Boat} {U : Set X} {pilot marks}
      {χ : X → Signal} {lam : X → Dose} :
    Boat.Joint V U →
    (∀ t ∈ U, ∃ plate e p, (V t).Divide ⟨pilot, marks, χ t⟩ plate e p) →
    LiftsOn (fun t : X × K => χ t.1 t.2) {t | t.1 ∈ U} →
    LiftsOn (fun t : X × Site => lam t.1 t.2) {t | t.1 ∈ U} →
    (∀ t ∈ U, lam t ∈ occPool) →
    Bank.Joint (fun t => (V t).divG ⟨pilot, marks, χ t⟩ (lam t)) U
  lifts_signal {v : Boat} {d plate e p} : v.Divide d plate e p → Lifts d.χ

/-- Second part; for usage ask for `DivisionTheory`, not this class. -/
class DivisionProfile : Prop extends DivisionCore where
  -- Precision
  price {v : Boat} {d plate e p lam} : v.Divide d plate e p → lam ∈ occPool →
    Price (-(c 124 : ℝ) - 2 * (c 40 : ℝ)) (v.divG d lam)
  price_sub_natural {v : Boat} {d plate e p lam} : v.Divide d plate e p → lam ∈ occPool →
    Price (life - (c 124 : ℝ) * lumen - 2 * (c 40 : ℝ))
      (v.divG d lam - v.divG .natural lam)
  price_sub_pair {v : Boat} {q q' plate e p lam} :
    v.Divide (.plain q) plate e p → v.Divide (.plain q') plate e p → lam ∈ occPool →
    Price (2 * life - (c 124 : ℝ) * lumen - 2 * (c 40 : ℝ))
      ((v.divG (.plain q) lam - v.divG .natural lam) -
        (q.mass / q'.mass) • (v.divG (.plain q') lam - v.divG .natural lam))
  divG_plain {v : Boat} {d plate e p q lam} :
    v.Divide d plate e p → d.pilot = some q → d.χ = 0 → lam ∈ occPool →
    v.divG d lam = v.divG (.plain q) lam

  -- Width control
  divG_site_zero {v : Boat} {d plate e p lam} {i} :
    v.Divide d plate e p → lam ∈ occPool → v.x i = 0 → v.divG d lam i = 0
  fits_divG {v : Boat} {d plate e p lam} :
    v.Divide d plate e p → lam ∈ occPool → plate.Stays p lam →
    Bank.Fits plate e p (v.divG d lam)

/-- Interface of divided gradient theorem. Typically via dot
notation rather than raw projections. The precision losses here
are chosen to work for comparisons of *any* satellite degrees
which occur. -/
class DivisionTheory : Prop extends DivisionProfile where
  -- Ward and Green
  covers {v : Boat} {d plate e p lam} :
    v.Divide d plate e p → lam ∈ occPool →
    Bank.Covers v.grid v.speed.Ω lam (v.divG d lam) v.x
  green {v : Boat} {X Y : K → Bank} {d plate e p lam} :
    Arc X → Arc Y → X 0 = Y 0 →
    (∀ t ∈ delta, {v with x := X t}.Divide d plate e p) →
    (∀ t ∈ delta, {v with x := Y t}.Divide d plate e p) →
    lam ∈ occPool →
    Bank.costPair lam (difZ (fun t => {v with x := X t}.divG d lam) 0 1) (difZ Y 0 1) =
    Bank.costPair lam (difZ (fun t => {v with x := Y t}.divG d lam) 0 1) (difZ X 0 1)

  -- Symmetries, including across occupancy or aperture changes
  divG_phase {v : Boat} {d plate plate' e p p' φ lam} :
    v.Divide d plate e p → (v.phase φ).Divide d plate' e p' →
    lam ∈ occPool →
    (v.phase φ).divG d lam = Bank.phase φ (v.divG d lam)
  divG_rotate {v : Boat} {d plate e p lam} :
    v.Divide d plate e p → v.Axial →
    (∀ θ, ∃ plate' p', (v.rotate θ).Divide d plate' e p') →
    lam ∈ occPool → ∀ θ,
    (v.rotate θ).divG d lam = Bank.rotate θ (v.divG d lam)
  divG_reindex {v w : Boat} {d plate plate' e p p' σ lam} :
    v.Divide d plate e p → w.Divide d plate' e p' → Boat.Reindex σ v w →
    lam ∈ occPool → ∀ i,
    w.divG d (lam ∘ σ) i = v.divG d lam (σ i)
  divG_ghost {v w : Boat} {d plate plate' e p p' lam lam'} :
    v.Divide d plate e p → w.Divide d plate' e p' → Boat.Flux v w →
    lam ∈ occPool → lam' ∈ occPool → (∀ i, v.x i ≠ 0 → lam' i = lam i) →
    w.divG d lam' = v.divG d lam

end Degree

namespace Boat
open Degree

alias Divide.bankFits := DivisionCore.bankFits
alias Divide.lifts_signal := DivisionCore.lifts_signal
alias Move.divG_ctrl := DivisionCore.arc
alias Joint.divG_ctrl := DivisionCore.joint

alias Divide.price := DivisionProfile.price
alias Divide.price_sub_natural := DivisionProfile.price_sub_natural
alias Divide.price_sub_pair := DivisionProfile.price_sub_pair
alias Divide.divG_plain := DivisionProfile.divG_plain
alias Divide.divG_site_zero := DivisionProfile.divG_site_zero
alias Divide.fits_divG := DivisionProfile.fits_divG

alias green_divG := DivisionTheory.green
alias Divide.covers := DivisionTheory.covers
alias Divide.divG_phase := DivisionTheory.divG_phase
alias Divide.divG_rotate := DivisionTheory.divG_rotate
alias Divide.divG_reindex := DivisionTheory.divG_reindex
alias Divide.divG_ghost := DivisionTheory.divG_ghost

/-! ## Basic usage -/

section
variable [DivisionCore]

theorem Divide.hol {v : Boat} {d plate e p} (h : v.Divide d plate e p) :
    Hol (v.divG d) occPool :=
  h.bankFits.hol

theorem Divide.inflate {v : Boat} {d plate e p z} (h : v.Divide d plate e p) (hz : z ∈ ampPool) :
    (v.inflate z).G d = Bank.inflate z (v.divG d (z^2)) :=
  h.bankFits.inflate z hz

theorem Move.divG {V : K → Boat} (h : Move V) {d plate e p} {lam : K → Dose}
    (hv : ∀ t ∈ delta, (V t).Divide d plate e p)
    (hq : d.marks ≠ none → ∀ t ∈ delta, Price (c 134) ((V t).grid.q - (V 0).grid.q))
    (ha : Arc lam) (hl : ∀ t ∈ delta, lam t ∈ occPool) :
    Arc (fun t => (V t).divG d (lam t)) :=
  h.divG_ctrl (pilot := d.pilot) hv hq (.const d.χ) ha hl

theorem Joint.divG {X R : Type} [Reps X R] {V : X → Boat} {U : Set X} (h : Joint V U)
    {d} {lam : X → Dose} (hv : ∀ t ∈ U, ∃ plate e p, (V t).Divide d plate e p)
    (ha : LiftsOn (fun t : X × Site => lam t.1 t.2) {t | t.1 ∈ U})
    (hl : ∀ t ∈ U, lam t ∈ occPool) :
    Bank.Joint (fun t => (V t).divG d (lam t)) U := by
  refine h.divG_ctrl (pilot := d.pilot) (marks := d.marks) (χ := fun _ => d.χ) hv ?_ ha hl
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨x, hx⟩
  · exact (LiftsOn.const (d.χ 0)).congr (fun _ h => False.elim h)
  · obtain ⟨_,_,_,h⟩ := hv x hx
    exact h.lifts_signal.comp (.snd .id) (fun _ _ => Set.mem_univ _)

end

variable [DivisionProfile]

namespace Divide

variable {v : Boat} {d plate e p lam} (h : v.Divide d plate e p) (hl : lam ∈ occPool)
include h hl

theorem absent_divG (i : Site) (hi : v.grid.u i = 0) : v.divG d lam i = 0 :=
  h.divG_site_zero hl (h.absent i hi)

theorem match_divG : Bank.MatchGrid v.grid plate e 1.1 (v.divG d lam) where
  tier := h.matchGrid.tier
  valid := h.valid
  absent := h.absent_divG hl
  tight := ((h.mono h.tier.2 le_rfl).fits_divG hl (h.stays_full lam)).tight h.full

theorem plain_divG [FitTheory] : Bank.Plain (v.divG d lam) :=
  (h.match_divG hl).plain

theorem match_divG_primary : Sheaf.Tight (plate 0) e 1.1 (v.divG d lam 0) := by
  simpa using (h.match_divG hl).tight.site 0

theorem divG_primary_eq [FitTheory] {z} (hz : z ∈ ampPool) (he : z^2 = lam) :
    v.divG d lam 0 = (v.inflate z).G d 0 := by
  rw [h.inflate hz, he, Bank.inflate_apply]
  exact ((h.match_divG_primary hl).fits.inflate_inactive h.nosat _).symm

end Divide

end Boat
end

/-! ## Reinflation for occupancy changes -/

namespace Degree.Member

theorem comp {a} {z : Dose} {σ : Site → Site} (hz : Member a z) (hσ : Lifts σ) :
    z ∘ σ ∈ Pool a := by
  obtain ⟨_, hb, hp⟩ := hz.high
  exact ⟨hz.lifts.comp hσ (fun _ _ => Set.mem_univ _), _, hb, fun i => hp (σ i)⟩

end Degree.Member

namespace Boat

theorem phase_inflate [FitTheory] (φ : Phase) (v : Boat) (z : Dose) :
    (v.inflate z).phase φ = (v.phase φ).inflate z := by
  simp only [inflate, phase, ← Bank.act_one, Bank.act_inflate]

theorem rotate_inflate (θ : K) (v : Boat) (z : Dose) :
    (v.inflate z).rotate θ = (v.rotate θ).inflate z := by
  simp only [inflate, rotate, Bank.rotate, Bank.act_inflate]

variable {v w : Boat} {σ : Site ≃ Site} {z z' : Dose}

theorem Axial.inflate (h : v.Axial) (z : Dose) : (v.inflate z).Axial := h

theorem Reindex.inflate (h : Reindex σ v w) (z : Dose) :
    Reindex σ (v.inflate z) (w.inflate (z ∘ σ)) :=
  { h with x := fun i => congrArg (Sheaf.inflate (z (σ i))) (h.x i) }

theorem Flux.inflate (h : Flux v w) (hz : ∀ i, v.x i ≠ 0 → z' i = z i) :
    Flux (v.inflate z) (w.inflate z') :=
  { h with
    x := funext fun i => by
      dsimp only [Boat.inflate]; rw [Bank.inflate_apply, Bank.inflate_apply, h.x]
      by_cases hx : v.x i = 0
      · rw [hx, Sheaf.inflate_zero, Sheaf.inflate_zero]
      rw [hz i hx] }

end Boat

namespace Degree

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : Dose → A} {a : ℝ}

/-- Continue from strictly positive *pairs* under a partial agreement
constraint. -/
theorem agree_of_sq (hf : Hol f (Pool (2*a))) (hg : Hol g (Pool (2*a)))
    {P : Site → Prop}
    (h : ∀ z ∈ Pool a, ∀ z' ∈ Pool a,
      (∀ i, 0 < z i) → (∀ i, 0 < z' i) → (∀ i, P i → z i = z' i) → f (z^2) = g (z'^2))
    {x y} (hx : x ∈ Pool (2*a)) (hy : y ∈ Pool (2*a))
    (he : ∀ i, P i → x i = y i) : f x = g y := by
  obtain ⟨s, hs, _, hd⟩ := exists_gap hx.high zero_lt_one
  obtain ⟨r, hr, hrs, hd'⟩ := exists_gap hy.high hs
  have hd := hd.mono (add_le_add_left hrs.le _)
  rw [← fill_zero (2*a) x, ← fill_zero (2*a) y]
  apply eq_at_zero_of_pos (hf.arc (arc_fill _ _) (fun _ => fill_mem hx))
    (hg.arc (arc_fill _ _) (fun _ => fill_mem hy)) hr
  intro t ht ht'
  have htx := fill_mem hx (ht.price.high hr)
  have hty := fill_mem hy (ht.price.high hr)
  have hpx := fun i => (fill_pos hd ht ht' i).2
  have hpy := fun i => (fill_pos hd' ht ht' i).2
  rw [← sq_root (fun i => (hpx i).le), ← sq_root (fun i => (hpy i).le)]
  refine h _ htx.root _ hty.root (fun i => K.sqrt_pos.mpr (hpx i))
    (fun i => K.sqrt_pos.mpr (hpy i)) (fun i hi => ?_)
  rw [root, root, fill, fill, he i hi]

end Degree

/-! ## Sparse continuation -/

namespace Degree

section
variable [ArcTheory] {E : Type} [AddCommGroup E] [Module K E]
  [Prices E] [Arcs E] [Gauze E]

omit [Loom] in
theorem closed_zero_of_pos {P : E → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : K) x, P x → P (c • x))
    (hc : Pack.ClosedPack P)
    {f : K → E} (hf : Arc f) (hb : ∀ t ∈ delta, ∃ p, Price p (f t))
    {r} (hr : 0 < r) (h : ∀ t, ExactPrice r t → 0 < t → P (f t)) :
    P (f 0) := by
  apply hc
  intro p
  obtain ⟨_,t,c,ht,_,g⟩ := interp_pos (fun e : Eye E K => e.arc hf)
    (fun _ hd => let ⟨_,h⟩ := hb _ hd; ⟨_, fun e => e.price h⟩) hr p
  refine ⟨∑ j, c j • f (t j), Finset.sum_induction _ P ha hz
    (fun j _ => hs _ _ (h _ (ht j).1 (ht j).2)), Gauze.price ?_⟩
  intro e
  simpa only [e.sub, e.sum, e.smul] using g e

/-- Continue a closed subspace on compatible doses; one may also mark
finitely many compatible sites to require their amplitudes nonzero
in all the tests. -/
theorem closed_stays_of_sq {plate : Tray} {p} {P : E → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : K) x, P x → P (c • x))
    (hc : Pack.ClosedPack P)
    {f : Dose → E} (hf : Hol f occPool)
    (hb : ∀ x ∈ occPool, ∃ b, Price b (f x))
    (s : Finset Site) (hs' : ∀ i ∈ s, (plate i).Fits p)
    (h : ∀ z ∈ ampPool, plate.Stays p z → (∀ i ∈ s, z i ≠ 0) → P (f (z^2)))
    {x} (hx : x ∈ occPool) (hxp : plate.Stays p x) :
    P (f x) := by
  obtain ⟨r,g,hr,hg,e,hd,h0,hpos⟩ := sparse hx s
  rw [← e]
  apply closed_zero_of_pos hz ha hs hc (hf hg hd) (fun _ ht => hb _ (hd ht)) hr
  intro t ht ht'
  have hp := hpos t ht ht'
  have hnn : 0 ≤ g t := by
    intro i
    by_cases hi : x i ≠ 0 ∨ i ∈ s
    · exact (hp i hi).le
    · push Not at hi
      exact (h0 t i hi.1 hi.2).symm.le
  rw [← sq_root hnn]
  have stay : plate.Stays p (g t) := by
    intro i hi
    by_cases hm : i ∈ s
    · exact hs' i hm
    · exact hxp i (fun e => hi (h0 t i e hm))
  exact h _ (hd (ht.price.high hr)).root stay.root
    (fun i hi => (K.sqrt_pos.mpr (hp i (.inr hi))).ne')

end
end Degree

/-! ## Differentiated division

In particular this enables interpolation even for derivatives of
the divided gradient.
-/

namespace Degree

namespace BankFits
variable {F G f g : Dose → Bank}

theorem add (hf : BankFits F f) (hg : BankFits G g) :
    BankFits (fun z => F z + G z) (fun lam => f lam + g lam) :=
  ⟨hf.hol.gadd hg.hol, fun z hz => by rw [hf.inflate z hz, hg.inflate z hz, Bank.inflate_add]⟩

theorem sub (hf : BankFits F f) (hg : BankFits G g) :
    BankFits (fun z => F z - G z) (fun lam => f lam - g lam) :=
  ⟨hf.hol.gsub hg.hol, fun z hz => by rw [hf.inflate z hz, hg.inflate z hz, Bank.inflate_sub]⟩

theorem smul (hf : BankFits F f) (a : K) :
    BankFits (fun z => a • F z) (fun lam => a • f lam) :=
  ⟨Hol.gsmul (.const _) hf.hol, fun z hz => by rw [hf.inflate z hz, Bank.inflate_smul]⟩

end BankFits

/-- Arc of divided packets, with specified reinflations. -/
structure Stream (F f : K → Dose → Bank) : Prop where
  fits (t) : t ∈ delta → BankFits (F t) (f t)
  arc (lam) : lam ∈ occPool → Arc (fun t => f t lam)
  plain (lam) : lam ∈ occPool → ∀ t ∈ delta, Bank.Plain (f t lam)

namespace Stream

variable {F f : K → Dose → Bank} (h : Stream F f)
include h

theorem raw {z} (hz : z ∈ ampPool) : Arc (fun t => F t z) :=
  (Bank.arc_inflate (.const z) (h.arc _ hz.sq)).congr fun _ ht => ((h.fits _ ht).inflate _ hz).symm

variable [ArcTheory] [FitTheory]

theorem dif :
    Stream
      (fun t z => difZ (fun s => F s z) t 1)
      (fun t lam => difZ (fun s => f s lam) t 1) where
  fits t ht := {
    inflate := by
      intro z hz
      let e := Bank.eyeInflate (hz.price.mono (Nat.cast_nonneg _))
      change _ = e _
      rw [Bank.solid_plain.eye_dif (h.arc _ hz.sq) (h.plain _ hz.sq) ht e]
      exact difZ_congr ((mem_nhdsZ.mpr (WideZ.delta.near ht)).mono (fun _ hs =>
        (h.fits _ hs).inflate _ hz)) _
    hol := by
      intro lam ha hd
      refine Gauze.arc fun e => arc_of_hasDifZ (x := fun _ => t) (v := fun _ => (1:K))
        (f := fun u s => e (f s (lam u)))
        (fun u hu => e.hasDifZ (Bank.solid_plain.hasDifZ
          (h.arc _ (hd hu)) (h.plain _ (hd hu)) ht)) ?_
      refine (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)).mono fun s hs => ?_
      have hs' : t + s • (1 : K) ∈ delta := by
        rw [smul_eq_mul, mul_one]
        exact (mem_delta.mp ht).add hs
      exact e.arc ((h.fits _ hs').hol ha hd)
  }
  arc _ hl := Bank.solid_plain.arc_dif (h.arc _ hl) (h.plain _ hl)
  plain _ hl _ ht := Bank.solid_plain.dif (h.arc _ hl) (h.plain _ hl) ht

theorem dif_fits {t} (ht : t ∈ delta) :
    BankFits (fun z => difZ (fun s => F s z) t 1) (fun lam => difZ (fun s => f s lam) t 1) :=
  h.dif.fits _ ht

theorem dif_inflate {t z} (ht : t ∈ delta) (hz : z ∈ ampPool) :
    difZ (fun s => F s z) t 1 = Bank.inflate z (difZ (fun s => f s (z^2)) t 1) :=
  (h.dif_fits ht).inflate _ hz

theorem iter (n : ℕ) :
    Stream
      (fun t z => iterZ n (fun s => F s z) t (fun _ => 1))
      (fun t lam => iterZ n (fun s => f s lam) t (fun _ => 1)) := by
  induction n with
  | zero => simpa only [iterZ_zero]
  | succ _ ih => simp only [iterZ_succ]; exact ih.dif

theorem coeff (n : ℕ) :
    BankFits (fun z => coeffZ (fun s => F s z) n) (fun lam => coeffZ (fun s => f s lam) n) :=
  ((h.iter n).fits 0 zero_mem_delta).smul _

end Stream
end Degree

variable [OptNorm] [SecNorm] [Tidy] [Portal] [FitTheory] [Degree.DivisionProfile]

namespace Boat.Move
variable {V : K → Boat} (h : Move V)
include h

theorem stream_ctrl {plate e p pilot marks} {χ : K → Signal}
    (hv : ∀ t ∈ delta, (V t).Divide ⟨pilot, marks, χ t⟩ plate e p)
    (hq : marks ≠ none → ∀ t ∈ delta, Price (c 134) ((V t).grid.q - (V 0).grid.q))
    (hχ : Arc χ) :
    Degree.Stream
      (fun t z => ((V t).inflate z).G ⟨pilot, marks, χ t⟩)
      (fun t lam => (V t).divG ⟨pilot, marks, χ t⟩ lam) where
  fits _ ht := (hv _ ht).bankFits
  arc lam hl := h.divG_ctrl hv hq hχ (.const lam) (fun _ _ => hl)
  plain _ hl _ ht := (hv _ ht).plain_divG hl

theorem stream {d plate e p}
    (hv : ∀ t ∈ delta, (V t).Divide d plate e p)
    (hq : d.marks ≠ none → ∀ t ∈ delta, Price (c 134) ((V t).grid.q - (V 0).grid.q)) :
    Degree.Stream (fun t z => ((V t).inflate z).G d) (fun t lam => (V t).divG d lam) :=
  h.stream_ctrl (pilot := d.pilot) hv hq (.const d.χ)

end Boat.Move

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
