module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunScan -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.RunLink
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Installed marker geometry in each bin

Over the whole step slab the deck gives a section, and at every marker
position we have room and temporal margins. We provide the marker/ray
correspondence with this section, in the common frequency normalization
given by the reference frequency `b.M`.
This module exposes a small API, keeping the much more detailed
geometry of `Scan` behind the firewall. (A few lemmas are aliases
of `_run` versions used already there.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid

set_option autoImplicit false

public section
noncomputable section

open Ep (K)
open Seam
open Scan -- internal

variable [Epoch] {R : Region}

open scoped Dominance EvRW

variable {c : Clock} {m : ℝ} {b : ℋ (Bin R)}
variable (h : Valid c m b)
include h

theorem M_pos : Ev (0 < b.M) := /-impl-/
  h.setup.mono fun g => neg_pos.mpr (g.mark _ g.rep).neg

theorem rich : Rich c.S K R.soft (b.slab c.d) := /-impl-/
  h.eye.cylinder.rich

theorem section_ok : Section c.S (b.slab c.d) b.deck.host := /-impl-/
  h.eye.sec

theorem times : Ev (Set.Icc (b.s - c.d) (b.t + c.d) ⊆ (b.slab c.d).I) := /-impl-/ by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  apply h.eye.cylinder.within (show (6 : ℝ) < 10 by norm_num)
  evt [ht, h.sep, h.home] with ht d a
  rw [abs_le] at a ⊢
  constructor <;> linarith only [ht.1, ht.2, d.2, a]

theorem left : Ev (b.s ∈ (b.slab c.d).I) := /-impl-/
  h.left_run

theorem right : Ev (b.t ∈ (b.slab c.d).I) := /-impl-/
  h.right_run

theorem safe : Ev (∀ p ∈ (b.slab c.d).zone, R.safeAt (0.8*c.δ) p) := /-impl-/
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun p =>
    h.clock.shift h.eye.safe (by norm_num) (h.eye.cylinder.zone p) (by norm_num)

theorem cube : Ev (∀ p ∈ (b.slab c.d).zone, ‖X.tail p‖ ≤ 3) := /-impl-/
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun p =>
    (h.eye.cylinder.weather p).center

variable {i j : ℋ R.Tile} {x : ℋ (X 4)}

theorem optical (hx : Inner b x) : Optical (b.slab c.d) b.deck.host x := /-impl-/
  h.optical_run hx

theorem room (hx : Inner b x) : Room K (b.slab c.d) (b.deck.host.y x 0) := /-impl-/
  h.eye.room ((Around.between h.sep (h.window hx)).both h.home)

theorem tight (hx : Inner b x) : c.D.Bd (-0.8) x := /-impl-/
  h.tight_run hx

theorem gap (hx : Inner b x) :
    Ev (b.deck.host.y x 0 ∈ Set.Icc (b.s + c.d^10 / 2) (b.t - c.d^5 / 2)) := /-impl-/ by
  simpa only [Buffered, one_div, ← div_eq_inv_mul] using h.buffer hx

/-! ## Marker/ray correspondence -/

-- begin internal

private theorem link {p : ℋ Spot} {s : ℋ ℝ} (hp : Arm c b (pose s i) p) :
    Link c b s i p.x (b.M⁻¹ • p.ξ) :=
  ⟨hp.follows.landing h.eye.sec h.clock.sk_le (h.clock.dk.dom hp.sharp)
    (h.M_pos.mono inv_pos.mpr) (by
      simpa only [div_eq_inv_mul] using h.clock.dk.mag hp.ratio), hp.inner⟩

-- end internal

theorem input (hi : Ev (i ∈ b.tiles)) :
    Link c b b.s i (b.spot i).x (b.M⁻¹ • (b.spot i).ξ) := /-impl-/
  h.link (h.here hi)

theorem output (hi : Ev (i ∈ b.tiles)) {q : ℋ Spot} {spill : ℋ Bool}
    (hq : Ev (b.Exit c.S spill i j q)) :
    Link c b b.t j q.x (b.M⁻¹ • q.ξ) := /-impl-/
  h.link (h.there hi hq)

variable {s t u : ℋ ℝ} {ξ : ℋ (X 3)}

theorem of_marks {p : ℋ Spot} (hx : Inner b p.x)
    (hs : Ev (s ∈ (b.slab c.d).I)) (hp : Ev (p.Marks b.deck.host u s i))
    (bd : K.Bd m p.ξ) (lo : K.Lo m p.τ) :
    Link c b s i p.x (b.M⁻¹ • p.ξ) := /-impl-/ by
  refine ⟨(h.mark hx hs hp).landing h.eye.sec h.clock.sk_le ?_
    (h.M_pos.mono inv_pos.mpr) ?_, hx⟩
  · unfold Sharp; dominance only [bd, lo]
  · dominance only [bd, lo, h.freq, tau_dom K p]

-- begin internal

private theorem read (hl : Link c b s i x ξ) :
    let p : ℋ Spot := ⟨x, b.M • ξ⟩
    Match (b.slab c.d) b.deck.host (pose s i) p ∧ Sharp K p := by
  intro p
  refine Match.of_landing h.eye.sec h.clock.sk_le (h.M_pos.mono inv_pos.mpr) ?_
  have eq : Ev (b.M⁻¹ • p.ξ = ξ) := h.M_pos.mono fun g => inv_smul_smul₀ g.ne' _
  evrw [eq]
  exact hl.landing

-- end internal

theorem marks (hl : Link c b s i x ξ) (hu : Ev (x 0 = u)) :
    Ev (Spot.Marks b.deck.host u s i ⟨x, b.M • ξ⟩) := /-impl-/ by
  obtain ⟨g, _⟩ := h.read hl
  evt [hu, g.neg, g.trace] with hu n r
  exact ⟨hu, n, r⟩

theorem ray (hl : Link c b s i x ξ) (ht : Ev (t ∈ (b.slab c.d).I)) :
    c.D.Bd (-0.8) (endpt R.geo s (R.grid.phase i) t - b.home) := /-impl-/ by
  let p : ℋ Spot := ⟨x, b.M • ξ⟩
  have g : Match (b.slab c.d) b.deck.host (pose s i) p := (h.read hl).1
  have d := h.clock.sd.dom (h.eye.sec.y_lip g.optical.dom h.eye.optical_zero.dom)
  simp only [sub_zero] at d
  have a : c.D.Bd (-0.8) ((p.state b.deck.host).pt-b.home) := by
    simp only [Spot.state, Node.pt_mk]
    exact .of_dom (d.trans (h.tight hl.inner).norm.dom)
  have f := h.eye.cylinder.drift (g.state h.eye.sec) ht
  evrw [h.back g ht] at f
  exact (f.pt.mono (by norm_num)).run_chain a

theorem atom (hl : Link c b s i x ξ) {k : Shape} (f : ℋ (Fiber k)) :
    Ev (R.safeAt (0.8*c.δ) (Atom.mk s i f).pt) ∧ K.Mag m (Atom.mk s i f).M := /-impl-/ by
  have d := ((h.read hl).1.node h.eye.sec).core
  constructor
  · evt [h.safe, core_zone h.eye.sec.toShort d] with a z
    exact a _ z
  · have g := (dil_mag (x := pose s i) (h.M_pos.mono inv_pos.mpr)).mp hl.landing.input.mag
    change K.Mag m (pose s i).freq
    dominance only [g, h.freq]

theorem free_output (hfree : Ev b.free) (hi : Ev (i ∈ b.tiles))
    {q : ℋ Spot} {spill : ℋ Bool} (hq : Ev (b.Exit c.S spill i j q)) :
    Ev (∀ v ∈ Set.Icc b.s b.t,
      Away R.rulings (Ep.shutter ^ (0.22 : ℝ)) (endpt R.geo b.t (R.grid.phase j) v)) := /-impl-/ by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
  have d := h.free_aligned hfree hi hq (h.eye.during h.home (.between h.sep hv))
  have e : Ev (Away R.rulings (Ep.shutter ^ (0.2 : ℝ)) (flow R.geo v (pose b.s i)).pt) := by
    evt [h.setup, hfree, hi, hv] with g f i v
    exact g.clear f _ i _ v
  change Ev (Away _ _ (flow R.geo v (pose b.t j)).pt)
  refine shift_away e ?_
  dominance only [d.pt, slope_pos, slope_mag, shutter_good]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.Valid
