module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.AttachChosen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI

/-!
# To a reference deck

Given the future chamber with its quiet completion, and the choice
of outgoing cut and side trim, supply the temporal middle and final
far reference.

`DeckGood` contains the main metric propagation requirements.
`Adapter.Report` exposes all intermediate markings. The resulting
identifications between charts are useful both for checking
communication in the crease and for recognizing the exact quiet
leg in an unperturbed solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

structure DeckGood (k : ℕ) (B : Middle.Base) (m : ℝ) (e : Data) : Prop where
  geom : B.Ok 1 (k + 5000)
  static : B.StaticTail m
  far : B.Accepts (k + 1000 + 100) (k + 1000)
  data : EqOn (Coord.sliceData B.gm 0) e (B.region B.hi)
  chosen : @Middle.Model.Chosen ⟨B⟩

namespace Host
namespace Kite

/-- Unfolded bottom. -/
def b (v : Kite) (y : V 3) : ℝ :=
  if v.R ≤ rad y then Static.B v.m v.R y - Static.F v.m y else v.L.b y

/-- Unfolded mark. -/
def post (v : Kite) (z : V 3) := tx (v.b (v.x z)) (v.x z)

end Kite

namespace Adapter
open Boot Optics

section
variable (v : Kite) (G : Graft)

/-- Pocket unfolded. -/
def belt : Set (V 4) := G.pocket v ∪ wedge v.m v.R

/-- Choice of middle band, given optical gauge, gate height and
label on the belt. -/
def bin (d : Chart) (T : ℝ) (l : V 4 → ℝ) : Band where
  K := {p | p ∈ belt v G ∧ T ≤ d.Y p}
  g := v.c.physical
  b := v.b
  x := v.x
  Y := d.Y
  G := T
  Δ := d.Δ
  h := d.href
  m := v.m
  R := v.R
  closed := G.closed
  l := l
  low := G.low
  lo := G.lo
  last := G.last
  hi := G.hi
  P := G.P

/-- At any sufficiently small gate, before imposing the propagation conditions. -/
structure CutReport (k : ℕ) (d : Chart) (T : ℝ) (l : V 4 → ℝ) (ε : ℝ) (w : Web) : Prop where
  kite : v.Ok (k + 50)
  graft : G.Ok v (k + 50)
  optics : d.Ok v (k + 20)
  small : T < d.G₀
  band : (bin v G d T l).Ok (k + 10)
  pocket {p} : p ∈ G.pocket v → l p = max G.low (G.l p)
  low {p} : p ∈ wedge v.m v.R → l p = G.low
  shelf {z} : v.R ≤ rad (v.x z) → v.post z ∈ wedge v.m v.R
  base {z} : v.post z ∈ (bin v G d T l).K ↔
    v.mark z ∈ G.pocket v ∨ v.R ≤ rad (v.x z)
  boot : (bin v G d T l).Result k ε w
  data : EqOn (Coord.sliceData w.B.gm 0) (v.e.pullback v.x) (w.B.region w.B.hi)
  room : w.B.hi ≤ v.a / 2

structure Report (k : ℕ) (d : Chart) (T : ℝ) (l : V 4 → ℝ) (ε : ℝ) (w : Web) : Prop
    extends CutReport v G (k + 5000) d T l ε w where
  deck : DeckGood k w.B v.m (v.e.pullback v.x)

end

class CutAPI : Prop where
  run {k : ℕ} (hk : 10 ≤ k) {v : Kite} (hv : v.Ok (k + 50)) {G : Graft}
      (hg : G.Ok v (k + 50)) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Chart, d.Ok v (k + 20) ∧
      ∀ᶠ T in 𝓝[>] (0 : ℝ), ∃ l w, CutReport v G k d T l ε w

class API : Prop where
  run {k : ℕ} {v : Kite} (hv : v.Ok (k + 13000)) {G : Graft}
      (hg : G.Ok v (k + 13000)) {ε : ℝ} (he : 0 < ε) :
    ∃ d T l w, Report v G k d T l ε w

end Adapter

/-! Consequences of the various labels agreeing on their collars. -/

lemma Kite.post_inner {v : Kite} {z} (hz : rad (v.x z) < v.R) :
    v.post z = v.mark z := by
  rw [post, b, ite_eq_right hz.not_ge]; rfl

lemma Kite.post_outer {v : Kite} {z} (hz : v.R ≤ rad (v.x z)) :
    v.post z = tx (Static.B v.m v.R (v.x z) - Static.F v.m (v.x z)) (v.x z) := by
  rw [post, b, ite_eq_left hz]

namespace Adapter.CutReport
open Boot Optics

variable {v : Kite} {G : Graft} {k : ℕ} {d : Chart} {T : ℝ} {l : V 4 → ℝ}
  {ε : ℝ} {w : Web} (r : CutReport v G k d T l ε w) {p : V 4} {z : V 3}
include r

local notation "D" => bin v G d T l

lemma hi : G.last < w.B.hi :=
  r.boot.hi ▸ left_lt_add_div_two.mpr r.band.gap

lemma exposed (hz : w.B.A z ≤ w.B.hi) :
    v.mark z ∈ G.pocket v ∨ v.R ≤ rad (v.x z) :=
  r.base.mp (r.boot.bottom.mp hz).1

lemma bottom_label (hz : w.B.A z ≤ w.B.hi) :
    (D).matchLabel (w.B.A z) (w.L (v.post z)) := by
  have h := (r.boot.trail (p := tx 0 z)
    ⟨⟨le_rfl, zero_le_one⟩, by simpa using hz⟩).label
  rw [r.boot.mark hz, sp_tx] at h
  exact h

lemma bottom_le {s : ℝ} (hs : s ∈ Icc G.lo w.B.hi)
    (hz : v.post z ∈ (D).K) (hl : l (v.post z) ≤ s) :
    w.B.A z ≤ s := by
  have h := (r.boot.tilt.small hz).2.trans hl
  exact ((r.bottom_label (r.boot.bottom.mpr ⟨hz, h.trans hs.2⟩)).le_iff hs.1).mpr h

lemma bottom_shelf (hz : v.R ≤ rad (v.x z)) : w.B.A z < G.lo := by
  have hb := r.base.mpr (.inr hz)
  have hl := (r.low (r.shelf hz)).trans_lt r.band.low_lo
  have he := r.bottom_le ⟨le_rfl, (r.band.lo_last.trans r.hi).le⟩ hb hl.le
  refine he.lt_of_ne (fun hz' => ?_)
  have h := r.bottom_label (hz'.le.trans (r.band.lo_last.trans r.hi).le)
  rw [hz'] at h
  exact ((r.boot.tilt.small hb).2.trans_lt hl).ne (h.eq_left le_rfl).symm

lemma chamber (h : p ∈ G.pocket v) (hu : p ∈ v.L.U) :
    p ∈ (D).K ∧ p ∉ (D).gate := by
  have hh := (r.small.trans r.optics.small.2).trans_eq
    (r.optics.chamber hu).self_of_nhds.symm
  exact ⟨⟨.inl h, hh.le⟩, fun hp => hh.ne hp.2.symm⟩

/-- High marks in the pocket really are inner marks. -/
lemma inner (hp : v.mark z ∈ G.pocket v) (hl : G.low ≤ G.l (v.mark z)) :
    rad (v.x z) < v.R := by
  by_contra! ho
  rcases hp.1 with hq|hq
  · have eq : v.mark z = tx 0 (v.x z) := by
      rw [Kite.mark, Layer.base,
        (r.kite.fine.outside (r.kite.fine.small.le.trans ho)).self_of_nhds.1]
    rw [eq] at hl hq
    exact (r.graft.shelf hq ho).not_ge hl
  have he := hq.1.1
  rw [Kite.mark, Layer.sp_base] at he
  exact r.kite.fine.small.not_ge (ho.trans he)

lemma bottom_zero (hc : G.closed = true) :
    w.B.A z = 0 ↔ v.mark z ∈ G.pocket v ∧ G.l (v.mark z) = 0 := by
  have h0 : G.lo < 0 := r.graft.neg hc
  have h0' : G.low < 0 := r.band.low_lo.trans h0
  have ha := (r.graft.order.2.2.2.1.trans r.hi).le
  constructor
  · intro hz
    have hi : rad (v.x z) < v.R := lt_of_not_ge fun ho =>
      (r.bottom_shelf ho).not_ge (h0.le.trans hz.ge)
    have he := hz.le.trans ha
    have hp := (r.exposed he).resolve_right hi.not_ge
    have hb := (r.boot.bottom.mp he).1
    have h : l (v.post z) = 0 := (r.boot.tilt.zero hb).mp
      (((r.bottom_label he).eq_iff h0.le).mp hz)
    rw [Kite.post_inner hi, r.pocket hp] at h
    exact ⟨hp, by rcases max_choice G.low (G.l (v.mark z)) with e|e
                  · exact (h0'.ne (e.symm.trans h)).elim
                  · exact e.symm.trans h⟩
  · rintro ⟨hp, hz⟩
    have hi := r.inner hp (h0'.le.trans hz.ge)
    have hb := r.base.mpr (.inl hp)
    have h : l (v.post z) = 0 := by
      rw [Kite.post_inner hi, r.pocket hp, hz, max_eq_right h0'.le]
    have he := (r.boot.tilt.zero hb).mpr h
    exact ((r.bottom_label (r.boot.bottom.mpr ⟨hb, he.le.trans ha⟩)).eq_iff h0.le).mpr he

lemma bottom_fixed (hp : v.mark z ∈ G.pocket v)
    (hl : G.l (v.mark z) ∈ Icc G.lo w.B.hi) (hm : G.P (v.mark z) = 0) :
    w.B.A z = G.l (v.mark z) := by
  have h : G.low ≤ G.l (v.mark z) := r.band.low_lo.le.trans hl.1
  have hi := Kite.post_inner (r.inner hp h)
  have hb := r.base.mpr (.inl hp)
  rw [← hi] at hm
  have h' : w.L (v.post z) = G.l (v.mark z) :=
    (r.boot.tilt.fixed hb hm).trans (by change l _ = _; rw [hi, r.pocket hp, max_eq_right h])
  exact ((r.bottom_label (r.boot.bottom.mpr ⟨hb, h'.le.trans hl.2⟩)).eq_iff hl.1).mpr h'

lemma image {s : ℝ} (hs : s ∈ Icc G.lo w.B.hi) :
    w.trail '' {p | p 0 ∈ Icc 0 1 ∧ w.B.A (sp p) ≤ s} =
      {q | q ∈ (D).K ∧ w.L q ≤ s} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hz⟩, rfl⟩
    have he : p ∈ w.slab := ⟨hp, hz.trans hs.2⟩
    have hi := mem_image_of_mem w.trail he
    rw [r.boot.image] at hi
    exact ⟨hi.1, ((r.boot.trail he).label.le_iff hs.1).mp hz⟩
  · rintro ⟨hq, hz⟩
    have hi : q ∈ w.trail '' w.slab := by
      rw [r.boot.image]; exact ⟨hq, hz.trans hs.2⟩
    obtain ⟨p, hp, rfl⟩ := hi
    exact ⟨p, ⟨hp.1, ((r.boot.trail hp).label.le_iff hs.1).mpr hz⟩, rfl⟩

lemma gate (hz : w.B.A z ≤ w.B.hi) :
    w.trail (tx 1 z) ∈ (D).gate :=
  (r.boot.trail (p := tx 1 z)
    ⟨⟨zero_le_one, le_rfl⟩, by simpa using hz⟩).top.mp rfl

lemma far_mark (hz : w.B.A z ≤ w.B.hi) :
    d.Δ (w.trail (tx 1 z)) = tx T (w.B.Z z) :=
  (r.boot.bridge hz).2.gate.self_of_nhds

lemma label_far (hz : w.B.A z ≤ w.B.hi) :
    (D).matchLabel (l (w.trail (tx 1 z))) (Middle.L (w.B.Z z)) := by
  have h : (D).matchLabel (l (w.trail (tx 1 z))) (Far.t (d.Δ (w.trail (tx 1 z)))) :=
    (r.band.bridge (r.gate hz)).label
  rwa [r.far_mark hz, Middle.t_eq_L, sp_tx] at h

lemma bottom_symm (hp : v.post z ∈ (D).K) (hl : w.L (v.post z) ≤ w.B.hi) :
    w.trail.symm (v.post z) = tx 0 z := by
  have he := r.boot.bottom.mpr ⟨hp, hl⟩
  rw [show v.post z = _ from (r.boot.mark he).symm]
  exact w.trail.left_inv (r.boot.trail
    ⟨⟨le_rfl, zero_le_one⟩, by simpa using he⟩).source

end Adapter.CutReport

/-! Order lowering -/

variable {k k' : ℕ} {v : Kite}

lemma Shelf.of_le {m R c} (h : Shelf k m R c) (h' : k' ≤ k) : Shelf k' m R c :=
  { h with vacuum := fun hp => (h.vacuum hp).mono fun _ hv => hv.of_le (by exact_mod_cast h') }

lemma Kite.Start.of_le (h : v.Start k) (h' : k' ≤ k) : v.Start k' := { h with
  fine := h.fine.of_le h'
  future := h.future.of_le (by exact_mod_cast h') }

lemma Kite.Ok.of_le (h : v.Ok k) (h' : k' ≤ k) : v.Ok k' := { h with
  toStart := h.toStart.of_le h'
  shelf := h.shelf.of_le h'
  vacuum := fun hp => (h.vacuum hp).mono fun _ hv => hv.of_le (by exact_mod_cast h') }

lemma Graft.Ok.of_le {G : Graft} (h : G.Ok v k) (h' : k' ≤ k) : G.Ok v k' := { h with
  cd := fun hp hl => (h.cd hp hl).of_le (by exact_mod_cast h')
  mask := fun hp hl => ⟨(h.mask hp hl).1.of_le (by exact_mod_cast h'), (h.mask hp hl).2⟩ }

end Host

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
