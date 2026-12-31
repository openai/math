module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Green
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Solve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcTighten
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Two-ray resolution of a tile

We use the same plane phase for the launch handoff wave and the returning
echo, with opposite carrier frequencies. To resolve a given tile as Cauchy
data we need the plane phase for the opposite tile too. The two displacements are
determined, to leading order, by a pointwise system with elliptic
determinant. Iterate this resolution on the velocity mismatch.
See `High.resolve` and the declarations leading up to it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Dominance Price Sat.Tactic
open Wave (slice)
open WKB Filter Topology Run
open Ep (K)

variable [Epoch] {R : Region} {k : Shape} (q : Desk R k)

/-- A high atom label on our seam; spatial radius `r` and log-frequency `m`. -/
structure High (a : ℋ (Atom R k)) (r m : ℝ) : Prop where
  seam : Ev (a.s = q.s)
  near : Ev (dist a.z.1 q.ox ≤ r*q.mark)
  radius : r ≤ 20
  high : m ∈ Set.Icc (R.base/2) (3*q.x)
  mag : K.Mag m a.M

section
variable [Cur]

-- Signs false = positive. d = adjoint/spatial sign. t = temporal sign.

def system (d : Bool) := if d then q.Q else q.P

def freq (a : Atom R k) (t : Bool) := if t then -a.M else a.M

def lot (a : Atom R k) (d t : Bool) : Lot :=
  { a.lot q.c.d with p := if d = t then a.p else -a.p }

/-- WKB wave ("pulse"). `d` says conjugate the seam carrier (adjoint);
`t` says negate the carrier frequency in spacetime. -/
def pulse (a : Atom R k) (d t : Bool) (v : k.Field) :=
  wave (q.lot a d t).φ (freq a t) v
end

variable {q} {a : ℋ (Atom R k)} {r m : ℝ}

theorem frame_high {s t : ℝ} (ha : Ev (a ∈ q.frame r s t))
    (hr : r ≤ 20) (hs : R.base/2 ≤ s) (ht : t ≤ 3*q.x) :
    ∃ m ∈ Set.Icc s t, q.High a r m := by
  have h := ha.mono fun h => q.frame_mem h
  simp only [Ev.and_iff] at h
  obtain ⟨seam, _, near, lo, up⟩ := h
  have hp : Ev (0 ≤ a.M) := Ev.all (len_nonneg _)
  have hl : K.Lo s a.M := by dominance only [lo]
  have hb : K.Bd t a.M := by dominance only [hp, up]
  obtain ⟨m, hm⟩ := hb.modt.mag hl.not_negl
  refine ⟨m, ⟨hl.le hm.bd, hm.lo.le hb⟩, seam, near, hr,
    ⟨hs.trans (hl.le hm.bd), (hm.lo.le hb).trans ht⟩, hm⟩

namespace High
open scoped VPrice
variable (h : q.High a r m)
include h

theorem gap : 2*R.mesh < m := by price only [h.high, q.cash]

theorem pos : Ev (0 < a.M) :=
  h.mag.lo.ne_zero.mono fun hn => lt_of_le_of_ne (len_nonneg _) hn.symm

theorem freq_mag (t : Bool) : K.Mag m (freq a t) := by
  cases t
  · exact h.mag
  · exact h.mag.neg

theorem site : Ev (dist a.pt q.y ≤ √q.c.d) := by
  evt [h.seam, h.near, q.room] with s n g
  rw [dist_comm, Atom.pt, dcons, dist_comm _ a.z.1]
  unfold ox at n
  exact max_le (by price! only [s, g]) (by price! only [n, g, h.radius])

theorem safe : Ev (R.safeAt (0.75*q.c.δ) a.pt) :=
  q.safe (by evt [h.site] with s; price!)

theorem good (d t : Bool) : Good q.c.S K (q.lot a d t) R.mesh := by
  have hs : Ev (R.safeAt (0.5*q.c.δ) a.pt) := by
    evt [h.safe, q.room] with s g
    exact fun _ hp => s (by price!)
  have hp := (q.good.lot hs h.pos).mono (τ := R.mesh) (by price only [q.cash])
  refine ⟨hp.toRich, hp.nonneg, hp.opened, hp.seam, ?_, hp.compact, hp.inside⟩
  by_cases b : d = t
  · simp only [lot, ite_eq_left b]; exact hp.mag
  · simp only [lot, ite_eq_right b]; exact hp.mag.neg

theorem contains (d t : Bool) : Ev (q.box.slab ⊆ (q.lot a d t).all) := by
  evt [h.seam, q.room] with s g
  intro p hp
  change p 0 ∈ Set.Icc _ _ at hp
  change p 0 ∈ Set.Ioo (a.s-10*q.c.d) (a.s+10*q.c.d)
  constructor <;> price!

theorem sub (d t : Bool) : q.sky.Sub (slab K (q.lot a d t)) :=
  fun _ hp => ⟨((h.contains d t).and hp).mono fun ⟨h, p⟩ => h p, .refl⟩

variable {p : ℋ (X 4)} {d t : Bool}

theorem core (hp : Ev (p ∈ q.box.zone)) (d t : Bool) :
    Seam.Core (q.lot a d t).b p := by
  refine ⟨((h.contains d t).and hp).mono fun ⟨h, p⟩ => h p.1, 3/4, by norm_num, ?_⟩
  evt [hp, h.near, q.room] with hp n g
  have f : dist (X.tail p) q.ox ≤ q.box.r := hp.2
  simp only [lot, Atom.lot, Region.slab, Atom.pt, X.tail_cons]
  vprice only [g, f, n, h.radius]

theorem zone (hp : Ev (p ∈ (q.lot a d t).b.zone)) :
    Ev (dist p q.y ≤ 3*√q.c.d) := by
  evt [hp, q.room, h.seam, h.near] with hp g s n
  have f : dist (X.tail p) (q.lot a d t).b.x ≤ √q.c.d := hp.2
  simp only [lot, Atom.lot, Region.slab, Atom.pt, X.tail_cons] at f
  have u : p 0 ∈ Set.Ioo (a.s-10*q.c.d) (a.s+10*q.c.d) := hp.1
  rw [dsplit]
  unfold ox at n
  apply max_le
  · price! only [u, g, s]
  · vprice only [n, f, g, h.radius]

theorem tube (hp : Ev (p ∈ (q.lot a d t).tube)) :
    Ev (dist (X.tail p) q.ox ≤ (r+1)*q.mark) := by
  let l : ℋ Lot := q.lot a d t
  have g := h.good d t
  obtain ⟨ht, he⟩ := Ev.and_iff.mp hp
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp he
  obtain ⟨hy, e⟩ := Ev.and_iff.mp hy
  have u := (g.flow_move g.seam ht (z := (y, l.p)) (g.label_near hy) g.p_ne).1
  have dur : Ev (|p 0 - l.s| * q.c.S.val ≤ √q.c.d) := by
    evt [g.duration, ht, g.seam] with u h t
    exact u _ h _ t
  have x : Ev (‖(Ray.flow l.b.g 0 l.s (p 0) (y, l.p)).1-y‖ ≤ q.mark/4) := by
    unfold mark
    dominance! only [u, dur]
  evt [x, e, hy, h.near, q.window, q.mark_pos] with x e y' n w k
  have wy : dist y a.z.1 ≤ _ := w _ _ y'
  rw [← e, Seam.endpt, Ray.event, X.tail_cons]
  vprice! only [wy, n, x, k]

theorem pilot (d t : Bool) :
    Pilot q.c.S K (q.lot a d t) R.mesh (q.system d).diag := by
  refine ⟨h.good d t, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · apply Ev.all
    intro _ x _
    cases d <;> exact congrFun (k.prin R.frozen R.host) x
  · cases d
    · exact ((q.weather (h.zone hx)).wave k).tame.cap (by price only [q.cash])
    · exact q.dual_diag (h.zone hx)
  · cases d
    · exact q.soft_low ((q.weather (h.zone hx)).wave k) [] (by simp)
    · exact q.dual_low (h.zone hx)

theorem off (d t : Bool) (x : ℋ (X 4)) (hx : Ev (x ∈ (q.lot a d t).tube)) :
    K.Tame x R.mesh (2*R.mesh) (q.system d).off := by
  have w : Ev (dist x q.y ≤ √q.c.d) := by
    evt [hx, h.tube hx, h.seam, q.room] with hx t s g
    have u : x 0 ∈ Set.Ioo (a.s-10*q.c.d) (a.s+10*q.c.d) := hx.1
    rw [dsplit]
    unfold ox at t
    apply max_le
    · price! only [u, g, s]
    · price! only [t, g, h.radius]
  cases d
  · exact (q.problem.coupled _ w).mono (by price only [q.cash])
  · exact q.dual_off w

variable {c : ℝ} {v w : ℋ k.Field}

theorem wave (hv : Amp K (q.lot a d t) R.mesh c v) :
    Amp K (q.lot a d t) m c (q.pulse a d t v) :=
  (h.good d t).wave hv (h.freq_mag t).bd (by price only [h.high, q.cash])

theorem band (hv : Amp K (q.lot a d t) R.mesh c v) :
    q.sky.Band 0 m c (q.pulse a d t v) :=
  (h.wave hv).band.restrict (h.sub d t)

theorem air (hv : Amp K (q.lot a d t) R.mesh c v) :
    q.Air (r+1) (q.pulse a d t v) := by
  refine q.air_band (h.band hv) ?_ ?_
  · exact ((h.contains d t).and (h.wave hv).smooth).mono fun ⟨s, g⟩ p hp => g p (s hp)
  · have e : Ev (∀ p ∈ (q.lot a d t).tube, dist (X.tail p) q.ox ≤ (r+1)*q.mark) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hp => h.tube hp
    evt [h.contains d t, (h.wave hv).support, e] with s w e
    exact fun p hp i => w p (s hp) fun g => i.not_ge (e p g)

end High

variable (q)

/-- Pulse amplitude at cost `c`, producing a solution up to negligible on the slab. -/
def Sol (a : ℋ (Atom R k)) (d t : Bool) (c : ℝ) (v : ℋ k.Field) : Prop :=
  Amp K (q.lot a d t) R.mesh c v ∧ q.sky.Null ((q.system d).act (q.pulse a d t v))

variable {q} {d t : Bool} {c : ℝ} {v w : ℋ k.Field}

namespace High
variable (h : q.High a r m)
include h

theorem signal (hv : q.Sol a false t c v) : q.Signal (r+1) (q.pulse a false t v) :=
  ⟨h.air hv.1, hv.2.restrict q.collar_sub⟩

theorem test (hv : q.Sol a true t c v) : q.Test (q.pulse a true t v) := by
  refine ⟨(h.air hv.1).widen (by price only [h.radius]), fun p hp b => ?_⟩
  exact (View.bd_bare (d := q.sky)).mp ((hv.2 0 b).bd) p
    ((q.walls.and hp).mono fun ⟨h, p⟩ => h.1 p.1)

theorem book (hb : Book.WorksAt q.c q.C q.B a m) (hs : Ev a.Start) :
    q.Sol a false false (100*m) (q.B.amp a) := by
  have l := hb.localized
  have un : ∀ p : ℋ (X 4), Ev (p ∈ Set.univ) := fun _ => Ev.all (Set.mem_univ _)
  refine ⟨⟨fun p _ => l.tame p (un p), fun p _ => l.localize p (un p)⟩,
    (hb.start_null hs).restrict (fun p hp => ⟨?_, .refl⟩)⟩
  change Ev (p 0 ∈ Set.Icc _ _) at hp
  change Ev (|p 0 - a.s| ≤ _)
  evt [hp, h.seam, q.room] with hp e g
  price!

end High

theorem pulse_add [Cur] {a : Atom R k} {v w} :
    q.pulse a d t (v+w) = q.pulse a d t v + q.pulse a d t w :=
  funext fun _ => smul_add _ _ _

theorem Sol.weaken (hv : q.Sol a d t c v) {e} (he : c ≤ e) :
    q.Sol a d t e v :=
  ⟨hv.1.weaken he, hv.2⟩

theorem High.add_sol (h : q.High a r m)
    (hv : q.Sol a d t c v) (hw : q.Sol a d t c w) :
    q.Sol a d t c (v+w) := by
  refine ⟨hv.1.add hw.1, (hv.2.add hw.2).germ fun p hp => ?_⟩
  have s : Ev (p ∈ (q.lot a d t).all) := (h.sub d t p hp).1
  evt [s, (h.good d t).open_all, (h.wave hv.1).smooth, (h.wave hw.1).smooth] with s o v' w'
  filter_upwards [o.eventually_mem s] with x hx
  rw [pulse_add, Twin.act_add _ ((v' x hx).lower le_top) ((w' x hx).lower le_top)]

/-! ## Future gradients and the two seam slopes -/

def normal [Cur] (R : Region) (p : X 4) (z : X 4) :=
  (ER.tensor R.host p).inv 0 ⬝ᵥ z

namespace High
variable (h : q.High a r m)
include h

section
variable {p : ℋ (X 4)}
variable (hp : Seam.Core (q.lot a d t).b p)
include hp

theorem normal_dom (z : ℋ (X 4)) : K.g.Dom (normal R p z) ‖z‖ := by
  have g := q.weather (h.zone ((h.good d t).zone hp))
  have ha : K.g.Adm (ER.tensor R.host p) :=
    ⟨g.temporal.mono (fun h => h.eventually_temporal.self_of_nhds),
      Scale.Bd.zero_iff.mp ((Scale.Lift.of_le g.le).bd g.size)⟩
  have hz : K.g.Dom z ‖z‖ := .self_norm
  exact ((ha.inv.mv hz).clm (.proj 0)).congr_right (Ev.all (one_mul _))

theorem future : Ev (0 < normal R p (cov (q.lot a d t).φ p)) ∧
    K.Lo 0 (normal R p (cov (q.lot a d t).φ p)) := by
  have g := h.good d t
  exact ⟨(g.valid hp).mono fun h => h.future, (g.vel_mag g.seam g.r_le_k hp g.p_mag).lo⟩

end
end High

section
variable [Cur] (q)

/-- Leading map from seam displacement to velocity. -/
def slope (a : Atom R k) (d t : Bool) (y : X 3) : ℂ :=
  Complex.I * freq a t * pd 0 (q.lot a d t).φ (X.cons a.s y)

/-- Seam carrier. -/
def trill (a : Atom R k) (d : Bool) :=
  Torus.wave (if d then -a.z.2 else a.z.2)

def cell (a : Atom R k) := R.grid.box a.z.1 1

end

namespace High
variable (h : q.High a r m)
include h

section
variable (d t) {y : ℋ (X 3)} (hy : Ev (y ∈ cell a))
include hy

theorem core_self : Seam.Core (q.lot a d t).b (X.cons a.s y) := by
  refine (h.good d t).core_tube ?_
  exact (((h.good d t).seam_tube).and hy).mono fun ⟨u, y⟩ => (u _).mpr y

theorem slope_tame : K.Tame y R.mesh m (q.slope a d t) := by
  have hv := tame_slice ((h.good d t).tame_cov (h.core_self d t hy))
  exact ((Scale.Tame.const (imag_mag (h.freq_mag t)).bd).mul
    ((hv.clm (.proj 0)).clm Complex.ofRealCLM)).mono (by price)

theorem tail_cov : Ev (X.tail (cov (q.lot a d t).φ (X.cons a.s y)) = (q.lot a d t).p) := by
  have g := h.good d t
  exact (g.cov_self g.seam (g.label_near hy) g.p_ne).mono fun e =>
    (congrArg X.tail e).trans (X.tail_cons ..)

/-- Seam slopes differ elliptically: spatial gradients match while
normal components have opposite signs. -/
theorem jump : K.Lo m (q.slope a d false y - q.slope a d true y) := by
  let p : ℋ (X 4) := X.cons a.s y
  let w : ℋ (Bool → X 4) := fun t => cov (q.lot a d t).φ p
  have hp := h.future (h.core_self d false hy)
  have hn := h.future (h.core_self d true hy)
  have dom := h.normal_dom (h.core_self d false hy) (w false + w true)
  simp only [normal, dotProduct_add] at dom hp hn
  have lo : K.Lo 0 (w false + w true) := by dominance! only [dom, hp.1, hp.2, hn.1]
  have z : Ev (‖w false + w true‖ ≤ |w false 0 + w true 0|) := by
    evt [h.tail_cov d false hy, h.tail_cov d true hy] with f g
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i =>
      change ‖X.tail (cov _ _) i + X.tail (cov _ _) i‖ ≤ _
      rw [f, g]
      cases d <;> simp [lot]

  have e : Ev (‖q.slope a d false y - q.slope a d true y‖ =
      |a.M| * |w false 0 + w true 0|) := by
    evt []
    have he : q.slope a d false y - q.slope a d true y =
        Complex.I * a.M * ((w false 0 + w true 0 : ℝ) : ℂ) := by
      simp only [slope, freq, w, p, WKB.cov]
      simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_neg]
      ring
    rw [he]
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  dominance only [lo, z, e, h.mag]

theorem trill_eq :
    Ev (carrier (q.lot a d t).φ (freq a t) (X.cons a.s y) = trill a d y) := by
  have g := h.good d t
  have e : Ev ((q.lot a d t).φ (X.cons a.s y) = y ⬝ᵥ (q.lot a d t).p) :=
    g.plane_self g.seam (g.label_near hy) g.p_ne
  evt [e, h.mag.lo.ne_zero] with e hn
  rw [carrier, trill, Torus.wave, e, mul_assoc, ← Complex.ofReal_mul, dotProduct_comm _ y]
  congr 3
  cases d <;> cases t <;> simp [lot, freq, Atom.p, dotProduct_smul, mul_inv_cancel_left₀ hn]

end

theorem trace (hv : Amp K (q.lot a d t) R.mesh c v) :
    Ev (∀ y,
      q.D (q.pulse a d t v) y = trill a d y • slice v a.s y ∧
      q.N (q.pulse a d t v) y = trill a d y •
        (slice (pd 0 v) a.s y + q.slope a d t y • slice v a.s y)) := by
  refine Ev.forall_iff.mpr fun y => ?_
  have g := h.good d t
  have hp : Ev (X.cons a.s y ∈ (q.lot a d t).all) := g.seam
  unfold D N ShortWave.disp ShortWave.velo slice pulse slope
  by_cases hy : Ev (y ∈ cell a)
  · have sf : Ev (CAt 1 (q.lot a d t).φ (X.cons a.s y)) :=
      (g.valid (h.core_self d t hy)).mono fun h => h.smooth.lower le_top
    evt [sf, (hv.tame _ hp).smooth, h.trill_eq d t hy, h.seam] with sf sa e s
    rw [← s, pd_wave _ sf (sa.lower le_top), WKB.wave, e]
    exact ⟨rfl, rfl⟩
  · have ht : Ev (X.cons a.s y ∉ (q.lot a d t).tube) :=
      (g.seam_tube.and (Ev.not_iff.mpr hy)).mono fun ⟨h, hy⟩ => (h _).not.mpr hy
    evt [hv.support, (hv.pd 0).support, ((h.wave hv).pd 0).support, hp, ht, h.seam] with
      v' p z hp ht s
    unfold pulse at z
    rw [← s, z _ hp ht, p _ hp ht, WKB.wave, v' _ hp ht]
    simp

end High

/-! ## Leading resolution of the tile into pulses -/

abbrev Page (k : Shape) := X 3 → V k

abbrev Paper (a : ℋ (Atom R k)) (c : ℝ) (g : ℋ (Page k)) :=
  Pack K Set.univ (cell a) R.mesh c g

def part (i : Bool) : V k →L[ℝ] (k.Idx → ℂ) :=
  .pi fun j => .proj (i, j)

/-- Weighted cost on data: first twin row pays `c`, second also pays
`m + 2*mesh` for coupling. -/
def Light (a : ℋ (Atom R k)) (m c : ℝ) (g : ℋ (Page k)) :=
  Paper a (c+m+2*R.mesh) g ∧
    Pack K Set.univ (cell a) R.mesh c (fun y => part false (g y))

def sing [Cur] (a : Atom R k) (d : Bool) (g : Page k) (y : X 3) :=
  trill a d y • g y

variable {g f : ℋ (Page k)}

theorem Light.zero : Light a m c 0 := ⟨.zero, .zero⟩

theorem Light.neg (h : Light a m c g) : Light a m c (-g) :=
  ⟨h.1.neg, h.2.neg⟩

theorem Light.add (h : Light a m c g) (k : Light a m c f) : Light a m c (g+f) :=
  ⟨h.1.add k.1, h.2.add k.2⟩

theorem Light.sub (h : Light a m c g) (k : Light a m c f) : Light a m c (g-f) :=
  ⟨h.1.sub k.1, h.2.sub k.2⟩

theorem Light.grow (h : Light a m c g) {e} (he : c ≤ e) : Light a m e g :=
  ⟨h.1.weaken (by price), h.2.weaken he⟩

theorem Light.smul (hg : Light a m c g) {z : ℋ (X 3 → ℂ)} {e}
    (hz : ∀ y : ℋ (X 3), Ev (y ∈ cell a) → K.Tame y R.mesh e z) :
    Light a m (e+c) (fun y => z y • g y) :=
  ⟨(hg.1.smul (fun y _ => hz y)).weaken (by price), hg.2.smul (fun y _ => hz y)⟩

namespace High
variable (h : q.High a r m)
include h

theorem light (hg : Paper a c g) : Light a m c g :=
  ⟨hg.weaken (by price only [h.high, q.cash]), hg.clm _⟩

/-- Play a data tile as displacement for one pulse.
Its velocity trace is a tile too; after subtracting the slope term,
it costs only an additional mesh power rather than `m`. -/
theorem play (hg : Light a m c g) (d t : Bool) :
    ∃ v : ℋ k.Field, ∃ e : ℋ (Page k),
      q.Sol a d t (c+m+2*R.mesh) v ∧ Light a m (c+R.mesh) e ∧
      Ev (q.D (q.pulse a d t v) = sing a d g ∧
        q.N (q.pulse a d t v) = sing a d (fun y => e y + q.slope a d t y • g y)) := by
  have p := h.pilot d t
  have hm := h.freq_mag t
  obtain ⟨x, hx, gx, nx, _⟩ := p.solve_single hm h.gap hg.2 Pack.zero
  obtain ⟨y, hy, gy, ny, _⟩ := solve_second p (h.off d t) hm h.gap hx
    (hg.1.clm (part true)) Pack.zero
  have hv := (hx.weaken (by price only [h.high, q.cash])).twinJoin hy
  let v : ℋ k.Field := Twin.join x y
  refine ⟨v, slice (pd 0 v) a.s, ⟨hv, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ((nx.twinJoin ny).restrict (h.sub d t)).congr (Ev.all ?_)
    intro
    have z : WKB.wave (q.lot a d t).φ (freq a t) (0 : X 4 → k.Idx → ℂ) = 0 :=
      funext fun _ => smul_zero _
    rw [z, sub_zero, sub_zero]
    exact funext fun _ => Twin.pack_ext rfl rfl
  · exact (p.slice (hv.pd 0)).weaken (by price)
  · refine (p.slice (hx.pd 0)).congr (Ev.all isOpen_univ) ?_
    evt [hv.smooth, p.seam] with s t'
    intro u _
    have sm : CAt 1 v (X.cons a.s u) := (s _ t').lower le_top
    exact pd_clm 0 (part false) sm.diff1
  · evt [gx, gy, h.trace hv] with gx gy he
    have e : slice (Twin.join x y) a.s = g :=
      funext fun u => Twin.pack_ext (congrFun gx u) (congrFun gy u)
    rw [e] at he
    exact ⟨funext fun u => (he u).1, funext fun u => (he u).2⟩

theorem sing_band (hg : Light a m c g) (d : Bool) :
    (View.all K (X 3)).Band 0 m (c+m+2*R.mesh) (sing a d g) := by
  obtain ⟨v, e, s, _, hv⟩ := h.play hg d false
  exact (q.D_band (h.band s.1)).congr (hv.mono (·.1))

theorem leading (hg : Light a m c g) (hf : Light a m (m+c) f) (d : Bool) :
    ∃ x y : ℋ (Page k), Light a m c x ∧ Light a m c y ∧
      Ev (∀ z, x z + y z = g z ∧
        q.slope a d false z • x z + q.slope a d true z • y z = f z) := by
  let num : ℋ (Page k) := f - fun z => q.slope a d true z • g z
  let jump : ℋ (X 3 → ℂ) := fun z => q.slope a d false z - q.slope a d true z
  have hn : Light a m (m+c) num := hf.sub (hg.smul (fun _ hz => h.slope_tame d true hz))
  let x : ℋ (Page k) := fun z => (jump z)⁻¹ • num z
  have hx : Light a m c x := (hn.smul (z := fun z => (jump z)⁻¹) (fun _ hz =>
    ((h.slope_tame d false hz).sub (h.slope_tame d true hz)).inv (h.jump d hz))).grow (by price)
  refine ⟨x, g-x, hx, hg.sub hx, Ev.forall_iff.mpr fun z => ?_⟩
  have e : Ev (jump z • x z = num z) := by
    by_cases hz : Ev (z ∈ cell a)
    · exact (h.jump d hz).ne_zero.mono fun h => smul_inv_smul₀ h _
    · evt [hn.1.support, Ev.not_iff.mpr hz] with n z
      simp [x, n _ trivial z]
  dsimp only [jump, num] at e
  evt [e]
  rw [sub_smul, Pi.sub_apply] at e
  rw [Pi.sub_apply, smul_sub]
  constructor
  · abel
  · linear_combination (norm := abel) e

end High

/-! ## Two pulses -/

abbrev Duo (k : Shape) := k.Field × k.Field

section
variable [Cur] (q)

def both (a : Atom R k) (d : Bool) (v : Duo k) :=
  q.pulse a d false v.1 + q.pulse a d true v.2

theorem both_add (a : Atom R k) (d : Bool) (v w : Duo k) :
    q.both a d (v+w) = q.both a d v + q.both a d w := by
  simp only [both, Prod.fst_add, Prod.snd_add, pulse_add]
  abel

end

variable (q)

/-- Approximate two-ray resolution, with an allowed
velocity error class `E`. -/
structure Stage (a : ℋ (Atom R k)) (d : Bool) (g f : ℋ (Page k))
    (E : (ℋ (Page k)) → Prop) (v : ℋ (Duo k)) : Prop where
  pos : q.Sol a d false (10*q.x) v.1
  neg : q.Sol a d true (10*q.x) v.2
  disp : Ev (q.D (q.both a d v) = g)
  velo : E (q.N (q.both a d v) - f)

theorem sat_stage {I : ℋ Type} (a : ℋ (I → Atom R k)) (d : Bool) (g f : ℋ (I → Page k))
    (v : ℋ (I → Duo k)) {E} (hE : Sat E) :
    Sat fun i : ℋ I => q.Stage (a i) d (g i) (f i) E (v i) := by
  have sol (t) (w : ℋ (I → k.Field)) :
      Sat (fun i : ℋ I => q.Sol (a i) d t (10*q.x) (w i)) := by
    have h : Sat (fun i : ℋ I => Amp K (q.lot (a i) d t) R.mesh (10*q.x) (w i)) :=
      Pack.sat (fun i => (q.lot (a i) d t).all) (fun i => (q.lot (a i) d t).tube) w
    exact h.and ((View.sat_null (d := q.sky) (by sati)).comp
      (fun i => (q.system d).act (q.pulse (a i) d t (w i))))
  sati

variable {q}

/-- Tile in weighted sizing, with carrier. -/
def Ink (a : ℋ (Atom R k)) (d : Bool) (m c : ℝ) (g : ℋ (Page k)) :=
  ∃ e : ℋ (Page k), Light a m c e ∧ Ev (sing a d e = g)

theorem ink_sat : Sat (Ink a d m c) := by
  have lit : Sat (Light a m c) :=
    (Pack.sat (fun _ => Set.univ) (fun _ => cell a) id).and
      (Pack.sat (fun _ => Set.univ) (fun _ => cell a) (fun x y => part false (x y)))
  unfold Ink
  sati

theorem Ink.zero : Ink a d m c 0 :=
  ⟨0, .zero, Ev.all (by intro; funext y; simp [sing])⟩

theorem Ink.neg (hg : Ink a d m c g) : Ink a d m c (-g) := by
  obtain ⟨v, h, e⟩ := hg
  refine ⟨-v, h.neg, ?_⟩
  evt [e]
  rw [← e]
  exact funext fun _ => smul_neg _ _

theorem Ink.grow (hg : Ink a d m c g) {e} (he : c ≤ e) : Ink a d m e g := by
  obtain ⟨v, h, t⟩ := hg
  exact ⟨v, h.grow he, t⟩

namespace High
variable (h : q.High a r m)
include h

/-- Leading resolution by the slope jump; leftover velocity is still a
tile, at a lower order. -/
theorem leading_stage (hc : c ≤ 0) (hg : Ink a d m c g) (hf : Ink a d m (m+c) f) :
    ∃ v : ℋ (Duo k), q.Stage a d g f (Ink a d m (c+R.mesh)) v := by
  obtain ⟨_, hg, ge⟩ := hg
  obtain ⟨_, hf, fe⟩ := hf
  obtain ⟨x, y, hx, hy, eq⟩ := h.leading hg hf d
  obtain ⟨v, e, hv, he, v'⟩ := h.play hx d false
  obtain ⟨w, u, hw, hu, w'⟩ := h.play hy d true
  have le : c+m+2*R.mesh ≤ 10*q.x := by price only [hc, h.high, q.cash]
  refine ⟨(v, w), hv.weaken le, hw.weaken le, ?_, e+u, he.add hu, ?_⟩
  · evt [v', w', eq, ge]
    change q.D (q.pulse _ _ _ v) + q.D (q.pulse _ _ _ w) = _
    rw [v'.1, w'.1, ← ge]
    funext z
    rw [Pi.add_apply, sing, sing, sing, ← smul_add, (eq z).1]
  · evt [fe, v', w', eq, (h.air hv.1).N_add (h.air hw.1)] with fe v' w' eq n
    symm
    dsimp only [both]
    rw [n, v'.2, w'.2, ← fe, sub_eq_iff_eq_add]
    funext z
    simp only [Pi.add_apply, sing, ← smul_add, ← (eq z).2]
    congr 1
    abel

end High

abbrev Resolved (q : Desk R k) (a : ℋ (Atom R k)) (d : Bool) (g f : ℋ (Page k)) :=
  q.Stage a d g f (View.all K (X 3)).Null

/-- Two-ray resolution with negligible velocity mismatch. -/
theorem High.resolve (h : q.High a r m) (hg : Ink a d m 0 g) (hf : Ink a d m 0 f) :
    ∃ v : ℋ (Duo k), q.Resolved a d g f v := by
  -- Improve allowed cost c of the velocity error.
  let C c := q.Stage a d g f (Ink a d m c)
  suffices ∃ v, ∀ c, C c v by
    obtain ⟨v, s⟩ := this
    refine ⟨v, { s 0 with velo := (View.null_iff_band 0 m).mpr fun b => ?_ }⟩
    obtain ⟨e, he, eq⟩ := (s (b-m-2*R.mesh)).velo
    exact ((h.sing_band he d).grow (by price)).congr eq

  have gain : 0 < m-R.mesh := by price only [h.high, q.cash]
  refine Sat.tighten C (b := 0+R.mesh) gain
    (fun _ => q.sat_stage (fun _ => a) d (fun _ => g) (fun _ => f) id ink_sat)
    (fun s le => { s with velo := s.velo.grow le })
    (h.leading_stage le_rfl hg (hf.grow (by price only [h.high, q.cash]))) ?_
  rintro c v hc ⟨p, n, D, N⟩
  -- Correct velocity, without changing displacement.
  have le : c-m ≤ 0 := by price only [hc, gain]
  obtain ⟨w, b, j, Z, u, l, H⟩ := h.leading_stage le Ink.zero (N.neg.grow (by price))
  have av : q.Air (r+1) (q.both a d v) := (h.air p.1).add (h.air n.1)
  have aw : q.Air (r+1) (q.both a d w) := (h.air b.1).add (h.air j.1)
  refine ⟨v+w, h.add_sol p b, h.add_sol n j, ?_, u, l.grow (by price), ?_⟩
  · evt [D, Z]
    rw [both_add]
    change q.D (q.both a d v) + q.D (q.both a d w) = _
    rw [D, Z, add_zero]
  · evt [H, av.N_add aw] with H eq
    rw [both_add, eq, H]
    abel

/-! ## Frame tiles and stencils -/

theorem stamp_tile :
    ∃ v : ℋ (Page k), Paper a 0 v ∧ Ev (sing a false v = stamp a) := by
  obtain ⟨i, hi⟩ := Ev.exists_const (letter a)
  have hb := Grid.bump_band _ (fun i => (res_mag R i).bd) a.tile.1
  have h : Pack K Set.univ (cell a) R.mesh 0 (R.grid.bump a.tile.1) := by
    refine ⟨fun x _ => ⟨Ev.all (Grid.bump_smooth _ _).contDiffAt,
      (View.band_zero_bare (d := View.all K (X 3)) R.mesh_pos.le).mp hb x trivial⟩,
      fun x _ ht => ?_⟩
    evt [ht]
    exact notMem_tsupport_iff_eventuallyEq.mp fun hy => ht (Grid.bump_tsupp _ _ hy)
  refine ⟨_, (h.clm Complex.ofRealCLM).clm
    (ContinuousLinearMap.single ℝ (fun _ => ℂ) i), ?_⟩
  evt [hi]
  funext y
  rw [stamp, hi]
  exact (Pi.single_smul i (trill a false y) _).symm

theorem High.ink_stamp (ha : q.High a r m) {z : ℋ ℂ} (hz : K.Bd 0 z) :
    Ink a false m 0 (z • stamp a) := by
  obtain ⟨v, h, e⟩ := stamp_tile (a := a)
  refine ⟨z • v, ha.light ((h.const_smul hz).weaken (by simp)), ?_⟩
  evt [e]
  rw [← e]
  exact funext fun y => smul_comm (trill a false y) z (v y)

theorem High.ink_stencil (ha : q.High a r m) :
    Ink a true m 0 (stencil a) := by
  obtain ⟨v, h, e⟩ := stamp_tile (a := a)
  have w := (((h.clm (starL ℝ).toContinuousLinearMap).const_smul
    (K.const_bd (Torus.cvol 3))).weaken (k := 0) (by simp)).clm Green.flip
  refine ⟨_, ha.light w, ?_⟩
  evt [e]
  funext y
  have he : trill a true y = star (trill a false y) := by
    simp [trill, Torus.wave, ← Complex.exp_conj]
  rw [sing, stencil, ← e, sing, star_smul, he, ← Green.flip_smul,
    smul_comm (Torus.cvol 3) (star _)]
  rfl

/-- For velocity testing we need only a positive adjoint pulse. -/
theorem High.probe (h : q.High a r m) :
    ∃ v : ℋ k.Field, q.Test (q.pulse a true false v) ∧
      Amp K (q.lot a true false) R.mesh (10*q.x) v ∧
      Ev (q.D (q.pulse a true false v) = stencil a) := by
  obtain ⟨w, p, e⟩ := h.ink_stencil
  obtain ⟨v, _, s, _, d⟩ := h.play p true false
  exact ⟨v, h.test s, s.1.weaken (by price only [h.high, q.cash]),
    (d.and e).mono fun ⟨d, e⟩ => d.1.trans e⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk
