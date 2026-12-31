module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Motor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Chance.WaveMill

/-!
# Lane inversion engine

We solve with an operator that is linear even beyond its domain of
applicability, and then test that it preserves classes of regular
solutions to a fixed-point problem.

We give simple sufficient conditions for regularity of the fixed
point through a mesh, with its custom lifting and matching rules.
These conditions also serve for parameterized families. For the
resonant morphism we assume the corresponding conditions on a
primitive; we'll build those later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped KArith

section
namespace ZoomCalc.Mesh
open Ext.D.F

variable [Zoom] {T X : Type} [AddCommGroup X] [Prices X] [Arcs X]

/-- A patch on which all visible fields are holomorphic. -/
structure Covers (M : Mesh T X) (t : T) (S : Set X) : Prop where
  live {x} : x ∈ S → M.live t x
  curve {f} : Arc f → Set.MapsTo f delta S → M.curve (fun _ => t) f

variable {M : Mesh T X} {P Q : Type} [Reps T P] [Reps X Q]

theorem Covers.hol {A R : Type} [Reps A R] [Arcs A] {f : T → X → A} {t S}
    (h : M.Covers t S) (a : M.Vis f) : Hol (f t) S :=
  fun _ g b => a.arc (h.curve g b)

theorem Vis.sum {ι : Type} {y : ι → T → X → KC} {s : Finset ι}
    (h : ∀ i, M.Vis (y i)) : M.Vis (fun t x => ∑ i ∈ s, y i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Vis.const (M := M) (0 : KC)
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

theorem Vis.prod {ι : Type} {y : ι → T → X → KC} {s : Finset ι}
    (h : ∀ i, M.Vis (y i)) : M.Vis (fun t x => ∏ i ∈ s, y i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Vis.const (M := M) (1 : KC)
  | insert _ _ hi ih => simp only [Finset.prod_insert hi]; exact (h _).mul ih

theorem Vis.det {ι : Type} [Fintype ι] [DecidableEq ι] {f : T → X → Matrix ι ι KC}
    (h : M.Vis f) : M.Vis (fun t x => (f t x).det) := by
  simp only [Matrix.det_apply']
  exact Vis.sum fun i => .mul (.const _) (.prod fun _ => h.entry ..)

variable {A R : Type} [Reps A R] [AddCommGroup A] [Module K A] [Arcs A]
    [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Vis.smul_lit [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
    [PriceSMul KC A] [SMul ℂ R] [RepsSMul KC ℂ A R] {a : T → X → KC} {p}
    (h : M.Vis a) (price : ∀ ⦃t x⦄, M.live t x → Price p (a t x)) {f : T → X → A}
    (k : M.Lit f) : M.Lit (fun t x => a t x • f t x) :=
  (h.smul k.vis).light k
    (fun _ _ d => by rw [k.blank d, smul_zero])
    (fun q => ⟨q - p, fun _ _ d u => ((price d).smul u).mono (by karith)⟩)

end ZoomCalc.Mesh
end

section
namespace Ext.D.F.ED
open ZoomCalc ZoomCalc.Mesh Spool T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Regularity -/

section
omit [Request] [Design] [Forecast]
variable {X : Type} [Arcs X]

def holStock (U : Set X) : Pit.Stock KC X where
  has f := Hol f U
  zero := .const _
  add := Hol.add
  neg := Hol.neg
  one := .const _
  half := .const _
  mul := Hol.mul

private theorem mat {U : Set X} {E : X → KM} :
    Hol E U ↔ (holStock U).mat E :=
  (hol_pi_iff (F := fun x i j => E x i j)).trans (forall_congr' fun _ => hol_pi_iff)

theorem hol_read {U : Set X} {E h : X → KM} (e : Hol E U) (v : Hol h U) :
    Hol (fun x => Pit.read (E x) (h x)) U := by
  exact hol_pi_iff.mpr ((holStock U).read (mat.mp e) (mat.mp v))

theorem hol_write {U : Set X} {g E : X → KM} {P : X → SW.Vec KC} {y : X → Amp}
    (m : Hol g U) (e : Hol E U) (p : Hol (fun x => Pit.normalized (E x) (P x)) U)
    (a : Hol y U) : Hol (fun x => Pit.write (g x) (E x) (P x) (y x)) U := by
  exact mat.mpr ((holStock U).write (mat.mp m)
    (mat.mp e) (hol_pi_iff.mp p) (hol_pi_iff.mp a))

end

variable {T P : Type} [Reps T P]
variable {c : Chance} (M : Mesh T Place) (m : T → Motor c)

omit [Reps T P] in
/-- Invertible with valuation constant along the test curves. -/
def Clear (f : T → Place → KC) : Prop :=
  ∀ ⦃p q⦄, M.curve p q → ∃ r, ∀ s ∈ delta, ExactPrice r (f (p s) (q s))

structure Engine : Prop where
  pos : 0 < c.ω
  side : ∃ b, ∀ t, (m t).side = b
  consistent : ∃ b, ∀ t, (m t).resonates = b
  here {t q} : M.live t q → (m t).BaseAt q
  met : M.Vis (fun t q => ((m t).G q).g)
  inv : M.Vis (fun t q => ((m t).G q).u)
  E : M.Vis (fun t q => ((m t).G q).E)
  Λ : M.Vis (fun t _ => (m t).Λ)
  vol : M.Vis (fun t q => ((m t).G q).μ)
  Pvis : M.Vis (fun t => (m t).P)
  back : Clear M (fun t => (m t).B)

structure Mixed : Prop extends Engine M m where
  local_mixed {t q} : M.live t q → (m t).MixedAt q
  square : Clear M (fun t q => SW.sq ((m t).G q).u ((m t).P q))

structure PureEngine : Prop extends Engine M m where
  local_pure {t q} : M.live t q → (m t).PureAt q
  clear : Clear M (fun t => (m t).τ)
  τ : M.Vis (fun t => (m t).τ)

variable {M m}

namespace Engine
variable [ArcTheory] (e : Engine M m)
include e

omit [ArcTheory] in
theorem B : M.Vis (fun t => (m t).B) := Pit.vis_gain e.E e.Pvis

theorem iB : M.Vis (fun t q => ((m t).B q)⁻¹) := e.B.inv e.back

theorem normalized : M.Vis (fun t => (m t).normed) :=
  e.iB.smul e.Pvis

theorem seat : Pit.Seat M (fun t q => ((m t).G q).g) (fun t q => ((m t).G q).u)
    (fun t q => ((m t).G q).E) (fun t => (m t).P) :=
  ⟨e.met, e.inv, e.E, e.normalized, fun h => (e.here h).met, fun h => (e.here h).inv,
    fun h => (e.here h).frame, fun h => (e.here h).direction⟩

theorem Q : M.Vis (fun t => (m t).Q) := by
  unfold Motor.Q
  rcases e.consistent with ⟨_ | _, con⟩ <;> simp only [con, Bool.false_eq_true, ↓reduceIte]
  · exact e.Pvis
  · exact e.B.smul e.seat.vis_nullify

theorem ivol : M.Vis (fun t q => ((m t).G q).μ⁻¹) := by
  apply e.vol.inv
  intro p q w
  refine ⟨0, fun s hs => ?_⟩
  have a := e.here (M.visible w s hs)
  exact ⟨a.volume, by simpa using a.ivol.inv (inv_ne_zero a.vol)⟩

theorem idenom : M.Vis (fun t q => ((m t).d q)⁻¹) := by
  simp only [Motor.d, pow_two, mul_inv]
  exact e.ivol.mul (e.iB.mul e.iB)

omit [ArcTheory] in
theorem det : M.Vis (fun _ q => (c.spot q).1.det⁻¹) :=
  e.inv.det.congr fun t q h => by
    rw [← Matrix.inv_eq_right_inv (e.here h).gram.inv, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]; rfl

theorem read {f} (h : M.Lit f) : M.Lit (fun t => (m t).read (f t)) := e.seat.read h

theorem write {f} (h : M.Lit f) : M.Lit (fun t => (m t).write (f t)) := e.seat.write h

theorem hol_write {t S} (cov : M.Covers t S) {f} (h : Hol f S) :
    Hol ((m t).write f) S :=
  ED.hol_write (cov.hol e.met) (cov.hol e.E) (cov.hol e.normalized) h

omit [ArcTheory] in
theorem hol_read {t S} (cov : M.Covers t S) {f} (h : Hol f S) :
    Hol ((m t).read f) S :=
  ED.hol_read (cov.hol e.E) h

omit [ArcTheory] in
theorem freq : ∃ v, ∀ t, (m t).ν = v := by
  obtain ⟨_, b⟩ := e.side
  simp only [Motor.ν, b]
  exact ⟨_, fun _ => rfl⟩

theorem sheet {f} (h : M.Lit f) : M.Lit (fun t => (m t).sheet (f t)) := by
  obtain ⟨v, hv⟩ := e.freq
  apply Lit.pair Lit.zero
  refine Lit.pair Lit.zero (.pi fun i => .pi fun j => ?_)
  let p := -v - 0.0001 * c.ω
  refine ((e.Q.apply i).mul (e.Q.apply j)).neg.smul_lit (p := p + p) ?_ h
  intro t q d
  have u := (e.here d).Q
  rw [hv] at u
  exact ((u.apply i).mul (u.apply j)).neg

variable [TransferTheory] [FilterTheory]

theorem shift {f} (h : M.Lit f) (i) : M.Lit (fun t => (m t).shift i (f t)) := by
  obtain ⟨v, hv⟩ := e.freq
  refine (h.diff _).add (((Vis.const KC.I).mul (e.Pvis.apply i)).smul_lit
    (p := 0 + (-v - 0.0001 * c.ω)) ?_ h)
  intro t q d
  have u := (e.here d).size
  rw [hv] at u
  exact Price.I.mul (u.apply i)

theorem jet {f} (h : M.Lit f) : M.Lit (fun t => (m t).jet (f t)) :=
  h.pair (.pair (.pi (e.shift h)) (.pi fun i => .pi fun j => e.shift (e.shift h j) i))

omit e in
private theorem der {f : T → Lane} (h : M.Vis f) (i) :
    M.Vis (fun t => c.der 0 i (f t)) := by
  simp
  exact h.der _

theorem spot : M.Vis (fun _ => c.spot) := by
  have v : M.Vis (fun _ => c.met) := e.met
  exact v.pair (.pair (.pi (der v)) (.pi fun i => .pi fun j => der (der v j) i))

variable [Bare.Theory]

theorem linear {y : T → Place → Bare.Jet} (h : M.Lit y) :
    M.Lit (fun t q => (m t).linear q (y t q)) := by
  have v : M.Vis (fun t q => Bare.vertex (m t).Λ ((m t).G q).μ (c.spot q)
      (fun _ : Fin 1 => y t q)) :=
    { arc := fun u => Bare.vertex_arc (e.Λ.arc u) (e.vol.arc u) (e.spot.arc u)
        (e.det.arc u) (arc_pi_iff.mpr (fun _ => h.arc u))
      lifts := Bare.vertex_liftsOn e.Λ.lifts e.vol.lifts e.spot.lifts e.det.lifts
        (.pi fun _ => h.vis.lifts)
      match_eq := fun u => by rw [e.vol.match_eq u, e.spot.match_eq u, h.vis.match_eq u] }
  have k : M.Vis (fun t q => (m t).linear q (y t q)) :=
    v.congr (fun t q d => Bare.vertex_one _ _ (e.here d).ground.metric _)
  exact k.light h
    (fun t q d => by rw [h.blank d, ((m t).lin_linear q).map_zero])
    (fun p => ⟨_, fun t q d py =>
      ((e.here d).linear py).mono (add_sub_cancel_right ..).ge⟩)

theorem tail {f} (h : M.Lit f) : M.Lit (fun t => (m t).tail (f t)) :=
  e.linear ((e.jet h).sub (e.sheet h))

end Engine

section
variable [ArcTheory]

theorem Mixed.off (r : Mixed M m) {b} (h : M.Lit b) :
    M.Lit (fun t => (m t).off (b t)) := by
  let e := r.toEngine
  have i := (Pit.vis_sq e.inv e.Pvis).inv r.square
  obtain ⟨v, hv⟩ := e.freq
  refine e.seat.off (p := -(-v - 0.98 * c.ω)) h
    ((e.ivol.mul i).congr fun t q d => ?_) ?_
  · rw [← mul_inv, ← (e.here d).toFrameAt.denom_eq]
    rfl
  · intro t q d
    have u := r.local_mixed d
    rw [← hv t, ← Motor.normed, u.toFrameAt.denom_eq, mul_inv]
    exact (u.ivol.mul u.transverse.inv).mono (zero_add _).ge

namespace PureEngine
variable (r : PureEngine M m)
include r

theorem compress {b} (h : M.Lit b) : M.Lit (fun t => (m t).compress (b t)) := by
  obtain ⟨v, hv⟩ := r.toEngine.freq
  refine r.toEngine.seat.compress (p := 2 * v - 0.0002 * c.ω) h r.toEngine.idenom ?_
  intro t q d
  rw [← hv t]; exact (r.local_pure d).coef

theorem itime : M.Vis (fun t q => ((m t).τ q)⁻¹) := r.τ.inv r.clear

theorem ears {b} (h : M.Lit b) : M.Lit (fun t => (m t).ears (b t)) := by
  obtain ⟨v, hv⟩ := r.toEngine.freq
  refine r.toEngine.seat.ears (p := v - 0.0001 * c.ω) h ?_ ?_
  · simp only [Gauge.gain, mul_inv]
    exact ((Vis.const _).mul r.toEngine.ivol).mul r.itime
  · intro t q d
    rw [← hv t]; exact (r.local_pure d).inverse_gain

theorem feed {a} (h : M.Lit a) : M.Lit (fun t => (m t).feed (a t)) := by
  obtain ⟨v, hv⟩ := r.toEngine.freq
  refine r.toEngine.seat.feed (p := -v - 0.0001 * c.ω) h
    (((Vis.const _).mul r.vol).mul r.τ) ?_
  intro t q d
  rw [← hv t]; exact (r.local_pure d).gain

theorem speed (i) : M.Vis (fun t q => (m t).speed q i) := by
  simp only [Motor.speed, div_eq_mul_inv]
  exact (Vis.sum (s := Finset.univ) fun j => (r.inv.entry i j).mul (r.Pvis.apply j)).mul r.itime

variable [TransferTheory] [FilterTheory]

theorem wind {a} (h : M.Lit a) : M.Lit (fun t => (m t).wind (a t)) := by
  have u (i) := (r.speed i).smul_lit
    (fun _ _ d => (r.local_pure d).speed.apply i) (h.diff (c.velocity i))
  refine (u 2).add ?_
  rcases r.side with ⟨_ | _, side⟩ <;> simp only [side, Bool.false_eq_true, ↓reduceIte]
  · exact .zero
  · exact u 3

variable [Bare.Theory]

theorem gust {a} (h : M.Lit a) : M.Lit (fun t => (m t).gust (a t)) :=
  (r.ears (r.toEngine.tail (r.toEngine.write h))).sub (r.wind h)

theorem chamber {f b} (hf : M.Lit f) (hb : M.Lit b) :
    M.Lit (fun t => (m t).chamber (f t) (b t)) :=
  r.compress (hb.add (r.toEngine.tail hf))

theorem source {f b} (hf : M.Lit f) (hb : M.Lit b) :
    M.Lit (fun t => (m t).source (f t) (b t)) :=
  (((r.ears hb).add (r.ears (r.toEngine.tail (r.chamber hf hb)))).add
    (r.gust (r.toEngine.read hf))).neg

end PureEngine
end

open Filter in
theorem lin_blank (u : Motor c) {f} (h : M.Lit f) {t q} (d : ¬M.live t q) :
    c.lin u.Λ u.p (f t) q = 0 := by
  have e : f t =ᶠ[nhdsZ q] fun _ => 0 :=
    mem_of_superset (disc_mem_nhdsZ M.radius)
      (fun _ hw => h.blank (fun hz => d ((M.live_iff hw).mp hz)))
  rw [Chance.lin, c.pack_congr e .rfl, c.pack_zero]
  exact (u.lin_linear q).map_zero

omit [Request] [Design] [Forecast] in
theorem Paid.of_price {A : Type} [Prices A] {f : Place → A} {S p}
    (h : Price p f) : Paid S p f := fun q _ => h.apply q

omit [Request] [Design] [Forecast] in
theorem Paid.price {A : Type} [Prices A] {f : Place → A} {p}
    (h : Paid Set.univ p f) : Price p f :=
  price_pi_iff.mpr (fun q => h q trivial)

/-! ## Non-resonant solve -/

namespace Motor
variable (u : Motor c)

def jump (b h : Lane) : Lane := u.off (b + u.tail h)

theorem lin_jump : Lin (Function.uncurry u.jump) :=
  u.lin_off.comp (Lin.fst.add (u.lin_tail.comp Lin.snd))

def skip (b : Lane) : Lane := Picard.respond (u.jump b)

theorem lin_skip : Lin u.skip := Picard.linear_respond u.lin_jump

end Motor

/-- Local room cover for applying coarse estimates. -/
def Space (c : Chance) (M : Mesh T Place) : Prop :=
  ∀ ⦃t q⦄, M.live t q → ∃ S, q ∈ S ∧ Room c S ∧ M.Covers t S

/-- Conclusions of a mixed solve. -/
structure Skipped (M : Mesh T Place) (m : T → Motor c) (b : T → Lane) : Prop where
  clean : M.Lit (fun t => (m t).skip (b t))
  slice (t q) : ((m t).G q).slice ((m t).skip (b t) q)
  test (t q) : ((m t).G q).test
    (c.lin (m t).Λ (m t).p ((m t).skip (b t)) q + b t q) = 0
  price {t p} : Price p (b t) → Price p ((m t).skip (b t))
  paid {t S p} : Room c S → M.Covers t S → Paid S p (b t) → Paid S p ((m t).skip (b t))

namespace Mixed
variable [TransferTheory] [FilterTheory] [ArcTheory] [Bare.Theory]
    (r : Mixed M m) {f b : T → Lane}
include r

theorem jump (hb : M.Lit b) (hf : M.Lit f) :
    M.Lit (fun t => (m t).jump (b t) (f t)) :=
  r.off (hb.add (r.toEngine.tail hf))

private theorem small (s : Space c M) (hb : M.Lit b) (hf : M.Lit f)
    {t p} (pb : Price p (b t)) (pf : Price p (f t)) :
    Price (p + 0.37 * c.ω) ((m t).jump (b t) (f t)) := by
  apply price_pi_iff.mpr; intro q
  by_cases d : M.live t q
  · obtain ⟨S, h, g, a⟩ := s d
    exact g.mixed_step (r.local_mixed d) h (a.hol hf.vis) (.of_price pf) (pb.apply q)
  · rw [(r.jump hb hf).blank d]
    exact .zero

theorem solve [SW.Theory] (s : Space c M) (hb : M.Lit b) {p} (init : ∀ t, Price p (b t)) :
    Skipped M m b := by
  have seed {t v} (pv : Price v (b t)) : Price v ((m t).jump (b t) 0) :=
    (r.small s hb .zero pv .zero).mono (by karith [r.pos])
  have w : Picard.Ready M (fun t => (m t).jump (b t)) (0.37 * c.ω) := {
    keep := r.jump hb
    small := fun t => ⟨p, seed (init t)⟩
    uniform := ⟨p, fun t _ => seed (init t)⟩
    lip := by
      intro f g hf hg t v h
      change Price _ (Function.uncurry (m t).jump (b t, f t) -
        Function.uncurry (m t).jump (b t, g t))
      rw [← (m t).lin_jump.map_sub, Prod.mk_sub_mk, sub_self]
      exact r.small s .zero (hf.sub hg) .zero h
    gain := by karith [r.pos]
  }
  let h t := (m t).skip (b t)
  have clean : M.Lit h := w.lit
  have fx (t) : h t = (m t).jump (b t) (h t) := w.fixed t
  have slice (t q) : ((m t).G q).slice (h t q) := by
    by_cases d : M.live t q
    · rw [fx]
      exact (r.here d).toFrameAt.slice_off _
    · rw [clean.blank d]
      exact SW.slice_zero _
  have cheap {t v} (pv : Price v (b t)) : Price v (h t) := w.price (seed pv)
  refine ⟨clean, slice, fun t q => ?_, cheap, ?_⟩
  · by_cases d : M.live t q
    · have a := r.local_mixed d
      exact (a.toFrameAt.off_test a.mode a.transverse.ne_zero (slice t q)
        ⟨_, clean.hol t q⟩ a.hol _).mpr (congrFun (fx t) q)
    · change Gauge.test _ (c.lin _ _ (h t) q + _) = _
      rw [lin_blank (m t) clean d, hb.blank d, add_zero]
      exact (SW.lin_test ..).map_zero
  · intro t S v g a pb
    change Paid _ _ (h t)
    refine Paid.boost ⟨p, .of_price (cheap (init t))⟩ w.gain ?_
    intro j jv u q hq
    rw [fx]
    exact (g.mixed_step (r.local_mixed (a.live hq)) hq (a.hol clean.vis) u
      ((pb q hq).mono (by karith [jv, r.pos]))).mono (sub_add_cancel ..).ge

end Mixed

/-! ## Resonant solve

Here the update recomputes a chamber correction before making a
transverse primitive. This two-step treatment is why our updates
still contract for the plain price (no graded norm).
-/

/-- Abstract primitive. -/
abbrev Valve := Tape × EndData →ₗ[KC] Tape

abbrev Drive := Lane × EndData

namespace Motor
variable (u : Motor c) (v : Valve)

def fluid (d : Drive) (h : Lane) : Tape := v (u.source h d.1, d.2)

def jumpPure (d : Drive) (h : Lane) : Lane :=
  u.chamber h d.1 + u.write (u.fluid v d h)

def run (d : Drive) : Lane :=
  Picard.respond (u.jumpPure v d)

theorem lin_jumpPure : Lin (Function.uncurry (u.jumpPure v)) := by
  have s : Lin (fun p : Drive × Lane => (p.2, p.1.1)) :=
    Lin.snd.pair (Lin.fst.comp Lin.fst)
  exact (u.lin_chamber.comp s).add (u.lin_write.comp
    (Lin.comp v.isLinear ((u.lin_source.comp s).pair (Lin.snd.comp Lin.fst))))

theorem lin_run : Lin (u.run v) := Picard.linear_respond (u.lin_jumpPure v)

end Motor

/-- Subregion for bootstrapping at a given drag `k`. -/
structure Region (M : Mesh T Place) (m : T → Motor c) (t : T) (S : Set Place)
    (k : ℝ) : Prop where
  lo : 0 ≤ k
  hi : k ≤ 0.3 * c.ω
  cover {q} : q ∈ S → M.live t q → ∃ U, q ∈ U ∧ U ⊆ S ∧
    (m t).Box U k ∧ M.Covers t U

/-- Preservation and coarse pricing of a primitive. -/
structure Flow (c : Chance) (M : Mesh T Place) (v : T → Valve)
    (k : ℝ) (a : T → EndData) : Prop where
  clean {g} : M.Lit g → M.Lit (fun t => v t (g t, a t))
  price {g t p} : M.Lit g → Price (p - (k + 0.002 * c.ω)) (g t) → Price p (a t) →
    Price p (v t (g t, a t))

/-- Record preconditions and fixed point. -/
structure Running (M : Mesh T Place) (m : T → Motor c) (v : T → Valve)
    (b : T → Lane) (a : T → EndData) (h : T → Lane) : Prop extends PureEngine M m where
  b_lit : M.Lit b
  clean : M.Lit h
  fluid : M.Lit (fun t => (m t).fluid (v t) (b t, a t) (h t))
  fixed (t) : h t = (m t).jumpPure (v t) (b t, a t) (h t)
  price {t p} : Price p (b t) → Price p (a t) → Price p (h t)
  rich (t) : ∃ p, Price p (h t)

variable {v : T → Valve} {a : T → EndData} {h b : T → Lane} {k : ℝ} {t : T}
variable [TransferTheory] [FilterTheory] [ArcTheory] [Bare.Theory]

namespace PureEngine
variable (r : PureEngine M m)
include r

theorem jump (f : Flow c M v k a) (hb : M.Lit b) (hh : M.Lit h) :
    M.Lit (fun t => (m t).jumpPure (v t) (b t, a t) (h t)) :=
  (r.chamber hh hb).add (r.toEngine.write (f.clean (r.source hh hb)))

variable {S : Set Place} {p : ℝ}

/-- Local pricing from a box. -/
theorem costs [SW.Theory] (s : Region M m t S k) (hh : M.Lit h) (hb : M.Lit b)
    (ph : Paid S (p + k) (h t)) (pb : Paid S (p - (m t).ν + 0.0001 * c.ω) (b t)) :
    Paid S (p + 0.602 * c.ω) ((m t).chamber (h t) (b t)) ∧
    Paid S p ((m t).source (h t) (b t)) := by
  have x := r.chamber hh hb
  simp only [Paid, ← forall_and]
  intro q hq
  by_cases d : M.live t q
  · obtain ⟨U, hu, i, box, cov⟩ := s.cover hq d
    have u := box.charge (cov.hol hh.vis) (cov.hol x.vis)
      (fun _ g => ph _ (i g)) (fun _ g => pb _ (i g))
    exact ⟨u.1 q hu, u.2 q hu⟩
  · rw [x.blank d, (r.source hh hb).blank d]
    exact ⟨.zero, .zero⟩

omit [TransferTheory] [FilterTheory] [Bare.Theory] [ArcTheory] in
theorem freq_nn (t) : 0 ≤ (m t).ν := by
  have hp := r.pos
  unfold Motor.ν brassFee
  split <;> positivity

omit [TransferTheory] [FilterTheory] [Bare.Theory] in
theorem write_paid {y} (hy : M.Lit y) (py : Paid S p (y t)) :
    Paid S p ((m t).write (y t)) := by
  intro q hq
  by_cases d : M.live t q
  · exact (r.here d).write (py q hq)
  · rw [(r.toEngine.write hy).blank d]
    exact .zero

omit [TransferTheory] [FilterTheory] [Bare.Theory] in
theorem read_paid (hh : M.Lit h) (ph : Paid S p (h t)) :
    Paid S p ((m t).read (h t)) := by
  intro q hq
  by_cases d : M.live t q
  · exact (r.here d).read (ph q hq)
  · rw [(r.toEngine.read hh).blank d]
    exact .zero

variable [SW.Theory]

/-- Local price step. The caller handles the primitive. -/
theorem step (s : Region M m t S k) (hh : M.Lit h) (hb : M.Lit b)
    (ph : Paid S (p - 0.002 * c.ω) (h t))
    (pb : Paid S (p - k - (m t).ν - 0.001 * c.ω) (b t))
    (y : M.Lit (fun t => (m t).fluid (v t) (b t, a t) (h t)))
    (lift : Paid S (p - (k + 0.002 * c.ω)) ((m t).source (h t) (b t)) →
      Paid S p ((m t).fluid (v t) (b t, a t) (h t))) :
    Paid S p ((m t).jumpPure (v t) (b t, a t) (h t)) := by
  have u := r.costs (p := p - (k + 0.002 * c.ω)) s hh hb
    (ph.mono (by karith)) (pb.mono (by karith [r.pos]))
  exact fun q hq => ((u.1 q hq).mono (by karith [r.pos, s.hi])).add
    (r.write_paid y (lift u.2) q hq)

private theorem small (s : Region M m t Set.univ k) (hb : M.Lit b) (hh : M.Lit h)
    (f : Flow c M v k a) (pb : Price p (b t)) (pa : Price p (a t))
    (ph : Price (p - 0.002 * c.ω) (h t)) :
    Price p ((m t).jumpPure (v t) (b t, a t) (h t)) := by
  have g := r.source hh hb
  refine (r.step s hh hb (.of_price ph) (.of_price (pb.mono ?_)) (f.clean g)
    (fun pg => .of_price (f.price g pg.price pa))).price
  karith [r.freq_nn t, r.pos, s.lo]

theorem solve (s : ∀ t, Region M m t Set.univ k) (hb : M.Lit b)
    (f : Flow c M v k a) (z : Flow c M v k (fun _ => 0))
    (init : ∀ t, Price p (b t) ∧ Price p (a t)) :
    Running M m v b a (fun t => (m t).run (v t) (b t, a t)) := by
  have cheap {t p} (bp : Price p (b t)) (ap : Price p (a t)) :
      Price p ((m t).jumpPure (v t) (b t, a t) 0) := by
    have u := r.small (s t) hb .zero f bp ap .zero
    exact u
  have seed (t) := cheap (init t).1 (init t).2
  have w : Picard.Ready M (fun t => (m t).jumpPure (v t) (b t, a t)) (0.002 * c.ω) := {
    keep := r.jump f hb
    small := fun t => ⟨p, seed t⟩
    uniform := ⟨p, fun t _ => seed t⟩
    lip := by
      intro h g hh hg t p hp
      let J := Function.uncurry ((m t).jumpPure (v t))
      have u : Lin J := (m t).lin_jumpPure _
      change Price _ (J ((b t, a t), h t) - J ((b t, a t), g t))
      rw [← u.map_sub, Prod.mk_sub_mk, sub_self]
      have hq := r.small (s t) .zero (hh.sub hg) z .zero .zero
        (hp.mono (add_sub_cancel_right p (0.002 * c.ω)).le)
      unfold J
      exact hq
    gain := by karith [r.pos]
  }
  exact ⟨r, hb, w.lit, f.clean (r.source w.lit hb), w.fixed,
    fun pb pa => w.price (cheap pb pa),
    fun t => ⟨p, w.price (seed t)⟩⟩

end PureEngine

namespace Running
variable (r : Running M m v b a h)
include r

theorem X : M.Lit (fun t => (m t).chamber (h t) (b t)) :=
  r.toPureEngine.chamber r.clean r.b_lit

theorem source : M.Lit (fun t => (m t).source (h t) (b t)) :=
  r.toPureEngine.source r.clean r.b_lit

omit [TransferTheory] [FilterTheory] [Bare.Theory] in
theorem read : M.Lit (fun t => (m t).read (h t)) :=
  r.toEngine.read r.clean

variable [SW.Theory]

section
omit [TransferTheory] [FilterTheory] [Bare.Theory]

theorem read_eq (t) :
    (m t).read (h t) = (m t).fluid (v t) (b t, a t) (h t) := by
  funext q
  by_cases d : M.live t q
  · conv => lhs; rw [r.fixed]
    exact ((r.here d).toFrameAt.compose _ _ _).2
  · exact (r.read.blank d).trans (r.fluid.blank d).symm

theorem split (t) :
    h t = (m t).chamber (h t) (b t) + (m t).write ((m t).read (h t)) := by
  rw [r.read_eq]; exact r.fixed t

omit [ArcTheory] in
theorem slice (t q) : ((m t).G q).slice (h t q) := by
  by_cases d : M.live t q
  · rw [r.fixed]
    exact ((r.here d).toFrameAt.compose _ _ _).1
  · rw [r.clean.blank d]
    exact SW.slice_zero _

/-- Criterion for solving the test equation with given transverse feed. -/
theorem test {q} (d : M.live t q) (yt : Tape)
    (law : (m t).wind ((m t).read (h t)) q = (m t).source (h t) (b t) q + yt q) :
    ((m t).G q).test
      (c.lin (m t).Λ (m t).p (h t) q + b t q - (m t).feed yt q) = 0 := by
  have g := r.local_pure d
  refine (g.toFrameAt.compress_test g.mode g.fast.ne_zero (r.slice t q)
    ⟨_, r.clean.hol t q⟩ g.hol _ _).mpr ⟨congrFun (r.split t) q, ?_⟩
  rw [(m t).mix_chamber _ _ (r.split t), Pi.sub_apply, law, add_sub_cancel_left]

end

variable {S : Set Place} {p : ℝ}

/-- Bootstrapping prices on a local region by a primitive estimate. -/
theorem paid (s : Region M m t S k) (pb : Paid S (p - k - (m t).ν - 0.001 * c.ω) (b t))
    (lift : ∀ w ≤ p, Paid S (w - (k + 0.002 * c.ω)) ((m t).source (h t) (b t)) →
      Paid S w ((m t).read (h t))) :
    Paid S p (h t) := by
  obtain ⟨u, init⟩ := r.rich t
  refine Paid.boost (e := 0.002 * c.ω) ⟨u, .of_price init⟩ (by karith [r.pos]) ?_
  intro w wp val
  rw [r.fixed]
  exact r.toPureEngine.step s r.clean r.b_lit val (pb.mono (by karith [wp])) r.fluid
    (by rw [← r.read_eq]; exact lift w wp)

end Running
end Ext.D.F.ED
end

/-! ## Conjugation -/

namespace Ext.D.F.ED
open scoped Matrix ComplexConjugate
open ZoomCalc T.Glide Spool

variable [Request] [Design] [Forecast] [Zoom]

omit [Request] [Design] [Forecast] in
theorem barLane_add (f g : Lane) : barLane (f + g) = barLane f + barLane g :=
  funext fun q => map_add Pit.barM (f q) (g q)

private theorem conjugate (c : Chance) (q l x y z) :
    Pit.barM (Bare.linear l (c.volume q) (c.spot q) (x, y, z)) =
    Bare.linear (conj l) (c.volume q) (c.spot q)
      (Pit.barM x, fun i => Pit.barM (y i), fun i j => Pit.barM (z i j)) := by
  have e := Bare.linear_conj l (c.volume q) (c.spot q) (x, y, z)
  rw [Chance.volume_conj, Chance.flip_spot] at e
  exact e

namespace Motor
variable {c : Chance} (m n : Motor c)

structure Bars : Prop where
  Λ : conj m.Λ = n.Λ
  p : n.p = -m.p
  τ (q) : conj (m.τ q) = -n.τ q
  side : n.side = m.side
  resonates : n.resonates = m.resonates

theorem clear (q) :
    Pit.Clear (m.G q).g (m.G q).u (m.G q).E (m.P q) :=
  Pit.Clear.ofK (c.gp q) _ _ (m.p q)

theorem phase (q i) : conj (m.P q i) = m.P q i := KC.conj_ofK _

theorem vol (q) : conj (m.G q).μ = (m.G q).μ := KC.conj_ofK _

theorem boost (q i) : conj (((m.G q).u *ᵥ m.P q) i) = ((m.G q).u *ᵥ m.P q) i := by
  simp [G, gauge, Matrix.mulVec, dotProduct, phase]

namespace Bars
variable {m n} (s : m.Bars n) (q : Place)
include s

theorem gauge : n.G q = m.G q := by simp [G, s.side]

theorem phase : n.P q = -m.P q := by
  funext i
  simp [P, s.p]

theorem speed (i) : conj (m.speed q i) = n.speed q i := by
  rw [Motor.speed, map_div₀, boost, s.τ, Motor.speed, s.gauge, s.phase, Matrix.mulVec_neg,
    Pi.neg_apply, neg_div, div_neg]

theorem back : conj (m.B q) = -n.B q := by
  rw [Motor.B, Motor.B, (m.clear q).conj_gain, s.gauge, s.phase, Pit.gain_neg, neg_neg]

theorem coef : conj (m.d q) = n.d q := by
  rw [Motor.d, map_mul, vol, map_pow, s.back, neg_sq, Motor.d, s.gauge]

theorem gauge_gain : conj ((m.G q).gain (m.τ q)) = (n.G q).gain (n.τ q) := by
  simp [Gauge.gain, s.τ, s.gauge, vol, map_ofNat]

theorem barQ : Pit.barV (m.Q q) = -n.Q q := by
  rw [Q, Q, s.resonates]
  split
  · rw [Pit.barV_smul, s.back, neg_smul, s.phase, s.gauge, (m.clear q).bar_nullify]
  · rw [(m.clear q).phase, s.phase, neg_neg]

theorem shift (i f) : barLane (m.shift i f) = n.shift i (barLane f) := by
  funext x
  change Pit.barM (m.shift i f x) = _
  rw [Motor.shift, map_add, Pit.barM_smul, map_mul, KC.conj_I, m.phase,
    diff, Total.map_diff, Motor.shift, s.phase, Pi.neg_apply, mul_neg, neg_mul]; rfl

theorem plane (h : KM) (i j) :
    Pit.barM (EE.plane (m.Q q) h i j) = EE.plane (n.Q q) (Pit.barM h) i j := by
  simp [EE.plane, Pit.barM_smul, ← Pit.barV_entry (m.Q q), s.barQ]

theorem tail (h) :
    barLane (m.tail h) = n.tail (barLane h) := by
  funext x
  change Pit.barM (m.tail h x) = _
  rw [Motor.tail, Motor.tail, linear, jet, sheet, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero,
    sub_zero, conjugate, s.Λ, linear, jet, sheet, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero]
  congr 1
  refine Prod.ext rfl (Prod.ext (funext fun i => congrFun (s.shift i h) x)
    (funext fun i => funext fun j => ?_))
  change Pit.barM (m.shift i (m.shift j h) x - _) = n.shift i (n.shift j (barLane h)) x - _
  rw [map_sub, s.plane, ← s.shift, ← s.shift]
  rfl

theorem off (b) : barLane (m.off b) = n.off (barLane b) := by
  funext x
  change Pit.barM (m.off b x) = _
  rw [Motor.off, (m.clear x).bar_off, s.coef, Motor.off, s.phase, s.gauge]
  rfl

theorem compress (b) : barLane (m.compress b) = n.compress (barLane b) := by
  funext x
  change Pit.barM (m.compress b x) = _
  rw [Motor.compress, (m.clear x).bar_compress, s.coef, Motor.compress, s.phase, s.gauge]
  rfl

theorem read (h) : star (m.read h) = n.read (barLane h) := by
  funext x
  rw [Motor.read, s.gauge]
  exact (m.clear x).bar_read _

theorem write (y) : barLane (m.write y) = n.write (star y) := by
  funext x
  rw [Motor.write, s.phase, s.gauge]
  exact (m.clear x).bar_write _

theorem feed (y) : barLane (m.feed y) = n.feed (star y) := by
  funext x
  rw [Motor.feed, Gauge.feed, ← s.gauge_gain, s.phase, s.gauge]
  exact (m.clear x).bar_feed _ _

theorem ears (b) : star (m.ears b) = n.ears (barLane b) := by
  funext x
  rw [Motor.ears, Gauge.ears, ← s.gauge_gain, s.phase, s.gauge]
  exact (m.clear x).bar_ears _ _

theorem wind (y) : star (m.wind y) = n.wind (star y) := by
  funext x
  change Pit.barV (m.wind y x) = _
  rw [Motor.wind, Motor.wind, s.side]
  split <;> simp only [add_zero, map_add, Pit.barV_smul, s.speed, diff, Total.map_diff] <;> rfl

theorem chamber (h b) :
    barLane (m.chamber h b) = n.chamber (barLane h) (barLane b) := by
  rw [Motor.chamber, s.compress, barLane_add, s.tail]; rfl

theorem gust (y) : star (m.gust y) = n.gust (star y) := by
  rw [Motor.gust, star_sub, s.ears, s.tail, s.write, s.wind]; rfl

theorem source (h b) :
    star (m.source h b) = n.source (barLane h) (barLane b) := by
  rw [Motor.source, star_neg, star_add, star_add, s.ears, s.ears, s.tail,
    s.chamber, s.gust, s.read]; rfl

theorem skip (b) : barLane (m.skip b) = n.skip (barLane b) := by
  suffices e : ∀ h, barLane (m.jump b h) = n.jump (barLane b) (barLane h) from
    funext fun _ => Picard.respond_map Pit.barM (fun h => congrFun (e h)) _
  intro h
  rw [jump, s.off, barLane_add, s.tail]
  rfl

theorem run (v : Valve) (hv : ∀ g a, star (v (g, a)) = v (star g, star a)) (b a) :
    barLane (m.run v (b, a)) = n.run v (barLane b, star a) := by
  suffices e : ∀ h, barLane (m.jumpPure v (b, a) h) =
      n.jumpPure v (barLane b, star a) (barLane h) from
    funext fun _ => Picard.respond_map Pit.barM (fun h => congrFun (e h)) _
  intro h
  rw [jumpPure, barLane_add, s.chamber, s.write, fluid, hv, s.source]
  rfl

end Bars
end Motor

/-! ## Arc extensions -/

variable {r : Road} {ℓ : r.r.Label} {n : ℕ}

omit [Request] [Design] [Forecast] in
private theorem spot {V : Type} [AddCommGroup V] [Module K V] {G : Prop}
    {x y : V} {k : K} (h : x ≠ 0 → G) (j : y ≠ 0 → G) : x - k • y ≠ 0 → G := by
  intro u
  by_cases a : y = 0
  · exact h (by simpa [a] using u)
  · exact j a

theorem Input.axpy {b a b' a'} (i : Input r ℓ n b a) (j : Input r ℓ n b' a') (k : K) :
    Input r ℓ n (b - k • b') (a - k • a') where
  cap := i.cap
  hard := i.hard
  allowed := i.allowed
  bed := {
    bed := spot i.bed.bed j.bed.bed
    live := spot i.bed.live j.bed.live
    hol hb := (i.bed.hol hb).sub ((Hol.const k).smul (j.bed.hol hb))
    period u v _ := by simp [i.bed.period u v, j.bed.period u v] }
  trace ne e := {
    inner := spot (i.trace ne e).inner (j.trace ne e).inner
    hol p x := ((i.trace ne e).hol p x).sub ((Hol.const k).smul ((j.trace ne e).hol p x))
    period u v _ := by simp [(i.trace ne e).period u v, (j.trace ne e).period u v] }
  launch ne e := {
    bed := spot (i.launch ne e).bed (j.launch ne e).bed
    live := spot (i.launch ne e).live (j.launch ne e).live
    hol p x := ((i.launch ne e).hol p x).sub ((Hol.const k).smul ((j.launch ne e).hol p x))
    period u _ := by simp [(i.launch ne e).period u, (j.launch ne e).period u] }
  lifts_b := i.lifts_b.sub ((LiftsOn.const k).smul j.lifts_b)
  lifts_a := i.lifts_a.sub ((LiftsOn.const k).smul j.lifts_a)
  rich := by
    obtain ⟨p, p₁, p₂⟩ := i.rich
    obtain ⟨q, q₁, q₂⟩ := j.rich
    obtain ⟨x, kx⟩ := PriceFinite.exists_price k
    exact ⟨min p (x + q),
      fun z => ((p₁ z).mono (min_le_left ..)).sub ((kx.smul (q₁ z)).mono (min_le_right ..)),
      fun z => ((p₂ z).mono (min_le_left ..)).sub ((kx.smul (q₂ z)).mono (min_le_right ..))⟩

private def listen (z : Place × Slice) : Drive →ₗ[K] KM × Amp where
  toFun d := (d.1 z.1, d.2 z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A linear readout admitting a price bound on valid inputs transports arcs. -/
theorem arc_response [ArcTheory] {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (L : Drive →ₗ[K] A)
    (price : ∀ d : Drive, Input r ℓ n d.1 d.2 → ∀ p, Earn p d.1 → Earn p d.2 → Price p (L d))
    (d : K → Drive) (ok : ∀ t ∈ delta, Input r ℓ n (d t).1 (d t).2)
    (b : ∀ q, Arc fun t => (d t).1 q) (a : ∀ q, Arc fun t => (d t).2 q) :
    Arc fun t => L (d t) := by
  refine arc_of_linear (f := fun z t => listen z (d t))
    (fun _ => (.pair (b _) (a _))) (fun t ht => ?_) (fun p => ⟨p, ?_⟩)
  · obtain ⟨p, p₁, p₂⟩ := (ok t ht).rich
    exact ⟨p, fun z => .pair (p₁ _) (p₂ _)⟩
  intro m t u c ht hu _ cheap
  let y (s : Finset (Fin m)) := d t - ∑ j ∈ s, c j • d (u j)
  have valid (s) : Input r ℓ n (y s).1 (y s).2 := by
    induction s using Finset.induction_on with
    | empty => simpa [y] using ok t ht
    | insert j s hj g =>
      simp only [y, Finset.sum_insert hj, sub_add_eq_sub_sub_swap]
      exact g.axpy (ok _ (hu j)) (c j)
  have py (z) : Price p (listen z (y Finset.univ)) := by
    simpa only [y, map_sub, map_sum, map_smul] using cheap z
  have e := price _ (valid Finset.univ) p
    (fun q => (py (q, 0)).1) (fun q => (py (0, q)).2)
  simpa only [y, map_sub, map_sum, map_smul] using e

theorem Slate.arc [ArcTheory] (s : Slate r) {Λp}
    (good : ∀ {b a}, Input r ℓ n b a → Light r ℓ n b a (s.h ℓ b a) (s.z ℓ b a) Λp)
    {b : K → Lane} {a : K → EndData} (ok : ∀ t ∈ delta, Input r ℓ n (b t) (a t))
    (bb : ∀ q, Arc fun t => b t q) (aa : ∀ q, Arc fun t => a t q) :
    (∀ q, Arc fun t => s.h ℓ (b t) (a t) q) ∧
    ∀ d q, Arc fun t => s.z ℓ (b t) (a t) d q := by
  let L := (s.solve ℓ).restrictScalars K
  let f t := (b t, a t)
  constructor
  · intro q
    let T := (LinearMap.proj q).comp ((LinearMap.fst ..).comp L)
    exact arc_response T (fun _ i _ h g => ((good i).price h g).1 q) f ok bb aa
  · intro d q
    let T := (LinearMap.proj q).comp ((LinearMap.proj d).comp ((LinearMap.snd ..).comp L))
    exact arc_response T (fun _ i _ h g => ((good i).price h g).2 d q) f ok bb aa

end Ext.D.F.ED

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
