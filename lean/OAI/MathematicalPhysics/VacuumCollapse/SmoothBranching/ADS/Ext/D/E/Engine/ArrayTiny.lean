module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArrayMint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineArrayFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineArrayGlaze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHullArc

/-!
# Cartesian moves at small scales in an office

For axial acquisition in ADS dann. We require translation stability
of a grammar already imposing the regularity and slot criteria, also
through brush restrictions in idle. We deduce it from canvas
compatibility of shifts, yaw adjustment criteria and the ability to
localize E slot factors on micro-boxes.

General tricks for propagating linear criteria along regular arcs:
sample, move inside the arc by Taylor and then use closedness.
Also under displacement that varies from point to point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw Aurora
open scoped ComplexConjugate

open scoped ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

section
variable [Request] [Design] [Forecast] [Size] {b : Place.Book}
namespace Office

variable (o : Office b) (s : Show o.toJar) (τ : Season)

/-- The minted setup, with warm micro-localization. -/
structure Tart : Prop extends o.Mint s τ where
  warm : G.Wx.Covers (G.Wx.warm b.yr) (o.scopes s τ)
  folder : ∃ D : b.Folder, D.Buffered
  light {X Y} : b.Boxlet X Y → b.Lit Y

/-- Setup for tiny translations. -/
structure Slap : Prop extends o.Tart s τ where
  wide : s.program.stage = .idle → ∀ ⦃f⦄, o.good s τ f → UniformZ o.wide f
  dx : s.program.stage = .idle → ∀ ⦃f⦄, o.good s τ f → ∀ j, o.good s τ (Site.dx j f)
  vivid : s.program.stage = .idle → ∀ ⦃d l⦄, CartInt l → s.Admits d l →
    o.dyeG d l.2 ≠ 0
  slip : ∃ v, ∀ ⦃h⦄, Price v h → s.Slips h
  jitter : ∃ v, ∀ ⦃h⦄, Price v h → o.Jitter h

/-! ## Micro-localization principle -/

/-- One micro-box patch; local Glaze factors can be used on this patch. -/
structure Cutout (β : K4 → KC) : Prop where
  lit {X} : β X ≠ 0 → b.Lit X
  diameter {X Y} : β X ≠ 0 → β Y ≠ 0 → b.Boxlet X Y
  cool : o.Cool s τ (fun p => β p.2)
  glaze {X} : β X ≠ 0 → ∀ ⦃z⦄, b.Glaze X z → o.Cool s τ (fun p => β p.2 * z p)

variable {o s τ}

theorem Tart.cutout (h : o.Tart s τ)
    {D : b.Folder} (buffer : D.Buffered) {X t} (lit : b.Lit X) (nz : D.β t X ≠ 0) :
    o.Cutout s τ (D.β t) := by
  have light {Y} (n : D.β t Y ≠ 0) : b.Lit Y := h.light (D.diameter lit nz n)
  have diam {Y Z} (n : D.β t Y ≠ 0) (m : D.β t Z ≠ 0) :=
    D.diameter (light n) n m
  have zero : UniformZ o.wide (0 : Air × K4 → KC) :=
    ⟨.const _, fun _ _ _ _ => Arc.const 0⟩
  refine ⟨light, diam, ?_, fun {Y} n {z} g => ?_⟩
  · exact h.of_dark (((LiftsOn.const t).pair (.snd .id)).post D.lift)
      ((D.test lit nz).mono h.warm) zero (fun p d => not_ne_iff.mp (d <| light ·))
  refine h.of_dark (buffer (light n) n g.lift) ?_ zero (fun p d => ?_)
  · apply G.Wx.Test.mono _ h.warm
    intro r hr a p hp
    by_cases hit : ∃ u ∈ delta, D.β t (b.ann.pocketChart (p u)) ≠ 0
    · obtain ⟨u, hu, m⟩ := hit
      exact (D.test lit nz hr hp).mul (g.arc hr hp ⟨_, hu, diam n m⟩)
    · push Not at hit
      refine (Arc.const 0).congr ?_
      intro u hu
      simp [Function.curry, hit u hu]
  · rw [not_ne_iff.mp (d <| light ·), zero_mul]; rfl

/-- To test a liftable output supported on lit points, one can
micro-localize. -/
theorem Tart.patch (h : o.Tart s τ) (idle : s.program.stage = .idle)
    {v : Film b.page} (lift : Lifts v)
    (lit : ∀ a k X, v (a, k, X) ≠ 0 → b.Lit X)
    (glue : ∀ β, o.Cutout s τ β → o.good s τ (fun p => β p.2.2 * v p)) :
    o.good s τ v := by
  obtain ⟨D, bfr⟩ := h.folder
  let := D.finite
  let F t (_ : Unit) p := D.β t p.2.2 * v p
  have st : Hull.Stable (o.good s τ).unit := (h.brush idle).stable
  have eq : v = fun p => ∫ᶻ t, F t () p ∂D.μ := by
    funext p
    unfold F
    trans (∫ᶻ t, D.β t p.2.2 ∂D.μ) * v p
    swap; · exact map_integralZ _ _ ((LinearMap.mul K KC).flip (v p))
    by_cases n : v p = 0
    · rw [n, mul_zero]
    · rw [D.total (lit _ _ _ n), one_mul]
  rw [eq]
  refine st.integral ?_ ?_
  · exact fun _ => ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd.snd).post D.lift).mul
      (LiftsOn.id.snd.post lift)
  · intro t _
    by_cases z : F t = 0
    · rw [z]; exact st.zero
    obtain ⟨_, u⟩ := Function.ne_iff.mp z
    obtain ⟨p, n⟩ := Function.ne_iff.mp u
    exact glue _ (h.cutout bfr (lit _ _ _ (right_ne_zero_of_mul n)) (left_ne_zero_of_mul n))

end Office
end

/-! ## General propagation criterion -/

namespace Space

section
variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [GenericTheory] [IntegrationTheory]

private theorem boxBound {f : X → KC} (lift : Lifts f) (q : ℝ) :
    ∃ p, ∀ x, Price q x → Price p (f x) := by
  classical
  have bound : BoundSupportZ (fun x : X => if Price q x then (1 : ℕ) else 0) :=
    ⟨q, by simp⟩
  obtain ⟨_, b, _, g⟩ := hasCompactSupportZ_iff_bound.mpr bound
  obtain ⟨p, h⟩ := b.exists_price_image (lift.restrict _)
  exact ⟨p, fun x hx => h x (g x trivial (by simp [hx]))⟩

variable [ArcTheory] {P : Space X} {w : ℝ}

/-- If all Taylor coefficients are good, then so is a signal obtained
by sampling with a good time variable close enough to zero. Liftability
lets us control the Taylor errors uniformly on small boxes. -/
private theorem Full.eval (h : P.Full w) {f : K → X → KC}
    (lift : Lifts (Function.uncurry f))
    (arc : ∀ x, Arc (fun t => f t x))
    (coeff : ∀ n, P (fun x => coeffZ (fun t => f t x) n))
    {t : X → K} (arg : P (fun x => t x)) (small : High 0 t) :
    P (fun x => f (t x) x) := by
  obtain ⟨r, r0, tr⟩ := small
  refine Hull.Stable.approx h.stable (f := fun _ x => f (t x) x) ?_
  intro _ p q
  obtain ⟨s, b⟩ := boxBound lift (min 0 q)
  obtain ⟨n, hn⟩ := exists_nat_gt ((p - s) / r)
  rw [div_lt_iff₀ r0] at hn
  have pow (i : ℕ) : P (fun x => (t x ^ i : K)) := by
    induction i with
    | zero =>
      simp only [pow_zero, KC.ofK_one]
      exact h.one
    | succ i ih =>
      simp only [pow_succ, KC.ofK_mul]
      exact h.mul ih arg
  refine ⟨∑ i ∈ Finset.range n, fun _ x => t x ^ i • coeffZ (fun u => f u x) i,
    Hull.Stable.sum h.stable ?_, ?_⟩
  · intro i _
    simp only [Algebra.smul_def]
    exact h.mul (pow i) (coeff i)
  · intro _ _ x hx
    simp only [Finset.sum_apply]
    exact ((arc x).price_sub_sum_range (fun u hu => b (u, x) (price_prod_iff.mpr
      ⟨(mem_delta.mp hu).price.mono (min_le_left ..), hx.mono (min_le_right ..)⟩))
      r0 (tr x) n).sub_symm.mono (by linarith)

end

variable {i : Type} [Finite i] {w : ℝ} {P : Space (Site i)} {f : Site i → KC}

omit [Finite i] in
private theorem slice (h : UniformZ w f) (a k x) :
    Hol (fun z => f (a, k, z)) (disc w x) :=
  fun _ g m => h.hol (a, k, x)
    ((Arc.const a).pair ((Arc.const k).pair g)) (fun _ t => by
      rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, m t⟩)

variable [ArcTheory]

/-- Translation criterion implies closure under spatial derivatives. -/
theorem Translating.dx [HullTheory] (tr : P.Translating) (h : P.Full w)
    (hf : P f) (j) : P (Site.dx j f) := by
  obtain ⟨v, move⟩ := tr
  have h0 := Hull.Stable.hol_difZ h.stable (r := max v w) (a := (0 : K4))
    (F := fun t _ (p : Site i) => f (p.1, p.2.1, p.2.2 + t)) (fun t ht => move hf t (by
      obtain ⟨_, l, h⟩ := ht
      simpa only [sub_zero] using h.mono ((le_max_left _ _).trans l.le))) (by
        rintro _ ⟨a, k, x⟩ _ g m
        refine slice (h.width hf) a k x ((Arc.const x).add g) ?_
        intro t ht
        have hi := mem_disc.mp (m ht)
        rw [mem_disc, add_sub_cancel_left]; rw [sub_zero] at hi
        exact hi.mono (le_max_right ..)) (Pi.single j 1)
  change P _ at h0
  refine Eq.mp (congrArg P (funext ?_)) h0
  rintro ⟨a, k, x⟩
  dsimp only [Site.dx]
  rw [← difZ_line]
  simp only [zero_add]
  exact difZ_line (f := fun z => f (a, k, z))

namespace Full
variable (h : P.Full w) (dx : ∀ ⦃f⦄, P f → ∀ j, P (Site.dx j f))
include h dx

section
omit [Finite i]
omit dx [ArcTheory] in
private theorem scalar (r : K) (hf : P f) : P (fun x => r • f x) := by
  simp only [← algebraMap_smul KC r]
  exact Hull.Stable.smul h.stable _ (f := fun _ => f) hf

private theorem all_dir (hf : P f) (e : K4) :
    P (fun p => difZ (fun z => f (p.1, p.2.1, z)) p.2.2 e) := by
  let F j (_ : Unit) p := e j • Site.dx j f p
  have g : P.unit (∑ j, F j) := Hull.Stable.sum h.stable
    (fun j _ => scalar h _ (dx hf j))
  refine Eq.mp (congrArg P (funext ?_)) g
  intro p
  simp only [Finset.sum_apply, F, Site.dx]
  have a : HolAt (fun z => f (p.1, p.2.1, z)) p.2.2 := ⟨_, slice (h.width hf) ..⟩
  simp only [← a.difZ_dir_smul, ← Pi.single_smul, smul_eq_mul, mul_one,
    ← a.difZ_dir_sum, Finset.univ_sum_single]

private theorem iter (hf : P f) (e : K4) (n : ℕ) :
    P (fun p => iterZ n (fun t : K => f (p.1, p.2.1, p.2.2 + t • e)) 0 (fun _ => 1)) := by
  induction n generalizing f with
  | zero =>
    simpa only [iterZ_zero, zero_smul, add_zero] using hf
  | succ n ih =>
    have g := ih (all_dir h dx hf e)
    simp only [iterZ_succ']
    refine Eq.mp (congrArg P (funext ?_)) g
    intro p
    refine congrArg (fun φ => iterZ n φ 0 _) (funext ?_)
    intro y
    symm; rw [← difZ_line]
    simp only [smul_eq_mul, mul_one, add_smul, ← add_assoc]
    exact difZ_line (f := fun z => f (p.1, p.2.1, z))

end

private theorem move [GenericTheory] [IntegrationTheory] (hf : P f)
    {e : K4} (he : Price w e) {t : K} (ht : High 0 t) :
    P (fun p => f (p.1, p.2.1, p.2.2 + t • e)) := by
  refine h.eval (f := fun t p => f (p.1, p.2.1, p.2.2 + t • e))
    ?_ (fun p => (slice (h.width hf) _ _ _).line he)
    (fun n => scalar h _ (iter h dx hf e n)) ?_ ?_
  · exact (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.fst.pair
        (LiftsOn.id.snd.snd.snd.add (LiftsOn.id.fst.smul (.const e))))).post (h.width hf).lifts
  · have g := scalar h t h.one
    simpa only [Pi.one_apply, Algebra.smul_def, mul_one] using! g
  · obtain ⟨_, l, h⟩ := ht
    exact ⟨_, l, fun _ => h⟩

private theorem translate [GenericTheory] [IntegrationTheory] (hf : P f)
    {v : K4} (hv : Price (w + 1) v) :
    P (fun p => f (p.1, p.2.1, p.2.2 + v)) := by
  have g := move h dx hf (e := mon (-1) • v)
    (((Price.mon _).smul hv).mono (by linarith))
    ((Price.mon 1).high zero_lt_one)
  rw [mon_neg] at g; simp only [smul_inv_smul₀ (mon_pos _).ne'] at g
  exact g

end Full
end Space

variable [Request] [Design] [Forecast] [Size] {b : Place.Book}

/-! ## Translation in the office -/

namespace Office.Slap

variable {o : Office b} {s : Show o.toJar} {τ : Season} (h : o.Slap s τ)
variable [Place.Socket] {f : Film b.page}

section
variable {v : K4}

def shift (f : Film b.page) (v : K4) : Film b.page :=
  fun p => f (p.1, p.2.1, p.2.2 + v)

theorem seat_shift (d l) : seat (shift f v) d l = seat f (d.slide v) l := rfl

theorem slide (sv : s.Slips v) (hf : s.canvas.Holds f) :
    s.canvas.Holds (shift f v) where
  regular := by
    have w := hf.regular.width
    refine ⟨⟨?_, ?_⟩, fun a X => hf.regular.loop a (X + v)⟩
    · exact (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        (LiftsOn.id.snd.snd.add (.const v)))).post w.lifts
    · intro p g arc mem
      refine w.hol (p.1, p.2.1, p.2.2 + v) (arc.fst.pair
        (arc.snd.fst.pair (arc.snd.snd.add (.const v)))) ?_
      intro t ht
      have a := mem ht; rw [disc_prod, disc_prod] at a ⊢
      exact ⟨a.1, a.2.1, mem_disc.mpr (by rw [add_sub_add_right_eq_sub]; exact a.2.2)⟩
  carries i n := sv.back i (hf.carries i n)
  dry {X} d a θ θ' l i := hf.dry (mt (sv.lit X).mpr d) a θ θ' l i
  tunes {p} hp := by
    have eq : seat (shift f v) = (Hop.slide v).run (seat f) := by
      funext d l
      exact (one_mul _).symm
    rw [eq]
    exact (sv.safe hp).tunes (fun _ _ _ _ i n => hf.carries i n)
      (fun _ h _ => hf.tunes h)
end

variable (idle : s.program.stage = .idle) {e : Place.Code b.page K}
include h idle

/-! ## Moving in the pulse coordinate -/

omit h idle [Place.Socket] in
private theorem dyeG_still (o : Office b) (a θ θ' X g) :
    o.dyeG (a, θ, X) g = o.dyeG (a, θ', X) g := rfl

private theorem pulse_seat (hf : s.canvas.Holds f)
    {g : G.Head.Score b.page K} (hl : CartInt (e, g)) (a X)
    {u ξ : K → K} (arc : Arc ξ) (mem : Set.MapsTo ξ delta (disc s.x (ξ 0)))
    (yaw : b.Lit X → ∀ t ∈ delta, IntK (u t - ξ t)) :
    Arc (fun t => s.dyeE (o.ring a (u t) X) e * seat f (o.ring a (u t) X) (e, g)) := by
  by_cases lit : b.Lit X
  · let d t := o.ring a (u t) X
    let c := o.dyeG (d 0) g
    have col t : o.dyeG (d t) g = c := dyeG_still ..
    by_cases ne : c ≠ 0
    · obtain ⟨p, hp, eq⟩ := h.zone lit
      have pose : s.ZoomPose s.day d :=
        ⟨_, _, _, (G.Wx.Fair.const a).probe_const hp, arc, mem, fun t ht =>
          ⟨rfl, eq.symm, by
            change IntK (_ - o.yaw _ _ - (_ - o.yaw a X))
            rw [sub_sub_sub_cancel_right]
            exact yaw lit t ht⟩⟩
      have s_mem : s.motion d ∈ s.canvas.scans := .inl ⟨d, ⟨_, rfl, pose⟩, rfl⟩
      have ok : Arc (fun t => s.dyeE (d t) e * o.dyeG (d t) g * seat f (d t) (e, g)) :=
        hf.tunes s_mem (e, g) hl
      refine (ok.mul (.const c⁻¹)).congr (fun t _ => ?_)
      dsimp only; rw [col, mul_right_comm, mul_inv_cancel_right₀ ne]
    · refine (Arc.const 0).congr ?_
      intro t _
      have z : seat f (d t) (e, g) = 0 := by
        by_contra n
        exact ne (fun e => h.vivid idle hl (hf.carries hl n) ((col t).trans e))
      exact (mul_eq_zero_of_right _ z).symm
  · refine (Arc.const (seat f (a, 0, X) (e, g))).congr ?_
    intro t _
    dsimp only [Jar.ring]; rw [hf.dry lit a (u t - _) 0 _ hl]
    by_cases e0 : e = 0
    · rw [e0, h.dyeE, one_mul]
    have z : seat f (a, 0, X) (e, g) = 0 := by
      by_contra n
      have ag : s.Admits _ _ := hf.carries hl n
      obtain ⟨_, _, _, entry⟩ := ag.entry e0
      exact lit entry.lit
    rw [z, mul_zero]

local notation "row" => Brush.row (brush o s τ)

variable [FourierTheory]

/-- All E rows enjoy pulse-width on the day disc. -/
theorem pulse (hf : s.canvas.Holds f) (he : CartInt e) (a k X)
    {u ξ : K → K} (arc : Arc ξ) (mem : Set.MapsTo ξ delta (disc s.x (ξ 0)))
    (yaw : b.Lit X → ∀ t ∈ delta, IntK (u t - ξ t)) :
    Arc (fun t => row f e (u t) (a, k, X)) := by
  let d t := o.ring a (u t) X
  let z t g := s.dyeE (d t) e • slotE f (d t) e g
  have l := hf.regular.width.lifts
  have lz t : Lifts (z t) := (LiftsOn.const _).mul (lifts_slotE l _ _)
  have loop t : PeriodicZ (z t) := by
    intro g x hx; simp only [z, periodic_slotE hf.regular.loop _ _ g x hx]
  refine (arc_iff_fourierCoeffZ (fun t _ => lz t) (fun t _ => loop t)).mpr ?_ (gh k)
  intro g hg
  simp only [z, fourierCoeffZ_smul, coeff_slotE l]
  exact pulse_seat h idle hf (cartInt_prod.mpr ⟨he, hg⟩) a X arc mem yaw

variable [ArcTheory]

theorem pulse_congr (hf : s.canvas.Holds f) (he : CartInt e) (a k X)
    {u ξ} (yaw : b.Lit X → IntK (u - ξ)) :
    row f e u (a, k, X) = row f e ξ (a, k, X) := by
  -- The pulse test permits arbitrary turns; apply with a single exceptional point.
  classical
  let z t := if t = mon 1 then u else ξ
  have g := h.pulse idle hf he a k X (u := z) (Arc.const ξ)
    (fun _ _ => mem_disc_self) (fun l t _ => by
      dsimp only [z]; split
      · exact yaw l
      · rw [sub_self]; exact .zero)
  have t : mon 1 ∈ delta := mem_delta.mpr ((Price.mon _).high zero_lt_one)
  have eq : row f e (z (mon 1)) (a, k, X) = row f e ξ (a, k, X) := by
    refine g.eqOn_of_eventuallyEq (Arc.const _) ?_ t
    rw [Filter.EventuallyEq, eventually_nhdsZ_iff]
    refine ⟨2, fun x p => ?_⟩
    have n : x ≠ mon 1 := by
      rw [sub_zero] at p
      intro e; subst x
      exact (by norm_num : ¬(2 : ℝ) ≤ 1) ((ExactPrice.mon _).price_iff.mp p)
    simp only [z, ite_eq_right n]
  simpa only [z, ite_true] using eq

omit [Place.Socket] [FourierTheory] [ArcTheory] in
theorem full : (o.good s τ).Full o.wide :=
  ⟨(h.brush idle).stable, (h.brush idle).one, (h.brush idle).mul, fun g => h.wide idle g⟩

variable [GenericTheory] [IntegrationTheory] [HullTheory]

/-- Skew the row by tiny displacement and a regular pulse shift.
This is Taylor twice: translating any good input, via derivative
closure; and then moving in the pulse argument, via sampling. -/
theorem skew (hf : o.space s τ f) (he : CartInt e) (ξ : K)
    {v : K4} (pv : Price (o.wide + 1) v)
    {δ : Air × K4 → K} (w : UniformZ o.wide δ)
    (test : G.Wx.Test b.ann (G.Wx.warm b.yr) (Function.curry δ))
    (p : Price (o.wide + 1) δ) :
    o.good s τ (fun (a, k, X) => row f e (ξ + δ (a, X)) (a, k, X + v)) := by
  let M := mon o.wide
  let F (t : K) : Film b.page := fun q => row f e (ξ + t * M) (q.1, q.2.1, q.2.2 + v)
  have full := h.full idle
  have ok t : o.good s τ (F t) := full.translate (h.dx idle) (hf.2 idle e he _) pv
  have lift : Lifts (Function.uncurry F) := by
    have g := (h.brush idle).liftsOn_row (y := fun _ => f) (U := @Set.univ K)
      (fun _ _ => hf.1) (LiftsOn.id.snd.post hf.1.regular.width.lifts)
      (.const e) (fun _ _ => he) ((LiftsOn.const ξ).add (LiftsOn.id.mul (.const M)))
    unfold Function.uncurry at g
    exact g.comp (f := fun q : K × Site _ => (q.1, q.2.1, q.2.2.1, q.2.2.2 + v))
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.fst.pair
        (LiftsOn.id.snd.snd.snd.add (.const v))))) (fun _ _ => ⟨trivial, trivial⟩)
  have arc q : Arc (fun t => F t q) :=
    h.pulse idle hf.1 he _ _ _ ((Arc.const ξ).add (Arc.id.mul (.const M)))
      (fun t ht => by
        rw [mem_disc, zero_mul, add_zero, add_sub_cancel_left]
        exact ((mem_delta.mp ht).mul_price (Price.mon _)).mono (by simpa using h.width))
      (fun _ _ _ => by rw [sub_self]; exact .zero)
  let t (q : Site (Fin (G.dim b.page))) := M⁻¹ * δ (q.1, q.2.2)
  have done : o.good s τ (fun q => F (t q) q) := by
    apply full.eval lift arc
    · intro n
      exact Hull.Stable.arc_coeffZ full.stable (F := fun t _ => F t)
        (fun t _ => ok t) (fun _ => arc) _
    · have c : o.Cool s τ (fun z => δ z) := by
        refine ⟨⟨w.lifts.ofK, ?_⟩, fun _ r _ _ g => (test.mono h.warm r g).ofK⟩
        intro q _ a m
        exact (w.hol q a m).ofK
      simp only [t, KC.ofK_mul]
      exact Hull.Stable.smul full.stable _ (f := fun _ q => δ (q.1, q.2.2)) (h.blank idle c)
    · exact ⟨1, zero_lt_one, fun q =>
        ((ExactPrice.mon _).inv.price.mul (p (q.1, q.2.2))).mono (by linarith)⟩
  dsimp only [F, t] at done
  simp only [show ∀ x, M⁻¹ * x * M = x from fun x => by
    rw [mul_right_comm, inv_mul_cancel₀ (show M ≠ 0 from (mon_pos _).ne'), one_mul]] at done
  exact done

omit [GenericTheory] [IntegrationTheory] [HullTheory] in
private theorem ratio (hf : s.canvas.Holds f) (he : CartInt e)
    {v} (sv : s.Slips v)
    {δ : Air × K4 → K} (yaw : ∀ a X, b.Lit X →
      IntK (o.yaw a (X + v) - o.yaw a X - δ (a, X))) (ξ a k X) :
    let d : PixelSite := o.ring a ξ X
    row (shift f v) e ξ (a, k, X) =
      (s.dyeE d e * conj (s.dyeE (d.slide v) e)) *
        row f e (ξ + δ (a, X)) (a, k, X + v) := by
  intro d
  let u := ξ - o.yaw a X + o.yaw a (X + v)
  have turn : b.Lit (X + v) → IntK (u - (ξ + δ (a, X))) := by
    intro l
    rw [show u - (ξ + _) = o.yaw a (X + v) - o.yaw a X - δ (a, X) by unfold u; ring]
    exact yaw _ _ ((sv.lit X).mpr l)
  rw [← h.pulse_congr idle hf he a k _ turn]
  let d' : PixelSite := o.ring a u (X + v)
  change s.dyeE d e * slotE f (d.slide v) e (gh k) =
    _ * (s.dyeE d' e * slotE f d' e (gh k))
  have eq : d' = d.slide v := by
    dsimp only [d', d, PixelSite.slide, Jar.ring, u]; rw [add_sub_cancel_right]
  rw [eq, mul_assoc, ← mul_assoc (conj _)]
  unfold Show.dyeE
  rw [KC.conj_phase, ← KC.phase_add, neg_add_cancel,
    KC.phase_zero, one_mul]

omit idle in
theorem move {v} (pv : Price (o.wide + 1) v) (sv : s.Slips v) (j : o.Jitter v)
    (hf : o.space s τ f) : o.space s τ (shift f v) := by
  have slid := slide sv hf.1
  refine ⟨slid, fun idle e he ξ => ?_⟩
  obtain ⟨δ, w, test, p, yaw⟩ := j
  let u : Film b.page := fun q =>
    row f e (ξ + δ (q.1, q.2.2)) (q.1, q.2.1, q.2.2 + v)
  have good : o.good s τ u := h.skew idle hf he ξ pv w test p
  let z := row (shift f v) e ξ
  let fee (q : Air × K4) :=
    let d : PixelSite := o.ring q.1 ξ q.2
    s.dyeE d e * conj (s.dyeE (d.slide v) e)
  have eq q : z q = fee (q.1, q.2.2) * u q := h.ratio idle hf.1 he sv yaw ξ _ _ _
  change o.good s τ z
  by_cases e0 : e = 0
  · subst e
    have hz : z = u := by
      funext q
      rw [eq]
      dsimp only [fee]; rw [h.dyeE, h.dyeE, map_one, mul_one, one_mul]
    rw [hz]; exact good
  have reach (a k X) (n : z (a, k, X) ≠ 0) :
      b.Lit X ∧ b.Glaze X fee := by
    let d := o.ring a ξ X
    change s.dyeE d e * slotE (shift f v) d e (gh k) ≠ 0 at n
    obtain ⟨g, i, t⟩ := exists_seat_of_slotE slid.regular.width.lifts
      slid.regular.loop (right_ne_zero_of_mul n)
    have l : CartInt (e, g) := cartInt_prod.mpr ⟨he, i⟩
    have ai : s.Admits _ _ := slid.carries l t
    obtain ⟨_, _, _, entry⟩ := ai.entry e0
    exact ⟨entry.lit, sv.ratio idle (a := a) (X := X) (ξ := ξ) (l := (e, g)) l ai e0⟩
  refine h.patch idle ((h.brush idle).lifts_row slid he ξ) (fun _ _ _ n => (reach _ _ _ n).1) ?_
  intro β cut
  by_cases zero : (fun q : Site _ => β q.2.2 * z q) = 0
  · rw [zero]; exact Hull.Stable.zero (h.full idle).stable
  obtain ⟨⟨a, k, X⟩, nz⟩ := Function.ne_iff.mp zero
  have mult := (h.full idle).mul (h.blank idle (cut.glaze (left_ne_zero_of_mul nz)
    (reach a k X (right_ne_zero_of_mul nz)).2)) good
  refine Eq.mp (congrArg (o.good s τ) (funext ?_)) mult
  rintro ⟨_, _, _⟩
  dsimp only [Pi.mul_apply]
  rw [eq, mul_assoc]

omit idle in
theorem translating : (o.space s τ).Translating := by
  obtain ⟨p, u⟩ := h.slip
  obtain ⟨q, v⟩ := h.jitter
  refine ⟨max (o.wide + 1) (max p q), fun _ hf _ price => ?_⟩
  exact h.move (price.mono (le_max_left ..)) (u (price.mono (by grind)))
    (v (price.mono (by grind))) hf

end Office.Slap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
