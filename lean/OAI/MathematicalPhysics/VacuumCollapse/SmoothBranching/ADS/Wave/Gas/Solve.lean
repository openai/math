module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas.Square
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericSelect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale

/-!
# Solving the lattice equations

Reflecting proof; equilibrium lattice solver.
Lifts of families; existence by contraction; arc dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work throughout with a common stack of contracts for these internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.GScale KArith
open ZoomCalc Vapor Loom

variable [Request] [Design] [Block] [Loom] [GenericTheory] [SiteTheory]

/-! ## Liftability (also of the two-input families) -/

section
variable {X R Y S : Type} [Reps X R] [Reps Y S] {D : Set X} {E : Set Y}

/-- Joint liftability of a family of arrays. -/
abbrev Film (D : Set X) (x : X → Vec) :=
  LiftsOn (fun p : X × Site => x p.1 p.2) {p | p.1 ∈ D}

variable {x σ b : X → Vec}

namespace Film

lemma reparam (h : Film D x) {f : Y → X} (hf : LiftsOn f E) (maps : Set.MapsTo f E D) :
    Film E (fun y => x (f y)) :=
  h.comp ((hf.comp LiftsOn.id.fst (fun _ a => a)).pair LiftsOn.id.snd) (fun _ a => maps a)

lemma eval (h : Film D x) {i : X → Site} (hi : LiftsOn i D) :
    LiftsOn (fun a => x a (i a)) D :=
  h.comp (LiftsOn.id.pair hi) (fun _ a => a)

lemma freeze {v : Vec} (l : Lifts v) : Film D (fun _ => v) :=
  LiftsOn.id.snd.post l

lemma at_param (h : Film D x) {a : X} (ha : a ∈ D) : Lifts (x a) :=
  h.comp (.pair (.const a) .id) (fun _ _ => ha)

abbrev plus (D : Set X) := {p : X × Site | p.1 ∈ D}

lemma extend {Z T : Type} [Reps Z T] {v : X → Z} (l : LiftsOn v D) :
    LiftsOn (fun p => v p.1) (plus D) :=
  l.comp LiftsOn.id.fst (fun _ h => h)

lemma right (h : Film D x) :
    LiftsOn (fun p => x p.1.1 p.2) (plus (plus D)) :=
  h.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ a => a)

lemma lifts_H (h : Film D x) : Film D (fun a => H (x a)) :=
  (LiftsOn.id.snd.post base_lifts).mul h

variable (h : Film D x) (g : ∀ a ∈ D, Box (x a))
include h g

lemma lifts_k : LiftsOn (fun a => k (x a)) D :=
  (LiftsOn.const _).div (liftsOn_siteZ h.lifts_H) (fun a ha => (g a ha).total_pos.ne')

lemma lifts_Q : Film D (fun a => Q (x a)) := by
  apply (extend (h.lifts_k g)).mul
  apply liftsOn_siteZ
  exact ((LiftsOn.id.snd.site_lt LiftsOn.id.fst.snd).if_then_else (.const _) (.const _)).mul
    h.lifts_H.right

lemma lifts_cot :
    LiftsOn (fun p => cot (x p.1.1) p.1.2 p.2) (plus (plus D)) :=
  lift_cot_of (fun p hp => g p.1.1 hp) LiftsOn.id.fst.snd LiftsOn.id.snd
    ((extend (h.lifts_Q g)).sub (h.lifts_Q g).right) (extend (extend (h.lifts_k g)))

lemma lifts_kernel :
    LiftsOn (fun p => kernel (x p.1.1) p.1.2 p.2) (plus (plus D)) :=
  lift_log ((extend (h.lifts_Q g)).sub (h.lifts_Q g).right).sin
    (lift_zero_set (fun p hp => g p.1.1 hp) LiftsOn.id.fst.snd LiftsOn.id.snd)

lemma lifts_P (l : Film D σ) (fine : ∀ a ∈ D, Fine (σ a)) : Film D (fun a => P (x a) (σ a)) := by
  have u : LiftsOn (fun a => adjust (σ a)) D :=
    (liftsOn_siteZ (l.pow 2)).div ((LiftsOn.const 2).mul (liftsOn_siteZ l)) fun a ha =>
      mul_ne_zero (by karith) (fine a ha).total_pos.ne'
  have w := ((LiftsOn.const 2).mul (h.lifts_k g)).log
    (fun a ha => mul_ne_zero (by karith) (g a ha).k_pos.ne')
  exact ((liftsOn_siteZ (l.right.mul (h.lifts_kernel g))).neg.sub (l.mul (extend w))).add
    (extend u)

lemma lifts_T (l : Film D σ) (m : Film D b) :
    Film D (fun a => T (σ a) (b a) (x a)) := by
  have c := h.lifts_cot g
  have z : Film D (fun a => B (x a) (σ a)) := liftsOn_siteZ (l.right.mul c)
  have e : Film D (fun a => err (x a) (σ a) (b a)) := z.sub m
  have a : Film D (fun d => A (x d) (σ d) (b d)) :=
    ((((z.pow 2).sub (m.pow 2)).sub ((LiftsOn.const _).mul
      (liftsOn_siteZ ((l.right.mul e.right).mul c)))).add
      (extend (((h.lifts_k g).mul (liftsOn_siteZ l)).pow 2))).sub (.const _)
  have r : LiftsOn (fun p => err (x p.1) (σ p.1) (b p.1) (step p.2)) (plus D) :=
    e.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post step_lifts)) (fun _ a => a)
  exact h.add ((LiftsOn.const _).mul
    ((h.lifts_H.mul (r.sub e)).add (((LiftsOn.const _).mul (h.lifts_H.pow 2)).mul a)))

end Film
end

section
variable {x σ b : Vec}

lemma Box.lift_P (g : Box x) (h : Fine σ) : Lifts (P x σ) :=
  (Film.lifts_P (D := Set.univ) (.freeze g.lifts) (fun _ _ => g) (.freeze h.lifts)
    (fun _ _ => h)).at_param (Set.mem_univ (0 : Site))

lemma Box.lift_T (g : Box x) (h : Load σ b) : Lifts (T σ b x) :=
  (Film.lifts_T (D := Set.univ) (.freeze g.lifts) (fun _ _ => g)
    (.freeze h.lifts) (.freeze h.lifts_b)).at_param (Set.mem_univ (0 : Site))

/-! ## The implicit solution -/

def cube := {x : Vec | Box x}

abbrev θ : ℝ := 1 - 1/10^60

lemma real_θ : K.real θ = shrink := by
  simp only [θ, map_sub, map_one, map_div₀, map_pow, map_ofNat, shrink]; karith

lemma damps (h : Load σ b) : Lock.Damps θ (T σ b) cube where
  nonneg := by unfold θ; karith
  lt := by unfold θ; karith
  input _ := Box.lifts
  output _ g := Box.lift_T g h
  bound _ g _ f := by
    rw [real_θ]; apply Lock.size_le
    exact damp h g f (fun j => Lock.abs_le_size ((Box.lifts g).sub (Box.lifts f)) j)

def chamber := {v : Reed | v.val ∈ cube}

def start : Reed := ⟨const 1, Mild.one.box.lifts⟩

lemma compact [TorusTheory] : CompactZ chamber := by
  have s : chamber = {v : Reed | ∀ i, v i ∈ Set.Icc (1-η) (1+η)} := by
    ext v
    constructor
    · intro (h : Box _) i
      constructor <;> karith [abs_le.mp (h.close i)]
    · intro h
      exact ⟨v.lifts, fun i => abs_le.mpr (by constructor <;> karith [(h i).1, (h i).2])⟩
  rw [s]; exact Reed.box_compact (.const _) (.const _)

def solutionReed (σ b : Vec) : Reed :=
  @Classical.epsilon Reed ⟨start⟩ fun v => Root v.val σ b

def solution (σ b : Vec) : Vec := (solutionReed σ b).val

lemma in_cube (g : Box x) (h : Load σ b) : Box (T σ b x) :=
  ⟨g.lift_T h, preservation g h⟩

lemma solution_root [TorusTheory] (h : Load σ b) : Root (solution σ b) σ b := by
  obtain ⟨x, g, e⟩ := (damps h).exists_fixed ⟨_, Mild.one.box⟩ compact (fun _ g => in_cube g h)
    (Film.lifts_T (x := Reed.val) (σ := fun _ => σ) (b := fun _ => b)
      (D := chamber) (Reed.lifts_eval.restrict _) (fun _ g => g)
      (.freeze h.lifts) (.freeze h.lifts_b))
  exact Classical.epsilon_spec (p := fun v : Reed => Root v.val σ b)
    ⟨⟨x, Box.lifts g⟩, root g h e⟩
end

variable [TorusTheory]

lemma film_solution {X R : Type} [Reps X R] {D : Set X} {σ b : X → Vec}
    (l : Film D σ) (m : Film D b) (f : ∀ a ∈ D, Load (σ a) (b a)) :
    Film D (fun a => solution (σ a) (b a)) := by
  apply (Reed.liftsOn_iff (fun a => solutionReed (σ a) (b a)) _).mp
  let score (a : X) (v : Reed) := Lock.size (T (σ a) (b a) v.val - v.val)
  have vx : Film (D ×ˢ chamber) (fun p => p.2.val) :=
    LiftsOn.id.fst.snd.reed LiftsOn.id.snd
  have ls : LiftsOn (Function.uncurry score) (D ×ˢ chamber) :=
    Lock.liftsOn_size ((vx.lifts_T (fun _ h => h.2)
      (l.reparam LiftsOn.id.fst (fun _ h => h.1))
      (m.reparam LiftsOn.id.fst (fun _ h => h.1))).sub vx)
  refine ls.argmin compact ⟨start, Mild.one.box⟩ ?_
  intro a ha v hv min
  have r := solution_root (f a ha)
  have low := min (show solutionReed (σ a) (b a) ∈ chamber from r.toBox)
  have z : score a v ≤ 0 := by
    refine low.trans (Lock.size_le ?_)
    change ∀ i, |(T _ _ (solution _ _) - solution (σ a) (b a)) i| ≤ _
    rw [r.fixed]; simp
  have e := Lock.eq_of_size_sub_nonpos (Box.lift_T hv (f a ha)) v.lifts z
  exact Reed.ext (congrFun ((root hv (f a ha) e).unique r))

lemma almost_flat {x σ b : Vec} (r : Root x σ b) (i : Site) : |x i - 1| ≤ η/2 := by
  have s := Mild.one.ghost_root
  apply Drift.core (fixed_drift _ r s)
  refine ⟨r.load, s.load, by gscale, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j = 0
    · subst j; rw [ghost, ite_eq_left rfl, sub_zero]
      gscale [r.load.primary, tiny, light_pos, w_lower i 0]
    · rw [ghost, ite_eq_right hj]; gscale [r.load.ordinary j hj, tiny, light_pos, w_lower i j]
  · rw [Pi.zero_apply, sub_zero]
    gscale [r.load.small j, tiny, light_pos, w_lower i j, N_pos]

lemma inner {x y σ b : Vec} (r : Root x σ b) (l : Lifts y)
    (h : High 0 (y - x)) : Box y := by
  refine ⟨l, fun i => ?_⟩
  have d : |y i - x i| ≤ η/2 := by
    have s : High 0 (y i - x i) := h.apply i
    zprice +sign [s]
  exact (abs_sub_le _ (x i) _).trans (by karith [d, almost_flat r i])

namespace Box
variable {x : Vec} (g : Box x)
include g

lemma price_x : Price 0 x := fun i => by zprice +sign [(g.x_range i).1, (g.x_range i).2]

lemma price_Q (i : Site) : Price 0 (Q x i) := by zprice +sign [(g.dial.range i).1, (g.dial.range i).2]

lemma price_k : ExactPrice Jj (k x) := by zprice +sign [(g.k_range).1, (g.k_range).2, N_price, N_pos]

lemma price_total : ExactPrice (-Jj) (mass (H x)) := by zprice +sign [(g.total).1, (g.total).2, N_price, N_pos]

lemma price_sine {i j : Site} {p} (q : ExactPrice p (i.steps j)) :
    ExactPrice (p + Jj) (Q x i - Q x j).sin := by
  zprice +sign [(g.dial.sin i j).1, (g.dial.sin i j).2, q, N_price, N_pos, i.steps_nonneg j]

end Box

lemma Fine.price_mass {σ : Vec} (h : Fine σ) : ExactPrice (-Jj) (mass σ) := by
  have r := solution_root h.rest
  rw [← r.length]
  exact r.price_total

lemma Fine.price {σ : Vec} (h : Fine σ) (i : Site) : Price 0 (σ i) := by
  zprice +sign [(h.range i).1, (h.range i).2]

lemma price_P {x σ : Vec} (g : Box x) (h : Fine σ) (i : Site) :
    Price (-Jj) (P x σ i) := by
  have u := price_siteZ (p := 0) (h.lifts.pow 2) (fun j => by zprice [h.price j])
  have v := price_siteZ (p := 0) (h.lifts.mul (g.lift_kernel i)) (fun j => by
    unfold kernel
    zprice [h.price j, Price.log (2 * (Q x i - Q x j).sin)])
  unfold P adjust mass
  have p := h.price_mass; unfold mass at p
  zprice [u, v, h.price i, p, Price.log (2*k x)]

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma arc_mass {v : K → Vec} (a : ∀ j, Arc (fun u => v u j))
    (l : ∀ u ∈ delta, Lifts (v u)) : Arc (fun u => mass (v u)) :=
  arc_integralZ (fun j _ => a j) fun u h => (l u h).integrableZ _

structure Flow (x : K → Vec) : Prop where
  box : ∀ u ∈ delta, Box (x u)
  arc : Arc x

namespace Flow

variable {x : K → Vec} (f : Flow x)
include f

lemma arc_H (i : Site) : Arc (fun u => H (x u) i) :=
  (Arc.const _).mul (f.arc i)

lemma arc_k : Arc (fun u => k (x u)) :=
  (Arc.const _).div
    (arc_mass f.arc_H (fun u h => (f.box u h).lift_H))
    (fun u h => (f.box u h).price_total.price)
    (f.box _ zero_mem_delta).price_total.low

lemma arc_Q (i : Site) : Arc (fun u => Q (x u) i) :=
  f.arc_k.mul (arc_mass (fun j => (Arc.const _).mul (f.arc_H j))
    (fun u h => (lap_lifts i).mul (f.box u h).lift_H))

lemma pair (i j : Site) :
    Arc (fun u => cot (x u) i j) ∧ Arc (fun u => kernel (x u) i j) := by
  by_cases h : i = j
  · subst j; simp only [cot_self, kernel, sub_self]
    exact ⟨.const _, .const _⟩
  obtain ⟨p, hp⟩ := exists_exact (Site.steps_pos h).ne'
  let d (u : K) := Q (x u) i - Q (x u) j
  have a : Arc d := (f.arc_Q i).sub (f.arc_Q j)
  have b (u) (hu : u ∈ delta) : Price 0 (d u) :=
    ((f.box u hu).price_Q i).sub ((f.box u hu).price_Q j)
  have diff := fun u hu => (b u hu).sub (b _ zero_mem_delta)
  have e (u) (hu : u ∈ delta) : ExactPrice (p+Jj) (d u).sin :=
    (f.box u hu).price_sine hp
  constructor
  · exact f.arc_k.mul ((a.cos diff).div (a.sin diff)
      (fun u hu => (e u hu).price) (e _ zero_mem_delta).low)
  · exact ((Arc.const 2).mul (a.sin diff)).log (p := p+Jj)
      (by zprice [e _ zero_mem_delta])
      (fun u hu => by zprice [e _ zero_mem_delta, e u hu])

lemma arc_P {σ : K → Vec} (a : Arc σ) (h : ∀ u ∈ delta, Fine (σ u)) (i : Site) :
    Arc (fun u => P (x u) (σ u) i) := by
  have ad : Arc (fun u => adjust (σ u)) :=
    (arc_mass (fun j => (a j).pow 2) (fun u hu => (h u hu).lifts.pow 2)).div (p := -Jj)
      ((Arc.const 2).mul (arc_mass a (fun u hu => (h u hu).lifts)))
      (fun u hu => by zprice [(h u hu).price_mass])
      (by zprice [(h _ zero_mem_delta).price_mass])
  have logk := ((Arc.const 2).mul f.arc_k).log (p := Jj)
    (by zprice [(f.box _ zero_mem_delta).price_k])
    (fun u hu => by zprice [(f.box _ zero_mem_delta).price_k, (f.box u hu).price_k])
  exact ((arc_mass (fun j => (a j).mul (f.pair i j).2)
    (fun u hu => (h u hu).lifts.mul ((f.box u hu).lift_kernel i))).neg.sub
      ((a i).mul logk)).add ad

end Flow

section
variable {x σ b : K → Vec}

lemma Flow.arc_T (f : Flow x) (u : Arc σ) (v : Arc b)
    (h : ∀ a ∈ delta, Load (σ a) (b a)) :
    Arc (fun a => T (σ a) (b a) (x a)) := by
  have m := arc_mass u (fun a ha => (h a ha).lifts)
  have z (i : Site) : Arc (fun a => B (x a) (σ a) i) :=
    arc_mass (fun j => (u j).mul (f.pair i j).1) (fun a ha =>
      (h a ha).lifts.mul ((f.box a ha).lift_cot (.const _) .id))
  have e (i : Site) : Arc (fun a => err (x a) (σ a) (b a) i) := (z i).sub (v i)
  have q (i : Site) : Arc (fun a => A (x a) (σ a) (b a) i) :=
    (((((z i).pow 2).sub ((v i).pow 2)).sub ((Arc.const _).mul
      (arc_mass (fun j => ((u j).mul (e j)).mul (f.pair i j).1) (fun a ha =>
        ((h a ha).lifts.mul (lift_err (f.box a ha) (h a ha))).mul
          ((f.box a ha).lift_cot (.const _) .id))))).add
            ((f.arc_k.mul m).pow 2)).sub (.const _)
  intro i
  exact (f.arc i).add ((Arc.const _).mul
    (((f.arc_H i).mul ((e _).sub (e i))).add
      (((Arc.const _).mul ((f.arc_H i).pow 2)).mul (q i))))

lemma solve_flow (u : Arc σ) (v : Arc b) (h : ∀ a ∈ delta, Load (σ a) (b a)) :
    Flow (fun a => solution (σ a) (b a)) := by
  have g := fun a ha => solution_root (h a ha)
  have r := g _ zero_mem_delta
  refine ⟨fun a ha => (g a ha).toBox,
    Lock.Damps.arc_fixed 0 (fun a ha => damps (h a ha))
      (fun a ha => (g a ha).toBox) (fun a ha => (g a ha).fixed)
      (fun _ => inner r) ?_ ?_⟩
  · intro y ay ly hy
    exact Flow.arc_T ⟨fun a ha => inner r (ly a ha) (hy a ha), ay⟩ u v h
  · intro a ha
    exact (in_cube r.toBox (h a ha)).price_x.sub r.price_x

end

/-! ## Adapter to the vapor interface -/

def kick (σ f : Vec) (i : Site) :=
  gasSize * (f i - if i = 0 then mass (fun j => σ j * f j) / σ 0 else 0)

def layout (σ f : Vec) := solution σ (kick σ f)

@[instance_reducible] def actual : Vapor where
  q σ f := Q (layout σ f)
  gap σ f := H (layout σ f)
  pot σ f := P (layout σ f) σ

attribute [local instance] actual

variable {σ f : Vec}

lemma primary (h : Weights σ) : 0 < σ 0 ∧ ExactPrice 0 (σ 0) := by
  have lo : light/2 ≤ σ 0 := by karith [abs_le.mp h.primary]
  zprice +sign [lo, (admitted h).primary.2, light_pos]

@[simp] lemma kick_zero (σ : Vec) : kick σ 0 = 0 := by
  funext i; simp [kick, m_const]

lemma kick_ne (σ f : Vec) {i : Site} (h : i ≠ 0) : kick σ f i = gasSize * f i := by
  rw [kick, ite_eq_right h, sub_zero]

lemma kick_price (h : Input σ f) (i : Site) : Price (Ar/2-Jj) (kick σ f i) := by
  have p : Price (0 - Jj) (mass (fun j => σ j * f j)) :=
    price_siteZ (h.weights.lifts.mul h.lifts) (fun j => by
      zprice [(admitted h.weights).price j, h.price j])
  rw [kick]
  split <;> zprice [p, primary h.weights, h.price i]

lemma Film.lifts_kick {X R : Type} [Reps X R] {D : Set X} {σ f : X → Vec}
    (l : Film D σ) (m : Film D f) (h : ∀ a ∈ D, Input (σ a) (f a)) :
    Film D (fun a => kick (σ a) (f a)) :=
  (LiftsOn.const _).mul (m.sub ((LiftsOn.id.snd.site_eq (.const 0)).if_then_else
    (extend ((liftsOn_siteZ (f := fun a j => σ a j * f a j) (l.mul m)).div (l.eval (.const _))
      (fun a ha => (primary (h a ha).weights).1.ne'))) (.const _)))

lemma kick_load (h : Input σ f) : Load σ (kick σ f) where
  toFine := admitted h.weights
  lifts_b := (Film.lifts_kick (D := Set.univ) (.freeze h.weights.lifts) (.freeze h.lifts)
    (fun _ _ => h)).at_param (Set.mem_univ (0 : Site))
  small i := by zprice +sign [kick_price h i, light_pos, N_price, N_pos]
  compat := by
    let v := mass (fun j => σ j * f j)
    have at_zero := mul_div_cancel₀ v (primary h.weights).1.ne'
    suffices e : mass (fun i => σ i * kick σ f i) =
        mass (fun i => gasSize * (σ i * f i - if i = 0 then v else 0)) by
      rw [e, m_mul, m_sub, m_spike]; unfold v; karith
    apply m_congr; intro i
    rw [kick]; split
    next hi =>
      subst i; unfold v at *; karith [at_zero * gasSize]
    · karith

lemma layout_root (h : Input σ f) : Root (layout σ f) σ (kick σ f) :=
  solution_root (kick_load h)

lemma calm_root (h : Weights σ) : Root (layout σ 0) σ 0 := by
  simpa using layout_root h.input

lemma actual_lifts {X R : Type} [Reps X R] {D : Set X} {σ f : X → Vec}
    (h : ∀ a ∈ D, Input (σ a) (f a)) (l : Film D σ) (m : Film D f) :
    Film D (fun a => q (σ a) (f a)) ∧ Film D (fun a => gap (σ a) (f a)) ∧
    Film D (fun a => pot (σ a) (f a)) := by
  have z : Film D (fun a => layout (σ a) (f a)) :=
    film_solution l (l.lifts_kick m h) fun a ha => kick_load (h a ha)
  have g := fun a ha => (layout_root (h a ha)).toBox
  exact ⟨z.lifts_Q g, z.lifts_H, z.lifts_P g l (fun a ha => admitted (h a ha).weights)⟩

lemma actual_arc {σ f : K → Vec} (h : ∀ a, High 0 a → Input (σ a) (f a))
    (u : Arc σ) (v : Arc f) :
    Arc (fun a => q (σ a) (f a)) ∧ Arc (fun a => gap (σ a) (f a)) ∧
    Arc (fun a => pot (σ a) (f a)) := by
  have i := fun a ha => h a (mem_delta.mp ha)
  have b : Arc (fun a => kick (σ a) (f a)) := by
    intro j
    unfold kick
    refine (Arc.const _).mul ((v j).sub ?_)
    split
    · exact (arc_mass (fun j => (u j).mul (v j)) (fun a ha =>
        (i a ha).weights.lifts.mul (i a ha).lifts)).div (u 0)
          (fun a ha => (primary (i a ha).weights).2.price)
          (primary (i _ zero_mem_delta).weights).2.low
    · exact .const _
  have z : Flow (fun a => layout (σ a) (f a)) :=
    solve_flow u b (fun a ha => kick_load (i a ha))
  exact ⟨z.arc_Q, z.arc_H, z.arc_P u (fun a ha => admitted (i a ha).weights)⟩

lemma actual_flip (h : Weights σ) (i : Site) :
    pot (mirror σ) 0 i = pot σ 0 i.flip ∧
    (i ≠ 0 → q (mirror σ) 0 i = K.pi - q σ 0 i.flip) := by
  have r := calm_root h
  have hr : Weights (mirror σ) :=
    ⟨r.load.reflect.lifts, r.load.reflect.ordinary, by simpa [mirror] using h.primary⟩
  change P (layout (mirror σ) 0) _ _ = _ ∧ (_ → Q (layout (mirror σ) 0) _ = _)
  rw [(calm_root hr).unique r.mirror_root]
  exact ⟨r.P_rev r.load.toFine _, r.Q_rev⟩

lemma actual_calm (h : Input σ f) :
    Price (0.4*Ar) (layout σ f - layout σ 0) ∧
    Price (0.4*Ar) (gap σ f - gap σ 0) ∧
    Price (0.4*Ar) (pot σ f - pot σ 0) ∧
    Price (0.4*Ar) (q σ f - q σ 0) := by
  -- Dilate on the force scale and apply arc Schwarz.
  let m := mon (0.45*Ar)
  let b (a : K) := fun j => a * m⁻¹ * kick σ f j
  let x (a : K) := solution σ (b a)
  have ab : Arc b := fun _ => (Arc.id.mul (.const _)).mul (.const _)
  have u : Arc (fun _ : K => σ) := fun _ => .const _
  have l := kick_load h
  have ok (a : K) (ha : a ∈ delta) : Load σ (b a) :=
    ⟨l.toFine, (LiftsOn.const _).mul l.lifts_b,
     fun j => by unfold b m; zprice +sign [ha, kick_price h j, light_pos, N_price, N_pos],
     by
      rw [show (fun j => σ j * b a j) = fun j => (a * m⁻¹) * (σ j * kick σ f j) from by
        funext j; unfold b; karith, m_mul, l.compat, mul_zero]⟩
  have z : Flow x := solve_flow u ab ok
  have mn : m ≠ 0 := by unfold m; zprice []
  have xm : layout σ f = x m := by simp [x, b, layout, mn]
  have xo : layout σ 0 = x 0 := by simp [x, b, layout]; rfl
  have md : m ∈ delta := by unfold m; zprice []
  have mp : Price (0.45*Ar) (m - 0) := by unfold m; zprice []
  have sch {F : Vec → Vec} {p} (a : Arc (fun t => F (x t)))
      (b : ∀ t ∈ delta, Price p (F (x t))) (pl : 0.4*Ar ≤ p + 0.45*Ar) :
      Price (0.4*Ar) (F (layout σ f) - F (layout σ 0)) := by
    rw [xm, xo]
    exact fun i => ((a i).price_sub (fun t ht => b t ht i) md zero_mem_delta mp).mono pl
  have p : 0.4*Ar ≤ 0 + 0.45*Ar := by price []
  refine ⟨sch (F := id) z.arc (fun t ht => (z.box t ht).price_x) p,
    sch (F := H) z.arc_H (fun t ht i => ?_) p,
    sch (F := fun x => P x σ) (z.arc_P u (fun _ _ => l.toFine))
      (fun t ht => price_P (z.box t ht) l.toFine) (by price []),
    sch (F := Q) z.arc_Q (fun t ht => (z.box t ht).price_Q) p⟩
  have r := (z.box t ht).H_range i
  zprice +sign [r.1, r.2]

lemma actual_output (h : Input σ f) : Output σ f := by
  have r := layout_root h
  have e : k (layout σ f) = spacing σ := by unfold k spacing; rw [r.length]
  refine ⟨r.dial, r.lift_H, r.lift_P r.load.toFine, fun i => ?_, r.length, fun i => ?_,
    fun i hi => ?_, fun i => ?_, (actual_calm h).2⟩
  · exact Set.Icc_subset_Icc (by karith) (by karith) (r.H_range i)
  · change Q _ i = _
    rw [Q, past, e]
    refine congrArg _ (m_congr fun j => ?_)
    rw [lap]
    split
    · rw [one_mul]; rfl
    · rw [zero_mul]
  · rw [← kick_ne _ _ hi, ← r.force]
    refine m_congr (fun j => ?_)
    rw [cot, e, mul_assoc]
    rfl
  · change P _ _ _ = _
    rw [P, e]
    rfl

/-! ## A weighted locality conversion -/

variable {τ : Vec} {p r s : ℝ} {i j : Site}

/-- The weight buys any price less than r/2 outside a window of radius r. -/
lemma weighted {a : K} (h : Price p a)
    (near : j ∈ Lock.window r i → High (p+s) a) (hs : s < r/2) :
    |a| ≤ η * mon (p+s) * w i j := by
  by_cases close : j ∈ Lock.window r i
  · zprice +sign [near close, w_lower i j]
  have far : mon (-r) < i.steps j := lt_of_not_ge close
  have grow : η * (i.steps j).sqrt ≤ w i j := le_add_of_nonneg_left zero_le_one
  zprice +sign [far, grow, h, hs]

lemma match_local (f : Fine σ) (g : Fine τ) (h : Price p (σ - τ))
    (near : ∀ j ∈ Lock.window r i, High (p+s) (σ j - τ j)) (hs : s < r/2) :
    Match σ 0 τ 0 i (mon (p+s)) :=
  ⟨f.rest, g.rest, by zprice +sign [], fun j => weighted (h j) (near j) hs,
    fun j => by rw [sub_self]; zprice +sign [N_pos, w_lower i j]⟩

lemma forgets {b : Vec} (h : Load σ b) (hs : s < r/2) :
    Lock.Forgets (T σ b) cube i (Lock.window r i) s := by
  intro x y gx gy p hp near
  have nn : 0 ≤ mon (p+s) := by zprice +sign []
  have d : Drift x y i (mon (p+s)) := by
    refine ⟨gx, gy, nn, fun j => ?_⟩
    have a : j ∈ Lock.window r i → High (p+s) (x j - y j) := by
      intro hj; rw [near hj, sub_self]; exact .zero
    gscale [weighted (a := x j - y j) (hp j) a hs, nn, w_lower i j]
  have := contraction d (.refl h i nn)
  zprice +sign [this]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Gas.actual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gas
