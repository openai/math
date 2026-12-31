module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Geometry coupons by weather tests

When transition waves are negotiating with an earlier (faster) palette,
many geometry coefficients must be paid on weather terms
(grammar membership). To issue the coupons we work on one ruling chart
and descend.

We want fields:

* supported with the waves;
* in a fixed isotropic width class;
* satisfying some sharper weather tests.

Thus package both kinds of analyticity tests as a set of paths.
A screen has corresponding paths in the ruling chart,
passing through bright points. One must be able to find a
screen path over a given test path meeting the footprint.
Then a `Spark` test on a would-be coefficient gives the coupons.

See ADS `dann` on rates and moving observations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Shell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Set DSL

variable [Zoom]

/-- A field test: support, path analyticity, and liftability. -/
structure Test (area : Set K4) (paths : Set (K → K4)) (f : K4 → KC) : Prop where
  lifts : Lifts f
  support {x} : f x ≠ 0 → x ∈ area
  on {x} : x ∈ paths → Arc (fun t => f (x t))

/-- A chart with paths. -/
structure Screen where
  c : Chart K
  paths : Set (K → Coord K)

namespace Screen

variable (s : Screen)

/-- Test paths here are taken through bright points. -/
abbrev sees (a : Coord K) : Prop := Stave.Bright (s.c.light a)
abbrev seesX (x : K4) : Prop := Stave.Bright (s.c.pad x)
abbrev footprint : Set (Coord K) := {a | s.sees a}
abbrev Lit (a : K → Coord K) : Prop := ∀ t ∈ delta, s.sees (a t)

/-- Paths through the footprint lift to chart paths. -/
structure OK (area : Set K4) (paths : Set (K → K4)) : Prop where
  rich : ∃ w η, s.c.Rich w η
  cover {a} : s.sees a → s.c.pos a ∈ area
  flare (n) {a} : a ∈ s.paths → s.Lit a →
    Arc (fun t => DSL.flare n (s.c.light (a t)))
  trace {x} : x ∈ paths → ∀ τ ∈ delta, ∀ {b}, s.sees b → s.c.pos b = x τ →
    ∃ a ∈ s.paths, s.Lit a ∧ ∀ t ∈ delta, s.c.pos (a t) = x t

/-- Condition on a coefficient in ruling coordinates. -/
structure Spark {A R : Type} [Arcs A] [Reps A R] (f : Coord K → A) : Prop where
  lifts : LiftsOn f s.footprint
  deck {a b} : s.sees a → s.sees b → s.c.pos a = s.c.pos b → f a = f b
  on {a} : a ∈ s.paths → s.Lit a → Arc (fun t => f (a t))

def mount (x : K4) : Coord K := Classical.epsilon fun a => s.sees a ∧ s.c.pos a = x

/-- Descend and apply a marker. -/
def field (n : ℕ) (f : Coord K → KC) (x : K4) : KC :=
  flare n (s.c.pad x) * f (s.mount x)

theorem field_one (n : ℕ) :
    s.field n (fun _ => 1) = fun x => flare n (s.c.pad x) :=
  funext fun _ => mul_one _

section
variable [ChartTheory]
variable {s} {f : Coord K → KC} {x : K4} {j : Branch}

theorem see {n} (h : flare n (s.c.pad x) ≠ 0) : s.seesX x :=
  visible_iff.mp ⟨_, h⟩

theorem see_light {a n} (h : flare n (s.c.light a) ≠ 0) : s.sees a :=
  visible_iff.mp ⟨_, h⟩

variable (g : s.c.Legal)
include g

theorem has_share (hx : s.seesX x) : ∃ j, 0 < s.c.share j x := by
  by_contra! hn
  have h := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hn j)
  rw [g.sum_share (visible_iff.mpr hx).pos] at h
  exact not_le_of_gt zero_lt_one h

theorem see_back (hx : s.seesX x) (hj : 0 < s.c.share j x) :
    s.sees (s.c.back j x) ∧ s.c.pos (s.c.back j x) = x := by
  have hp := (visible_iff.mpr hx).pos
  refine ⟨?_, g.pos_back hp hj⟩
  rw [sees, g.light_back hp hj]
  exact hx

theorem see_mount (hx : s.seesX x) : s.sees (s.mount x) ∧ s.c.pos (s.mount x) = x := by
  obtain ⟨j, hj⟩ := has_share g hx
  exact Classical.epsilon_spec (p := fun a => s.sees a ∧ s.c.pos a = x) ⟨_, see_back g hx hj⟩

theorem seen_x {a} (ha : s.sees a) : s.seesX (s.c.pos a) := by
  rw [seesX, g.pad_at (visible_iff.mpr ha).pos]
  exact ha

theorem mount_value (h : s.Spark f) {a} (ha : s.sees a) (e : s.c.pos a = x) :
    f (s.mount x) = f a := by
  subst e
  obtain ⟨hs, ep⟩ := see_mount g (seen_x g ha)
  exact h.deck hs ha ep

theorem field_pos (h : s.Spark f) {a} (ha : s.sees a) (n) :
    s.field n f (s.c.pos a) = flare n (s.c.light a) * f a := by
  rw [field, mount_value g h ha rfl, g.pad_at (visible_iff.mpr ha).pos]

end

section
variable [ChartTheory] {s} {f : Coord K → KC}

/-- Liftability after descent, using marker overlap so no assumption is needed
on the coefficient beyond bright points. -/
private theorem lifts_field (n : ℕ) {w η} (r : s.c.Rich w η) (h : s.Spark f) :
    Lifts (s.field n f) := by
  have hc (m : ℕ) : Lifts (fun x => flare m (s.c.pad x)) :=
    r.pad_reg.lifts.post (flare_uniform m).lifts
  -- If marker n+1 isn't one there's nothing to do.
  refine LiftsOn.glue₂ (.ne (hc (n+1)) (.const 1)) (.ne (hc (n+1)) (.const 0)) ?_ ?_ ?_
  · intro x _
    exact or_iff_not_imp_left.mpr fun e => (not_not.mp e).symm ▸ one_ne_zero
  · refine (LiftsOn.const 0).congr fun x hx => ?_
    have hz : flare n (s.c.pad x) = 0 := not_ne_iff.mp (mt flare_next hx.2)
    rw [field, hz, zero_mul]
  · refine (hc n |>.restrict _).mul ?_
    -- Now it is bright and one can use any of the branches.
    refine LiftsOn.glue (fun j x => 0 < s.c.share j x)
      (fun j => .lt (.const 0) ((r.share_reg j).lifts.restrict _))
      (fun x hx => has_share r.toLegal (see hx.2)) ?_
    intro j
    refine (h.lifts.comp ((r.back j).lifts.restrict _) ?_).congr ?_
    · intro x hx
      exact (see_back r.toLegal (see hx.1.2) hx.2).1
    · intro x hx
      have u := see_back r.toLegal (see hx.1.2) hx.2
      exact (mount_value r.toLegal h u.1 u.2).symm

variable {area : Set K4} {paths : Set (K → K4)} (g : s.OK area paths)

include g in
theorem Spark.field (h : s.Spark f) (n) : Test area paths (s.field n f) := by
  obtain ⟨_, _, r⟩ := g.rich
  have see_field {x} (ne : s.field n f x ≠ 0) := see_mount r.toLegal
    (see (n := n) (x := x) (left_ne_zero_of_mul ne))
  refine ⟨lifts_field n r h, ?_, ?_⟩
  · intro x hx
    rw [← (see_field hx).2]
    exact g.cover (see_field hx).1
  · intro x hx
    by_cases z : ∀ t ∈ delta, s.field n f (x t) = 0
    · exact (Arc.const 0).congr fun t ht => (z t ht).symm
    push Not at z
    obtain ⟨τ, hτ, ne⟩ := z
    obtain ⟨a, ha, hl, hp⟩ := g.trace hx τ hτ (see_field ne).1 (see_field ne).2
    refine ((g.flare n ha hl).mul (h.on ha hl)).congr fun t ht => ?_
    rw [← hp t ht]
    exact (field_pos r.toLegal h (hl t ht) n).symm

include g in
theorem Spark.agrees (h : s.Spark f) {n a} (ha : flare n (s.c.light a) ≠ 0) :
    s.field (n + 1) f (s.c.pos a) = f a := by
  obtain ⟨_, _, r⟩ := g.rich
  rw [field_pos r.toLegal h (see_light ha), flare_next ha, one_mul]

end

/-! ## Some spark calculus -/

namespace Spark
variable {s}

section
variable {A B R S : Type} [Arcs A] [Arcs B] [Reps A R] [Reps B S]

variable {f g : Coord K → A}

theorem congr (h : s.Spark f) (e : EqOn f g s.footprint) : s.Spark g where
  lifts := h.lifts.congr e
  deck ha hb he := by rw [← e ha, ← e hb]; exact h.deck ha hb he
  on ha hl := (h.on ha hl).congr fun t ht => e (hl t ht)

theorem const (a : A) : s.Spark (fun _ => a) :=
  ⟨.const a, fun _ _ _ => rfl, fun _ _ => .const a⟩

theorem pair {g : Coord K → B} (h : s.Spark f) (k : s.Spark g) :
    s.Spark (fun a => (f a, g a)) :=
  ⟨h.lifts.pair k.lifts, fun ha hb e => Prod.ext (h.deck ha hb e) (k.deck ha hb e),
   fun ha hl => (h.on ha hl).pair (k.on ha hl)⟩

theorem poly [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] (h : s.Spark f)
    (ψ : A → B) (hψ : Hol ψ univ) : s.Spark (fun a => ψ (f a)) :=
  ⟨h.lifts.post hψ.lifts_univ, fun ha hb e => congrArg ψ (h.deck ha hb e),
    fun ha hl => hψ.arc (h.on ha hl) (fun _ _ => trivial)⟩

end

variable {f : Coord K → K}

theorem ofK (h : s.Spark f) : s.Spark (fun a => (f a : KC)) :=
  ⟨h.lifts.ofK, fun ha hb e => by rw [h.deck ha hb e], fun ha hl => (h.on ha hl).ofK⟩

theorem phase [ElemTheory] (h : s.Spark f)
    (small : ∀ a ∈ s.paths, s.Lit a → ∀ t ∈ delta, Price 0 (f (a t) - f (a 0))) :
    s.Spark (fun a => KC.phase (f a)) :=
  ⟨h.lifts.phase, fun ha hb e => congrArg _ (h.deck ha hb e),
    fun ha hl => (h.on ha hl).phase (small _ ha hl)⟩

theorem smoothTransition [ElemTheory] (h : s.Spark f)
    (small : ∀ a ∈ s.footprint, Price 0 (f a)) :
    s.Spark (fun a => K.smoothTransition (f a)) :=
  ⟨h.lifts.smoothTransition, fun ha hb e => congrArg _ (h.deck ha hb e),
    fun ha hl => (h.on ha hl).smoothTransition fun _ ht =>
      (small _ (hl _ ht)).sub (small _ (hl _ zero_mem_delta))⟩

theorem inv [ArcTheory] (h : s.Spark f)
    (nz : ∀ a ∈ s.footprint, f a ≠ 0)
    (p : ∀ a ∈ s.paths, s.Lit a → ∃ r, ∀ t ∈ delta, ExactPrice r (f (a t))) :
    s.Spark (fun a => (f a)⁻¹) := by
  refine ⟨h.lifts.inv nz, fun ha hb e => congrArg _ (h.deck ha hb e), ?_⟩
  intro a ha hl
  obtain ⟨r, pr⟩ := p a ha hl
  exact (h.on ha hl).inv (fun _ ht => (pr _ ht).price) (pr _ zero_mem_delta).low

theorem sqrt [ElemTheory] (h : s.Spark f)
    (p : ∀ a ∈ s.paths, s.Lit a → ∃ r, ∀ t ∈ delta, ExactPrice r (f (a t))) :
    s.Spark (fun a => K.sqrt (f a)) := by
  refine ⟨h.lifts.sqrt, fun ha hb e => congrArg _ (h.deck ha hb e), ?_⟩
  intro a ha hl
  obtain ⟨r, pr⟩ := p a ha hl
  have p0 := pr _ zero_mem_delta
  exact (h.on ha hl).sqrt p0.low fun _ ht => (pr _ ht).price.sub p0.price

end Spark

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Shell
