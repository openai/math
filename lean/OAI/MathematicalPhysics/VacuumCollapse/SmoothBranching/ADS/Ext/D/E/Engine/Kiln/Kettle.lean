module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherCalorie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Card
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission

/-!
# Seed and primary calculus

Interface for two ways of inserting fresh waves (F.D8–10):
use directly as seed, or use the primary of a released experiment.
In particular, how to commute these linear operators with
tabulation, and how to track price as the background changes.

Includes compactness arguments justifying that certain
launch families automatically have *some* price.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora
open scoped Classical

variable [Zoom]

private abbrev bar (p : ℝ) := mon (p-1)

private theorem bar_abs {p : ℝ} {x : K} (h : Price p x) : |x| ≤ bar p :=
  (h.high (sub_lt_self _ zero_lt_one)).abs_lt_mon.le

section

variable [GenericTheory] [IntegrationTheory]

private theorem penBox (p : ℝ) (ι : Type) [Finite ι] :
    ∃ s : Set (ι → K), CompactZ s ∧ (∀ x, Price p x → (∀ i, IntK (x i)) → x ∈ s) ∧
      ∀ x ∈ s, ∀ i, IntK (x i) := by
  let g := gridBoxZ (-bar p) (bar p)
  exact ⟨_, CompactZ.pi (fun _ : ι => g.compact_set), fun x hx hi i =>
    mem_gridBoxZ_set_k.mpr ⟨hi i, abs_le.mp (bar_abs (hx i))⟩,
    fun x hx i => (mem_gridBoxZ_set_k.mp (hx i)).1⟩

private theorem pen (p : ℝ) : ∃ s : Set (KV 4), CompactZ s ∧ ∀ x, Price p x → x ∈ s := by
  let g := boxZ (-bar p) (bar p)
  refine ⟨_, CompactZ.pi (fun _ : Fin 4 => g.compact_set), fun x hx i => ?_⟩
  rw [show g.set = _ from boxZ_set_k ..]
  exact Set.Icc_subset_uIcc (abs_le.mp (bar_abs (hx i)))

end

variable [Request] [Design] [Forecast] {b : Book}

abbrev LiftsKick {a : Atlas b} {X R : Type} [Reps X R] (F : X → Kick a) :=
  LiftsOn (fun p : X × Stem a × KV 4 => F p.1 p.2.1 p.2.2)
    {p | ∀ i, IntK (p.2.1.x i)}

section

variable [GenericTheory] [IntegrationTheory] {j : Jar b} {s : Show j}

-- As in `sparkCost`, now uniformly capturing a whole family.

private theorem tight (b : Book) (pad pulse : ℝ) :
    ∃ s : Set (KV 4), CompactZ s ∧
      ∀ ⦃w freq f⦄, Spark.Shape b pad pulse w freq f → ∀ z, f z ≠ 0 →
        ∃ y ∈ s, f z = f y := by
  obtain ⟨r, hr⟩ := b.wrapT
  obtain ⟨_, c, hc⟩ := pen (min (min pad (pulse+b.clock)) r)
  refine ⟨_, c, fun w freq f hf z hz => ?_⟩
  obtain ⟨p₀,p₁⟩ := hf.support z hz
  obtain ⟨v,t,hvt,pv,pt⟩ := hr (z 3) (z 2)
  refine ⟨![z 0,z 1,t,v], hc _ (fun i => ?_), ?_⟩
  · fin_cases i
    · exact p₀.mono (min_le_of_left_le (min_le_left ..))
    · exact p₁.mono (min_le_of_left_le (min_le_right ..))
    · exact pt.mono (min_le_right ..)
    · exact pv.mono (min_le_right ..)
  · rw [← hf.period ![z 0,z 1,t,v] _ _ hvt]
    congr 1
    funext i
    fin_cases i <;> simp

theorem kickCostFamily {a : Atlas b} {g} {w} {p : Program a}
    {X R : Type} [Reps X R] {F : X → Kick a} (hc : CompactZ (Set.univ : Set X))
    (h : ∀ i, Kick.SetUp p g w (F i)) (lift : LiftsKick F) : ∃ r, Price r F := by
  obtain ⟨_, t, ht⟩ := tight b p.pad p.pulse
  obtain ⟨_, u, hu, hu'⟩ := penBox (-cost b p.level) (Index b.page)
  have c : CompactZ (Set.univ : Set a.Cell) := compactZ_tabular
  have d : CompactZ (Set.univ : Set (Ray b.page)) := .of_finite (Set.finite_univ)
  obtain ⟨r,hr⟩ := (hc.prod ((c.prod (d.prod u)).prod t)).exists_price_image
    (lift.mono fun _ hp => hu' _ hp.2.1.2.2)
  refine ⟨r, fun i k z => ?_⟩
  by_cases hz : F i k z = 0
  · rw [hz]
    exact .zero
  obtain ⟨y,hy,e⟩ := ht ((h i).shape k.c k.r k.x) z hz
  change F i k z = _ at e
  rw [e]
  have budget := ((h i).fit (show F i (k.c,k.r,k.x) ≠ 0 from fun n => hz (congrFun n z))).budget
  exact hr (i,k,y) ⟨Set.mem_univ _, ⟨Set.mem_univ _, Set.mem_univ _,
    hu _ budget.price budget.int⟩, hy⟩

theorem contractCostFamily {X R : Type} [Reps X R] [Tabular X] {F : X → Kick j.a}
    (h : ∀ i, s.Contract (F i)) (lift : LiftsKick F) : ∃ r, Price r F :=
  kickCostFamily compactZ_tabular (fun i => (h i).call.setUp) lift

theorem kickCost {a : Atlas b} {g w} {p : Program a}
    {F : Kick a} (h : Kick.SetUp p g w F) : ∃ r, Price r F := by
  obtain ⟨r,hr⟩ := kickCostFamily compactZ_tabular (fun _ : Unit => h)
    (h.lift.comp (.snd .id) (fun _ hp => hp))
  exact ⟨r, hr ()⟩

theorem contractCost {F : Kick j.a} (h : s.Contract F) : ∃ r, Price r F :=
  kickCost h.call.setUp

end

variable [E.Size]

variable (o : Office b)

abbrev foam (j : ℕ) (u : Packet b.page) (F : Kick o.a) :=
  primary o.rig j u (o.seed F)

variable [Place.Socket] (s : Show o.toJar)

structure FireLaw (f : Kick o.a → Packet b.page) : Prop where
  zero : f 0 = 0
  add {F G} : s.Contract F → s.Contract G → f (F+G) = f F + f G
  sub {F G} : s.Contract F → s.Contract G → f (F-G) = f F - f G
  smul {F} : s.Contract F → ∀ c : KC, f (c • F) = c • f F
  price {F p} : s.Contract F → Price p F → Price (p - 6*b.f) (f F)
  fuel {F} : s.Contract F → MetB (o.house s .warm) (f F)
  wave {F} : s.Contract F → (o.house s .warm).Wave (f F)
  bunch {X R : Type} [Reps X R] [Tabular X] {F : X → Kick o.a} :
    LiftsKick F → (∀ i, s.Contract (F i)) → Bunch (o.house s .warm) (f ∘ F)
  tab {X R : Type} [Reps X R] [Tabular X] [Nonempty R] {F : X → Kick o.a} :
    LiftsKick F → (∀ i, s.Contract (F i)) →
    f (fun k z => ∫ᶻ i, F i k z ∂tabZ X) = packetSum (f ∘ F)

/-- Inject in the solver as raw seed, or use the first-order retained response. -/
structure Kettle : Prop where
  seed : FireLaw o s o.seed
  seed_pair {F G} : s.Contract F → s.Contract G → F.Pair G → o.seed G = companion (o.seed F)
  seed_moves {F} : s.Contract F → b.Moving (o.seed F)
  speaks {F d l} : s.Contract F → CartInt l → Packet.seats (o.seed F) d l ≠ 0 →
    ∃ k, F k ≠ 0 ∧ s.Speaks d k ∧ l = k.word
  foam_moves {u F} : Kindling b (o.house s .warm) u → b.Moving u → s.Contract F →
    ∀ j, b.Moving (foam o j u F)
  foam_pair {u F G} : Kindling b (o.house s .warm) u → companion u = u →
    s.Contract F → s.Contract G → F.Pair G → ∀ j, foam o j u G = companion (foam o j u F)
  lip {u u' p F q} : Kindling b (o.house s .warm) u → Kindling b (o.house s .warm) u' →
    Price p (u-u') → s.Contract F → Price q F →
    ∀ j, Price (p+q - 6*b.f) (foam o j u F - foam o j u' F)
  foam {u} : Kindling b (o.house s .warm) u → ∀ j, FireLaw o s (foam o j u)

variable {o} {j : ℕ} {e : Age} {u : Packet b.page}

theorem Captain.kindling (hu : Captain o e u) : Kindling b (o.hearth e) u := by
  have p : 0 < b.f :=
    mul_pos b.yr.pos (Nat.cast_pos.mpr (zero_lt_one.trans b.page.one_lt_ratio))
  refine ⟨hu.met, hu.price.mono (le_mul_of_one_le_right p.le ?_)⟩
  exact_mod_cast (b.page.one_lt (q := 224.4) (by decide +kernel)).le

theorem Chalet.plank {k} (hu : Chalet o (.wage j true) k u) : Plank o j u :=
  ⟨hu.cabin, hu.met⟩

theorem Captain.floor (hu : Captain o (.wage j true) u) : Floorboard o j u :=
  ⟨hu.plank, hu.kindling.price⟩

theorem Floorboard.kindling (hu : Floorboard o j u) :
    Kindling b (o.hearth (.wage j true)) u :=
  ⟨hu.met, hu.price⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
