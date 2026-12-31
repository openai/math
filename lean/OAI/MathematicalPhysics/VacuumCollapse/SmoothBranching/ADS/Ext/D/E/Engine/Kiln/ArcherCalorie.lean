module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ButterflyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnPacket

/-!
# Economy of the retained responses

Squarefree variation of an observable of the retained solve
(ADS `dann`, cf. F D7–10). What we want for each observable:

* `Calorie`: expansion with complex multilinear slots, compatible
  with table sums, priced per slot; changes (of both the setup and
  directions); approximation by finite stencils.

The slots encode individual waves, or more generally retained-data
perturbations. All prices below are absolute: the setup scale is `b.f`,
but directions need not be priced at that scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Place

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {m : Menu} {b : Book}

structure MetB (h : Hearth (Fin (G.dim m))) (v : Packet m) : Prop where
  met : v.Met h
  bd : ∃ p, Price p v

structure Kindling (b : Book) (h : Hearth (Fin (G.dim b.page))) (u : Packet b.page) :
    Prop where
  met : u.Met h
  price : Price b.f u

structure Bunch (h : Hearth (Fin (G.dim m))) {X R : Type} [Reps X R] (v : X → Packet m) :
    Prop where
  met (x) : (v x).Met h
  lift : LiftsPacket v
  bd : ∃ p, Price p v

/-! ## Target and stencil conventions -/

/-- Table families in an output space. -/
structure TabSpec (A : Type) where
  lift {X R : Type} [Reps X R] : (X → A) → Prop
  sum {X R : Type} [Reps X R] [Tabular X] : (X → A) → A

abbrev scalarSpec : TabSpec KC where
  lift := Lifts
  sum := integralZ (tabZ _)

abbrev packetSpec : TabSpec (Packet m) where
  lift := LiftsPacket
  sum := packetSum

open Butterfly

/-- Probe squarefree slot `S` to precision `q`, given direction price `p`. -/
structure Probe (b : Book) {σ : Type} [Finite σ] (p q : ℝ) (S : Finset σ)
    (d : Stencil σ) : Prop where
  near (j) : d.z j ∈ disc (b.f - p) 0
  exact_to {g : (σ → K) → KC} : Hol g (disc (b.f - p) 0) →
    (∀ z ∈ disc (b.f - p) 0, Price (-b.f) (g z)) → Price q (d.eval g - mixed S g)

omit [Size] in
theorem probe [ArcTheory] (b : Book) {σ : Type} [Finite σ] (p q : ℝ) (S : Finset σ)
    (r : ℝ) : ∃ d : Stencil σ, Probe b p q S d ∧ ∀ j, d.z j ∈ disc r 0 := by
  classical
  obtain ⟨d, near, good⟩ := reproduce (max (b.f-p) r) (-b.f) q S
  have sub : disc (max (b.f-p) r) (0 : σ → K) ⊆ disc (b.f-p) 0 :=
    disc_anti (le_max_left ..)
  refine ⟨d, ⟨fun j => sub (near j), fun hg hp =>
    good _ (hg.mono sub) (fun _ hz => hp _ (sub hz))⟩, ?_⟩
  intro j
  exact disc_anti (le_max_right ..) (near j)

/-! ## Variation economy -/

open Function
open scoped ZoomCalc.Tablet

abbrev Slots (b : Book) (A : Type) :=
  ∀ (σ : Type) [Finite σ], Packet b.page → (σ → Packet b.page) → Finset σ → A

structure Calorie (b : Book) (h : Hearth (Fin (G.dim b.page)))
    {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Module KC A]
    (spec : TabSpec A) (f : Packet b.page → A) (J : Slots b A) : Prop where
  stable : h.space.Stable
  pos : 0 < b.f
  empty {σ : Type} [Finite σ] (u v) : J σ u v ∅ = f u
  price_j {σ : Type} [Finite σ] {u v} {p : σ → ℝ} :
    Kindling b h u → (∀ i, Packet.Met h (v i)) → (∀ i, Price (p i) (v i)) → ∀ S,
    Price ((∑ i ∈ S, p i) - (S.card+1)*b.f) (J σ u v S)
  delta_j {σ : Type} [Finite σ] {u u' v v'} {p : σ → ℝ} {q} :
    Kindling b h u → Kindling b h u' →
    (∀ i, Packet.Met h (v i)) → (∀ i, Packet.Met h (v' i)) →
    (∀ i, Price (p i) (v i)) → (∀ i, Price (p i) (v' i)) →
    Price q (u-u') → (∀ i, Price (p i+q) (v i - v' i)) → ∀ S,
    Price (q + (∑ i ∈ S, p i) - (S.card+1)*b.f) (J σ u v S - J σ u' v' S)
  arc_j {σ : Type} [Finite σ] {u : K → Packet b.page} {v : σ → K → Packet b.page} :
    (∀ t ∈ delta, Kindling b h (u t)) →
    (∀ i t, t ∈ delta → Packet.Met h (v i t)) →
    (∀ i, ∃ p, ∀ t ∈ delta, Price p (v i t)) →
    Arc u → (∀ i, Arc (v i)) → ∀ S, Arc (fun t => J σ (u t) (fun i => v i t) S)
  taylor {u v q} : Kindling b h u → Kindling b h v → Price q v → b.f ≤ q → ∀ n : ℕ,
    Price (n*q - (n+1)*b.f)
      (f (u+v) - ∑ k ∈ Finset.range n,
        (k.factorial : K)⁻¹ • J (Fin k) u (fun _ => v) Finset.univ)
  stencil {σ : Type} [Finite σ] {p q S d u v} :
    Probe b p q S d → Kindling b h u →
    (∀ i, Packet.Met h (v i)) → (∀ i, Price p (v i)) →
    Price q (d.eval (fun z => f (affine u v z)) - J σ u v S)

  reindex {σ σ' : Type} [Finite σ] [Finite σ'] {u v v'} {S : Finset σ} {S' : Finset σ'} :
    Kindling b h u → (∀ i, MetB h (v i)) →
    ∀ e : S ≃ S', (∀ i : S, v i.val = v' (e i).val) → J σ u v S = J σ' u v' S'
  slot_add {σ : Type} [Finite σ] [DecidableEq σ] {u v j S x y} :
    Kindling b h u → (∀ i, MetB h (v i)) → j ∈ S → MetB h x → MetB h y →
    J σ u (update v j (x+y)) S = J σ u (update v j x) S + J σ u (update v j y) S
  slot_smul {σ : Type} [Finite σ] [DecidableEq σ] {u v j S x} :
    Kindling b h u → (∀ i, MetB h (v i)) → j ∈ S → MetB h x → ∀ c : KC,
    J σ u (update v j (c • x)) S = c • J σ u (update v j x) S

  lifts {σ : Type} [Finite σ] {X R : Type} [Reps X R] [Tabular X]
      {u : X → Packet b.page} {v : σ → X → Packet b.page} :
    (∀ x, Kindling b h (u x)) → LiftsPacket u → (∀ i, Bunch h (v i)) → ∀ S,
    spec.lift (fun x => J σ (u x) (fun i => v i x) S)
  rider {σ : Type} [Finite σ] [DecidableEq σ] {X R : Type} [Reps X R] [Tabular X]
      {u v j S} {w : X → Packet b.page} :
    Kindling b h u → (∀ i, MetB h (v i)) → j ∈ S → Bunch h w → v j = packetSum w →
    J σ u v S = spec.sum (fun x => J σ u (update v j (w x)) S)
  multi {σ : Type} [Fintype σ]
      {X R : σ → Type} [∀ i, Reps (X i) (R i)] [∀ i, Tabular (X i)]
      {u v} {w : ∀ i, X i → Packet b.page} :
    Kindling b h u → (∀ i, MetB h (v i)) → (∀ i, Bunch h (w i)) →
    (∀ i, v i = packetSum (w i)) → J σ u v Finset.univ =
      spec.sum (fun x : ∀ i, X i => J σ u (fun i => w i (x i)) Finset.univ)

theorem Kindling.metB {h : Hearth (Fin (G.dim b.page))} {u} (hu : Kindling b h u) : MetB h u :=
  ⟨hu.met, _, hu.price⟩

section Nursery
variable {h : Hearth (Fin (G.dim m))} {u v : Packet m}
variable {X R : Type} [Reps X R] {f g : X → Packet m}
variable (s : h.space.Stable)

/-! ## Bounded operations -/

namespace MetB
include s

theorem zero : MetB h 0 := ⟨.zero s, 0, .zero⟩

theorem sub (hu : MetB h u) (hv : MetB h v) : MetB h (u-v) :=
  let ⟨p, hp⟩ := hu.bd
  let ⟨q, hq⟩ := hv.bd
  ⟨hu.met.sub s hv.met, min p q, (hp.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))⟩

theorem neg (hu : MetB h u) : MetB h (-u) := by simpa using sub s (zero s) hu

theorem add (hu : MetB h u) (hv : MetB h v) : MetB h (u+v) := by
  simpa using hu.sub s (hv.neg s)

theorem smul (hu : MetB h u) (c : KC) : MetB h (c • u) :=
  let ⟨p, hp⟩ := exists_price c
  let ⟨q, hq⟩ := hu.bd
  ⟨hu.met.smul s c, p + q, hp.smul hq⟩

theorem real_smul (hu : MetB h u) (c : K) : MetB h (c • u) := by
  simpa only [IsScalarTower.algebraMap_smul] using hu.smul s (algebraMap K KC c)

theorem sum {α : Type*} {t : Finset α} {u : α → Packet m}
    (g : ∀ i ∈ t, MetB h (u i)) : MetB h (∑ i ∈ t, u i) :=
  Finset.sum_induction u (MetB h) (fun _ _ => add s) (zero s) g

end MetB

namespace Bunch

theorem point (hf : Bunch h f) (x : X) : MetB h (f x) :=
  let ⟨p, hp⟩ := hf.bd
  ⟨hf.met x, p, hp x⟩

theorem comp (hf : Bunch h f) {Y S : Type} [Reps Y S] {g : Y → X} (hg : Lifts g) :
    Bunch h (fun y => f (g y)) := by
  obtain ⟨p, hp⟩ := hf.bd
  refine ⟨fun y => hf.met _, ?_, p, fun y => hp _⟩
  exact LiftsOn.comp hf.lift ((hg.comp LiftsOn.id.fst (fun _ _ => trivial)).pair LiftsOn.id.snd)
    (fun _ _ => trivial)

include s

theorem const (hu : MetB h u) : Bunch h (fun _ : X => u) :=
  let ⟨p, hp⟩ := hu.bd
  ⟨fun _ => hu.met, (hu.met.has.lifts_uncurry s).comp LiftsOn.id.snd (fun _ _ => trivial),
    p, fun _ => hp⟩

theorem zero : Bunch h (0 : X → Packet m) := const s (.zero s)

theorem sub (hf : Bunch h f) (hg : Bunch h g) : Bunch h (f-g) :=
  let ⟨p, hp⟩ := hf.bd
  let ⟨q, hq⟩ := hg.bd
  ⟨fun x => (hf.met x).sub s (hg.met x), LiftsOn.sub hf.lift hg.lift, min p q,
    (hp.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))⟩

theorem neg (hf : Bunch h f) : Bunch h (-f) := by
  simpa using sub s (zero s) hf

theorem add (hf : Bunch h f) (hg : Bunch h g) : Bunch h (f+g) := by
  simpa using hf.sub s (hg.neg s)

theorem smul_family (hf : Bunch h f) {c : X → KC} (hc : Lifts c)
    {p} (hp : Price p c) : Bunch h (fun x => c x • f x) :=
  let ⟨q, hq⟩ := hf.bd
  ⟨fun x => (hf.met x).smul s _, (hc.comp LiftsOn.id.fst (fun _ _ => trivial)).smul hf.lift,
    p + q, fun x => (hp x).smul (hq x)⟩

theorem smul (hf : Bunch h f) (c : KC) : Bunch h (c • f) :=
  let ⟨p, hp⟩ := exists_price c
  hf.smul_family s (.const c) (p := p) (fun _ => hp)

theorem real_smul (hf : Bunch h f) (c : K) : Bunch h (c • f) := by
  simpa only [IsScalarTower.algebraMap_smul] using hf.smul s (algebraMap K KC c)

theorem sum {α : Type*} {t : Finset α} {w : α → X → Packet m}
    (g : ∀ i ∈ t, Bunch h (w i)) : Bunch h (∑ i ∈ t, w i) :=
  Finset.sum_induction w (Bunch h) (fun _ _ => add s) (zero s) g

end Bunch

/-! ## Summing a bunch -/

variable [Tabular X]

theorem packetSum_entry (f : X → Packet m) (a z i j) :
    packetSum f a z i j = ∫ᶻ t, f t a z i j ∂tabZ X :=
  map_integralZ _ _ (Matrix.entryLinearMap K KC i j)

include s in
theorem has_packetSum [GenericTheory] (hf : ∀ x, h.Has (f x)) (hl : LiftsPacket f) :
    h.Has (packetSum f) := by
  intro i j
  simp only [packetSum_entry]
  exact s.integral (F := fun x _ z => f x z.1 z.2 i j)
    (fun _ => (LiftsOn.entry hl i j).mono (Set.subset_univ _))
    (fun x _ => hf x i j)

theorem symm_packetSum (hf : ∀ x, (f x).FSymm) : (packetSum f).FSymm := by
  intro a z
  apply Matrix.IsSymm.ext_iff.mpr
  intro i j
  rw [packetSum_entry, packetSum_entry]
  congr 1
  exact funext fun x => Matrix.IsSymm.ext_iff.mp (hf x a z) i j

theorem price_packetSum [GenericTheory] (hl : LiftsPacket f)
    {p q} (hp : Price p (tabCard X)) (hq : Price q f) : Price (p+q) (packetSum f) :=
  fun a z => price_integralZ_finite (by rwa [tabZ_mass])
    (LiftsOn.comp hl (LiftsOn.id.pair (.const (a, z))) (fun _ _ => trivial))
    (fun x _ => hq x a z)

open scoped Matrix
omit [Request] [Design] [Forecast] [Size] in
private theorem slice_sum (v : SW.Vec KC) (m : X → KM) (hm : ∀ x, SW.Slice v (m x)) :
    SW.Slice v (integralZ (tabZ X) m) := by
  constructor
  · let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K KC).toLinearMap
    change L (integralZ (tabZ X) m) = _
    rw [map_integralZ]
    congr 1
    exact funext fun x => (hm x).1
  · let L : KM →ₗ[K] SW.Vec KC :=
      { toFun := fun a => a *ᵥ v
        map_add' := fun _ _ => Matrix.add_mulVec ..
        map_smul' := fun _ _ => Matrix.smul_mulVec .. }
    change L (integralZ (tabZ X) m) = _
    rw [map_integralZ, show (fun x => L (m x)) = fun _ => 0 from funext (fun x => (hm x).2),
      integralZ_zero]

variable [GenericTheory] [IntegrationTheory]

theorem mode_packetSum (hl : LiftsPacket f) (a k x) :
    Clock.mode (packetSum f a) k x = ∫ᶻ t, Clock.mode (f t a) k x ∂tabZ X := by
  simp only [Clock.mode, fourierCoeffZ_apply]
  calc
    _ = ∫ᶻ w, ∫ᶻ t, waveZ (-k) w • f t a (w, x) ∂tabZ X ∂unitZ := by
        congr 1
        funext w
        exact map_integralZ _ _ ((LinearMap.lsmul KC KM _).restrictScalars K)
    _ = _ := integralZ_swap_finite <|
      ((LiftsOn.const (-k)).pairZ LiftsOn.id.fst).wave.smul <| LiftsOn.comp hl
        (LiftsOn.id.snd.pair ((LiftsOn.const a).pair (LiftsOn.id.fst.pair (.const x))))
        (fun _ _ => trivial)

theorem mean_packetSum (hl : LiftsPacket f) (a x) :
    Clock.mean (packetSum f a) x = ∫ᶻ t, Clock.mean (f t a) x ∂tabZ X := by
  simp only [← Clock.mode_DC]
  exact mode_packetSum hl a 0 x

theorem osc_packetSum (hl : LiftsPacket f) :
    (fun a => Clock.osc (packetSum f a)) =
      packetSum (fun x a => Clock.osc (f x a)) := by
  funext a z
  change packetSum f a z - Clock.mean (packetSum f a) z.2 = _
  rw [mean_packetSum hl, packetSum, ← integralZ_sub]
  rfl

omit [Tabular X] in
theorem liftsPacket_osc (hl : LiftsPacket f) :
    LiftsPacket (fun x a => Clock.osc (f x a)) := by
  exact LiftsOn.sub hl (LiftsOn.integralZ_finite (μ := unitZ)
    (LiftsOn.comp (W := Set.univ) (p := fun z => f z.1 z.2.1 z.2.2) hl
      (LiftsOn.id.fst.fst.pair
        (LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd.snd)))
      (fun _ _ => trivial)))

theorem sliced_packetSum (hl : LiftsPacket f) {a plan}
    (hf : ∀ x, Axis.Plan.Sliced plan (f x a)) : plan.Sliced (packetSum f a) := by
  intro k hk w hw z hz
  let C : KM →ₗ[KC] KM :=
    { toFun := fun A => w.Y (fun _ => A) z
      map_add' := fun A B => congrFun (w.lin_Y.map_add (fun _ => A) (fun _ => B)) z
      map_smul' := fun c A => congrFun (w.lin_Y.map_smul c (fun _ => A)) z }
  change SW.Slice _ ((C.restrictScalars K) (Clock.mode _ k (w.chart z)))
  rw [mode_packetSum hl, map_integralZ]
  exact slice_sum _ _ (fun x => hf x k hk w hw z hz)

include s

theorem met_packetSum (hf : ∀ x, (f x).Met h) (hl : LiftsPacket f) :
    (packetSum f).Met h where
  has := has_packetSum s (fun x => (hf x).has) hl
  symm := symm_packetSum fun x => (hf x).symm
  sliced a := by
    rw [congrFun (osc_packetSum hl) a]
    exact sliced_packetSum (liftsPacket_osc hl) (fun x => (hf x).sliced a)

theorem wave_packetSum (hf : ∀ x, h.Wave (f x)) (hl : LiftsPacket f) :
    h.Wave (packetSum f) where
  has := has_packetSum s (fun x => (hf x).has) hl
  mean a := by
    funext x
    rw [mean_packetSum hl]
    simp only [(hf _).mean, Pi.zero_apply, integralZ_zero]
  sliced a := sliced_packetSum hl (fun x => (hf x).sliced a)

theorem Bunch.metB (hf : Bunch h f) : MetB h (packetSum f) :=
  let ⟨_, p⟩ := exists_price (tabCard X)
  let ⟨_, q⟩ := hf.bd
  ⟨met_packetSum s hf.met hf.lift, _, price_packetSum hf.lift p q⟩

end Nursery

section Kindling

variable {h : Hearth (Fin (G.dim b.page))} {u v : Packet b.page}
variable {σ : Type} [Finite σ] {w : σ → Packet b.page} {p q : ℝ}
variable (s : h.space.Stable)
include s

namespace Kindling

theorem zero : Kindling b h 0 := ⟨.zero s, .zero⟩

theorem sub (hu : Kindling b h u) (hv : Kindling b h v) : Kindling b h (u-v) :=
  ⟨hu.met.sub s hv.met, hu.price.sub hv.price⟩

theorem neg (hu : Kindling b h u) : Kindling b h (-u) :=
  ⟨hu.met.neg s, hu.price.neg⟩

theorem add (hu : Kindling b h u) (hv : Kindling b h v) : Kindling b h (u+v) :=
  ⟨hu.met.add s hv.met, hu.price.add hv.price⟩

theorem smul (hu : Kindling b h u) {c : KC} (hp : Price 0 c) : Kindling b h (c • u) :=
  ⟨hu.met.smul s c, (hp.smul hu.price).mono (zero_add _).ge⟩

theorem real_smul (hu : Kindling b h u) {c : K} (hp : Price 0 c) : Kindling b h (c • u) :=
  ⟨(hu.metB.real_smul s c).met, (hp.smul hu.price).mono (zero_add _).ge⟩

theorem sum {α : Type*} {t : Finset α} {u : α → Packet b.page}
    (g : ∀ i ∈ t, Kindling b h (u i)) : Kindling b h (∑ i ∈ t, u i) :=
  Finset.sum_induction u (Kindling b h) (fun _ _ => add s) (zero s) g

theorem affine (hu : Kindling b h u) (hm : ∀ i, (w i).Met h) (hp : ∀ i, Price p (w i))
    {z} (hz : z ∈ disc (b.f-p) 0) : Kindling b h (affine u w z) := by
  have bz : Price (b.f-p) z := High.price (by simpa [disc] using hz)
  cases nonempty_fintype σ
  rw [Butterfly.affine, finsum_eq_sum_of_fintype]
  refine hu.add s (sum s fun i _ => ?_)
  have mb : MetB h (w i) := ⟨hm i, _, hp i⟩
  exact ⟨(mb.real_smul s _).met, ((bz i).smul (hp i)).mono (sub_add_cancel ..).ge⟩

end Kindling

theorem Probe.kindling {S : Finset σ} {d} (hd : Probe b p q S d)
    (hu : Kindling b h u) (hm : ∀ i, (w i).Met h) (hp : ∀ i, Price p (w i)) (j) :
    Kindling b h (affine u w (d.z j)) :=
  hu.affine s hm hp (hd.near j)

end Kindling

namespace Calorie

variable {h : Hearth (Fin (G.dim b.page))}
variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Module KC A]
variable {spec : TabSpec A} {f : Packet b.page → A} {J : Slots b A}
variable (C : Calorie b h spec f J)
include C
variable {u u' : Packet b.page}
variable {σ : Type} [Finite σ] {v : σ → Packet b.page} {S : Finset σ}

/-! ### Prices and first-order expansions -/

theorem price (hu : Kindling b h u) : Price (-b.f) (f u) := by
  simpa [C.empty] using C.price_j (v := fun (_ : Empty) => 0) (p := fun _ => 0)
    hu (fun i => nomatch i) (fun i => nomatch i) ∅

theorem lip_j {p : σ → ℝ} {q} (hu : Kindling b h u) (hu' : Kindling b h u')
    (hv : ∀ i, (v i).Met h) (hp : ∀ i, Price (p i) (v i))
    (hq : Price q (u-u')) (S : Finset σ) :
    Price (q + (∑ i ∈ S, p i) - (S.card+1)*b.f) (J σ u v S - J σ u' v S) :=
  C.delta_j hu hu' hv hv hp hp hq (by intro i; rw [sub_self]; exact .zero) S

theorem lip {q} (hu : Kindling b h u) (hu' : Kindling b h u')
    (hq : Price q (u-u')) : Price (q-b.f) (f u - f u') := by
  simpa [C.empty] using C.lip_j (v := fun (_ : Empty) => 0) (p := fun _ => 0)
    hu hu' (fun i => nomatch i) (fun i => nomatch i) hq ∅

theorem arc {u : K → Packet b.page} (hu : ∀ t ∈ delta, Kindling b h (u t))
    (ha : Arc u) : Arc (fun t => f (u t)) := by
  simpa only [C.empty] using C.arc_j (v := fun (_ : Empty) => 0)
    hu (fun i => nomatch i) (fun i => nomatch i) ha (fun i => nomatch i) ∅

theorem lifts_empty {X R : Type} [Reps X R] [Tabular X]
    {u : X → Packet b.page} (hu : ∀ x, Kindling b h (u x)) (hl : LiftsPacket u) :
    spec.lift (fun x => f (u x)) := by
  simpa only [C.empty] using C.lifts (v := fun (_ : Empty) => 0)
    hu hl (fun i => nomatch i) ∅

theorem one_price (hu : Kindling b h u) {x : Packet b.page} (hx : x.Met h)
    {q} (hq : Price q x) :
    Price (q-2*b.f) (J Unit u (fun _ => x) Finset.univ) := by
  have := C.price_j hu (fun _ : Unit => hx) (fun _ => hq) Finset.univ
  norm_num at this
  exact this

theorem one_lip (hu : Kindling b h u) (hu' : Kindling b h u')
    {x : Packet b.page} (hx : x.Met h) {q} (hq : Price q x) {p} (hp : Price p (u-u')) :
    Price (p+q-2*b.f)
      (J Unit u (fun _ => x) Finset.univ - J Unit u' (fun _ => x) Finset.univ) := by
  have := C.lip_j hu hu' (fun _ : Unit => hx) (fun _ => hq) hp Finset.univ
  norm_num at this
  exact this

theorem quadratic (hu : Kindling b h u) {x : Packet b.page} (hx : Kindling b h x)
    {q} (hq : Price q x) (he : b.f ≤ q) :
    Price (2*q-3*b.f) (f (u+x) - f u - J Unit u (fun _ => x) Finset.univ) := by
  have e : J (Fin 1) u (fun _ => x) Finset.univ = J Unit u (fun _ => x) Finset.univ :=
    C.reindex hu (fun _ => hx.metB) (Fintype.equivOfCardEq (by simp)) (fun _ => rfl)
  have := C.taylor hu hx hq he 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, e,
      show (Finset.univ : Finset (Fin 0)) = ∅ by simp, C.empty] at this
  norm_num at this
  rwa [sub_sub]

/-- Linearize, allowing a different base for the derivative. -/
theorem first [PriceGroup A] (hu : Kindling b h u) {x : Packet b.page}
    (hx : Kindling b h x) (hu' : Kindling b h u') {q} (hq : Price q x)
    {p} (hp : Price p (u-u')) (he : b.f ≤ q) :
    Price (q + min p q - 3*b.f)
      (f (u+x) - f u - J Unit u' (fun _ => x) Finset.univ) :=
  ((C.quadratic hu hx hq he).mono (by linarith only [min_le_right p q])).sub_trans
    ((C.one_lip hu hu' hx.met hq hp).mono (by linarith only [min_le_left p q, C.pos]))

/-! ### Elementary slot consequences -/

variable (hu : Kindling b h u) (hv : ∀ i, MetB h (v i))
include hu hv

theorem congr {w} (h : ∀ i ∈ S, v i = w i) : J σ u v S = J σ u w S :=
  C.reindex hu hv (Equiv.refl _) fun i => h _ i.2

theorem singleton (j : σ) :
    J σ u v {j} = J Unit u (fun _ => v j) Finset.univ :=
  C.reindex hu hv (Fintype.equivOfCardEq (by simp)) fun i =>
    congrArg v (Finset.mem_singleton.mp i.2)

theorem slot_zero [DecidableEq σ] {j : σ} (hj : j ∈ S) : J σ u (update v j 0) S = 0 := by
  simpa using C.slot_smul hu hv hj (hv j) 0

theorem eq_zero {j : σ} (hj : j ∈ S) (hz : v j = 0) : J σ u v S = 0 := by
  classical
  simpa [← hz] using C.slot_zero hu hv hj

theorem slot_neg [DecidableEq σ] {j : σ} (hj : j ∈ S) {x : Packet b.page}
    (hx : MetB h x) :
    J σ u (update v j (-x)) S = -J σ u (update v j x) S := by
  simpa using C.slot_smul hu hv hj hx (-1)

theorem slot_sub [DecidableEq σ] {j : σ} (hj : j ∈ S) {x y : Packet b.page}
    (hx : MetB h x) (hy : MetB h y) :
    J σ u (update v j (x-y)) S = J σ u (update v j x) S - J σ u (update v j y) S := by
  rw [sub_eq_add_neg, C.slot_add hu hv hj hx (hy.neg C.stable), C.slot_neg hu hv hj hy,
    sub_eq_add_neg]

theorem slot_sum [DecidableEq σ] {j : σ} (hj : j ∈ S) {α : Type*} {t : Finset α}
    {x : α → Packet b.page} (hx : ∀ i ∈ t, MetB h (x i)) :
    J σ u (update v j (∑ i ∈ t, x i)) S = ∑ i ∈ t, J σ u (update v j (x i)) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, C.slot_zero hu hv hj]
  | @insert i t hi ih =>
    have ht : ∀ a ∈ t, MetB h (x a) := fun a ha => hx a (Finset.mem_insert_of_mem ha)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      C.slot_add hu hv hj (hx i (by simp)) (MetB.sum C.stable ht), ih ht]

theorem rescale (c : σ → KC) (S : Finset σ) :
    J σ u (fun i => c i • v i) S = (∏ i ∈ S, c i) • J σ u v S := by
  classical
  let w (T : Finset σ) i := if i ∈ T then c i • v i else v i
  have m (T : Finset σ) (i) : MetB h (w T i) := by
    unfold w; split; exact (hv i).smul C.stable _; exact hv i
  rw [← C.congr hu (m S) (w := fun i => c i • v i) (fun i hi => ite_eq_left hi)]
  suffices ∀ T ⊆ S, J σ u (w T) S = (∏ i ∈ T, c i) • J σ u v S from this S (by rfl)
  intro T
  induction T using Finset.induction_on with
  | empty => simp [w]
  | @insert i T hi ih =>
    intro sub
    have e : w (insert i T) = update (w T) i (c i • w T i) := by
      funext k
      by_cases hk : k = i
      · simp [w, hk, hi]
      · simp [w, hk]
    rw [e, C.slot_smul hu (m T) (sub (Finset.mem_insert_self ..)) (m T i), update_eq_self,
      ih (fun _ hj => sub (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi, mul_smul]

theorem rescale_real [IsScalarTower K KC A] (c : σ → K) (S : Finset σ) :
    J σ u (fun i => c i • v i) S = (∏ i ∈ S, c i) • J σ u v S := by
  simpa only [← map_prod, IsScalarTower.algebraMap_smul] using
    C.rescale hu hv (fun i => algebraMap K KC (c i)) S

omit hv
omit C hu in
private theorem take (v : Unit → Packet b.page) (x) : update v () x = fun _ => x := by
  funext ⟨⟩
  exact update_self ..

theorem one_zero : J Unit u (fun _ => 0) Finset.univ = 0 := by
  simpa only [take] using C.slot_zero hu (fun _ => hu.metB) (Finset.mem_univ ())

theorem one_neg {x} (hx : MetB h x) :
    J Unit u (fun _ => -x) Finset.univ = -J Unit u (fun _ => x) Finset.univ := by
  simpa only [take] using C.slot_neg hu (fun _ => hx) (Finset.mem_univ ()) hx

theorem one_add {x y} (hx : MetB h x) (hy : MetB h y) :
    J Unit u (fun _ => x+y) Finset.univ =
      J Unit u (fun _ => x) Finset.univ + J Unit u (fun _ => y) Finset.univ := by
  simpa only [take] using C.slot_add hu (fun _ => hx) (Finset.mem_univ ()) hx hy

theorem one_sub {x y} (hx : MetB h x) (hy : MetB h y) :
    J Unit u (fun _ => x-y) Finset.univ =
      J Unit u (fun _ => x) Finset.univ - J Unit u (fun _ => y) Finset.univ := by
  simpa only [take] using C.slot_sub hu (fun _ => hx) (Finset.mem_univ ()) hx hy

theorem one_sum {α : Type*} {t : Finset α} {x : α → Packet b.page}
    (hx : ∀ i ∈ t, MetB h (x i)) :
    J Unit u (fun _ => ∑ i ∈ t, x i) Finset.univ =
      ∑ i ∈ t, J Unit u (fun _ => x i) Finset.univ := by
  simpa only [take] using C.slot_sum hu (fun _ => hu.metB) (Finset.mem_univ ()) hx

theorem one_smul {x} (hx : MetB h x) (c : KC) :
    J Unit u (fun _ => c • x) Finset.univ = c • J Unit u (fun _ => x) Finset.univ := by
  simpa only [take] using C.slot_smul hu (fun _ => hx) (Finset.mem_univ ()) hx c

theorem one_real_smul [IsScalarTower K KC A] {x} (hx : MetB h x) (c : K) :
    J Unit u (fun _ => c • x) Finset.univ = c • J Unit u (fun _ => x) Finset.univ := by
  simpa only [IsScalarTower.algebraMap_smul] using C.one_smul hu hx (algebraMap K KC c)

theorem one_rider {X R : Type} [Reps X R] [Tabular X] {w : X → Packet b.page}
    {x} (hx : MetB h x) (hw : Bunch h w) (he : x = packetSum w) :
    J Unit u (fun _ => x) Finset.univ =
      spec.sum (fun t => J Unit u (fun _ => w t) Finset.univ) := by
  simpa only [take] using C.rider hu (fun _ => hx) (Finset.mem_univ ()) hw he

end Calorie

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
