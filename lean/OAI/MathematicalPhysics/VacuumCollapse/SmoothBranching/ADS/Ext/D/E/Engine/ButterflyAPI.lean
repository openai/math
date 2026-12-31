module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Butterfly: varying a solve

See `Furnace`: a *true* solution operator of the axial oscillation system.
How does it depend on its input (metric and seed)? One wants very precise
control of variation, down to individual polarized coefficients.
We simply take derivatives (`Butterfly.variation`) of this operator.

Then `ButterflyTheory`:

* `Spark` property of scalar outputs. They respect inflation (in auxiliary
  variables). In particular:
  * Full holomorphic control when varying the input, hence Taylor estimates.
  * Coefficients exactly complex multilinear. Even over sums indexed by a
    table (in particular, one can expand in modes of such large catalogs).
* The fields vary within their grammar; fixed point relation.
* Bare case (i.e. no prior effective equation): the coefficients are governed
  exactly by formal vacuum and optical equations.

Files:

* `Mixed`: coefficients `mixed` and `variation`;
* here: contract, price/Taylor and multilinearity consequences.

Related especially to D10 (including bare comparisons, cf. D5 and D9).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open ZoomCalc Raw
open scoped ZoomCalc.Tablet

variable [Zoom]
variable {i σ T R : Type}

/-! ## Variation directions -/

namespace Fuel

/-- Liftability as a family of fields. -/
structure Joint [Finite i] [Reps T R] (u : T → Fuel i) : Prop where
  fst : Lifts (fun z : T × Air × K4 => (u z.1).1 z.2.1 z.2.2)
  snd : Lifts (fun z : T × Site i => (u z.1).2 z.2.1 z.2.2)

/-- A table sum, with weights. -/
def blend [Reps T R] [Tabular T] (c : T → KC) (u : T → Fuel i) : Fuel i :=
  (fun a x => ∫ᶻ t, c t • (u t).1 a x ∂tabZ T,
   fun a z => ∫ᶻ t, c t • (u t).2 a z ∂tabZ T)

end Fuel

namespace Hearth

variable [Finite i] [Reps T R] (h : Hearth i) (f : Furnace i) (l : Load)

/-- Allowed direction, not normalized. -/
structure Wild (v : Fuel i) : Prop where
  met : h.Met v.1
  symm (a x) : (v.1 a x).IsSymm
  wave : h.Wave v.2
  bound : ∃ p, Price p v

/-- Allowed direction within bounds, so it can be added to a paid input. -/
structure Fits (v : Fuel i) : Prop where
  wild : h.Wild v
  fst : Price (f.oracle.floor l) v.1
  snd : Price (f.oracle.floor l + f.oracle.w) v.2

/-- A family of directions. -/
structure Gang (u : T → Fuel i) : Prop where
  joint : Fuel.Joint u
  wild (t) : h.Wild (u t)
  bound : ∃ p, Price p u

end Hearth

/-! ## Varying a scalar reading -/

namespace Butterfly

variable [Finite i] (h : Hearth i) (f : Furnace i) (l : Load)

/-- Inflation hypotheses. -/
structure Fire {ρ : Type} (P : Space (Aux ρ)) (k : Aux ρ → Fuel i) : Prop where
  full : P.Full f.oracle.w
  paid (t) : h.Paid f l (k t)
  met : h.MetAux P (fun t => (k t).1)
  seed : h.HasAux P (fun t => (k t).2)

/-- A scalar reading which respects inflation.
Think e.g. density component at some point. -/
structure Spark (r : Fuel i → KC) : Prop where
  glow {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} {k} :
    Fire h f l P k → P (fun t => r (k t))

/-- Similarly for a field. -/
structure Plume {X A : Type} [Reps X A] (U : Set X) (r : Fuel i → X → KC) : Prop where
  spark {x} : x ∈ U → Spark h f l (fun k => r k x)
  glow {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} {k} :
    Fire h f l P k → LiftsOn (fun z : Aux ρ × X => r (k z.1) z.2) (Set.univ ×ˢ U)

end Butterfly

open Butterfly

namespace Furnace

/-- Where we monitor the optical outputs. -/
def deck (f : Furnace i) : Set (View i) :=
  {z | z.2.2 ∈ f.oracle.Ω}

/-! ## Response coefficients -/

variable [Finite i] (f : Furnace i) (l : Load)

/-- Coefficient of the output. Definitionally a variation per scalar site.
We reset the passage cap to the furnace cap. -/
def response (k : Fuel i) (v : σ → Fuel i) (S : Finset σ) : Output i where
  y a z := Matrix.of fun b c => variation (fun k => (f.solve l k).y a z b c) k v S
  F a z := Matrix.of fun b c => variation (fun k => (f.solve l k).F a z b c) k v S
  H a z := variation (fun k => (f.solve l k).H a z) k v S
  J a z := variation (fun k => (f.solve l k).J a z) k v S
  pass a :=
    { cap := f.cap
      G := fun ℓ z => variation (fun k => (f.solve l k).G ℓ a z) k v S
      V := fun ℓ z => variation (fun k => (f.solve l k).V ℓ a z) k v S }

theorem solve_cap (k : Fuel i) (a) : ((f.solve l k).pass a).cap = f.cap := by
  rw [solve_finish]
  rfl

@[simp] theorem response_empty (k : Fuel i) (v : σ → Fuel i) :
    f.response l k v ∅ = f.solve l k := by
  have e (a) : (f.solve l k).pass a =
      ⟨f.cap, fun ℓ => (f.solve l k).G ℓ a, fun ℓ => (f.solve l k).V ℓ a⟩ := by
    rw [← f.solve_cap l k a]
    rfl
  simp only [response, variation_empty]
  exact congrArg (Output.mk _ _ _ _) (funext fun a => (e a).symm)

end Furnace

namespace Butterfly

variable [Finite i]

/-- Grammar and linear equations satisfied by a coefficient. -/
structure Burn (h : Hearth i) (f : Furnace i) (l : Load)
    (k : Fuel i) (v : σ → Fuel i) (S : Finset σ) : Prop where
  graded : h.Graded f (f.response l k v S)
  feedback : h.Feedback f (slot k v S).2 (f.response l k v S).y (f.response l k v S).F
  eff (a x b c) : (f.response l k v S).eff a x b c =
    variation (fun k => (f.solve l k).eff a x b c) k v S

/-! ## Bare response equations -/

variable [Finite σ]

/-- Formal full metric built from responses. Only squarefree terms matter. -/
def fullSeries (k : Fuel i) (v : σ → Fuel i) (o : Finset σ → Output i)
    (a : Air) (θ : Clock i) : Series σ MF :=
  Series.squarefree fun S => (slot k v S).1 a + freeze ((o S).y a) θ

open EE.Formal in
/-- Bare vacuum-density and momentum-square rules. -/
structure Glass (Λ : KC) (k : Fuel i) (v : σ → Fuel i)
    (o : Finset σ → Output i) : Prop where
  F (S a θ) :
    let g := fullSeries k v o a θ
    let μ := EE.Formal.vol g (Raw.vol (g 0))
    freeze ((o S).F a) θ = density (Series.C Λ) μ g (MI.mark S)
  H (S a θ x p) :
    let g := fullSeries k v o a θ
    (o S).H a (θ, x, p) = Score.form (upper g (MI.mark S) x) p

open Set Avg

def HSeries (o : Finset σ → Output i) (a : Air) :=
  Series.squarefree fun S => (o S).H a

def GSeries (o : Finset σ → Output i) (a : Air) (ℓ : ℕ) :=
  Series.squarefree fun S => (o S).G ℓ a

/-- Squarefree optical equations for a given coefficient. -/
structure Gleam (Ω : Port) (D : Device i) (o : Finset σ → Output i)
    (S : Finset σ) (a : Air) : Prop where
  lateG (ℓ : ℕ) : S.card ≤ ℓ → EqOn ((o S).G ℓ a) 0 (over Ω)
  lateV (ℓ : ℕ) : S.card ≤ ℓ → EqOn ((o S).V ℓ a) 0 Ω
  mean (ℓ) : EqOn (Clock.mean ((o S).G ℓ a)) 0 Ω
  flux (ℓ) : EqOn ((o S).V ℓ a) (flux (HSeries o a) (GSeries o a) ℓ (MI.mark S)) Ω
  fault (ℓ) : EqOn (D.fault (HSeries o a) (GSeries o a) ℓ (MI.mark S)) 0 (over Ω)
  result : EqOn ((o S).J a) (D.result (HSeries o a) (GSeries o a) (MI.mark S)) Ω

end Butterfly

/-! ## Theory -/

local macro "∀bf " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ", " t:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i] {$h : Hearth $i} {$f : Furnace $i} {$l : Load}, $t)
local macro "∀lit " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ", " t:term : term =>
  `(∀bf $i $h $f $l, Hearth.Lit $h $f $l → $t)

class ButterflyTheory : Prop where
  -- Scalar variation.
  hol : ∀bf i h f l, ∀ {r}, Spark h f l r → h.Lit f l →
    ∀ {σ : Type} [Finite σ] {k} {v : σ → Fuel i},
      h.Paid f l k → (∀ j, h.Fits f l (v j)) →
      Hol (fun z => r (affine k v z)) (disc 0 0)
  /-- Single-slot exchange law. -/
  rider : ∀bf i h f l, ∀ {r}, Spark h f l r → h.Lit f l →
    ∀ {σ : Type} [Finite σ] [DecidableEq σ] {T R : Type} [Reps T R] [Tabular T]
      {k} {v : σ → Fuel i} {S : Finset σ} {j : σ} {u : T → Fuel i} {c : T → KC},
      h.Paid f l k → (∀ j, h.Wild (v j)) → j ∈ S →
      h.Gang u → Lifts c → v j = Fuel.blend c u →
      variation r k v S = ∫ᶻ t, c t * variation r k (Function.update v j (u t)) S ∂tabZ T

  /-- Joint liftability of coefficients. -/
  lifts : ∀bf i h f l, ∀ {X A : Type} [Reps X A] {U : Set X} {r},
    Plume h f l U r → h.Lit f l →
    ∀ {σ : Type} [Finite σ] {T R : Type} [Reps T R] [Tabular T]
      {k : T → Fuel i} {v : σ → T → Fuel i},
      (∀ t, h.Paid f l (k t)) → Fuel.Joint k → (∀ j, h.Gang (v j)) → ∀ S : Finset σ,
      LiftsOn (fun z : T × X => variation (fun k => r k z.2) (k z.1) (fun j => v j z.1) S)
        (Set.univ ×ˢ U)

  -- Applying to the solve.
  plume_met : ∀lit i h f l, ∀ b c,
    Plume h f l Set.univ (fun k (z : Site i) => k.1 z.1 z.2.2 b c)
  plume_seed : ∀lit i h f l, ∀ b c,
    Plume h f l Set.univ (fun k (z : Site i) => k.2 z.1 z.2 b c)
  plume_y : ∀lit i h f l, ∀ b c,
    Plume h f l Set.univ (fun k (z : Site i) => (f.solve l k).y z.1 z.2 b c)
  plume_F : ∀lit i h f l, ∀ b c,
    Plume h f l Set.univ (fun k (z : Site i) => (f.solve l k).F z.1 z.2 b c)
  plume_eff : ∀lit i h f l, ∀ b c,
    Plume h f l Set.univ (fun k (z : Site i) => (f.solve l k).eff z.1 z.2.2 b c)
  plume_H : ∀lit i h f l, Plume h f l f.deck (fun k z => (f.solve l k).H z.1 z.2)
  plume_J : ∀lit i h f l, Plume h f l f.deck (fun k z => (f.solve l k).J z.1 z.2.2)
  plume_G : ∀lit i h f l, ∀ ℓ, Plume h f l f.deck (fun k z => (f.solve l k).G ℓ z.1 z.2)
  plume_V : ∀lit i h f l, ∀ ℓ, Plume h f l f.deck (fun k z => (f.solve l k).V ℓ z.1 z.2.2)

  burn : ∀lit i h f l,
    ∀ {σ : Type} [Finite σ] {k} {v : σ → Fuel i},
      h.Paid f l k → (∀ j, h.Wild (v j)) → ∀ S, Burn h f l k v S
  glass : ∀ [Zoom] {i : Type} [Finite i] {h : Hearth i} {f : Furnace i}, h.Lit f .bare →
    ∀ {σ : Type} [Finite σ] {k} {v : σ → Fuel i},
      h.Paid f .bare k → (∀ j, h.Wild (v j)) →
      Glass f.oracle.Λ k v (f.response .bare k v)
  gleam : ∀ [Zoom] {i : Type} [Finite i] {h : Hearth i} {f : Furnace i}, h.Lit f .bare →
    ∀ {σ : Type} [Finite σ] {k} {v : σ → Fuel i},
      h.Paid f .bare k → (∀ j, h.Wild (v j)) → k.2 = 0 →
      ∀ {S : Finset σ}, S.card ≤ f.cap →
      ∀ a, Gleam f.oracle.Ω (f.dev a) (f.response .bare k v) S a

namespace Hearth.Lit
export ButterflyTheory (plume_met plume_seed plume_y plume_F plume_eff plume_H plume_J plume_G
  plume_V burn glass gleam)
end Hearth.Lit

namespace Butterfly.Spark
export ButterflyTheory (hol rider)
end Butterfly.Spark

namespace Butterfly.Plume
export ButterflyTheory (lifts)
end Butterfly.Plume

end

/-!
## Elementary fuel rules

Allowed and paid directions; changing scales; tables.
-/

section
open ZoomCalc Raw Butterfly

variable [Zoom] {i σ T R : Type}
variable [Finite i]

namespace Butterfly

variable {X A : Type} [Prices X] [Reps X A]
  {P : Space X} {g k : X → KC}

theorem stable_lifts (s : P.Stable) (hg : P g) : Lifts g :=
  s.lifts (f := fun _ => g) hg ()

theorem stable_zero (s : P.Stable) : P 0 := s.zero

theorem stable_add (s : P.Stable) (hg : P g) (hk : P k) : P (g + k) :=
  s.add (f := fun _ => g) (g := fun _ => k) hg hk

theorem stable_sub (s : P.Stable) (hg : P g) (hk : P k) : P (g - k) :=
  s.sub (f := fun _ => g) (g := fun _ => k) hg hk

theorem stable_neg (s : P.Stable) (hg : P g) : P (-g) :=
  s.neg (f := fun _ => g) hg

theorem stable_smul (s : P.Stable) (c : KC) (hg : P g) : P (c • g) :=
  s.smul (f := fun _ => g) c hg

theorem full_const [Sub X] [Arcs X] {w} (s : P.Full w) (c : KC) :
    P (fun _ => c) := by
  simpa [Pi.smul_def] using stable_smul s.stable c s.one

end Butterfly

namespace Hearth.Lit

variable {h : Hearth i} {f : Furnace i} {l : Load} (hl : h.Lit f l)
include hl

private theorem wave_zero : h.Wave 0 where
  has _ _ := hl.full.stable.zero
  mean _ := Clock.mean_zero
  sliced _ := .zero

private theorem wave_sub {y z} (hy : h.Wave y) (hz : h.Wave z) :
    h.Wave (y - z) where
  has b c := stable_sub hl.full.stable (hy.has b c) (hz.has b c)
  mean a := by rw [Pi.sub_apply, Clock.mean_sub, hy.mean, hz.mean, sub_self]
  sliced a := (hy.sliced a).sub (hz.sliced a)

private theorem wave_add {y z} (hy : h.Wave y) (hz : h.Wave z) :
    h.Wave (y + z) := by
  simpa using hl.wave_sub hy (hl.wave_sub hl.wave_zero hz)

omit hl in
private theorem map_mean_smul {X B : Type} [AddCommGroup B] [Module K B] [Prices B]
    [Arcs B] [Cart B] [Module KC B] [SMulCommClass K KC B]
    (d : KC) (g : Clock i × X → B) :
    Clock.mean (d • g) = d • Clock.mean g := by
  funext x
  have e : d • g = fun y => (d • (LinearMap.id : B →ₗ[K] B)) (g y) := rfl
  rw [e, Clock.mean_map (fun _ => d • LinearMap.id)]
  rfl

private theorem wave_smul [Axis.Theory] {y} (hy : h.Wave y) (d : KC) :
    h.Wave (d • y) where
  has b c := stable_smul hl.full.stable d (hy.has b c)
  mean a := by
    rw [Pi.smul_apply, map_mean_smul, hy.mean, smul_zero]
  sliced a := Axis.Theory.sliced_smul (hy.sliced a) _

variable {u v k : Fuel i}

theorem wild_zero : h.Wild 0 where
  met _ _ := hl.full.stable.zero
  symm _ _ := Matrix.isSymm_zero
  wave := hl.wave_zero
  bound := ⟨0, .zero⟩

theorem wild_sub (hu : h.Wild u) (hv : h.Wild v) : h.Wild (u - v) where
  met b c := stable_sub hl.full.stable (hu.met b c) (hv.met b c)
  symm a x := (hu.symm a x).sub (hv.symm a x)
  wave := hl.wave_sub hu.wave hv.wave
  bound := by
    obtain ⟨p, hp⟩ := hu.bound
    obtain ⟨q, hq⟩ := hv.bound
    exact ⟨min p q, (hp.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))⟩

theorem wild_add (hu : h.Wild u) (hv : h.Wild v) : h.Wild (u + v) := by
  simpa using hl.wild_sub hu (hl.wild_sub hl.wild_zero hv)

theorem wild_smul [Axis.Theory] (hu : h.Wild u) (d : KC) : h.Wild (d • u) where
  met b c := stable_smul hl.full.stable d (hu.met b c)
  symm a x := (hu.symm a x).smul d
  wave := hl.wave_smul hu.wave d
  bound := by
    obtain ⟨_, hp⟩ := hu.bound
    obtain ⟨_, hq⟩ := exists_price d
    exact ⟨_, hq.smul hp⟩

theorem wild_real_smul [Axis.Theory] (hu : h.Wild u) (d : K) : h.Wild (d • u) := by
  rw [← IsScalarTower.algebraMap_smul KC]
  exact hl.wild_smul hu _

theorem fits_zero : h.Fits f l 0 := ⟨hl.wild_zero, .zero, .zero⟩

theorem fits_add (hu : h.Fits f l u) (hv : h.Fits f l v) : h.Fits f l (u + v) :=
  ⟨hl.wild_add hu.wild hv.wild, hu.fst.add hv.fst, hu.snd.add hv.snd⟩

theorem fits_smul [Axis.Theory] (hu : h.Fits f l u) {d : KC} (hd : Price 0 d) :
    h.Fits f l (d • u) :=
  ⟨hl.wild_smul hu.wild d, (hd.smul hu.fst).mono (zero_add _).ge,
    (hd.smul hu.snd).mono (zero_add _).ge⟩

theorem fits_real_smul [Axis.Theory] (hu : h.Fits f l u) {d : K} (hd : Price 0 d) :
    h.Fits f l (d • u) :=
  ⟨hl.wild_real_smul hu.wild d, (hd.smul hu.fst).mono (zero_add _).ge,
    (hd.smul hu.snd).mono (zero_add _).ge⟩

private theorem met_width {m} (hm : h.Met m) (a) : UniformZ f.oracle.w (m a) where
  lifts := .matrix fun b c =>
    (hl.full.width (hm b c)).lifts.comp (f := fun x => (a, 0, x))
      (.pair (.const _) (.pair (.const _) .id)) (fun _ _ => trivial)
  hol x := by
    intro g hg hg' b c
    refine (hl.full.width (hm b c)).hol (a, 0, x)
      (.pair (.const a) (.pair (.const 0) hg)) ?_
    intro t ht
    exact High.pair (by rw [sub_self]; exact .zero)
      (High.pair (by rw [sub_self]; exact .zero) (hg' ht))

theorem paid_add (hk : h.Paid f l k) (hv : h.Fits f l v) :
    h.Paid f l (k + v) := by
  have hm : h.Met (k.1 + v.1) :=
    fun b c => stable_add hl.full.stable (hk.metric.1 b c) (hv.wild.met b c)
  refine ⟨⟨hm, ?_⟩, hl.wave_add hk.wave hv.wild.wave, hk.price.add hv.snd⟩
  intro a
  have ha := hk.metric.2 a
  refine ⟨fun x => (ha.symm x).add (hv.wild.symm a x), hl.met_width hm a, ?_⟩
  rw [Prod.fst_add, Pi.add_apply, add_sub_right_comm]
  exact ha.price.add (hv.fst.apply a)

theorem fits_sub_paid {k'} (hk : h.Paid f l k) (hk' : h.Paid f l k') :
    h.Fits f l (k - k') := by
  have hp : Price (f.oracle.floor l) (k.1 - k'.1) := fun a =>
    (hk.metric.2 a).price.sub_trans (hk'.metric.2 a).price.sub_symm
  have hq := hk.price.sub hk'.price
  refine ⟨⟨?_, fun a x => ((hk.metric.2 a).symm x).sub ((hk'.metric.2 a).symm x),
    hl.wave_sub hk.wave hk'.wave,
      ⟨_, hp.pair (hq.mono (le_add_of_nonneg_right hl.valid.pos.le))⟩⟩, hp, hq⟩
  exact fun b c => stable_sub hl.full.stable (hk.metric.1 b c) (hk'.metric.1 b c)

theorem fits_sum {w : σ → Fuel i} {S : Finset σ} (hw : ∀ j ∈ S, h.Fits f l (w j)) :
    h.Fits f l (∑ j ∈ S, w j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hl.fits_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hl.fits_add (hw i (Finset.mem_insert_self ..))
      (ih fun j hj => hw _ (Finset.mem_insert_of_mem hj))

theorem wild_sum {w : σ → Fuel i} {S : Finset σ} (hw : ∀ j ∈ S, h.Wild (w j)) :
    h.Wild (∑ j ∈ S, w j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hl.wild_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hl.wild_add (hw i (Finset.mem_insert_self ..))
      (ih fun j hj => hw _ (Finset.mem_insert_of_mem hj))

theorem paid_affine [Axis.Theory] [Finite σ] (hk : h.Paid f l k)
    {v : σ → Fuel i} (hv : ∀ j, h.Fits f l (v j)) {z} (hz : Price 0 z) :
    h.Paid f l (affine k v z) := by
  let := Fintype.ofFinite σ
  rw [affine_eq]
  exact hl.paid_add hk (hl.fits_sum fun j _ => hl.fits_real_smul (hv j) (hz.apply j))

section Scale
open Filter

variable [Axis.Theory]

theorem scale_family {w : T → Fuel i} (hw : ∀ t, h.Wild (w t)) (hp : ∃ p, Price p w) :
    ∀ᶠ r in atTop, ∀ t, h.Fits f l (mon r • w t) := by
  obtain ⟨p, hp⟩ := hp
  filter_upwards [eventually_ge_atTop (f.oracle.floor l + f.oracle.w - p)] with r hr t
  have hq := ((Price.mon r).smul (hp.apply t)).mono (sub_le_iff_le_add.mp hr)
  exact ⟨hl.wild_real_smul (hw t) _, hq.fst.mono (le_add_of_nonneg_right hl.valid.pos.le), hq.snd⟩

theorem scale (hu : h.Wild u) : ∀ᶠ r in atTop, h.Fits f l (mon r • u) := by
  obtain ⟨p, hp⟩ := hu.bound
  exact (hl.scale_family (w := fun _ : Unit => u) (fun _ => hu) ⟨p, fun _ => hp⟩).mono
    (fun _ h => h ())

theorem scale_all [Finite σ] {w : σ → Fuel i} (hw : ∀ j, h.Wild (w j)) :
    ∀ᶠ r in atTop, ∀ j, h.Fits f l (mon r • w j) :=
  eventually_all.mpr fun j => hl.scale (hw j)

end Scale

/-! ## Families -/

variable [Reps T R]

private theorem joint {v : Fuel i} (hm : h.Met v.1) (hs : h.Wave v.2) :
    Fuel.Joint (fun _ : T => v) where
  fst := .matrix fun b c =>
    (hl.full.width (hm b c)).lifts.comp (f := fun z : T × Air × K4 => (z.2.1, 0, z.2.2))
      (.pair LiftsOn.id.snd.fst (.pair (.const _) LiftsOn.id.snd.snd)) (fun _ _ => trivial)
  snd := .matrix fun b c =>
    (hl.full.width (hs.has b c)).lifts.comp LiftsOn.id.snd (fun _ _ => trivial)

theorem joint_paid (hk : h.Paid f l k) : Fuel.Joint (fun _ : T => k) :=
  hl.joint hk.metric.1 hk.wave

theorem gang_const (hu : h.Wild u) : h.Gang (fun _ : T => u) where
  joint := hl.joint hu.met hu.wave
  wild _ := hu
  bound := hu.bound.imp fun _ hp _ => hp

end Hearth.Lit

variable {A B : Type} [Reps A B] [Reps T R]
  {u v : T → Fuel i} {g : A → T}

theorem Fuel.Joint.comp (h : Joint u) (hg : Lifts g) : Joint (fun t => u (g t)) where
  fst := h.fst.comp (.pair (LiftsOn.id.fst.post hg) LiftsOn.id.snd) (fun _ _ => trivial)
  snd := h.snd.comp (.pair (LiftsOn.id.fst.post hg) LiftsOn.id.snd) (fun _ _ => trivial)

theorem Hearth.Gang.comp {h : Hearth i} (hu : h.Gang u) (hg : Lifts g) :
    h.Gang (fun t => u (g t)) where
  joint := hu.joint.comp hg
  wild _ := hu.wild _
  bound := hu.bound.imp fun _ hp _ => hp _

theorem Fuel.Joint.sub (hu : Joint u) (hv : Joint v) : Joint (fun t => u t - v t) where
  fst := hu.fst.sub hv.fst
  snd := hu.snd.sub hv.snd

theorem Fuel.Joint.real_smul (hu : Joint u) (c : K) : Joint (fun t => c • u t) where
  fst := (.smul (.const c) hu.fst)
  snd := (.smul (.const c) hu.snd)

end

/-!
## Varying scalar readings

Elementary closure, prices and Taylor.
-/

section
namespace Butterfly
open ZoomCalc

variable [Zoom]
variable {i σ X A : Type}

section Closure

variable [Finite i] {h : Hearth i} {f : Furnace i} {l : Load}

namespace Spark

variable {r s : Fuel i → KC}

theorem const (c : KC) : Spark h f l (fun _ => c) :=
  ⟨fun h => full_const h.full c⟩

theorem add (hr : Spark h f l r) (hs : Spark h f l s) :
    Spark h f l (fun k => r k + s k) :=
  ⟨fun h => stable_add h.full.stable (hr.glow h) (hs.glow h)⟩

theorem neg (hr : Spark h f l r) : Spark h f l (fun k => -r k) :=
  ⟨fun h => stable_neg h.full.stable (hr.glow h)⟩

theorem sub (hr : Spark h f l r) (hs : Spark h f l s) :
    Spark h f l (fun k => r k - s k) :=
  ⟨fun h => stable_sub h.full.stable (hr.glow h) (hs.glow h)⟩

theorem mul (hr : Spark h f l r) (hs : Spark h f l s) :
    Spark h f l (fun k => r k * s k) :=
  ⟨fun h => h.full.mul (hr.glow h) (hs.glow h)⟩

theorem pow (hr : Spark h f l r) (n : ℕ) : Spark h f l (fun k => r k ^ n) := by
  induction n with
  | zero => simpa using const (h := h) (f := f) (l := l) 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hr

theorem sum {ι : Type*} {S : Finset ι} {u : Fuel i → ι → KC}
    (hu : ∀ j ∈ S, Spark h f l (fun k => u k j)) :
    Spark h f l (fun k => ∑ j ∈ S, u k j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add (ih fun j hj => hu _ (Finset.mem_insert_of_mem hj))

theorem congr (hr : Spark h f l r) (he : ∀ k, h.Paid f l k → r k = s k) :
    Spark h f l s where
  glow hg := (funext fun t => he _ (hg.paid t)) ▸ hr.glow hg

theorem plume [Reps X A] (hr : Spark h f l r) (U : Set X) :
    Plume h f l U (fun k _ => r k) where
  spark _ := hr
  glow hg := (stable_lifts hg.full.stable (hr.glow hg)).comp LiftsOn.id.fst (fun _ _ => trivial)

end Spark

namespace Plume

variable [Reps X A] {U : Set X} {r s : Fuel i → X → KC}

theorem const {c : X → KC} (hc : LiftsOn c U) : Plume h f l U (fun _ => c) :=
  ⟨fun _ => .const _, fun _ => hc.comp LiftsOn.id.snd (fun _ hz => hz.2)⟩

theorem add (hr : Plume h f l U r) (hs : Plume h f l U s) :
    Plume h f l U (fun k x => r k x + s k x) :=
  ⟨fun hx => (hr.spark hx).add (hs.spark hx), fun h => (hr.glow h).add (hs.glow h)⟩

theorem neg (hr : Plume h f l U r) :
    Plume h f l U (fun k x => -r k x) :=
  ⟨fun hx => (hr.spark hx).neg, fun h => (hr.glow h).neg⟩

theorem sub (hr : Plume h f l U r) (hs : Plume h f l U s) :
    Plume h f l U (fun k x => r k x - s k x) :=
  ⟨fun hx => (hr.spark hx).sub (hs.spark hx), fun h => (hr.glow h).sub (hs.glow h)⟩

theorem mul (hr : Plume h f l U r) (hs : Plume h f l U s) :
    Plume h f l U (fun k x => r k x * s k x) :=
  ⟨fun hx => (hr.spark hx).mul (hs.spark hx), fun h => (hr.glow h).mul (hs.glow h)⟩

theorem pow (hr : Plume h f l U r) (n : ℕ) : Plume h f l U (fun k x => r k x ^ n) :=
  ⟨fun hx => (hr.spark hx).pow n, fun h => (hr.glow h).pow n⟩

theorem sum {ι : Type*} {S : Finset ι} {u : Fuel i → X → ι → KC}
    (hu : ∀ j ∈ S, Plume h f l U (fun k x => u k x j)) :
    Plume h f l U (fun k x => ∑ j ∈ S, u k x j) :=
  ⟨fun hx => .sum (fun j hj => (hu j hj).spark hx),
   fun h => .sum fun j hj => (hu j hj).glow h⟩

theorem congr (hr : Plume h f l U r)
    (he : ∀ k, h.Paid f l k → Set.EqOn (r k) (s k) U) :
    Plume h f l U s :=
  ⟨fun hx => (hr.spark hx).congr (fun k hk => he k hk hx),
   fun h => (hr.glow h).congr fun z hz => he _ (h.paid z.1) hz.2⟩

theorem comp {Y B : Type} [Reps Y B] {p : Y → X} {V : Set Y}
    (hr : Plume h f l U r) (hp : LiftsOn p V) (hm : Set.MapsTo p V U) :
    Plume h f l V (fun k y => r k (p y)) :=
  ⟨fun hy => hr.spark (hm hy), fun h => (hr.glow h).comp
    (.pair LiftsOn.id.fst (hp.comp LiftsOn.id.snd (fun _ hz => hz.2)))
    (fun _ hz => ⟨hz.1, hm hz.2⟩)⟩

end Plume
end Closure

/-! ## Scaling -/

variable [Finite σ]

section
variable [AddCommGroup X] [Module K X]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Normalize to price-zero knob variant. -/
theorem affine_scale (a : X) (v : σ → X) (b : ℝ) (z : σ → K) :
    affine a v z =
      affine a (fun j => mon b • v j) (mon (-b) • z) := by
  let := Fintype.ofFinite σ
  simp only [affine_eq, Pi.smul_apply, smul_smul, smul_eq_mul,
    mul_right_comm (mon (-b)) _ (mon b), ← mon_add, neg_add_cancel, mon_zero, one_mul]

omit [Finite σ] in
theorem scale_disc {b : ℝ} {z : σ → K} (hz : z ∈ disc b 0) :
    mon (-b) • z ∈ disc 0 0 := by
  simp only [disc, Set.mem_ofPred_eq, sub_zero] at hz ⊢
  simpa using (Price.mon (-b)).smul_high hz

omit [Prices A] [Cart A] [AddCommGroup A] [Module K A] in
theorem hol_scale {a : X} {v : σ → X} {r : X → A} {b : ℝ}
    (h : Hol (fun z => r (affine a (fun j => mon b • v j) z)) (disc 0 0)) :
    Hol (fun z => r (affine a v z)) (disc b 0) := by
  simp_rw [affine_scale a v b]
  intro g hg hg'
  exact h ((Arc.const _).smul hg) (fun _ ht => scale_disc (hg' ht))

variable [ArcTheory]

/-- Pay for each slot separately. -/
theorem variation_scale {a : X} {v : σ → X} {r : X → A}
    {p : σ → ℝ}
    (h : HolAt (fun z => r (affine a (fun j => mon (-p j) • v j) z)) 0)
    (S : Finset σ) :
    variation r a v S =
      (∏ j ∈ S, mon (p j)) • mixed S (fun z => r (affine a (fun j => mon (-p j) • v j) z)) := by
  rw [← variation_eq_mixed, ← variation_rescale h]
  simp only [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]

/-- Comparing coefficients, even at different centers/slots. -/
theorem price_variation_sub {a a' : X} {v v' : σ → X} {r r' : X → A}
    {p : σ → ℝ} {q : ℝ}
    (h : Hol (fun z => r (affine a (fun j => mon (-p j) • v j) z)) (disc 0 0))
    (h' : Hol (fun z => r' (affine a' (fun j => mon (-p j) • v' j) z)) (disc 0 0))
    (hq : ∀ z, High 0 z → Price q
      (r (affine a (fun j => mon (-p j) • v j) z) -
        r' (affine a' (fun j => mon (-p j) • v' j) z))) (S : Finset σ) :
    Price (q + ∑ j ∈ S, p j) (variation r a v S - variation r' a' v' S) := by
  rw [variation_scale ⟨_, h⟩, variation_scale ⟨_, h'⟩, ← smul_sub,
    ← mixed_sub ⟨_, h⟩ ⟨_, h'⟩, add_comm]
  apply (Price.prod (fun _ _ => Price.mon _)).smul
  simpa using price_mixed (h.sub h') (fun z hz => hq _ (by simpa [disc] using hz)) S

end

end Butterfly
end

section
open ZoomCalc Butterfly

variable [Zoom] {i σ : Type} [Finite i] [Finite σ]
  {h : Hearth i} {f : Furnace i} {l : Load} {k : Fuel i} {v : σ → Fuel i} {b : ℝ}

theorem Hearth.Lit.paid_disc [Axis.Theory] (hl : h.Lit f l) (hk : h.Paid f l k)
    (hv : ∀ j, h.Fits f l (mon b • v j))
    {z} (hz : z ∈ disc b 0) :
    h.Paid f l (affine k v z) := by
  rw [affine_scale k v b]
  exact hl.paid_affine hk hv
    (by simpa using (show High _ _ from scale_disc hz).price)

namespace Butterfly.Spark

variable [ButterflyTheory] {r : Fuel i → KC}

theorem hol_disc (hr : Spark h f l r) (hl : h.Lit f l) (hk : h.Paid f l k)
    (hv : ∀ j, h.Fits f l (mon b • v j)) :
    Hol (fun z => r (affine k v z)) (disc b 0) :=
  hol_scale (hr.hol hl hk hv)

variable [Axis.Theory]

theorem holAt (hr : Spark h f l r) (hl : h.Lit f l) (hk : h.Paid f l k)
    (hv : ∀ j, h.Wild (v j)) :
    HolAt (fun z => r (affine k v z)) 0 :=
  let ⟨_, hb⟩ := (hl.scale_all hv).exists
  ⟨_, hr.hol_disc hl hk hb⟩

variable [ArcTheory]

theorem variation_cost (hr : Spark h f l r) (hl : h.Lit f l) (hk : h.Paid f l k)
    {p : σ → ℝ} (hv : ∀ j, h.Fits f l (mon (-p j) • v j))
    {q} (hq : ∀ k', h.Paid f l k' → Price q (r k')) (S : Finset σ) :
    Price (q + ∑ j ∈ S, p j) (variation r k v S) := by
  have h := hr.hol hl hk hv
  rw [variation_scale ⟨_, h⟩, add_comm]
  apply (Price.prod (fun _ _ => Price.mon _)).smul
  simpa using price_mixed h (fun z hz => hq _ (hl.paid_affine hk hv
    (by simpa using (show High _ _ from hz).price))) S

theorem taylor_one (hr : Spark h f l r) (hl : h.Lit f l) (hk : h.Paid f l k)
    {p} {u : Fuel i} (hp : 0 < p) (hu : h.Fits f l (mon (-p) • u))
    {q} (hq : ∀ k', h.Paid f l k' → Price q (r k')) (n : ℕ) :
    Price (q + n * p) (r (k + u) - ∑ m ∈ Finset.range n,
      (m.factorial : K)⁻¹ • variation r k (fun _ : Fin m => u) Finset.univ) := by
  have hr' := hr.hol_disc hl hk (v := fun _ : Unit => u) (fun _ => hu)
  have hp0 : Price 0 (unit ()) := price_unit _
  have est := hr'.price_taylor_disc (fun _ hz => hq _ (hl.paid_disc hk (fun _ => hu) hz))
    (z := unit ()) (by simpa [disc] using hp0.high (neg_neg_of_pos hp))
    (q := 0) (by simpa) n
  have e (m) :
      iterZ m (fun z => r (affine k (fun _ : Unit => u) z)) 0 (fun _ => unit ()) =
        variation r k (fun _ : Fin m => u) Finset.univ := by
    rw [variation_eq, iterZ_change (P := affine k (fun _ => u)) (w := fun _ => u)
      (fun _ _ _ => affine_step ..), affine_zero]
    exact congrArg (fun d => iterZ d r k (fun _ => u)) (by simp)
  have e₂ : affine k (fun _ => u) (unit ()) = k + u := by
    simpa using affine_unit k (fun _ => u) 1 ()
  simpa only [sub_zero, zero_sub, neg_neg, e, e₂] using est

end Butterfly.Spark

end

/-! ## Consequences of the rider law -/

namespace Butterfly

open Function ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom] {i σ T R : Type}
variable [Finite i] {h : Hearth i} {f : Furnace i} {l : Load}

/-! ## Finite slot rules -/

private theorem gang_bool (hl : h.Lit f l) {w : Bool → Fuel i} (hw : ∀ b, h.Wild (w b)) :
    h.Gang w := by
  have hg (b) := (hl.gang_const (T := Bool) (hw b)).joint
  refine ⟨⟨?_, ?_⟩, hw, ?_⟩
  · refine ((LiftsOn.id.fst.eq (.const true)).if_then_else
      (hg true).fst (hg false).fst).congr ?_
    rintro ⟨_ | _, _⟩ _ <;> rfl
  · refine ((LiftsOn.id.fst.eq (.const true)).if_then_else
      (hg true).snd (hg false).snd).congr ?_
    rintro ⟨_ | _, _⟩ _ <;> rfl
  · obtain ⟨p, hp⟩ := (hw false).bound
    obtain ⟨q, hq⟩ := (hw true).bound
    exact ⟨min p q, fun | false => hp.mono (min_le_left ..) | true => hq.mono (min_le_right ..)⟩

namespace Spark

variable [ButterflyTheory] {r : Fuel i → KC} (hr : Spark h f l r) (hl : h.Lit f l)
include hr hl

theorem lifts [Finite σ] [Reps T R] [Tabular T] {k : T → Fuel i} {v : σ → T → Fuel i}
    (hk : ∀ t, h.Paid f l (k t)) (hj : Fuel.Joint k) (hv : ∀ j, h.Gang (v j)) (S : Finset σ) :
    Lifts (fun t => variation r (k t) (fun j => v j t) S) :=
  ((hr.plume (Set.univ : Set K)).lifts hl hk hj hv S).comp
    (.pair .id (.const 0)) (fun _ _ => ⟨trivial, trivial⟩)

variable {k : Fuel i} (hk : h.Paid f l k)
include hk

section

variable [Finite σ] [DecidableEq σ] {v : σ → Fuel i} (hv : ∀ j, h.Wild (v j))
variable {S : Finset σ} {j : σ} (hj : j ∈ S)
include hv hj

theorem rider_update [Reps T R] [Tabular T]
    {w} (hw : h.Wild w) {u : T → Fuel i} (hu : h.Gang u)
    {c} (hc : Lifts c) (he : w = Fuel.blend c u) :
    variation r k (update v j w) S =
      ∫ᶻ t, c t * variation r k (update v j (u t)) S ∂tabZ T := by
  have hv' (a) : h.Wild (update v j w a) := by
    by_cases h : a = j
    · simpa [h]
    · simpa [h] using hv a
  rw [hr.rider hl hk hv' hj hu hc (by simpa)]
  simp_rw [update_idem]

variable [GenericTheory]

theorem slot_add {a b} (ha : h.Wild a) (hb : h.Wild b) :
    variation r k (update v j (a + b)) S =
      variation r k (update v j a) S + variation r k (update v j b) S := by
  let u := fun t => cond t a b
  have hu := gang_bool hl (w := u) (fun | true => ha | false => hb)
  have he : a + b = Fuel.blend (fun _ => 1) u := by
    apply Prod.ext <;> funext c x <;> simp [Fuel.blend, tabInt_bool, u]
  rw [hr.rider_update hl hk hv hj (hl.wild_add ha hb) hu (.const 1) he,
    tabInt_bool, one_mul, one_mul]
  rfl

theorem slot_smul [Axis.Theory] {a} (ha : h.Wild a) (c : KC) :
    variation r k (update v j (c • a)) S = c * variation r k (update v j a) S := by
  have he : c • a = Fuel.blend (fun _ : Unit => c) (fun _ => a) := by
    apply Prod.ext <;> funext b x <;> simp [Fuel.blend, tabInt_fintype]
  rw [hr.rider_update hl hk hv hj (hl.wild_smul ha c) (hl.gang_const ha) (.const c) he,
    tabInt_fintype, Fintype.sum_unique]

theorem slot_zero : variation r k (update v j 0) S = 0 := by
  simpa using (hr.slot_add hl hk hv hj hl.wild_zero hl.wild_zero).symm

theorem slot_sum {ι : Type} {s : Finset ι} {a : ι → Fuel i} (ha : ∀ t ∈ s, h.Wild (a t)) :
    variation r k (update v j (∑ t ∈ s, a t)) S =
      ∑ t ∈ s, variation r k (update v j (a t)) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr.slot_zero hl hk hv hj]
  | insert p s hp ih =>
    have hb (t) (ht : t ∈ s) := ha t (Finset.mem_insert_of_mem ht)
    rw [Finset.sum_insert hp, Finset.sum_insert hp,
      hr.slot_add hl hk hv hj (ha p (Finset.mem_insert_self ..)) (hl.wild_sum hb), ih hb]

end

/-! ## Expanding all slots at once -/

theorem multi [Fintype σ] [GenericTheory] {v : σ → Fuel i} (hv : ∀ j, h.Wild (v j))
    {D E : σ → Type} [∀ j, Reps (D j) (E j)] [∀ j, Tabular (D j)]
    {u : ∀ j, D j → Fuel i} (hu : ∀ j, h.Gang (u j))
    {c : ∀ j, D j → KC} (hc : ∀ j, Lifts (c j))
    (he : ∀ j, v j = Fuel.blend (c j) (u j)) :
    variation r k v Finset.univ =
      ∫ᶻ t, ((∏ j, c j (t j)) * variation r k (fun j => u j (t j)) Finset.univ)
        ∂tabZ (∀ j, D j) := by
  classical
  by_cases hn : ∀ j, Nonempty (D j)
  case neg =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [hr.rider hl hk hv (Finset.mem_univ j) (hu j) (hc j) (he j),
      tabInt_zero (fun t => (hj ⟨t⟩).elim), tabInt_zero (fun t => (hj ⟨t j⟩).elim)]
  let o j := (hn j).some
  -- Keep the table types fixed: unopened slots carry delta weights.
  let w (s : Finset σ) j : D j → Fuel i := if j ∈ s then u j else fun _ => v j
  let d (s : Finset σ) j : D j → KC := if j ∈ s then c j else fun a => if a = o j then 1 else 0
  have hw (s) (j) : h.Gang (w s j) := by
    unfold w
    split
    · exact hu j
    · exact hl.gang_const (hv j)
  have hd (s) (j) : Lifts (d s j) := by
    unfold d
    split
    · exact hc j
    · exact (LiftsOn.id.eq (.const _)).if_then_else (.const _) (.const _)
  have hb (s) (j) : v j = Fuel.blend (d s j) (w s j) := by
    by_cases hj : j ∈ s
    · simpa only [d, w, ite_eq_left hj] using he j
    · apply Prod.ext <;> funext a b <;>
        simp [Fuel.blend, d, w, hj, ite_smul, tabInt_ite_eq']
  let m (s) (t : ∀ j, D j) :=
    (∏ j, d s j (t j)) * variation r k (fun j => w s j (t j)) Finset.univ
  have hm (s) : Lifts (m s) := by
    have hprod (S : Finset σ) : Lifts (fun t : ∀ j, D j => ∏ j ∈ S, d s j (t j)) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact .const _
      | insert j S hj ih =>
        simp only [Finset.prod_insert hj]
        exact ((LiftsOn.id.apply j).post (hd s j)).mul ih
    exact (hprod _).mul (hr.lifts hl (fun _ => hk) (hl.joint_paid hk)
      (fun j => (hw s j).comp (LiftsOn.id.apply j)) _)
  suffices ∀ s, variation r k v Finset.univ = integralZ (tabZ _) (m s) by
    simpa [m, d, w] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [tabInt_single o]
    · simp [m, d, w]
    · intro t ht
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [d, hj])) _
  | insert j s _ ih =>
    rw [ih, tabInt_pi_split (hm s) j, tabInt_pi_split (hm (insert j s)) j]
    refine tabInt_congr fun b => ?_
    let T a := (Equiv.piSplitAt j D).symm (a, b)
    let P := ∏ e : {e // e ≠ j}, d s e (b e)
    let y e := w s e (T (o j) e)
    have aux (s' : Finset σ) (hs : ∀ e, e ≠ j → (e ∈ s' ↔ e ∈ s)) :
        (∫ᶻ a, m s' (T a) ∂tabZ (D j)) =
        P * variation r k (update y j (v j)) Finset.univ := by
      have hy (e) : h.Wild (y e) := (hw s e).wild _
      rw [hr.rider_update hl hk hy (Finset.mem_univ j) (hv j) (hw s' j) (hd s' j) (hb s' j)]
      refine Eq.trans ?_ (map_integralZ _ _ (LinearMap.mul K KC P)).symm
      refine tabInt_congr fun a => ?_
      have tj : T a j = a := by simp [T]
      have ueq : (fun e => w s' e (T a e)) = update y j (w s' j a) := by
        funext e
        by_cases he : e = j
        · subst e; rw [tj, update_self]
        · simp [y, w, T, he, hs e he]
      have p : (∏ e : {e // e ≠ j}, d s' e (T a e)) = P :=
        Finset.prod_congr rfl fun e _ => by simp [d, hs _ e.2, T, e.2]
      unfold m
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, p, tj, ueq,
        mul_comm _ P, mul_assoc]
      rfl
    exact (aux s (fun _ _ => .rfl)).trans (aux _ (fun e he => by simp [he])).symm

end Spark

end Butterfly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
