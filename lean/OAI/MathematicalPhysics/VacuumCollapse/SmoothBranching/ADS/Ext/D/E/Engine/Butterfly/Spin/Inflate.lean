module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ButterflyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Inflation on knobs

Working toward the proof of `ButterflyTheory`:

* Use an auxiliary knob to access a table of data.
* Grammar for inflating with an auxiliary space; slicing the output to
  recover `Spark` and `Plume`.
* Consequences for holomorphy and liftability, including with varying
  families of directions.

## Painting a table onto a knob

We can mark out a table on the line with room: put tent functions over
the marks (with nice arc width) with no overlaps. So we can paint **any**
family of colors on this line while retaining width. At the same time we
can often write the painting as an integral over the table, for purposes
of grammar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Classical ZoomCalc.Tablet

variable [Zoom]

def tent (x : K) : K :=
  (1 + x).smoothTransition * (1 - x).smoothTransition

def clip (x : K) : K := tent x * x

theorem tent_support {x} (h : tent x ≠ 0) : |x| < 1 := by
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp h
  exact abs_lt.mpr
    ⟨lt_of_not_ge fun e => hl (K.smoothTransition.zero_of_nonpos (by linarith only [e])),
      lt_of_not_ge fun e => hr (K.smoothTransition.zero_of_nonpos (by linarith only [e]))⟩

theorem tent_price (x) : Price 0 (tent x) := by
  simpa [tent] using (Price.smoothTransition (1 + x)).mul (Price.smoothTransition (1 - x))

theorem tent_id {x} (h : High 0 x) : tent x = 1 := by
  have h₁ : High 0 (1 - (1 + x)) := by simpa using h.neg
  have h₂ : High 0 (1 - (1 - x)) := by simpa
  rw [tent, K.smoothTransition.one_of_small h₁, K.smoothTransition.one_of_small h₂, one_mul]

theorem lifts_tent : Lifts tent :=
  ((LiftsOn.const _).add .id).smoothTransition.mul
    ((LiftsOn.const _).sub .id).smoothTransition

theorem hol_tent [ElemTheory] (x) : Hol tent (disc 0 x) := by
  intro g hg hg'
  refine ((hol_smoothTransition (1 + x)) ((Arc.const _).add hg) ?_).mul
    ((hol_smoothTransition (1 - x)) ((Arc.const _).sub hg) ?_)
  · intro t ht
    simpa [disc] using hg' ht
  · intro t ht
    change High _ (1 - g t - (1 - x))
    rw [show 1 - g t - (1 - x) = -(g t - x) by abel]
    exact High.neg (hg' ht)

theorem clip_id {x} (h : High 0 x) : clip x = x := by
  rw [clip, tent_id h, one_mul]

theorem clip_price (x) : Price 0 (clip x) := by
  by_cases h : tent x = 0
  · rw [clip, h, zero_mul]
    exact .zero
  have hp : Price 0 x := Price.one.of_abs_le (by simpa using (tent_support h).le)
  simpa [clip] using (tent_price x).mul hp

theorem lifts_clip : Lifts clip := lifts_tent.mul .id

theorem hol_clip [ElemTheory] (x) : Hol clip (disc 0 x) :=
  fun _ hg hg' => ((hol_tent _) hg hg').mul hg

variable {T R i : Type} [Reps T R]

/-- Spaced marks on the line. -/
structure Wire (T : Type) {R : Type} [Reps T R] where
  mark : T → K
  lifts : Lifts mark
  sep (s t) : s ≠ t → 2 ≤ |mark s - mark t|

theorem wire (T : Type) {R : Type} [Reps T R] [Tabular T] : Nonempty (Wire T) := by
  obtain ⟨f, hf, h⟩ := TableTheory.separate (A := T)
  refine ⟨fun t => 2 * f t, (LiftsOn.const _).mul hf, fun s t hne => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)]
  linarith only [h s t hne]

namespace Wire
variable (w : Wire T)

def dye (x : K) (t : T) : K := tent (x - w.mark t)

theorem unique {x s t} (hs : w.dye x s ≠ 0) (ht : w.dye x t ≠ 0) : s = t := by
  by_contra h
  have h₂ := abs_sub_le (w.mark s) x (w.mark t)
  rw [abs_sub_comm (w.mark s) x] at h₂
  linarith only [w.sep s t h, tent_support hs, tent_support ht, h₂]

@[simp] theorem dye_self (s) : w.dye (w.mark s) s = 1 :=
  tent_id (by rw [sub_self]; exact .zero)

theorem dye_mark [DecidableEq T] (s t) :
    w.dye (w.mark s) t = if s = t then 1 else 0 := by
  split
  · subst t; exact dye_self ..
  · by_contra h
    exact ‹s ≠ t› (w.unique (by simp) h)

def paint (u : T → Fuel i) (x : K) : Fuel i :=
  if h : ∃ t, w.dye x t ≠ 0 then w.dye x h.choose • u h.choose else 0

variable (u : T → Fuel i)

theorem hit {x t} (ht : w.dye x t ≠ 0) : w.paint u x = w.dye x t • u t := by
  have h : ∃ t, w.dye x t ≠ 0 := ⟨_,ht⟩
  rw [paint, dite_eq_left h, w.unique h.choose_spec ht]

@[simp] theorem paint_mark (t) : w.paint u (w.mark t) = u t := by
  rw [w.hit u (by simp : w.dye (w.mark t) t ≠ 0), dye_self, one_smul]

theorem paint_fits [Axis.Theory] [Finite i] {h : Hearth i} {f : Furnace i} {l : Load}
    (hl : h.Lit f l) (hu : ∀ t, h.Fits f l (u t)) (x) : h.Fits f l (w.paint u x) := by
  unfold paint
  split
  · exact hl.fits_real_smul (hu _) (tent_price _)
  · exact hl.fits_zero

end Wire

variable [Tabular T]

private theorem blend_zero (u : T → Fuel i) {c} (hc : ∀ t, c t = 0) :
    Fuel.blend c u = 0 := by
  apply Prod.ext <;> funext a x <;> simp [Fuel.blend, hc, integralZ_zero]

theorem blend_left (c : T → KC) (u : T → Fuel i) (b : K) :
    b • Fuel.blend c u = Fuel.blend (fun t => b • c t) u := by
  apply Prod.ext <;> funext a x <;>
    simp [Fuel.blend, smul_assoc, integralZ_smul]

theorem blend_right (c : T → KC) (u : T → Fuel i) (b : K) :
    b • Fuel.blend c u = Fuel.blend c (fun t => b • u t) := by
  apply Prod.ext <;> funext a x <;>
    simp [Fuel.blend, smul_comm _ b, integralZ_smul]

variable [GenericTheory]

private theorem blend_single (u : T → Fuel i) {c} (t : T) (hc : ∀ s, s ≠ t → c s = 0) :
    Fuel.blend c u = c t • u t := by
  apply Prod.ext <;> funext a x
  · exact tabInt_single t fun s hs => by rw [hc s hs, zero_smul]
  · exact tabInt_single t fun s hs => by rw [hc s hs, zero_smul]

namespace Wire

theorem paint_bill (w : Wire T) (u : T → Fuel i) (x) :
    w.paint u x = Fuel.blend (fun t => (w.dye x t : KC)) u := by
  unfold paint
  split
  · rename_i h
    rw [blend_single u h.choose]
    · exact (IsScalarTower.algebraMap_smul KC ..).symm
    · intro s hs
      have : w.dye x s = 0 := by_contra fun h' => hs (w.unique h' h.choose_spec)
      simp [this]
  · rename_i h
    push Not at h
    exact (blend_zero u (fun t => by simp [h])).symm

/-- The extra center carries exactly the blend of all other colors.
Then the whole painting has an integral presentation using only the
other colors. -/
theorem option_bill (w : Wire (Option T)) (u : Option T → Fuel i) (c : T → KC)
    (he : u none = Fuel.blend c (fun t => u (some t))) (x) :
    w.paint u x =
      Fuel.blend (fun t => (w.dye x (some t) : KC) + w.dye x none • c t)
        (fun t => u (some t)) := by
  by_cases h : w.dye x none = 0
  · simp only [h, zero_smul, add_zero]
    by_cases ht : ∃ t, w.dye x t ≠ 0
    · obtain ⟨_ | t, ht⟩ := ht
      · exact (ht h).elim
      rw [w.hit u ht, blend_single _ t]
      · exact (IsScalarTower.algebraMap_smul KC ..).symm
      · intro s hs
        by_cases e : w.dye x (some s) = 0
        · simp [e]
        exact (hs (Option.some.inj (w.unique e ht))).elim
    rw [paint, dite_eq_right ht]
    push Not at ht
    exact (blend_zero _ (fun t => by simp [ht])).symm
  have hh (t) : w.dye x (some t) = 0 := by
    by_contra h'
    cases w.unique h h'
  rw [w.hit u h, he, blend_left]
  simp [hh]

end Wire
end

open ZoomCalc
open scoped Classical ZoomCalc.Tablet

variable [Zoom]

/-! ## Slicing -/

section Slice

variable [HullTheory] {ρ i : Type} [Finite ρ] [Finite i]

variable {h : Hearth i} {f : Furnace i}
variable {P : Space (Aux ρ)}

/-- Slicing an element of a closure on a product with knobs reduces to
slicing atoms. -/
private theorem slice {X B : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X B] [AddCommGroup B] [Module ℝ B] [RepsCart X B]
    (hp : P.Stable) {R : Space (Aux ρ × X)} {g} (hg : R.closure g)
    (x : X) (hs : ∀ k, R k → P (fun t => k (t, x))) :
    P (fun t => g (t, x)) :=
  Hull.mapElim hg hp (Hull.normal_pull id (u := fun _ t => (t, x))
    (fun _ => .pair .id (.const _))) (fun a ha _ => hs (a ()) ha)

theorem tensor_slice (hp : P.Stable) {g} (hg : P.tensor h.space g) (z : Site i) :
    P (fun t => g (t, z)) := by
  apply slice hp hg z
  rintro _ ⟨a, b, ha, _, rfl⟩
  simpa [Pi.smul_def, mul_comm] using stable_smul hp (b z) ha

theorem tint_slice (hp : P.Stable) {g} (hg : h.NiceAux f P g) {z : View i} (hz : z ∈ f.deck) :
    P (fun t => g t z.1 z.2) := by
  refine hp.approx (f := fun _ t => g t z.1 z.2) ?_
  intro _ p _
  obtain ⟨k, hk, he⟩ := hg.approx p
  refine ⟨fun _ t => k () (t, z), ?_, fun () _ t _ => (he () (t, z) hz).sub_symm⟩
  refine slice hp (g := k ()) hk z ?_
  rintro _ ⟨a, b, _, hb, rfl⟩
  exact stable_smul hp (a z.1 z.2.2) (tensor_slice hp hb z.site)

theorem tint_lifts {g} (hg : h.NiceAux f P g) :
    LiftsOn (fun z : Aux ρ × View i => g z.1 z.2.1 z.2.2) (Set.univ ×ˢ f.deck) := by
  refine .limit fun p => ?_
  obtain ⟨k, hk, he⟩ := hg.approx p
  exact ⟨k (), (hk.lifts ()).mono (Set.subset_univ _), fun z hz => (he () z hz.2).sub_symm⟩

end Slice

/-! ## Applying to the solve -/

section
variable [HullTheory] {i : Type} [Finite i] {h : Hearth i} {f : Furnace i} {l : Load}

private theorem plume_site {g : Fuel i → Air → MP i}
    (hg : ∀ {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} {k},
      Fire h f l P k → h.HasAux P (fun t => g (k t)))
    (b c) : Plume h f l Set.univ (fun k (z : Site i) => g k z.1 z.2 b c) where
  spark {z} _ := ⟨fun e => tensor_slice e.full.stable (hg e b c) z⟩
  glow e := (Hull.lifts (hg e b c) ()).mono (Set.subset_univ _)

private theorem plume_tint {g : Fuel i → Air → OP i}
    (hg : ∀ {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} {k},
      Fire h f l P k → h.NiceAux f P (fun t => g (k t))) :
    Plume h f l f.deck (fun k z => g k z.1 z.2) where
  spark hz := ⟨fun e => tint_slice e.full.stable (hg e) hz⟩
  glow e := tint_lifts (hg e)

theorem plume_met (b c) :
    Plume h f l Set.univ (fun k (z : Site i) => k.1 z.1 z.2.2 b c) :=
  plume_site (g := fun k a => inert (k.1 a)) (fun e => e.met) ..

theorem plume_seed (b c) :
    Plume h f l Set.univ (fun k (z : Site i) => k.2 z.1 z.2 b c) :=
  plume_site (g := Prod.snd) (fun e => e.seed) ..

variable [BoilerTheory] (hl : h.Lit f l)
include hl

omit [HullTheory] in
theorem amplified {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} {k}
    (e : Fire h f l P k) :
    h.Amplified f P (fun t => f.solve l (k t)) :=
  hl.inflate e.full e.paid e.met e.seed

theorem plume_y (b c) :
    Plume h f l Set.univ (fun k (z : Site i) => (f.solve l k).y z.1 z.2 b c) :=
  plume_site (g := fun k => (f.solve l k).y)
    (fun e => (amplified hl e).y) ..

theorem plume_F (b c) :
    Plume h f l Set.univ (fun k (z : Site i) => (f.solve l k).F z.1 z.2 b c) :=
  plume_site (g := fun k => (f.solve l k).F)
    (fun e => (amplified hl e).F) ..

theorem plume_eff (b c) :
    Plume h f l Set.univ (fun k (z : Site i) => (f.solve l k).eff z.1 z.2.2 b c) :=
  plume_site (g := fun k => fun a => inert ((f.solve l k).eff a))
    (fun e => (amplified hl e).eff) ..

theorem plume_H :
    Plume h f l f.deck (fun k z => (f.solve l k).H z.1 z.2) :=
  plume_tint (g := fun k => (f.solve l k).H)
    (fun e => (amplified hl e).H)

theorem plume_J :
    Plume h f l f.deck (fun k z => (f.solve l k).J z.1 z.2.2) :=
  plume_tint (g := fun k => fun a => inert ((f.solve l k).J a))
    (fun e => (amplified hl e).J)

theorem plume_G (ℓ) :
    Plume h f l f.deck (fun k z => (f.solve l k).G ℓ z.1 z.2) :=
  plume_tint (g := fun k => (f.solve l k).G ℓ)
    (fun e => (amplified hl e).G ℓ)

theorem plume_V (ℓ) :
    Plume h f l f.deck (fun k z => (f.solve l k).V ℓ z.1 z.2.2) :=
  plume_tint (g := fun k => fun a => inert ((f.solve l k).V ℓ a))
    (fun e => (amplified hl e).V ℓ)

end

/-! ## Inflating inputs -/

variable {i ρ : Type} [Finite i] [Finite ρ]

/-- A convenient knob algebra. -/
abbrev Puff (ρ : Type) [Finite ρ] : Space (Aux ρ) := UniformZ 0

theorem puff_full [HullTheory] {w} (hw : 0 ≤ w) : (Puff ρ).Full w where
  stable :=
    (Hull.stable_uniform 0).congr (fun _ => ⟨fun g => g (), fun g _ => g⟩)
  one := ⟨.const _, fun _ => .const _⟩
  mul h k := ⟨h.lifts.mul k.lifts, fun x => (h.hol x).mul (k.hol x)⟩
  width h := ⟨h.lifts, fun x => (h.hol x).mono (disc_anti hw)⟩

theorem puff_clip [ElemTheory] (j : ρ) : Puff ρ (fun z => clip (z j)) := by
  refine ⟨((LiftsOn.id.apply j).post lifts_clip).ofK, ?_⟩
  intro x g hg hg'
  refine ((hol_clip (x j)) (hg.apply j) ?_).ofK
  exact fun _ ht => High.apply (hg' ht) j

theorem puff_tent [ElemTheory] (j : ρ) (y : K) : Puff ρ (fun z => tent (z j - y)) := by
  refine ⟨(((LiftsOn.id.apply j).sub (.const y)).post lifts_tent).ofK, ?_⟩
  intro x g hg hg'
  refine ((hol_tent (x j - y)) ((hg.apply j).sub (.const y)) ?_).ofK
  intro t ht
  change High _ (_ - y - _)
  simpa using High.apply (hg' ht) j

/-- Tensor membership for both inputs. -/
structure Weft (h : Hearth i) (P : Space (Aux ρ)) (k : Aux ρ → Fuel i) : Prop where
  fst : h.MetAux P (fun z => (k z).1)
  snd : h.HasAux P (fun z => (k z).2)

variable {h : Hearth i} {f : Furnace i} {l : Load} {P : Space (Aux ρ)}

namespace Weft

variable (hl : h.Lit f l) (hp : P.Full f.oracle.w)

section
omit [Finite ρ]

section
omit [Finite i]

theorem zero : Weft h P (fun _ => 0) where
  fst _ _ := Hull.zero
  snd _ _ := Hull.zero

theorem add {a b} (ha : Weft h P a) (hb : Weft h P b) :
    Weft h P (fun z => a z + b z) where
  fst p q := Hull.add (ha.fst p q) (hb.fst p q)
  snd p q := Hull.add (ha.snd p q) (hb.snd p q)

theorem sum {σ : Type} {s : Finset σ} {u : σ → Aux ρ → Fuel i}
    (hu : ∀ j ∈ s, Weft h P (u j)) :
    Weft h P (fun z => ∑ j ∈ s, u j z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact add (hu j (Finset.mem_insert_self ..))
      (ih fun j hj => hu _ (Finset.mem_insert_of_mem hj))

end

include hl hp

private theorem atom {c g} (hc : P c) (hg : h.space g) :
    P.tensor h.space (fun z => c z.1 * g z.2) := by
  apply Hull.mem
  · exact ⟨_, _, hc, hg, rfl⟩
  · exact fun _ => (LiftsOn.id.fst.post (hp.width hc).lifts).mul
      (LiftsOn.id.snd.post (hl.full.width hg).lifts)

private theorem color {c} (hc : P c) {v : Fuel i} (hm : h.Met v.1) (hs : h.Wave v.2) :
    Weft h P (fun z => c z • v) where
  fst p q := atom hl hp hc (hm p q)
  snd p q := atom hl hp hc (hs.has p q)

theorem paid {k} (hk : h.Paid f l k) : Weft h P (fun _ => k) := by
  simpa using color hl hp hp.one hk.metric.1 hk.wave

theorem wild {v} (hv : h.Wild v) {c : Aux ρ → K} (hc : P (fun z => c z)) :
    Weft h P (fun z => c z • v) := by
  rw [← funext (fun z => IsScalarTower.algebraMap_smul KC (c z) v)]
  exact color hl hp hc hv.met hv.wave

end
include hl hp

variable {T R : Type} [Reps T R] [Tabular T] [HullTheory] [GenericTheory]

private theorem fabric
    {g : T → Site i → KM}
    (hg : ∀ t, h.space.Matrix (g t))
    (hj : Lifts (Function.uncurry g))
    {c : Aux ρ → T → KC} (hc : ∀ t, P (fun z => c z t))
    (hd : Lifts (Function.uncurry c)) :
    (P.tensor h.space).Matrix
      (fun z => ∫ᶻ t, c z.1 t • g t z.2 ∂tabZ T) := by
  intro a b
  have e (z : Aux ρ × Site i) :
      (∫ᶻ t, c z.1 t • g t z.2 ∂tabZ T) a b =
      ∫ᶻ t, c z.1 t * g t z.2 a b ∂tabZ T := by
    apply Eq.trans (map_integralZ _ _ (Matrix.entryLinearMap K KC a b))
    exact tabInt_congr fun _ => rfl
  simp_rw [e]
  refine Hull.stable.integral (F := fun t _ (z : Aux ρ × Site i) => c z.1 t * g t z.2 a b) ?_
    (fun t _ => atom hl hp (hc t) (hg t a b))
  intro _
  exact ((LiftsOn.id.snd.fst.pair LiftsOn.id.fst).post hd).mul
    (((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post hj).entry a b)

/-- An integral presentation proving inflation at once for all sensors. -/
theorem fabric_blend
    {u : T → Fuel i} (hu : ∀ t, h.Wild (u t)) (hj : Fuel.Joint u)
    {c : Aux ρ → T → KC} (hc : ∀ t, P (fun z => c z t))
    (hd : Lifts (Function.uncurry c)) :
    Weft h P (fun z => Fuel.blend (c z) u) where
  fst :=
    fabric hl hp (g := fun t z => (u t).1 z.1 z.2.2) (fun t => (hu t).met)
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd)).post hj.fst)
      hc hd
  snd :=
    fabric hl hp (g := fun t z => (u t).2 z.1 z.2) (fun t => (hu t).wave.has)
      hj.snd hc hd

end Weft

/-- Always price zero, and invisible on the open unit disc. -/
def clips (z : Aux ρ) : ρ → K := fun j => clip (z j)

omit [Finite ρ] in
theorem clips_price (z : Aux ρ) : Price 0 (clips z) := fun _ => clip_price _

omit [Finite ρ] in
theorem clips_id {z : Aux ρ} (hz : High 0 z) : clips z = z :=
  funext fun j => clip_id (hz.apply j)

variable {σ : Type} [Finite σ]

section Affine

variable [Axis.Theory] (hl : h.Lit f l)
include hl

omit [Finite ρ] in
/-- Gauntlet for affinely varying the input in auxiliary knobs.
Allows arbitrary mode of dependence (including spectator knobs,
and moving base/directions). -/
theorem affine_fire (hp : P.Full f.oracle.w)
    {k : Aux ρ → Fuel i} (hk : ∀ z, h.Paid f l (k z))
    (hm : Weft h P k)
    {v : Aux ρ → σ → Fuel i} (hv : ∀ z j, h.Fits f l (v z j))
    {g : Aux ρ → σ → K} (hg : ∀ z, Price 0 (g z))
    (ha : ∀ j, Weft h P (fun z => g z j • v z j)) :
    Fire h f l P (fun z => affine (k z) (v z) (g z)) := by
  have hw : Weft h P (fun z => affine (k z) (v z) (g z)) := by
    let := Fintype.ofFinite σ
    simp only [affine_eq]
    exact hm.add (.sum (u := fun j z => g z j • v z j) (fun j _ => ha j))
  exact ⟨hp, fun z => hl.paid_affine (hk z) (hv z) (hg z), hw.fst, hw.snd⟩

variable [HullTheory] [ElemTheory]

theorem clips_fire {k} {v : σ → Fuel i}
    (hk : h.Paid f l k) (hv : ∀ j, h.Fits f l (v j)) :
    Fire h f l (Puff σ) (fun z => affine k v (clips z)) :=
  let hp := puff_full (ρ := σ) hl.valid.pos.le
  affine_fire hl hp (fun _ => hk) (Weft.paid hl hp hk) (fun _ => hv) clips_price
    (fun j => Weft.wild hl hp (hv j).wild (c := fun z => clips z j) (puff_clip j))

variable {r : Fuel i → KC}

theorem hol (hr : Spark h f l r)
    {k} {v : σ → Fuel i} (hk : h.Paid f l k) (hv : ∀ j, h.Fits f l (v j)) :
    Hol (fun z => r (affine k v z)) (disc 0 0) := by
  apply ((hr.glow (clips_fire hl hk hv)).hol 0).congr
  intro z hz
  dsimp only
  rw [clips_id (by simpa [disc] using hz)]

theorem hol_scaled (hr : Spark h f l r)
    {k} {v : σ → Fuel i} {b : ℝ}
    (hk : h.Paid f l k) (hv : ∀ j, h.Fits f l (mon b • v j)) :
    Hol (fun z => r (affine k v z)) (disc b 0) :=
  hol_scale (hol hl hr hk hv)

end Affine

/-! ## Joint liftability of variations -/

abbrev Aug (σ : Type) := Aux (Option σ)

/-- One spectator and the other knobs. -/
def pack (y : K) (z : σ → K) : Aug σ
  | none => y
  | some j => z j

def buttons (z : Aug σ) (j : σ) := clip (z (some j))

omit [Finite σ] in
theorem buttons_price (z : Aug σ) : Price 0 (buttons z) := fun _ => clip_price _

omit [Finite σ] in
theorem buttons_pack (y : K) (z : σ → K) : buttons (pack y z) = clips z := rfl

variable {T R : Type} [Reps T R]

omit [Finite σ] in
theorem pack_lifts {y : T → K} {z : T → σ → K}
    (hy : Lifts y) (hz : Lifts z) : Lifts (fun t => pack (y t) (z t)) := by
  refine .pi ?_
  rintro (_|j)
  · exact hy
  · exact hz.apply j

variable [HullTheory] [ElemTheory] [GenericTheory]

omit [ElemTheory] [GenericTheory] in
theorem puff_mul {c d} (hc : Puff ρ c) (hd : Puff ρ d) :
    Puff ρ (fun z => c z * d z) :=
  (puff_full le_rfl).mul hc hd

variable [Tabular T] (hl : h.Lit f l)
include hl

/-- Paint any direction and give it a scalar control. -/
private theorem weft_paint (w : Wire T) {u : T → Fuel i} (hu : ∀ t, h.Wild (u t))
    (hj : Fuel.Joint u) {p : Aug σ → K}
    (hp : Puff (Option σ) (fun z => p z)) :
    Weft h (Puff (Option σ)) (fun z => p z • w.paint u (z none)) := by
  simp_rw [w.paint_bill, blend_left]
  simp only [Algebra.smul_def, KC.algebraMap_apply]
  exact Weft.fabric_blend hl (puff_full hl.valid.pos.le) hu hj
    (fun t => puff_mul hp (puff_tent none (w.mark t)))
    ((LiftsOn.id.fst.post hp.lifts).mul
      (((LiftsOn.id.fst.apply none).sub (LiftsOn.id.snd.post w.lifts)).post lifts_tent).ofK)

variable [Axis.Theory]

/-- Extend a whole table of knob families with a single extra knob. -/
private theorem extend (w : Wire T) (a : T)
    {k : T → Fuel i} (hk : ∀ t, h.Paid f l (k t)) (hj : Fuel.Joint k)
    {v : σ → T → Fuel i} (hv : ∀ j t, h.Fits f l (v j t)) (hvj : ∀ j, Fuel.Joint (v j)) :
    ∃ g, Fire h f l (Puff (Option σ)) g ∧
      ∀ t z, g (pack (w.mark t) z) = affine (k t) (fun j => v j t) (clips z) := by
  let hp := puff_full (ρ := Option σ) hl.valid.pos.le
  let d t := k t - k a
  have hd t : h.Fits f l (d t) := hl.fits_sub_paid (hk _) (hk _)
  let m (z : Aug σ) := k a + w.paint d (z none)
  have hm z : h.Paid f l (m z) :=
    hl.paid_add (hk a) (w.paint_fits _ hl hd _)
  have hmw : Weft h (Puff (Option σ)) m := by
    have hp1 : Puff (Option σ) (fun _ => ((1 : K) : KC)) := full_const hp _
    refine (Weft.paid hl hp (hk a)).add ?_
    simpa only [one_smul] using weft_paint hl w (fun t => (hd t).wild)
      (hj.sub (hl.joint_paid (hk a))) hp1
  refine ⟨_, affine_fire hl hp hm hmw
    (v := fun z j => w.paint (v j) (z none)) (fun z j => w.paint_fits _ hl (hv j) _)
    buttons_price (fun j => weft_paint hl w (fun t => (hv j t).wild) (hvj j)
      (p := fun z => buttons z j) (puff_clip (some j))), ?_⟩
  intro t z
  rw [buttons_pack]
  simp [m, d, pack]

variable [TransferTheory] [FilterTheory]

theorem lifts {X A : Type} [Reps X A] {U : Set X} {r}
    (hr : Plume h f l U r) {k : T → Fuel i} {v : σ → T → Fuel i}
    (hk : ∀ t, h.Paid f l (k t)) (hj : Fuel.Joint k)
    (hv : ∀ j, h.Gang (v j)) (S : Finset σ) :
    LiftsOn (fun y : T × X => variation (fun k => r k y.2) (k y.1) (fun j => v j y.1) S)
      (Set.univ ×ˢ U) := by
  cases isEmpty_or_nonempty T with
  | inl _ => exact (LiftsOn.const 0).congr fun y _ => isEmptyElim y.1
  | inr hT =>
    obtain ⟨w⟩ := wire T
    obtain ⟨b, hb⟩ := (Filter.eventually_all.mpr
      (fun j => hl.scale_family (hv j).wild (hv j).bound)).exists
    obtain ⟨g, hg, he⟩ := extend hl w hT.some hk hj hb
      (fun j => (hv j).joint.real_smul _)
    let p (y : T × X) z := r (affine (k y.1) (fun j => v j y.1) z) y.2
    simp_rw [variation_eq_mixed]
    simp only [mixed, variation_eq]
    refine LiftsOn.iterZ_family (f := p) ?_
      (fun _ hy => hol_scaled hl (hr.spark hy.2) (hk _) (fun j => hb j _)) (.const _) (.const _)
    have hmap : Lifts (fun z : (T × X) × (σ → K) =>
        pack (w.mark z.1.1) (mon (-b) • z.2)) :=
      pack_lifts (LiftsOn.id.fst.fst.post w.lifts) (.smul (.const _) LiftsOn.id.snd)
    refine ((hr.glow hg).comp (.pair (hmap.mono (Set.subset_univ _)) LiftsOn.id.fst.snd)
      (fun _ hz => ⟨trivial, hz.1.2⟩)).congr ?_
    intro z hz
    dsimp only [p]
    rw [he, clips_id (by simpa [disc] using scale_disc hz.2), ← affine_scale]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin
