module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Freight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Silk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTipOperator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondTailTipLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

/-!
# Depth algebra for the affine echo construction (V H4.1)

An operator calculus near the source:
* `Depth` controls derivatives in the strip as in `Deep`, and on the
  whole punctured wedge via the radial scale below the strip. It is
  particularly simple to use on smooth functions or on functions
  vanishing below a cusp.
* The ideal `Level` of all-depth errors has excellent regularity
  properties after extension.
* `Facing` is a regular part representation with specified order for
  the error; we prove the usual closure properties including
  differentiation (also in laboratory coordinates).
* All estimates are for fixed standard fields; `Flare` serves as
  grading witness in the estimates and defers the two-region split.

We deduce estimates for differential operators on a Deck and on its
Quay (regular model for the metric). Residuals of variations respect
Facing (including the actual residuals with FIR on the singular side,
since in a neighborhood of the tip they're purely local anyway). Also,
Level behaves well e.g. under the subsidiary wave operator (`gauge`).

Finally we prepare all-orders correction and damping for use with Level. There one needs to kill a lower germ
exactly by subtracting a twisted representative (`Echo.strike`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance ER.PolyRel.Tactic

open scoped ContDiff
open Filter Topology

open Set Wedge

/-! ## Depth calculus -/

/-- Testing regions and gradings for depth. -/
inductive Flare (D : Drum) (t : ℝ) (x : ℋ (X 4)) :
    (r : ℋ ℝ) → (w : ℋ (Fin 4 → ℝ)) → Prop
  | band (hd : D.Sound) (hc : Cv x (D.axis t)) (hs : Strip D x) :
      Flare D t x (D.ρ x) (D.cost x)
  | low (hd : D.Sound) (hc : Cv x (D.axis t)) (hs : Ev (x ∈ bay D)) :
      Flare D t x (rad D x) 1

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Strip and radial estimates of depth `b`. -/
def Depth (D : Drum) (b : ℝ) (f : X 4 → A) : Prop :=
  ∀ ⦃t x r w⦄, @Flare D t @x @r @w → ordinary.Sym ⊤ f x w (r ^ b)

def Level (D : Drum) (f : X 4 → A) : Prop :=
  ∀ b, Depth D b f

/-- Bounded, with a limit at the tip. -/
structure Limpid (D : Drum) (f : X 4 → A) (a : ℝ → A) : Prop where
  depth : Depth D 0 f
  cv : ∀ ⦃t x r w⦄, @Flare D t @x @r @w → Cv (f x) (a t)

/-- Regular part representation. -/
structure Facing (D : Drum) (b : ℝ) (f g : X 4 → A) : Prop extends Berth D f g where
  error : Depth D b (f - g)

variable {D : Drum} {f f' g g' : X 4 → A} {a : ℝ → A}
variable {b b' : ℝ} {t : ℝ} {x : ℋ (X 4)} {r : ℋ ℝ} {w : ℋ (Fin 4 → ℝ)}

namespace Flare

variable (h : @Flare D t @x @r @w)
include h

theorem cv : Cv x (D.axis t) := by cases h <;> assumption
theorem sound : D.Sound := by cases h <;> assumption

theorem inside : Ev (x ∈ D.wedge ∩ D.punct) := by
  cases h with
  | band hd hc hs =>
    evt [hc.ev (near_strip hd t), hs] with he hs
    exact ⟨(he.mp hs.1).1, hs.2⟩
  | low hd hc hs =>
    evt [hc.ev (near_core hd t), hs] with he hs
    exact ⟨hd.core_subset_wedge (he.mpr (le_of_lt hs)), bay_punct hs⟩

theorem pos : Ev (0 < r) := by
  cases h with
  | band hd hc hs => exact hs.rho_pos hd
  | low hd hc hs => exact hs.mono fun hx => (rad_pos_iff _ _).mpr (bay_punct hx)

theorem small : Cv r 0 := by
  cases h with
  | band hd hc hs => simpa using hc.post hd.ρ_reg.continuous.continuousAt
  | low hd hc hs => simpa only [rad_axis] using hc.post (rad_cont D).continuousAt

theorem bdd : ordinary.Dom r 1 := h.small.dom

theorem smaller : ordinary.Dom r (rad D x) := by
  cases h with
  | band hd hc hs =>
    dominance only [hs.rad_pos, hs.rho_pos hd, hs.rho_le_rad hd]
  | low => exact .refl

theorem bigger : ordinary.Dom (rad D x) (r ^ slim D) := by
  have hp := h.pos
  have hb := h.bdd
  cases h with
  | band hd hc hs => exact hs.rad_dom hd
  | low hd => dominance only [hp, hb, slim_le hd]

theorem charge_lo (i) : ordinary.Dom (1 : ℋ ℝ) (w i) := by
  cases h with
  | band hd hc hs => exact hs.cost_lower hd i
  | low => exact .refl

theorem charge_hi (i) : ordinary.Dom (w i) r⁻¹ := by
  have hp := h.pos
  have hb := h.bdd
  cases h with
  | band hd hc hs => exact hs.cost_upper hd i
  | low => change ordinary.Dom (1 : ℋ ℝ) _; dominance only [hp, hb]

end Flare

theorem flare_exists (hd : D.Sound) (hc : Cv x (D.axis t)) (hw : Ev (x ∈ D.wedge ∩ D.punct)) :
    ∃ r w, @Flare D t @x @r @w := by
  by_cases hx : Ev (x ∈ bay D)
  · exact ⟨_, _, .low hd hc hx⟩
  · refine ⟨_, _, .band hd hc ?_⟩
    evt [Ev.not_iff.mpr hx, hw, hc.ev (near_strip hd t)] with hx hw he
    exact ⟨he.mpr ⟨hw.1, hx⟩, hw.2⟩

namespace Depth

theorem deep (hf : Depth D b f) (hd : D.Sound) : Deep D b f :=
  fun _ _ hc hs => hf (.band hd hc hs)

theorem lower (hf : Depth D b f) (h : b' ≤ b) : Depth D b' f :=
  fun _ _ _ _ hx => (hf hx).mono (by dominance only [hx.pos, hx.bdd, h])

theorem zero : Depth D b (0 : X 4 → A) := fun _ _ _ _ _ => .zero

theorem sub (hf : Depth D b f) (hg : Depth D b g) : Depth D b (f - g) :=
  fun _ _ _ _ h => (hf h).sub (hg h)

theorem add (hf : Depth D b f) (hg : Depth D b g) : Depth D b (f + g) :=
  fun _ _ _ _ h => (hf h).add (hg h)

theorem prodMk {k : X 4 → B} (hf : Depth D b f) (hk : Depth D b k) :
    Depth D b (fun x => (f x, k x)) := fun _ _ _ _ h => (hf h).prodMk (hk h)

theorem pd (hf : Depth D b f) (i) : Depth D (b-1) (pd i f) :=
  fun _ _ _ _ h => ((hf h).pd i le_top).mono (by dominance only [h.charge_hi i, h.pos])

theorem charge (hf : Depth D b f) (hx : Flare D t x r w) (l) :
    ordinary.Dom (pds l f x) (r ^ (b - l.length : ℝ)) := by
  have h := (hf hx).cost (c' := fun _ => r⁻¹) hx.charge_hi
  refine (h.bound l le_top).trans ?_
  simp only [List.map_const', List.prod_replicate]
  dominance only [hx.pos]

theorem charge_rad (hf : Depth D b f) (hx : Flare D t x r w) (l)
    {p : ℝ} (hp : 0 ≤ p) (hl : p + l.length ≤ b) :
    ordinary.Dom (pds l f x) (rad D x ^ p) :=
  (hf.charge hx l).trans (by
    have h : Ev (0 < rad D x) := hx.inside.mono fun h => (rad_pos_iff _ _).mpr h.2
    dominance only [hx.smaller, hx.bdd, hx.pos, h, hp, hl])

theorem limpid (hf : Depth D b f) (hb : 0 < b) : Limpid D f 0 := by
  refine ⟨hf.lower hb.le, fun _ _ _ _ h => (hf h).val.cv_zero ?_⟩
  simpa [Real.zero_rpow hb.ne'] using h.small.post
    (Real.continuousAt_rpow_const _ _ (.inr hb.le))

theorem unit (hf : Depth D 0 f) (hx : Flare D t x r w) : ordinary.Sym ⊤ f x w 1 := by
  simpa using hf hx

end Depth

theorem Fine.limpid (hf : Fine D f) : Limpid D f (f ∘ D.axis) := by
  refine ⟨?_, fun t _ _ _ h => h.cv.post (hf.tip t).continuousAt⟩
  intro t x r w hx
  simpa using (CvJet.fixed (hf.tip t) hx.cv).sym.cost hx.charge_lo

theorem Limpid.prodMk {v : X 4 → B} {c : ℝ → B} (hf : Limpid D f a) (hv : Limpid D v c) :
    Limpid D (fun y => (f y, v y)) (fun t => (a t, c t)) :=
  ⟨hf.depth.prodMk hv.depth, fun _ _ _ _ h => (hf.cv h).prodMk_nhds (hv.cv h)⟩

theorem Fine.rapid (hf : Fine D f) (hz : Dips D f) (hc : Cv x (D.axis t)) :
    Rapid (rad D x) f x :=
  rapid_taylor (fun _ => .all (hz _ _)) fun _ h =>
    (CvJet.fixed (hf.tip t) (cv_segment (by
      have ha : Continuous (fun y : X 4 => D.axis (y 0)) :=
        X.continuous_cons.comp (f := fun y : X 4 => (y 0, D.o))
          ((continuous_apply _).prodMk continuous_const)
      simpa using hc.post ha.continuousAt) hc h)).sym

theorem level_of_rapid (hf : ∀ ⦃t x r w⦄, @Flare D t @x @r @w → Rapid (rad D x) f x) :
    Level D f := by
  intro b t x r w hx
  obtain ⟨n, hn⟩ := slim_gain hx.sound b
  refine ((hf hx n).cost hx.charge_lo).mono ?_
  simpa using hn hx.pos hx.bdd hx.bigger

theorem Fine.level (hf : Fine D f) (hz : Dips D f) : Level D f :=
  level_of_rapid fun _ _ _ _ hx => hf.rapid hz hx.cv

theorem Depth.congr (hf : Depth D b f)
    (he : ∀ ⦃t x r w⦄, @Flare D t @x @r @w → Ev (g =ᶠ[𝓝 x] f)) :
    Depth D b g := fun _ _ _ _ hx => (hf hx).congr (he hx)

theorem Flare.bay_follow (hc : Cv x (D.axis t)) (hs : Ev (x ∈ bay D)) :
    Follows x (inlet D t) := tendsto_nhdsWithin_iff.mpr ⟨hc, hs⟩

theorem Under.depth (he : Under D f g) (hg : Depth D b g) (hf : Deep D b f) :
    Depth D b f := by
  intro t x r w hx
  cases hx with
  | band _ hc hs => exact hf _ _ hc hs
  | low hd hc hs =>
    exact (hg (.low hd hc hs)).congr ((Flare.bay_follow hc hs).ev (he.germ hd t))

theorem Berth.dips_of_level (he : Berth D f g) (hd : D.Sound) (hf : Level D f) : Dips D g := by
  intro l t
  let : (inlet D t).IsCountablyGenerated := by unfold inlet; infer_instance
  obtain ⟨x, hx, hx'⟩ := exists_follows
    (show ∃ᶠ y in inlet D t, y ∈ bay D from Eventually.frequently self_mem_nhdsWithin)
  have hc : Cv x (D.axis t) := hx.mono_right inlet_nhds
  have hcv := hc.post ((he.fine.tip t).pds (l := ⊤) l le_top).continuousAt
  have hd₀ := (hf (l.length + 1)).charge (.low hd hc hx') l
  have hz : Cv (pds l f x) 0 := hd₀.cv_zero (by simpa using (Flare.low hd hc hx').small)
  exact tendsto_nhds_unique hcv
    (hz.congr_ev ((hx.ev (he.under.germ hd t)).mono fun hg => pds_congr _ hg))

theorem Berth.face (he : Berth D f g) (hf : Deep D b (f - g)) : Facing D b f g := by
  have hu : Under D (f - g) 0 := fun t => (he.under t).mono fun _ h => sub_eq_zero.mpr h
  exact ⟨he, hu.depth .zero hf⟩

theorem Facing.lower (h : Facing D b f g) (hb : b' ≤ b) : Facing D b' f g :=
  ⟨h.toBerth, h.error.lower hb⟩

theorem Facing.limpid (h : Facing D b f g) (hb : 0 < b) : Limpid D f (g ∘ D.axis) := by
  have hd := h.error.limpid hb
  have hg := h.fine.limpid
  refine ⟨by simpa using hd.depth.add hg.depth, ?_⟩
  intro _ _ _ _ hx
  have hc := (hd.cv hx).add (hg.cv hx)
  simpa [Function.comp_def] using hc

theorem Level.zero : Level D (0 : X 4 → A) := fun _ => .zero

theorem Level.limpid (hf : Level D f) : Limpid D f 0 := (hf 1).limpid zero_lt_one

theorem Level.sub (hf : Level D f) (hg : Level D g) : Level D (f - g) :=
  fun _ => (hf _).sub (hg _)

theorem Level.congr (hf : Level D f)
    (he : ∀ ⦃t x r w⦄, @Flare D t @x @r @w → Ev (g =ᶠ[𝓝 x] f)) :
    Level D g := fun _ => (hf _).congr he

section Post

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

variable {F : A → B}

theorem Depth.post_sub (hf : Limpid D f a) (hg : Limpid D g a)
    (hd : Depth D b (f-g)) (hs : ∀ t, ∀ᶠ x in 𝓝 (a t), CAt ⊤ F x) :
    Depth D b (fun x => F (f x) - F (g x)) := by
  intro t x r w hx
  let S := interior {x | CAt ⊤ F x}
  have ha : S ∈ 𝓝 (a t) := interior_mem_nhds.mpr (hs t)
  exact (hd hx).compare_smooth (hf.depth.unit hx) (hg.depth.unit hx) (S := S) isOpen_interior
    (fun _ h => (show CAt ⊤ F _ from interior_subset h).lower le_top)
    ((hf.cv hx).safe ha) ((hg.cv hx).safe ha)

theorem Facing.post (h : Facing D b f g) (hb : 0 < b)
    (hs : ∀ t, ∀ᶠ x in 𝓝 (g (D.axis t)), CAt ⊤ F x) :
    Facing D b (F ∘ f) (F ∘ g) where
  error := Depth.post_sub (h.limpid hb) h.fine.limpid h.error hs
  under t := (h.under t).mono fun _ => congrArg F
  fine t := by
    filter_upwards [h.fine t, (h.fine.tip t).continuousAt.eventually (hs t)] with y hg hc
    exact hc.comp _ hg

end Post

theorem Level.post {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {H : V × A → B} {v : X 4 → V} {q : ℝ → V}
    (hf : Level D f) (hv : Limpid D v q)
    (hs : ∀ t, ∀ᶠ x in 𝓝 (q t, 0), CAt ⊤ H x) (hz : ∀ x, H (x, 0) = 0) :
    Level D (fun y => H (v y, f y)) := by
  intro b
  have hd : Depth D b (fun y => (v y, f y) - (v y, 0)) := by
    simpa using (Depth.zero (A := V)).prodMk (hf b)
  have hz₀ : Limpid D (fun _ => (0 : A)) 0 := Level.zero.limpid
  simpa [hz] using Depth.post_sub (hv.prodMk hf.limpid) (hv.prodMk hz₀) hd hs

theorem Facing.prodMk {v v' : X 4 → B} (h : Facing D b f g) (hv : Facing D b v v') :
    Facing D b (fun y => (f y, v y)) (fun y => (g y, v' y)) where
  error := h.error.prodMk hv.error
  under t := ((h.under t).and (hv.under t)).mono fun _ hx => Prod.ext hx.1 hx.2
  fine t := ((h.fine t).and (hv.fine t)).mono fun _ hx => hx.1.prodMk hx.2

theorem Fine.facing (h : Fine D f) (b) : Facing D b f f where
  fine := h
  under _ := EventuallyEq.rfl
  error := by rw [sub_self]; exact .zero

theorem Facing.add (h : Facing D b f g) (h' : Facing D b f' g') :
    Facing D b (f + f') (g + g') where
  under t := (h.under t).add (h'.under t)
  error := by rw [add_sub_add_comm]; exact h.error.add h'.error
  fine t := ((h.fine t).and (h'.fine t)).mono fun _ hx => hx.1.add hx.2

theorem Facing.germ (h : Facing D b f g)
    (hf : ∀ t, f' =ᶠ[𝓝 (D.axis t)] f)
    (hg : ∀ t, g' =ᶠ[𝓝 (D.axis t)] g) : Facing D b f' g' where
  fine t := by
    filter_upwards [h.fine t, (hg t).eventually_nhds] with y hy he
    exact hy.congr_of_eventuallyEq he
  under := (Under.of_near hf).trans (h.under.trans (Under.of_near hg).symm)
  error := h.error.congr fun t _ _ _ hx => hx.cv.ev ((hf t).sub (hg t)).eventually_nhds

theorem Depth.smul0 {a : X 4 → ℝ} (ha : Depth D 0 a) (hf : Depth D b f) :
    Depth D b (a • f) :=
  fun _ _ _ _ hx => by simpa only [one_mul] using! (ha.unit hx).smul (hf hx)

theorem Depth.sum {ι : Type} (s : Finset ι) {u : ι → X 4 → A}
    (hu : ∀ i ∈ s, Depth D b (u i)) :
    Depth D b (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hu

theorem Depth.pi {ι : Type} [Fintype ι] {u : X 4 → ι → A}
    (hu : ∀ i, Depth D b (fun x => u x i)) : Depth D b u :=
  fun _ _ _ _ hx => .pi fun i => hu i hx

theorem Level.pi {ι : Type} [Fintype ι] {u : X 4 → ι → A}
    (hu : ∀ i, Level D (fun x => u x i)) : Level D u :=
  fun b => .pi fun i => hu i b

theorem Facing.pi {ι : Type} [Fintype ι] {u v : X 4 → ι → A}
    (hu : ∀ i, Facing D b (fun x => u x i) (fun x => v x i)) :
    Facing D b u v where
  fine t := (eventually_all.mpr (fun i => (hu i).fine t)).mono fun _ hx => contDiffAt_pi.mpr hx
  under t := (eventually_all.mpr (fun i => (hu i).under t)).mono fun _ => funext
  error := .pi fun i => (hu i).error

theorem Level.prodMk {k : X 4 → B} (hf : Level D f) (hk : Level D k) :
    Level D (fun y => (f y, k y)) := fun _ => (hf _).prodMk (hk _)

theorem Level.germ (hf : Level D f) (he : ∀ t, g =ᶠ[𝓝 (D.axis t)] f) :
    Level D g := hf.congr fun t _ _ _ hx => hx.cv.ev (he t).eventually_nhds

theorem Facing.depth (h : Facing D b f g) (hd : Dips D g) : Depth D b f := by
  simpa using h.error.add (h.fine.level hd b)

lemma Level.add (hf : Level D f) (hg : Level D g) : Level D (f + g) :=
  fun _ => (hf _).add (hg _)

lemma Facing.smul {a : X 4 → ℝ} (hf : Facing D b f g) (ha : Fine D a) :
    Facing D b (a • f) (a • g) where
  fine t := ((ha t).and (hf.fine t)).mono fun _ hx => hx.1.smul hx.2
  under t := (hf.under t).mono fun x hx => congrArg (a x • ·) hx
  error := by rw [← smul_sub]; exact ha.limpid.depth.smul0 hf.error

lemma Facing.zero : Facing D b (0 : X 4 → A) 0 :=
  (Fine.of_cd contDiff_const).facing _

lemma Facing.retarget (hf : Facing D b f g) (hd : D.Sound) (hg : Berth D f g') :
    Facing D b f g' := by
  have hu : Berth D 0 (g-g') :=
    { fine t := ((hf.fine t).and (hg.fine t)).mono fun _ hx => hx.1.sub hx.2
      under t := ((hf.under t).symm.trans (hg.under t)).mono fun _ hx =>
        (sub_eq_zero.mpr hx).symm }
  have hdip := hu.dips hd (Facing.zero (b := b)).toBerth (fun w _ => pds_zero w)
  exact ⟨hg, by simpa using hf.error.add (hu.fine.level hdip b)⟩

lemma Facing.sub (hf : Facing D b f g) (hf' : Facing D b f' g') :
    Facing D b (f-f') (g-g') where
  under t := (hf.under t).sub (hf'.under t)
  fine t := ((hf.fine t).and (hf'.fine t)).mono fun _ hx => hx.1.sub hx.2
  error := by rw [sub_sub_sub_comm]; exact hf.error.sub hf'.error

/-! ### Lab differentiation -/

open Deckside Aug ER

variable {c : Source.Config} {s : Station c}
local notation "𝕡" => s.orbit
local notation "g₀" => s.orbit.g
local notation "Φ" => s.orbit.phi
local notation "Ψ" => s.orbit.psi
local notation "γ₀" => s.orbit.ray
local notation "β₀" => s.orbit.par.base
local notation "tub" => Cyl.tube 1

section
variable [c.Ready]
variable (h : s.Deck D)

theorem Depth.lab_pd (h : s.Deck D) (hf : Depth D b (f ∘ Φ)) (i) :
    Depth D (b-1) (StableAttractors.pd i f ∘ Φ) := by
  let a := fun j x => Axes.coord j (StableAttractors.pd i Ψ (Φ x))
  have ha j : Fine D (a j) := fun _ => Eventually.of_forall fun _ =>
    aboard h (f := fun y => Axes.coord j (StableAttractors.pd i Ψ y))
      ((Axes.coord j).contDiff.contDiffAt.comp _ ((h.psi _ trivial).pd i le_top))
  have hd := Depth.sum Finset.univ fun j _ => (ha j).limpid.depth.smul0 (hf.pd j)
  refine hd.congr ?_
  intro t x r w hx
  have ch := h.good.solves.charts
  evt [(hf hx).uc 1 le_top] with hr
  filter_upwards [hr.ev (by simp)] with y hy
  have hz : DifferentiableAt ℝ (f ∘ Φ) (Ψ (Φ y)) := by
    rw [ch.psi_phi]; exact hy.diff le_rfl
  have hp := pd_comp i hz ((h.psi _ trivial).diff le_top)
  have he : (fun z => (f ∘ Φ) (Ψ z)) = f := funext fun z => congrArg f (ch.phi_psi z)
  rw [he, ch.psi_phi] at hp
  rw [Finset.sum_apply]
  exact hp

theorem Level.lab_pd (hf : Level D (f ∘ Φ)) (h : s.Deck D) (i) :
    Level D (StableAttractors.pd i f ∘ Φ) :=
  fun b => by simpa using (hf (b+1)).lab_pd h i

include h

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem ashore_germ {x : X 4} (hf : f ∘ Φ =ᶠ[𝓝 x] g ∘ Φ) :
    f =ᶠ[𝓝 (Φ x)] g := by
  have ch := h.good.solves.charts
  have he : Tendsto Ψ (𝓝 (Φ x)) (𝓝 x) := by
    simpa only [ContinuousAt, ch.psi_phi] using (h.psi (Φ x) trivial).continuousAt
  filter_upwards [he.eventually hf] with y hy
  simpa only [Function.comp_apply, ch.phi_psi] using hy

theorem Under.lab_pd (hf : Under D (f ∘ Φ) (g ∘ Φ)) (i) :
    Under D (pd i f ∘ Φ) (pd i g ∘ Φ) :=
  fun t => (hf.germ h.sound t).mono fun _ hx => pd_congr i (ashore_germ h hx)

theorem Fine.lab_pd (hf : Fine D (f ∘ Φ)) (i) : Fine D (pd i f ∘ Φ) :=
  fun t => (hf t).mono fun _ hx => aboard h ((ashore h hx).pd i le_top)

theorem Facing.lab_pd (hf : Facing D b (f ∘ Φ) (g ∘ Φ)) (i) :
    Facing D (b-1) (StableAttractors.pd i f ∘ Φ) (StableAttractors.pd i g ∘ Φ) where
  fine := hf.fine.lab_pd h _
  under := hf.under.lab_pd h _
  error := by
    have he : Depth D b ((f-g) ∘ Φ) := hf.error
    refine (he.lab_pd h i).congr ?_
    intro t x r w hx
    evt [(he hx).uc 1 le_top, hx.cv.ev (hf.fine t)] with hr hg
    have hg' := hg.lower (l := (1 : ℕ)) le_top
    filter_upwards [hr.ev (by simp), hg'.ev (by simp)] with y hr hg
    have hv := ashore h hg
    have hu : CAt 1 f (Φ y) := by
      rw [← sub_add_cancel f g]; exact (ashore h hr).add hv
    exact (pd_sub _ (hu.diff le_rfl) (hv.diff le_rfl)).symm

theorem Facing.lab_grad (hf : Facing D b (f ∘ Φ) (g ∘ Φ)) :
    Facing D (b-1) (grad4 f ∘ Φ) (grad4 g ∘ Φ) :=
  Facing.pi fun _ => hf.lab_pd h _

theorem Facing.lab_hes (hf : Facing D b (f ∘ Φ) (g ∘ Φ)) :
    Facing D (b-2) (hes4 f ∘ Φ) (hes4 g ∘ Φ) := by
  rw [show b-2 = b-1-1 by ring]
  exact Facing.pi fun _ => Facing.pi fun _ => (hf.lab_pd h _).lab_pd h _

theorem Level.lab_grad (hf : Level D (f ∘ Φ)) : Level D (grad4 f ∘ Φ) :=
  Level.pi fun _ => hf.lab_pd h _

theorem Level.lab_hes (hf : Level D (f ∘ Φ)) : Level D (hes4 f ∘ Φ) :=
  Level.pi fun _ => Level.pi fun _ => (hf.lab_pd h _).lab_pd h _

theorem jet_transport {n : ℕ∞} :
    JEq (D.axis t) n (f ∘ Φ) (g ∘ Φ) ↔ JEq (γ₀ t) n f g := by
  rw [← ray_eq h]
  constructor
  · intro he
    have ch := h.good.solves.charts
    rw [← ch.psi_phi (D.axis t)] at he
    have hh (u : X 4 → A) : (u ∘ Φ) ∘ Ψ = u := funext fun x => congrArg _ (ch.phi_psi x)
    simpa only [hh] using he.pre ((h.psi _ trivial).lower le_top)
  · intro he
    exact he.pre ((h.phi _ trivial).lower le_top)

theorem Fine.lab_tip (hf : Fine D (f ∘ Φ)) (t) : CAt ⊤ f (γ₀ t) := by
  rw [← ray_eq h]; exact ashore h (hf.tip t)

theorem Berth.lab_jet {n : ℕ∞} (he : Berth D (f ∘ Φ) (g ∘ Φ))
    (hf : CAt n f (γ₀ t)) : JEq (γ₀ t) n f g := by
  rw [← ray_eq h] at hf
  rw [← jet_transport h]
  exact he.under.jets h.sound (aboard h hf) ((he.fine.tip t).lower le_top)

end

/-! ### Depth estimates for the field operators

We use `Quay` to record a regular representative for the background;
it will also give a smooth-coefficient comparison problem.
-/

variable {gs : TenF}

section
variable (s) in
/-- The deck and a regular laboratory model for the background (to leading cusp order). -/
structure Quay (D : Drum) (gs : TenF) : Prop where
  deck : s.Deck D
  bank : Facing D (Source.m s.v) (g₀ ∘ Φ) (gs ∘ Φ)
  smooth : ContDiff ℝ ∞ gs
  per : Cyl.Periodic gs s.L
end

namespace Deckside

section
variable [c.Ready] (h : s.Deck D)
include h

theorem near_ray {P : X 4 → Prop} (hp : ∀ᶠ y in 𝓝 (γ₀ t), P y) :
    ∀ᶠ x in 𝓝 (D.axis t), P (Φ x) :=
  (h.phi _ trivial).continuousAt.eventually (by rw [ray_eq h]; exact hp)

theorem near_tip (t) :
    ∀ᶠ x in 𝓝 (D.axis t), Φ x ∈ interior tub ∧ (𝕡).law.Mist (Φ x) :=
  near_ray h ((isOpen_interior.eventually_mem (axis_interior h _)).and
    (quiet h.good t).ev)

theorem spray_germ (u) (t) :
    spray s u ∘ Φ =ᶠ[𝓝 (D.axis t)] (β₀).linF g₀ u.g ∘ Φ :=
  (near_tip h t).mono fun _ hx => spray_mist hx.2 _

theorem smoke_germ (u) (t) :
    smoke s u ∘ Φ =ᶠ[𝓝 (D.axis t)] (β₀).linC g₀ u.g ∘ Φ :=
  (near_tip h t).mono fun _ hx => smoke_mist hx.2 _

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [c.Ready]
theorem round_trip (f : X 4 → A) : (f ∘ Φ) ∘ Ψ = f :=
  funext fun x => congrArg _ (h.good.solves.charts.phi_psi x)

theorem trip_round (f : X 4 → A) : (f ∘ Ψ) ∘ Φ = f :=
  funext fun x => congrArg _ (h.good.solves.charts.psi_phi x)

end

end Deckside

/-! #### Point operators -/

private abbrev Triple (V : Type) := V × Four V × Four (Four V)

private def mkOp (x : Triple (Ten ℝ) × ER.Data ℝ) :=
  Inp.mk x.1.1 x.1.2.1 x.1.2.2 x.2

private lemma mkOp_smooth (x) : CAt ⊤ mkOp x := by
  delta mkOp
  polysmooth

private lemma Facing.triple [c.Ready] (h : Facing D b (f ∘ Φ) (g ∘ Φ)) (hd : s.Deck D) :
    Facing D (b-2) (fun x => (f (Φ x), grad4 f (Φ x), hes4 f (Φ x)))
      (fun x => (g (Φ x), grad4 g (Φ x), hes4 g (Φ x))) :=
  (h.lower (by linarith only)).prodMk
    (((h.lab_grad hd).lower (by linarith only)).prodMk (h.lab_hes hd))

theorem Facing.input [c.Ready] {f g : TenF} {β : Frozen}
    (h : Facing D b (f ∘ Φ) (g ∘ Φ)) (hd : s.Deck D) (hb : 2 < b)
    (hs : Fine D (β.data ∘ Φ)) :
    Facing D (b-2) (β.input f ∘ Φ) (β.input g ∘ Φ) := by
  exact ((h.triple hd).prodMk (hs.facing _)).post (F := mkOp) (sub_pos.mpr hb)
    fun _ => Eventually.of_forall mkOp_smooth

namespace Quay

private def fOp (x : Inp ℝ × Inp ℝ) := x.1.linF x.1.u x.1.r x.2
private def cOp (x : Inp ℝ × Inp ℝ) := x.1.linC x.1.u x.2
private def gOp (x : Inp ℝ × Triple (X 4)) :=
  x.1.cF x.1.u x.1.r x.2.1 x.2.2.1 x.2.2.2
private def dOp (x : Inp ℝ × Ten ℝ × Four (Ten ℝ)) :=
  (-2 * x.1.r) • Raw.div x.1.u
    (Raw.gamma x.1.u (Raw.physD x.1.g x.1.p x.1.z)) x.2.1 x.2.2
private def bOp (x : Inp ℝ × X 4 × Mat 4) :=
  Raw.B x.1.g x.1.u x.1.a x.2.1 x.2.2

private lemma f_smooth {x} (h : (Prod.fst x : Inp ℝ).Good) : CAt ⊤ fOp x := by
  delta fOp
  polysmooth
  · exact (Inp.smooth_u h.1).comp _ contDiffAt_fst
  · exact (Inp.smooth_r h).comp _ contDiffAt_fst

private lemma c_smooth {x} (h : (Prod.fst x : Inp ℝ).Good) : CAt ⊤ cOp x := by
  delta cOp
  polysmooth
  exact (Inp.smooth_u h.1).comp _ contDiffAt_fst

private lemma g_smooth {x} (h : (Prod.fst x : Inp ℝ).Good) : CAt ⊤ gOp x := by
  delta gOp
  polysmooth
  · exact (Inp.smooth_u h.1).comp _ contDiffAt_fst
  · exact (Inp.smooth_r h).comp _ contDiffAt_fst

private lemma d_smooth {x} (h : (Prod.fst x : Inp ℝ).Good) : CAt ⊤ dOp x := by
  delta dOp
  polysmooth
  · exact (Inp.smooth_r h).comp _ contDiffAt_fst
  · exact (Inp.smooth_u h.1).comp _ contDiffAt_fst
  · exact (Inp.smooth_u h.1).comp _ contDiffAt_fst

private lemma b_smooth {x} (h : (Prod.fst x : Inp ℝ).Good) : CAt ⊤ bOp x := by
  delta bOp
  polysmooth
  exact (Inp.smooth_u h.1).comp _ contDiffAt_fst

private lemma g_linear (j : Inp ℝ) : IsLinearMap ℝ (fun y => gOp (j, y)) := by
  dsimp only [gOp]
  polylinear

private lemma d_linear (j : Inp ℝ) : IsLinearMap ℝ (fun y => dOp (j, y)) := by
  dsimp only [dOp]
  polylinear

local notation "j₀" => s.orbit.par.base.input g₀
local notation "js" => s.orbit.par.base.input gs
local notation "m₀" => Source.m s.v

section
variable [c.Ready] (h : Quay s D gs)
include h

lemma roomy : 100 < m₀ := h.deck.good.source.m_large

lemma profile (t) : JEq (γ₀ t) (c.W+1) g₀ gs :=
  h.bank.toBerth.lab_jet h.deck (lab_reg h.deck.good _ (interior_subset (axis_interior h.deck t)))

lemma temp (t) : Temporal (unpack (gs (γ₀ t))) := by
  rw [← (h.profile t).value]
  exact h.deck.good.temporal_inner (interior_subset (axis_interior h.deck t))

lemma clear : Limpid D (g₀ ∘ Φ) ((gs ∘ Φ) ∘ D.axis) :=
  h.bank.limpid (by linarith only [h.roomy])

lemma input : Facing D (m₀-2) (j₀ ∘ Φ) (js ∘ Φ) :=
  h.bank.input h.deck (by linarith only [h.roomy]) fun t =>
    (near_tip h.deck t).mono fun _ hx =>
      aboard h.deck (base_data h.deck.good _ (interior_subset hx.1))

private lemma ready (t) : ∀ᶠ j in 𝓝 (js (Φ (D.axis t))), j.Good := by
  rw [ray_eq h.deck]
  apply Inp.good_eventually
  apply Inp.good_of_temporal
  exact h.temp t

lemma facing_equation : Facing D (m₀-2) 0 ((β₀).F gs ∘ Φ) := by
  have hf : Facing D (m₀-2) ((β₀).F g₀ ∘ Φ) ((β₀).F gs ∘ Φ) :=
    h.input.post (F := Inp.localF) (by linarith only [h.roomy]) fun t =>
      (h.ready t).mono fun _ => Inp.localF_cAt
  refine hf.germ (fun t => ?_) (fun _ => .rfl)
  filter_upwards [near_tip h.deck t] with x hx
  have hx' : Φ x ∈ (𝕡).lab univ := by
    rw [h.deck.good.lab_univ]
    exact interior_subset hx.1
  exact (h.deck.good.solves.sol.wave hx').symm.trans (hx.2.F _)

private lemma allow {H : Inp ℝ × A → B}
    (hs : ∀ ⦃x⦄, (Prod.fst x : Inp ℝ).Good → CAt ⊤ H x) {t} {v : A} :
    ∀ᶠ x in 𝓝 (js (Φ (D.axis t)), v), CAt ⊤ H x := by
  exact (continuousAt_fst.eventually (h.ready t)).mono fun _ hx => hs hx

section
variable {k ks : TenF} (hk : Facing D (Source.m s.v - 2) (k ∘ s.orbit.phi) (ks ∘ s.orbit.phi))
include hk

private lemma pair :
    Facing D (m₀-4)
      (fun x => (j₀ (Φ x), (0 : Frozen).input k (Φ x)))
      (fun x => (js (Φ x), (0 : Frozen).input ks (Φ x))) := by
  rw [show m₀-4 = m₀-2-2 by ring]
  refine (h.input.lower (by linarith only)).prodMk
    (hk.input h.deck (β := 0) (by linarith only [h.roomy]) ?_)
  rw [Frozen.data_zero]
  exact Fine.of_cd contDiff_const

lemma facing_F :
    Facing D (m₀-4) ((β₀).linF g₀ k ∘ Φ) ((β₀).linF gs ks ∘ Φ) :=
  (h.pair hk).post (F := fOp) (by linarith only [h.roomy]) fun _ =>
    h.allow fun _ => f_smooth

lemma facing_C :
    Facing D (m₀-4) ((β₀).linC g₀ k ∘ Φ) ((β₀).linC gs ks ∘ Φ) :=
  (h.pair hk).post (F := cOp) (by linarith only [h.roomy]) fun _ =>
    h.allow fun _ => c_smooth

end

variable {u : Run c ℝ} {ks : TenF} {v vs : VecF}

lemma facing_spray (hk : Facing D (m₀-2) (u.g ∘ Φ) (ks ∘ Φ)) :
    Facing D (m₀-4) (spray s u ∘ Φ) ((β₀).linF gs ks ∘ Φ) :=
  (h.facing_F hk).germ (spray_germ h.deck u) (fun _ => EventuallyEq.rfl)

lemma facing_smoke (hk : Facing D (m₀-2) (u.g ∘ Φ) (ks ∘ Φ)) :
    Facing D (m₀-4) (smoke s u ∘ Φ) ((β₀).linC gs ks ∘ Φ) :=
  (h.facing_C hk).germ (smoke_germ h.deck u) (fun _ => EventuallyEq.rfl)

lemma facing_gauge (hv : Facing D (m₀-4) (v ∘ Φ) (vs ∘ Φ)) :
    Facing D (m₀-6) ((β₀).cF g₀ v ∘ Φ) ((β₀).cF gs vs ∘ Φ) := by
  rw [show m₀-6 = m₀-4-2 by ring]
  exact ((h.input.lower (by linarith only)).prodMk (hv.triple h.deck)).post
    (F := gOp) (by linarith only [h.roomy]) fun _ => h.allow fun _ => g_smooth

lemma limpid :
    Limpid D (j₀ ∘ Φ) ((js ∘ Φ) ∘ D.axis) :=
  h.input.limpid (by linarith only [h.roomy])

lemma gauge_level (hv : Level D (v ∘ Φ)) : Level D ((β₀).cF g₀ v ∘ Φ) :=
  (hv.prodMk ((hv.lab_grad h.deck).prodMk (hv.lab_hes h.deck))).post
    (H := gOp) h.limpid (fun _ => h.allow fun _ => g_smooth) fun j => (g_linear j).map_zero

lemma veil_level (hv : Level D (v ∘ Φ)) : Level D (veil s v ∘ Φ) := by
  have hb (β : Frozen) (g : TenF) (x) :
      β.B g v x = bOp (β.input g x, v x, grad4 v x) := by
    unfold bOp Frozen.B Inp.u
    rfl
  have he : (β₀).B g₀ v ∘ Φ =
      fun x => bOp (j₀ (Φ x), v (Φ x), grad4 v (Φ x)) :=
    funext fun _ => hb _ _ _
  have hl : Level D ((β₀).B g₀ v ∘ Φ) := by
    rw [he]
    exact (hv.prodMk (hv.lab_grad h.deck)).post (H := bOp) h.limpid
      (fun _ => h.allow fun _ => b_smooth) fun j =>
      (rawB_lin j.g j.u j.a).map_zero
  exact hl.germ fun t => (near_tip h.deck t).mono fun _ hx => veil_mist hx.2 v

variable {T : TenF}

private lemma temporal {t} {w : Ten ℝ} :
    ∀ᶠ x in 𝓝 (gs (Φ (D.axis t)), w), Temporal (unpack x.1) := by
  rw [ray_eq h.deck]
  exact continuousAt_fst.eventually (temporal_eventually (h.temp t))

lemma unaccel_level (hf : Level D (T ∘ Φ)) :
    Level D ((fun x => unaccel (g₀ x) (T x)) ∘ Φ) :=
  hf.post (H := Function.uncurry unaccel) h.clear
    (fun _ => h.temporal.mono fun _ hx => unaccel_cAt hx.lorentz.det _)
    fun _ => (unaccel_linear _).map_zero

-- As in veil_level, supply an explicit pointwise identification
-- rather than unfolding a composite expression by unification.

omit h [c.Ready] in
private lemma d_eval (β : Frozen) (g T : TenF) (x) :
    (-2 * normalizer (g x)) • β.div g T x = dOp (β.input g x, T x, grad4 T x) := by
  have he : normalizer (g x) = (β.input g x).r := rfl
  rw [he]
  rfl

lemma div_level (hf : Level D (T ∘ Φ)) :
    Level D ((fun x => (-2 * normalizer (g₀ x)) • (β₀).div g₀ T x) ∘ Φ) := by
  simp only [d_eval]
  exact (hf.prodMk (hf.lab_grad h.deck)).post (H := dOp) h.limpid
    (fun _ => h.allow fun _ => d_smooth) fun j => (d_linear j).map_zero

lemma smoke_propagates (hu : COn 3 u.g tub) (hf : Level D (spray s u ∘ Φ)) :
    Level D ((β₀).cF g₀ (smoke s u) ∘ Φ) :=
  (h.div_level (h.unaccel_level hf)).germ fun t =>
    (near_tip h.deck t).mono fun _ hx => smoke_wave h.deck hu hx.1 hx.2

lemma salt_level (hu : COn 3 u.g tub) (hf : Level D (spray s u ∘ Φ))
    (hv : Level D (smoke s u ∘ Φ)) :
    Level D (salt s u ∘ Φ) :=
  ((h.unaccel_level hf).sub (h.veil_level hv)).germ fun t =>
    (near_tip h.deck t).mono fun _ hx =>
      (sub_eq_iff_eq_add.mpr (spray_pull h.deck.good hu (interior_subset hx.1))).symm

end

end Quay

namespace Deckside

variable (β : Frozen) (g : TenF) {k l : TenF} {x : X 4}

lemma linC_add (hk : CAt 2 k x) (hl : CAt 2 l x) :
    β.linC g (k+l) x = β.linC g k x + β.linC g l x := by
  unfold Frozen.linC Frozen.varC
  rw [Frozen.input_add _ hk hl]
  exact (Inp.linC_linear ..).map_add ..

lemma wave_here [c.Ready] (h : s.Deck D) (he : k =ᶠ[𝓝 x] l) :
    wave s k x = wave s l x := by
  have ht : Tendsto Ψ (𝓝 (Φ x)) (𝓝 x) := by
    simpa only [ContinuousAt, h.good.solves.charts.psi_phi] using (h.psi (Φ x) trivial).continuousAt
  exact Frozen.linF_congr_at EventuallyEq.rfl rfl (he.comp_tendsto ht)

end Deckside

/-! ### Using the analytic all-orders inputs

Subtract a periodic smooth representative in the lower region to use
the strip estimates. When the lower jets are already zero, this
subtraction is invisible modulo `Level`.
-/

structure Draft (D : Drum) (b : ℝ) (f : X 4 → A) : Prop where
  depth : Depth D b f
  polite : Polite D f
  zero : ∃ g, Berth D f g ∧ Dips D g

variable {L : ℝ} {z : ℂ}

theorem Echo.strike [FiniteDimensional ℝ A] {f : Bool → X 4 → A} (he : Echo D L z f)
    (hd : D.Sound) (hl : 0 < L) (hz : 1 ≤ ‖z‖) (hf : ∀ i, Draft D b (f i)) :
    ∃ v, Echo D L z v ∧ ∀ i,
      Polite D (v i) ∧ Under D (v i) 0 ∧ Deep D b (v i) ∧ Level D (f i - v i) := by
  choose g hg hg0 using fun i => (hf i).zero
  obtain ⟨w, hw, hw'⟩ := he.berth hd hl hz hg
  refine ⟨_, he.sub hw, fun i => ?_⟩
  obtain ⟨hb, hc⟩ := hw' i
  have hh := hb.fine.level (hb.dips hd (hg i) (hg0 i))
  have hp : Polite D (f i - w i) := fun _ hx =>
    ((hf i).polite _ hx).sub hc.contDiffAt
  exact ⟨hp, fun t => (hb.under t).mono fun _ => sub_eq_zero.mpr,
    ((hf i).depth.sub (hh b)).deep hd, by simpa using hh⟩

theorem Quay.gauge_sub [c.Ready] (h : Quay s D gs) {a b : VecF}
    (ha : Polite D a) (hb : Polite D b)
    (hg : Level D (gauge s a)) (hd : Level D (a-b)) :
    Level D (gauge s b) := by
  have hl : Level D (gauge s (a-b)) := h.gauge_level (by rw [trip_round h.deck]; exact hd)
  obtain ⟨_, _, hf⟩ := h.deck.gauge_form
  refine (hg.sub hl).congr ?_
  intro t x r w hx
  evt [hx.inside] with hx
  have ha := (ha _ hx).lower (l := 2) le_top
  have hb := (hb _ hx).lower (l := 2) le_top
  exact (hf.add_germ hx hb (ha.sub hb)
    (show a =ᶠ[_] b + (a-b) by rw [add_sub_cancel])).mono fun _ he =>
      eq_sub_iff_add_eq.mpr he.symm

open Tail
variable [c.Ready]

theorem damp_out (h : Quay s D gs) (hz : 1 ≤ ‖z‖)
    {f : Bool → VecF} (he : Echo D s.L z f) (hf : ∀ i, Draft D (Source.m s.v - 5) (f i))
    (hg : ∀ i, Level D (gauge s (f i))) : ∀ i, Level D (f i) := by
  have hd := h.deck.sound
  obtain ⟨v, hv, hv'⟩ := he.strike hd h.deck.good.pos hz hf
  have hdamp := h.deck.damp hz hv (fun i => (hv' i).1) (fun i => (hv' i).2.1)
    (fun i => (hv' i).2.2.1) fun i b =>
      (h.gauge_sub (hf i).polite (hv' i).1 (hg i) (hv' i).2.2.2 b).deep hd
  intro i
  have hl : Level D (v i) := fun b => (hv' i).2.1.depth .zero (hdamp i b)
  simpa using (hv' i).2.2.2.add hl

theorem borel_level (h : s.Deck D) (hz : 1 ≤ ‖z‖)
    {f : Bool → TenF} (he : Echo D s.L z f) (hf : ∀ i, Draft D (order c - 2) (f i)) :
    ∃ v, Echo D s.L z v ∧ ∀ i,
      Polite D (v i) ∧ Under D (v i) 0 ∧ Depth D (order c - 3) (v i) ∧
      Level D (f i - wave s (v i)) := by
  have hd := h.sound
  obtain ⟨w, hw, hw'⟩ := he.strike hd h.good.pos hz hf
  obtain ⟨v, hv, hv'⟩ := h.borel hz hw (fun i => (hw' i).1) (fun i => (hw' i).2.1)
    (fun i => (hw' i).2.2.1)
  refine ⟨v, hv, fun i => ?_⟩
  obtain ⟨hp, hu, hd', hr⟩ := hv' i
  obtain ⟨_, _, form⟩ := h.wave_form
  have he := (hw' i).2.1.trans (form.toAdapts.under hd hu).symm
  have h0 : Under D (w i - wave s (v i)) 0 := fun t => (he t).mono fun _ => sub_eq_zero.mpr
  have hl : Level D (w i - wave s (v i)) := fun _ => h0.depth .zero (hr _)
  refine ⟨hp, hu, hu.depth .zero hd', ?_⟩
  simpa using (hw' i).2.2.2.add hl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
