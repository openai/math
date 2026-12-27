module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoxSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand

/-!
# Band snapshot coordinates

A good-band sector action will have ranks governed by measures in
the spoke coordinates. Each spoke carries its own mass distribution,
the profile measure projected to time. Sector rank on boxes will be
the product of spoke masses in these intervals, times a brightness
factor (band duration, coefficient dimension, spectator widths,
normalization factors).

Also collect here the restriction maps along shrinks on a single band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Rays

namespace Spoke

open P2 MeasureTheory

variable (w : Spoke)

/-- Mass seen on a time set. -/
def inMass (s : Set ℝ) :=
  ∫ z in TimeType.t ⁻¹' s, w.profile z

lemma inMass_nonneg (s) : 0 ≤ w.inMass s :=
  integral_nonneg w.profile_nonneg

@[simp] lemma inMass_univ : w.inMass Set.univ = w.mass := by
  simp [inMass, mass, Profile.mu]

@[simp] lemma inMass_empty : w.inMass ∅ = 0 := by
  simp [inMass]

variable {s t : Set ℝ}

lemma inMass_mono (h : s ⊆ t) : w.inMass s ≤ w.inMass t :=
  setIntegral_mono_set w.profile.integrable.integrableOn
    (.of_forall w.profile_nonneg) (.of_forall fun _ hx => h hx)

lemma inMass_le (s) : w.inMass s ≤ w.mass :=
  (w.inMass_mono (Set.subset_univ _)).trans_eq w.inMass_univ

lemma inMass_add (d : Disjoint s t) (h : MeasurableSet t) :
    w.inMass (s ∪ t) = w.inMass s + w.inMass t :=
  setIntegral_union (d.preimage _) (h.preimage TimeType.measurePreserving_t.measurable)
    w.profile.integrable.integrableOn w.profile.integrable.integrableOn

lemma inMass_compl (h : MeasurableSet s) :
    w.inMass s + w.inMass sᶜ = w.mass := by
  rw [← w.inMass_add disjoint_compl_right h.compl, Set.union_compl_self, inMass_univ]

variable {w}

lemma Valid.inMass_Icc (h : w.Valid) {M : ℝ} (m : ∀ g t, w g t ≤ M)
    {a b} (hab : a ≤ b) :
    w.inMass (Set.Icc a b) ≤ M * (b - a) := by
  have e : volume (TimeType.t ⁻¹' Set.Icc a b : Set TimeAxis) = ENNReal.ofReal (b-a) := by
    rw [TimeType.measurePreserving_t.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
  apply (le_abs_self _).trans
  unfold inMass
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const (C:=M) (by rw [e]; simp) ?_).trans_eq
  · rw [measureReal_def, e, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  intro z _
  rw [h.apply, Real.norm_of_nonneg ((w _).nonneg _)]
  exact m _ _

end Spoke

namespace Ribbon

variable (X : Ribbon) (C : Context)

/-- Cartesian time condition relative to the root. -/
def rootBox (s : ℝ → Set ℝ) : Times :=
  {t | ∀ i ∈ X.leaves, t i - t X.star.root ∈ s i}

lemma rootBox_shape {s : ℝ → Set ℝ}
    (h : ∀ i ∈ X.leaves, (s i).OrdConnected) :
    BoxSector X.star.face X.star.root (X.rootBox s) := by
  unfold rootBox
  simp_rw [_root_.Set.ofPred_forall]
  exact BoxSector.biInter X.star.root_mem fun i hi =>
    BoxSector.interval (X.mem_leaves.mp hi).1 X.star.root_mem (h i hi)

@[simp] lemma rootBox_univ : X.rootBox (fun _ => Set.univ) = Set.univ := by
  simp [rootBox]

lemma rootBox_inter (s t) :
    X.rootBox s ∩ X.rootBox t = X.rootBox (fun i => s i ∩ t i) := by
  ext; simp [rootBox, forall_and]

lemma rootBox_only {i} (hi : i ∈ X.leaves) (w : Set ℝ) :
    X.rootBox (fun j => if j = i then w else Set.univ) =
      {t | t i - t X.star.root ∈ w} := by
  ext t
  refine ⟨fun h => by simpa using h i hi, ?_⟩
  intro h j _
  dsimp only
  split
  · subst j; exact h
  · trivial

/-- Spectator width multiplier at an axis. -/
def dimmer (i : ℝ) : ℝ :=
  if i ∈ X.star.face then 1 else X.width i / C.R.b

lemma dimmer_face {i} (hi : i ∈ X.star.face) :
    X.dimmer C i = 1 := ite_eq_left hi

lemma dimmer_off {i} (hi : i ∉ X.axes C) : X.dimmer C i = 1 := by
  by_cases e : i ∈ X.star.face
  · exact X.dimmer_face C e
  · rw [dimmer, ite_eq_right e, ← X.factor_spectator C e, X.factor_off C hi]

/-- Normalization in the product formula. -/
def brightness (k l : ℝ) : ℝ :=
  ((Fintype.card X.coeff.ι : ℝ) / C.R.b) * max (l-k) 0 / C.R.b ^ X.leaves.card *
    ∏ᶠ i, X.dimmer C i

lemma brightness_eq {d : Finset ℝ} (hd : X.axes C ⊆ d) (k l) :
    X.brightness C k l =
      ((Fintype.card X.coeff.ι : ℝ) / C.R.b) * max (l-k) 0 / C.R.b ^ X.leaves.card *
        ∏ i ∈ d \ X.star.face, X.width i / C.R.b := by
  have sub : Function.mulSupport (X.dimmer C) ⊆ (↑(d \ X.star.face) : Set ℝ) := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨hd ?_, fun h => hi (X.dimmer_face C h)⟩
    exact by_contradiction fun h => hi (X.dimmer_off C h)
  rw [brightness, finprod_eq_prod_of_mulSupport_subset _ sub]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi =>
    ite_eq_right (Finset.mem_sdiff.mp hi).2)

lemma brightness_nominal (h : ∀ i ∉ X.star.face, X.base i = C.R.ref) (k l) :
    X.brightness C k l =
      ((Fintype.card X.coeff.ι : ℝ) / C.R.b) * max (l-k) 0 / C.R.b ^ X.leaves.card := by
  have sub : X.axes C ⊆ X.star.face := by
    intro i hi
    by_contra e
    exact (hi.resolve_left e) (h i e)
  rw [X.brightness_eq C sub, Finset.sdiff_self, Finset.prod_empty, mul_one]

/-- Band at a prime. -/
abbrev raysBand (p : Nat.Primes) :=
  (X.wide C).band (.finite p)

variable {X C} {Y Z : Ribbon}

lemma Valid.brightness_nonneg (hx : X.Valid C) (k l) :
    0 ≤ X.brightness C k l := by
  rw [X.brightness_eq C hx.coe_support.ge]
  have := C.R.b_pos
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi =>
    div_nonneg (hx.spectator _ (Finset.mem_sdiff.mp hi).2) C.R.b_pos.le)

lemma Valid.brightness_mass (hx : X.Valid C) (k l) :
    X.brightness C k l * (∏ i ∈ X.leaves, (X.star.spoke i).mass) =
      X.density C * max (l-k) 0 := by
  rw [X.brightness_eq C hx.coe_support.ge, X.density_split C hx.coe_support.ge]
  simp only [Finset.prod_div_distrib, Finset.prod_const]
  ring

lemma Shrink.shortAt {p} (g : X.Shrink Y) (h : X.ShortAt p) : Y.ShortAt p :=
  h.shrink g

lemma Shrink.brightness (g : X.Shrink Y) (C k l) :
    X.brightness C k l = Y.brightness C k l := by
  simp only [Ribbon.brightness, dimmer, Ribbon.width, g.coeff, g.leaves, g.face, g.base]

namespace Valid

open _root_.CategoryTheory CategoryTheory Wide.Band.Hom

variable (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)
    (p : Nat.Primes) (k l : ℝ)

/-- Spoke restriction at fixed band endpoints. -/
abbrev bandTrim (g : X.Shrink Y) :
    (X.raysBand C p).B k l ⟶ (Y.raysBand C p).B k l :=
  ((res C X Y).localMap _).app
    ((g.restrict.fits hx hy _).refl k)
    ((g.restrict.fits hx hy _).refl l)

lemma bandTrim_refl : hx.bandTrim hx p k l (.refl X) = 𝟙 _ := by
  simp [bandTrim, res_self hx]

@[reassoc] lemma bandTrim_trans (f : X.Shrink Y) (g : Y.Shrink Z) :
    hx.bandTrim hy p k l f ≫ hy.bandTrim hz p k l g =
      hx.bandTrim hz p k l (f.trans g) := by
  unfold bandTrim
  have h : (res C X Y).localMap (.finite p) ≫ (res C Y Z).localMap (.finite p) =
      (res C X Z).localMap (.finite p) :=
    congrArg (fun f => Wide.Hom.localMap f (.finite p))
      ((f.restrict.link hx hy).comp (g.restrict.link hy hz))
  rw [app_app, Wide.Band.Hom.congr_app h]

lemma bandTrim_split (g : X.Shrink Y) :
    IsSplitEpi (hx.bandTrim hy p k l g) :=
  ⟨⟨(g.epic hx hy).band (Y.frame C) _ k l⟩⟩

lemma bandTrim_split_over (g : X.Shrink Y) :
    ∃ f, f ≫ hx.bandTrim hy p k l g = 𝟙 _ ∧ f.over (C.inBlock (X.axes C)) := by
  refine ⟨_, ((g.epic hx hy).band (Y.frame C) (.finite p) k l).id, ?_⟩
  have h : Wide.Epic.Tame (Log.Raw.supportSys (C.inBlock (X.axes C)))
      Place.sizeR (0 : Unit → ℝ) (fun _ => g.epic hx hy) :=
    fun _ _ _ _ => ⟨.const .., fun _ _ _ => g.epic_over hx hy _ _⟩
  have e : X.axes C = Y.axes C := g.live _
  have over := hy.frame_over
  rw [← e] at over
  have result := h.band (G:=fun _ => Y.frame C) hx.wide_over.tame over.tame
    (v := fun _ => .finite p) (k:=fun _ => k) (l:=fun _ => l)
    (.const ..) (.const _ k) (.const _ l)
  exact result ()


variable {k l} {a b : ℝ}

@[reassoc] lemma tr_bandTrim (g : X.Shrink Y) (hk : a ≤ k) (hl : b ≤ l) :
    (X.raysBand C p).tr hk hl ≫ hx.bandTrim hy p a b g =
      hx.bandTrim hy p k l g ≫ (Y.raysBand C p).tr hk hl := by
  unfold bandTrim
  simp

end Valid
end Ribbon

namespace Ribbon

variable (X : Ribbon) (C : Context) (k l : ℝ)

/-- Intensity in a box. -/
def exposure (s : ℝ → Set ℝ) :=
  X.brightness C k l * ∏ i ∈ X.leaves, (X.star.spoke i).inMass (s i)

/-- Single-axis density, used for slab bounds. -/
def flare (i : ℝ) :=
  X.brightness C k l * ∏ j ∈ X.leaves.erase i, (X.star.spoke j).mass

lemma exposure_at {i} (hi : i ∈ X.leaves) (s) :
    X.exposure C k l s =
      (X.brightness C k l *
        ∏ j ∈ X.leaves.erase i, (X.star.spoke j).inMass (s j)) *
      (X.star.spoke i).inMass (s i) := by
  rw [exposure, mul_assoc, Finset.prod_erase_mul _ _ hi]

lemma exposure_only {i} (hi : i ∈ X.leaves) (w) :
    X.exposure C k l (fun j => if j = i then w else Set.univ) =
    X.flare C k l i * (X.star.spoke i).inMass w := by
  rw [X.exposure_at C k l hi, ite_eq_left rfl, flare]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1, Spoke.inMass_univ]

variable {X C}

lemma Valid.exposure_univ (hx : X.Valid C) :
    X.exposure C k l (fun _ => Set.univ) = X.density C * max (l-k) 0 := by
  simp only [exposure, Spoke.inMass_univ]
  exact hx.brightness_mass ..

lemma Valid.flare_nonneg (hx : X.Valid C) (i) :
    0 ≤ X.flare C k l i :=
  mul_nonneg (hx.brightness_nonneg ..)
    (Finset.prod_nonneg fun _ _ => Spoke.mass_nonneg _)

lemma Valid.exposure_nonneg (hx : X.Valid C) (s) :
    0 ≤ X.exposure C k l s :=
  mul_nonneg (hx.brightness_nonneg ..)
    (Finset.prod_nonneg fun _ _ => Spoke.inMass_nonneg ..)

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
