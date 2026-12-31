module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View

/-!
# Unposed histories

Default feeds during calibration. Besides constructing these, we
check the clipping protocol through representative and size claims;
the pose computation uses the same clipping. And to prepare
for the posed version, we develop some of the oscillation control
for the hardware (here in unposed we only need càdlàg).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Flicker control

Some ingredients of the raw posing operation are sampled by calendar;
the others are exogenous càdlàg signals, results of computations of
finite-dimensional parameters, primitives and continuous compositions.
Through a calendar slice, by prior refinement we can make oscillations
arbitrarily small, uniformly for inputs of bounded norm whose sampled
signals are held exactly there.

We keep this simple by proving stronger control through each operation:
a pair comparison that only asks for equal samples at the two times under
test. We combine this with càdlàg regularity, and a compact range condition
that makes it easy to pass through any continuous operation.
-/

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Raw

open Set

/-- Times not separated by a cut (the cut point belongs to the later side). -/
def SameSide (c : Finset ℝ) (t u : ℝ) : Prop :=
  ∀ p ∈ c, p ≤ t ↔ p ≤ u

lemma SameSide.mono {c d : Finset ℝ} {t u : ℝ} (h : SameSide c t u) (s : d ⊆ c) :
    SameSide d t u :=
  fun p hp => h p (s hp)

variable {X : Type}

/-- Input set to price and time pairs to compare. -/
structure TestsAt (X : Type) where
  small : Set X
  compare : X → ℝ → ℝ → Prop

variable {W : TestsAt X}

def Tight {Y : Type} [TopologicalSpace Y] (W : TestsAt X) (f : X → ℝ → Y) : Prop :=
  ∃ K, IsCompact K ∧ ∀ x ∈ W.small, ∀ t, f x t ∈ K

section
variable {Y : Type} [NormedAddCommGroup Y] {f : X → ℝ → Y}

lemma Tight.bound (h : Tight W f) :
    ∃ C : ℝ, ∀ x ∈ W.small, ∀ t, ‖f x t‖ ≤ C := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, fun x hx t => hC _ (h x hx t)⟩

lemma Tight.of_bound [ProperSpace Y] (C : ℝ) (hC : ∀ x ∈ W.small, ∀ t, ‖f x t‖ ≤ C) :
    Tight W f :=
  ⟨_, isCompact_closedBall 0 C, fun x hx t =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hC x hx t)⟩

end

structure Flick {Y : Type} [PseudoMetricSpace Y] (W : TestsAt X) (f : X → ℝ → Y) : Prop where
  cad : ∀ x, IsCad (f x)
  tight : Tight W f
  osc : ∀ ε > 0, ∃ c, ∀ x ∈ W.small, ∀ t u, W.compare x t u → SameSide c t u →
    dist (f x t) (f x u) < ε

namespace Flick

section

variable {Y Z : Type} [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : X → ℝ → Y}

lemma exactOn (cad : ∀ x, IsCad (f x)) (tight : Tight W f)
    (c) (he : ∀ x ∈ W.small, ∀ t u, W.compare x t u → SameSide c t u → f x t = f x u) :
    Flick W f :=
  ⟨cad, tight, fun _ h => ⟨c, fun x hx t u htu hs => by rw [he x hx t u htu hs, dist_self]; exact h⟩⟩

lemma congr (h : Flick W f) {g} (e : ∀ x t, g x t = f x t) : Flick W g := by
  rwa [show g = f by funext x t; exact e x t]

lemma static {g : X → Y} (ht : Tight W (fun x _ => g x)) : Flick W (fun x _ => g x) :=
  exactOn (fun _ => IsCad.const _) ht ∅ (fun _ _ _ _ _ _ => rfl)

lemma const (y : Y) : Flick W (fun _ _ => y) :=
  static ⟨_, isCompact_singleton, fun _ _ _ => mem_singleton y⟩

lemma map (h : Flick W f) {p : Y → Z} (hp : Continuous p) :
    Flick W (fun x t => p (f x t)) := by
  obtain ⟨K, hK, k⟩ := h.tight
  refine ⟨fun x => (h.cad x).map hp,
    ⟨_, hK.image hp, fun x hx t => mem_image_of_mem _ (k x hx t)⟩, fun ε he => ?_⟩
  obtain ⟨δ, d, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hp.continuousOn) ε he
  obtain ⟨c, hc⟩ := h.osc δ d
  exact ⟨c, fun x hx t u htu hs => hδ _ (k x hx t) _ (k x hx u) (hc _ hx _ _ htu hs)⟩

lemma prod (h : Flick W f) {g : X → ℝ → Z} (l : Flick W g) :
    Flick W (fun x t => (f x t, g x t)) where
  cad x := (h.cad x).prod (l.cad x)
  tight := by
    obtain ⟨K, hK, k⟩ := h.tight
    obtain ⟨L, hL, l⟩ := l.tight
    exact ⟨_, hK.prod hL, fun x hx t => ⟨k x hx t, l x hx t⟩⟩
  osc ε he := by
    obtain ⟨c, hc⟩ := h.osc ε he
    obtain ⟨d, hd⟩ := l.osc ε he
    refine ⟨c ∪ d, fun x hx t u htu hs => max_lt ?_ ?_⟩
    · exact hc x hx t u htu (hs.mono Finset.subset_union_left)
    · exact hd x hx t u htu (hs.mono Finset.subset_union_right)

lemma fst {q : X → ℝ → Y × Z} (h : Flick W q) : Flick W (fun x t => (q x t).1) :=
  h.map continuous_fst

lemma snd {q : X → ℝ → Y × Z} (h : Flick W q) : Flick W (fun x t => (q x t).2) :=
  h.map continuous_snd

lemma split (h : Flick W f) {g} (k : Flick W g) (a : ℝ) :
    Flick W (fun x t => if a ≤ t then f x t else g x t) where
  cad x := by simpa only [← not_le, ite_not] using (k.cad x).splice (h.cad x) a
  tight := by
    obtain ⟨K, hK, m⟩ := h.tight
    obtain ⟨L, hL, l⟩ := k.tight
    exact ⟨_, hK.union hL, fun x hx t => by
      beta_reduce
      split
      · exact .inl (m x hx t)
      · exact .inr (l x hx t)⟩
  osc ε he := by
    obtain ⟨c, hc⟩ := (h.prod k).osc ε he
    refine ⟨insert a c, fun x hx t u htu hs => ?_⟩
    obtain ⟨d, d'⟩ := max_lt_iff.mp (hc x hx t u htu (hs.mono (Finset.subset_insert ..)))
    simp only [hs a (by simp)]
    split
    · exact d
    · exact d'

lemma cut [Zero Y] (h : Flick W f) {a b : ℝ} :
    Flick W (fun x t => Mask.cut a b t (f x t)) := by
  refine (((const 0).split h b).split (const 0) a).congr ?_
  intro x t
  simp only [Mask.cut, ← not_le, ite_and, ite_not]

/-- Unit pass-through: for reusing operations when only packing. -/
def blank : TestsAt Unit := ⟨∅, fun _ _ _ => False⟩

lemma adapt {f : ℝ → Y} (h : IsCad f) : Flick blank (fun _ => f) :=
  exactOn (fun _ => h) ⟨_, isCompact_empty, fun _ hx => hx.elim⟩ ∅ (fun _ hx => hx.elim)

end

section

variable {Y : Type} [NormedAddCommGroup Y] {f g : X → ℝ → Y} {r s : X → ℝ → ℝ}

lemma add (h : Flick W f) (k : Flick W g) : Flick W (fun x t => f x t + g x t) :=
  (h.prod k).map continuous_add

lemma sub (h : Flick W f) (k : Flick W g) : Flick W (fun x t => f x t - g x t) :=
  (h.prod k).map continuous_sub

lemma smul [NormedSpace ℝ Y] (h : Flick W r) (k : Flick W f) :
    Flick W (fun x t => r x t • f x t) :=
  (h.prod k).map (continuous_fst.smul continuous_snd)

lemma mul (h : Flick W r) (k : Flick W s) : Flick W (fun x t => r x t * s x t) :=
  h.smul k

end

set_option synthInstance.maxSize 2000 in -- large BundleAt
lemma bundle {Y : Type} [PseudoMetricSpace Y] [Zero Y]
    {g : X → ℝ → GearAt ℝ Y} (h : Flick W g) :
    Flick W (fun x t => Mask.bundle t (g x t)) := by
  have k := h.fst.fst.fst
  have kd := k.prod h.fst.fst.snd.fst
  have pre := h.fst.snd.snd.fst.snd.fst
  have charts := h.snd.snd
  refine h.prod ((k.cut.prod k.cut).prod ?_)
  exact (kd.cut.prod (charts.fst.cut.prod pre)).prod (kd.prod charts.snd).cut

end Flick
end StableCascade.FrameRegistration.Raw

/-! ## Unposed -/

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField Mask Set
open scoped FastCol FastNormed FastRealJet

set_option synthInstance.maxSize 2000 -- large BundleAt

section

variable {a₀ b₀ t₀ : RepresentativeSequence ℝ} {a b t : Tm}
variable [Scale] {X : Type} {Y : ℕ → Type} [Model X Y]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [ModelNorm X Y]

/-- Splits at a hypertime compare by the **actual inequalities on
representatives**, not the order after valuation collapse. -/
lemma split_represents
    (ha : Represents a₀ a) (ht : Represents t₀ t)
    {y z : X} {y₀ z₀} (hy : a ≤ t → Represents y₀ y) (hz : ¬a ≤ t → Represents z₀ z) :
    Represents (fun i => if a₀ i ≤ t₀ i then y₀ i else z₀ i) (if a ≤ t then y else z) := by
  obtain rfl : Hyper.mk a₀ = a := ha
  obtain rfl : Hyper.mk t₀ = t := ht
  by_cases h : Hyper.mk a₀ ≤ Hyper.mk t₀
  · rw [ite_eq_left h]
    exact (hy h).congr ((show Ev i, a₀ i ≤ t₀ i from h).mono fun _ e => (ite_eq_left e).symm)
  · rw [ite_eq_right h]
    have : Ev i, ¬a₀ i ≤ t₀ i := by transfer i [h]; exact h
    exact (hz h).congr (this.mono fun _ e => (ite_eq_right e).symm)

variable {y : X} {y₀ : ∀ i, Y i}

lemma represents_on (ht : Represents t₀ t) (ha : Represents a₀ a) (hb : Represents b₀ b)
    (hy : t ∈ Ico a b → Represents y₀ y) :
    Represents (fun i => cut (a₀ i) (b₀ i) (t₀ i) (y₀ i)) (cut a b t y) := by
  simp only [cut, ite_and, ← not_le, ite_not]
  exact split_represents ha ht (fun h => split_represents hb ht (fun _ => Represents.zero)
    (fun h' => hy ⟨h, lt_of_not_ge h'⟩)) (fun _ => Represents.zero)

lemma represents_cut (ht : Represents t₀ t) (ha : Represents a₀ a)
    (hb : Represents b₀ b) (hy : Represents y₀ y) :
    Represents (fun i => cut (a₀ i) (b₀ i) (t₀ i) (y₀ i)) (cut a b t y) :=
  represents_on ht ha hb (fun _ => hy)

end

open OfScientific in
lemma mark {m e : ℕ} {s : Bool} :
    Represents (fun _ => (ofScientific m s e : ℝ)) (ofScientific m s e : Tm) :=
  Hyper.std_ofScientific ..

lemma dawn_mark : Represents (fun _ => (0 : ℝ)) (0 : Tm) := rfl
lemma issue_mark : Represents (fun _ => (1 : ℝ)) (1 : Tm) := rfl

variable [Scale] [Params]

lemma represents_bundle {t₀ : RepresentativeSequence ℝ} {t : Tm} (ht : Represents t₀ t)
    {g : GearAt 𝓡 FieldsAt} {g₀} (h : Represents g₀ g) :
    Represents (fun i => bundle (t₀ i) (g₀ i)) (bundle t g) := by
  have k := h.fst.fst.fst
  have kd := k.prod h.fst.fst.snd.fst
  have pre := h.fst.snd.snd.fst.snd.fst
  have charts := h.snd.snd
  unfold bundle
  refine h.prod (((represents_cut ht mark mark k).prod (represents_cut ht dawn_mark mark k)).prod ?_)
  exact ((represents_cut ht mark mark kd).prod
    ((represents_cut ht mark mark charts.fst).prod pre)).prod
    (represents_cut ht mark issue_mark (kd.prod charts.snd))

omit [Params] in
lemma mark_last : Represents Age.R.last Age.last := Age.last_eq.symm

omit [Params] in
lemma mark_up {t₀ : RepresentativeSequence ℝ} {t : Tm} (ht : Represents t₀ t) :
    Represents (fun i => Age.R.up i (t₀ i)) (Age.up t) := by
  obtain rfl : Hyper.mk t₀ = t := ht
  exact (Age.up_mk _).symm

lemma mark_right : Represents Raw.wideStart Tests.right := by
  change Hyper.mk _ = _
  unfold Tests.right Tests.margin
  rw [← Hyper.std_ofScientific]
  rfl

omit [Params] in
lemma represents_age {t₀ : RepresentativeSequence ℝ}
    {t : Tm} (ht : Represents t₀ t) (h : t ∈ Age.life) :
    Represents t₀ t.col := by
  obtain rfl : Hyper.mk t₀ = t := ht
  exact Hyper.projectsTo_mk.mp (Age.slow_of_life h).moderate.represents

lemma represents_resize [HarmColShift] {k : FieldsAt} {k₀} (hk : Represents k₀ k) :
    Represents (fun i => Raw.resize i (k₀ i)) (resize k) :=
  VJet.represents_cscale ((represents_cpowN _).div (represents_cpowN _) (cpowN_pos _).ne') hk

lemma represents_boost : Represents Raw.boost Slot.boost :=
  PhysicalCascade.Home.boost

namespace Raw

section
omit [Params]

lemma cad_up {Y : Type} [TopologicalSpace Y] (i) {f : ℝ → Y} (h : IsCad f) :
    IsCad (fun t => f (Age.R.up i t)) := by
  let g : ℝ ≃o ℝ := {
    toFun := Age.R.up i
    invFun := Age.R.dn i
    left_inv := (Age.R.good i).dn_up
    right_inv := (Age.R.good i).up_dn
    map_rel_iff' := (Age.R.good i).up_strict.le_iff_le }
  exact h.orderIso g

open Filter in
omit [Scale] in
lemma Flick.cut_fixed {Y : Type} [Zero Y] [PseudoMetricSpace Y]
    {f : ℝ → Y} (h : Continuous f) {a b} :
    Flick blank (fun _ t => Mask.cut a b t (f t)) := by
  apply adapt
  unfold Mask.cut
  refine IsCad.clip (x := 0) (a := a) (b := b) (fun _ ht => ite_eq_right ht) ?_ ?_
  · intro t ht hh
    rw [ite_eq_left (mem_Ico.mp ht)]
    exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_of_superset hh fun _ ht => (ite_eq_left ht).symm)
  · intro t _ hh
    exact ⟨f t, (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_of_superset hh fun _ ht => (ite_eq_left ht).symm)⟩

end

open Flick in
lemma pack_preset (i) (H J : Jet) :
    ∃ x, ∀ t, look x t = Mask.bundle t (preset i H J t) := by
  have hc : Continuous (center i) := by unfold center; fun_prop
  have k := adapt H.isCad
  have ℓ : Flick blank (fun _ t => Mask.cut 0 (Age.R.last i) t (1 : ℝ)) := (const 1).cut
  have I := (const (0 : Triple ℝ)).prod (ℓ.prod (const (0 : Triple ℝ)))
  have h : Flick blank (fun _ t => preset i H J t) := by
    unfold preset Mask.neutral Mask.feed
    refine Flick.prod ((k.cut.prod (const _)).prod ?_) ?_
    · refine (((k.map (resize i).continuous).cut.prod k.cut).prod ?_)
      exact ((const _).cut.prod (const _)).prod
        ((cut_fixed hc).prod ((adapt (cad_up i J.isCad)).cut.prod (const _)))
    · refine Flick.prod ?_ ((I.prod (const _)).prod ((I.prod (const _)).prod I))
      exact (k.cut.prod ((const _).prod (ℓ.prod (const _)))).prod
        ((ℓ.prod (const _)).prod (cut_fixed (hc.prodMk continuous_const)))
  exact packs _ (h.bundle.cad ()) (fun _ _ => ⟨⟨rfl, rfl⟩, rfl⟩)

end Raw

namespace Rest

variable [HarmColShift]

lemma represents_nominal {H J : Fields} {H₀ J₀} (hH : Represents H₀ H) (hJ : Represents J₀ J)
    {t₀ : RepresentativeSequence ℝ} {t : Tm} (ht : Represents t₀ t) :
    Represents (fun i => Raw.preset i (H₀ i) (J₀ i) (t₀ i)) (nominal H J t) := by
  have k := Rep.atCad hH ht
  have ℓ := represents_cut ht dawn_mark mark_last (Represents.one : Represents _ (1 : 𝓡))
  have z : Represents (fun _ => (0 : Triple ℝ)) (0 : AsymptoticVector3) := Represents.zero
  have I := z.prod (ℓ.prod z)
  have center (h : t ∈ Ico 1 Age.last) :
      Represents (fun i => Raw.center i (t₀ i)) (Slot.center t.col) :=
    (Represents.one.sub (represents_age ht ⟨zero_le_one.trans h.1, h.2⟩)).smul represents_boost
  unfold Raw.preset nominal Mask.neutral Mask.feed
  refine Represents.prod (((represents_cut ht dawn_mark mark_last k).prod
    (Represents.zero.prod Represents.zero)).prod ?_) ?_
  · refine ((represents_cut ht mark mark_last (represents_resize k)).prod
      (represents_cut ht mark_right mark_last k)).prod ?_
    exact ((represents_cut ht issue_mark mark_last Represents.zero).prod
      (Represents.one.prod Represents.one)).prod
      ((represents_on ht issue_mark mark_last center).prod
        ((represents_cut ht issue_mark mark_last (Rep.atCad hJ (mark_up ht))).prod Represents.one))
  · refine Represents.prod ?_ ((I.prod Represents.zero).prod ((I.prod Represents.zero).prod I))
    exact ((represents_cut ht mark mark_last k).prod (z.prod (ℓ.prod (z.prod z)))).prod
      ((ℓ.prod (z.prod z)).prod (represents_on ht issue_mark mark_last
        (fun h => (center h).prod represents_boost.neg)))

lemma pack {H J : Fields} {H₀ J₀} (hH : Represents H₀ H) (hJ : Represents J₀ J)
    {x} (hx : ∀ i t, Raw.look (x i) t =
        bundle t (Raw.preset i (H₀ i) (J₀ i) t)) :
    Represents x (rest H J) ∧ ∀ t, look (rest H J) t = bundle t (nominal H J t) := by
  let g t := bundle t (nominal H J t)
  obtain ⟨z, rz, hz⟩ := reads.lift (x₀ := x) (g := g) (fun t => by
    simp_rw [hx]
    have ht : Represents t (Hyper.mk t) := rfl
    exact represents_bundle ht (represents_nominal hH hJ ht))
  have e : ∀ t, look (rest H J) t = g t :=
    Classical.epsilon_spec (p := fun y => ∀ t, look y t = g t) ⟨z, hz⟩
  have : rest H J = z := reads.ext fun t => (e t).trans (hz t).symm
  exact ⟨this.symm ▸ rz, e⟩

lemma see (H J : Fields) (t) : look (rest H J) t = bundle t (nominal H J t) := by
  choose x hx using fun i => Raw.pack_preset i (reprSeq H i) (reprSeq J i)
  exact (pack (represents_reprSeq _) (represents_reprSeq _) hx).2 t

lemma ni : NearlyInternal (Function.uncurry rest) := by
  choose x hx using Raw.pack_preset
  exact ⟨fun i p => x i p.1 p.2,
    fun p _ _ h => (pack (x := fun i => x i (p i).1 (p i).2) h.fst h.snd (fun i => hx i _ _)).1⟩

end Rest

/-! ### Prices -/

section
omit [Scale] [Params]

variable {c : ℝ} {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

private def Close (c : ℝ) (x y : X) : Prop := ‖x - y‖ ≤ c

private lemma Close.refl (x : X) (h : 0 ≤ c) : Close c x x := by simpa [Close]

private lemma Close.fst {x y : X × Y} (h : Close c x y) : Close c x.1 y.1 :=
  (norm_fst_le _).trans h

private lemma Close.snd {x y : X × Y} (h : Close c x y) : Close c x.2 y.2 :=
  (norm_snd_le _).trans h

private lemma Close.pair {x x' : X} {y y' : Y} (h : Close c x x') (k : Close c y y') :
    Close c (x, y) (x', y') :=
  max_le h k

private lemma Close.clip {a b t : Tm} {x y : X} (h : Close c x y) :
    Close c (cut a b t x) (cut a b t y) := by
  unfold cut
  split
  · exact h
  · exact .refl _ ((norm_nonneg _).trans h)

private lemma Close.pack {p q : GearAt X Y} {t : Tm} (h : Close c p q) :
    Close c (bundle t p) (bundle t q) := by
  unfold bundle
  have k := h.fst.fst.fst
  have kd := k.pair h.fst.fst.snd.fst
  have v := h.snd.snd
  refine h.pair ((k.clip.pair k.clip).pair ?_)
  exact (kd.clip.pair (v.fst.clip.pair h.fst.snd.snd.fst.snd.fst)).pair
    (kd.pair v.snd).clip

private lemma cut_norm {a b t : Tm} {x : X} (hc : 0 ≤ c)
    (h : t ∈ Ico a b → ‖x‖ ≤ c) : ‖cut a b t x‖ ≤ c := by
  unfold cut
  split
  · exact h ‹_›
  · simpa

lemma cut_zero {T E : Type} [LinearOrder T] [Zero E] (a b t : T) :
    cut a b t (0 : E) = 0 := by simp [cut]

lemma bundle_zero {T K J : Type} [Field T] [LinearOrder T] [Zero K] [Zero J] (t : T) :
    bundle t (0 : GearAt K J) = 0 := by
  simp only [bundle, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero, cut_zero]

lemma pack_norm {p : GearAt X Y} {t : Tm} (h : ‖p‖ ≤ c) : ‖bundle t p‖ ≤ c := by
  have hp : Close c p 0 := by simpa [Close]
  simpa only [Close, bundle_zero, sub_zero] using hp.pack (t := t)

end

namespace Rest

variable [HarmColShift] [HarmonicTransfer.FarApart]

omit [HarmColShift] in
lemma boost_cost : ‖Slot.boost‖ ≤ stepFee 300 := by
  rw [Slot.norm_boost]
  trop []

theorem law : Law where
  rep {H₀ J₀} {H J} hH hJ := by
    choose x hx using fun i => Raw.pack_preset i (H₀ i) (J₀ i)
    exact ⟨x, (pack hH hJ hx).1, hx⟩
  look := see
  ni := ni
  lip a b d e := by
    let c := max ‖a - b‖ ‖d - e‖
    have hc : 0 ≤ c := by unfold c; positivity
    refine reads.bound_of fun t => ?_
    rw [reads.sub, see, see]
    have k : Close c (a t) (b t) := by
      rw [Close, ← MCad.sub_apply]
      exact (MCad.norm_apply_le ..).trans (le_max_left ..)
    have j : Close c (d (Age.up t)) (e (Age.up t)) := by
      rw [Close, ← MCad.sub_apply]
      exact (MCad.norm_apply_le ..).trans (le_max_right ..)
    have z : Close c (resize (a t)) (resize (b t)) := by
      rw [Close, ← map_sub]
      exact (norm_resize_apply_le _).trans k
    refine Close.pack ?_
    unfold nominal neutral feed
    refine ((k.clip.pair (.refl _ hc)).pair ?_).pair ?_
    · exact (z.clip.pair k.clip).pair
        (Close.pair (.refl _ hc) (Close.pair (.refl _ hc) (j.clip.pair (.refl _ hc))))
    · exact ((k.clip.pair (.refl _ hc)).pair (.refl _ hc)).pair (.refl _ hc)

  base := by
    refine reads.bound_of fun t => ?_
    rw [see]
    have h1 : 1 ≤ stepFee 300 := by trop []
    have z : 0 ≤ stepFee 300 := by positivity
    have c : t ∈ Ico 1 Age.last → ‖Slot.center t.col‖ ≤ stepFee 300 := by
      intro ht
      have u := Age.slow_of_life (t := t) ⟨zero_le_one.trans ht.1, ht.2⟩
      rw [Slot.center, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by trop [u.norm_col])).trans boost_cost
    have l : ‖cut 0 Age.last t (1 : 𝓡)‖ ≤ stepFee 300 := cut_norm z (fun _ => by simpa using h1)
    refine pack_norm ?_
    simp only [nominal, neutral, feed, MCad.zero_apply, map_zero, cut_zero, Prod.mk_zero_zero,
      Prod.norm_def, max_le_iff, norm_zero, norm_one, z, h1, l, and_true, true_and]
    have h : ‖cut 1 Age.last t (Slot.center t.col,
      -Slot.boost)‖ ≤ stepFee 300 :=
      cut_norm z fun ht => max_le (c ht) ((norm_neg _).trans_le boost_cost)
    exact ⟨cut_norm z c, max_le_iff.mp h⟩

end Rest
end StableCascade.FrameRegistration

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField StableCascade

theorem resting [HarmColShift] :
    WStep (FarApart) (: Rest.Law) := by
  filter_upwards
  intros
  exact Rest.law

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
