module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl

/-! Interface to more general unary components. Used for axiomatic
arguments that also apply to refinements of the pole space, with an embedding
of ordinary poles. We construct standard atlases and fresh increments also for
controlled families. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Pole

/-- An anchor with times bounded below. -/
def After (p : Pole) (t : ℝ) : Prop :=
  p.IsAnchor ∧ ∀ z, p (.inr z) ≠ 0 → t ≤ z.t

lemma After.mono {p : Pole} {s t} (h : p.After t) (h' : s ≤ t) : p.After s :=
  ⟨h.1, fun z hz => h'.trans (h.2 z hz)⟩

lemma After.smul {p : Pole} {t} (h : p.After t) (a : ℝ) : (a • p).After t :=
  ⟨h.1.smul a, fun z hz => h.2 z (right_ne_zero_of_mul hz)⟩

lemma after_band (a b) : (band a b).After a := by
  refine ⟨isAnchor_band _ _, fun z hz => ?_⟩
  rw [band_inr] at hz
  split at hz
  · rename_i h; exact h.1
  · contradiction

def bandRay (t : ℝ) : ℝ →+o Pole where
  toFun x := x • band t (t+1)
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _
  monotone' := fun _ _ h => smul_le_smul_of_nonneg_right h (band_nonneg _ _)

lemma bandRay_apply (t x) : bandRay t x = x • band t (t+1) := rfl

@[simp] lemma width_bandRay (t x) : (bandRay t x).width = x := by
  simp [bandRay_apply]

lemma after_bandRay (t x) : (bandRay t x).After t := (after_band ..).smul x

lemma apart_bandRay {s t} (h : s+1 ≤ t) (x y) : apart (bandRay s x) (bandRay t y) := by
  rintro (a|z)
  · simp [bandRay_apply]
  · by_cases hz : z.t ∈ Set.Ico s (s+1)
    · right
      have hn : z.t ∉ Set.Ico t (t+1) := fun hz' => hz.2.not_ge (h.trans hz'.1)
      simp [bandRay_apply, band_inr, hn]
    · left; simp [bandRay_apply, band_inr, hz]

end Pole

variable {I : Type} {u : I → ℝ}

lemma Controlled.pole_bandRay {t x} (ht : ExpLin u t) (hx : ExpLin u x) :
    Controlled u (fun i => Pole.bandRay (t i) (x i)) :=
  (pole_band ht (ht.add (ExpLin.const _ 1))).pole_smul hx


variable (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
  [Apart P] [Controls P] [HasOrdinary P]

class RefinesPole : Prop where
  mass_ordinary (p) : mass (ordinary P p) = p.width
  inf (p q) : ordinary P (p ⊓ q) = ordinary P p ⊓ ordinary P q
  apart_ordinary {p q} : apart p q → apart (ordinary P p) (ordinary P q)
  controlled {I : Type} {u : I → ℝ} {p} :
    Controlled u p → Controlled u (fun i => ordinary P (p i))
  envelope {I : Type} {u : I → ℝ} (p : Ctrl u P) :
    ∃ b : Ctrl u Pole, 0 ≤ b ∧ (∀ i, |p i| ≤ ordinary P (b i)) ∧
      ∀ i a, apart (b i) a → apart (p i) (ordinary P a)

instance : RefinesPole Pole where
  mass_ordinary _ := rfl
  inf _ _ := rfl
  apart_ordinary := id
  controlled := id
  envelope p :=
    ⟨|p|, abs_nonneg _, fun _ => le_rfl, fun _ _ h x => (h x).imp_left abs_eq_zero.mp⟩

variable [RefinesPole P]

attribute [simp] RefinesPole.mass_ordinary RefinesPole.inf

namespace RefinesPole

variable {P}

lemma envelope_const (p : P) :
    ∃ b : Pole, 0 ≤ b ∧ |p| ≤ ordinary P b ∧
      ∀ a, apart b a → apart p (ordinary P a) := by
  obtain ⟨b,hb,hp,h⟩ := envelope (Ctrl.const (fun _ : Unit => 0) p)
  exact ⟨_, hb (), hp (), h ()⟩

/-- Uniform radius beyond which ordinary increments are fresh. -/
lemma fresh_outside (p : Ctrl u P) :
    ∃ B : Ctrl u ℝ, ∀ i (a : Pole), (∀ x, a x ≠ 0 → B i ≤ Label.size x) →
      apart (p i) (ordinary P a) := by
  obtain ⟨b,-,-,h⟩ := envelope p
  obtain ⟨_,hB,hb⟩ := b.controlled.pole_bound
  refine ⟨⟨_, hB.add (ExpLin.const _ 1)⟩, fun i a ha => h i a fun x => ?_⟩
  exact or_iff_not_imp_right.mpr fun hx => by_contra fun hn =>
    (lt_add_one _).not_ge ((ha x hx).trans ((hb i).size hn))

lemma after (p : Ctrl u P) :
    ∃ t : Ctrl u ℝ, ∀ i (a : Pole), a.After (t i) → apart (p i) (ordinary P a) := by
  obtain ⟨t,h⟩ := fresh_outside p
  refine ⟨t,fun i a ha => h i a ?_⟩
  rintro (x|z) hx
  · exact (hx (ha.1 x)).elim
  · exact (ha.2 z hx).trans (le_abs_self z.t)

lemma eventually_apart (p : P) :
    ∀ᶠ v : Place ℚ in Filter.cofinite, ∀ t : ℝ, apart p (ordinary P (t • Pole.atBase v)) := by
  obtain ⟨b,-,-,h⟩ := envelope_const p
  filter_upwards [b.finite_baseSupport.compl_mem_cofinite] with v hv t
  apply h
  rintro (x|z)
  · refine or_iff_not_imp_left.mpr fun hx => ?_
    have hn : x.base ≠ v := by
      rintro rfl
      exact hv (Pole.mem_baseSupport hx)
    simp [Pole.atBase_inl, hn]
  · simp

end RefinesPole

@[simp] lemma ordinary_le_ordinary (p q : Pole) :
    ordinary P p ≤ ordinary P q ↔ p ≤ q := by
  refine ⟨fun h => ?_, fun h => (ordinary P).monotone' h⟩
  have h' : ordinary P (p ⊓ q) = ordinary P p := by rw [RefinesPole.inf, inf_eq_left.mpr h]
  have he := congrArg mass h'
  simp only [RefinesPole.mass_ordinary] at he
  exact inf_eq_left.mp (Pole.eq_of_le_of_width_ge inf_le_left he.ge)

lemma ordinary_injective : Function.Injective (ordinary P) :=
  fun p q h => le_antisymm ((ordinary_le_ordinary P p q).mp h.le)
    ((ordinary_le_ordinary P q p).mp h.ge)

def ordinaryCtrl : Ctrl u Pole →+o Ctrl u P where
  toFun p := ⟨_, RefinesPole.controlled p.controlled⟩
  map_zero' := Ctrl.ext (funext fun _ => map_zero (ordinary P))
  map_add' _ _ := Ctrl.ext (funext fun _ => map_add (ordinary P) _ _)
  monotone' := fun _ _ h i => (ordinary P).monotone' (h i)

@[simp] lemma ordinaryCtrl_apply (p : Ctrl u Pole) (i) :
    ordinaryCtrl P p i = ordinary P (p i) := rfl

/-- Standard atlas: the two consecutive unit time bands. -/
def ordinaryAtlas : Atlas P where
  ray b := (ordinary P).comp (Pole.bandRay (if b then 1 else 0))
  mass_ray _ _ := by
    change mass (ordinary P (Pole.bandRay _ _)) = _
    simp
  apart_ray {x y} _ _ := RefinesPole.apart_ordinary <|
    Pole.apart_bandRay (s := 0) (t := 1) (by simp) x y

lemma ray_ordinaryAtlas (b x) :
    (ordinaryAtlas P).ray b x = ordinary P (Pole.bandRay (if b then 1 else 0) x) := rfl

lemma controlled_ordinaryAtlas (b) {x} (hx : ExpLin u x) :
    Controlled u (fun i => (ordinaryAtlas P).ray b (x i)) :=
  RefinesPole.controlled (Controlled.pole_bandRay (ExpLin.const _ _) hx)

lemma RefinesPole.after_const (p : P) :
    ∃ t, ∀ a : Pole, a.After t → apart p (ordinary P a) := by
  obtain ⟨t,h⟩ := RefinesPole.after (Ctrl.const (fun _ : Unit => 0) p)
  exact ⟨_, h ()⟩

instance (priority := low) : PoleSite P where
  atlas_exists := ⟨ordinaryAtlas P⟩
  fresh {p w} _ hw := by
    obtain ⟨t,h⟩ := RefinesPole.after_const P p
    exact ⟨ordinary P (Pole.bandRay t w), map_nonneg _ (map_nonneg _ hw),
      h _ (Pole.after_bandRay ..), by simp⟩

variable [ControlsMass P]

private def familyAtlas : Atlas (Ctrl u P) where
  ray b := {
    toFun := fun x => ⟨_, controlled_ordinaryAtlas P b x.expLin⟩
    map_zero' := Ctrl.ext (funext fun _ => map_zero ((ordinaryAtlas P).ray b))
    map_add' := fun _ _ => Ctrl.ext (funext fun _ => map_add ((ordinaryAtlas P).ray b) _ _)
    monotone' := fun _ _ h i => ((ordinaryAtlas P).ray b).monotone' (h i) }
  mass_ray b _ := Ctrl.ext (funext fun _ => (ordinaryAtlas P).mass_ray b _)
  apart_ray hx hy i := (ordinaryAtlas P).apart_ray (hx i) (hy i)

instance (priority := low) : PoleSite (Ctrl u P) where
  atlas_exists := ⟨familyAtlas P⟩
  fresh {p w} _ hw := by
    obtain ⟨t,h⟩ := RefinesPole.after p
    let q : Ctrl u Pole := ⟨_, Controlled.pole_bandRay t.expLin w.expLin⟩
    have hq : 0 ≤ q := fun i => map_nonneg (Pole.bandRay (t i)) (hw i)
    exact ⟨ordinaryCtrl P q, map_nonneg _ hq,
      fun i => h i (q i) (Pole.after_bandRay ..), by ext; simp [q]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
