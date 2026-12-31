module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Properties and existence of sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F} {I J : Type}

namespace Spark

open Filter Topology

variable (b : Spark g) (u : UFrame I) (v : UFrame J)

@[simp] lemma hub_fst : b.hub.1 = b.slot := rfl
@[simp] lemma hub_mem : b.hub ∈ b.face := b.star.hub_mem_face _
lemma nonempty : b.face.Nonempty := ⟨_, b.hub_mem⟩
lemma slots : b.face.slots = {b.slot} := b.star.slots_face _

@[simp] lemma colors_hub : b.colors b.hub = b.center := b.star.nameColor_hub _
@[simp] lemma colors_name (k) :
    b.colors (b.slot, b.star.name k) = b.star.color b.center k := b.star.nameColor_name ..

@[simp] lemma ramp_shape : (b.ramp I).shape = b.face := rfl
@[simp] lemma ramp_colors (i : I) : (b.ramp I).colors i = b.colors := rfl

@[simp] lemma palette_reindex (f : J → I) : (b.palette u).reindex v f = b.palette v := rfl

@[simp] lemma atTurn_slot (r) : (b.atTurn r).slot = b.slot := rfl
@[simp] lemma atTurn_face (r) : (b.atTurn r).face = b.face := rfl
@[simp] lemma atTurn_star (r) : (b.atTurn r).star = b.star := rfl
@[simp] lemma atTurn_hub (r) : (b.atTurn r).hub = b.hub := rfl

@[simp] lemma atTurn_center (r) :
    (b.atTurn r).center = g.clock.shift r b.center := rfl

@[simp] lemma atTurn_colors (r a) :
    (b.atTurn r).colors a = g.clock.shift r (b.colors a) := b.star.nameColor_shift ..

@[simp] lemma atTurn_zero : b.atTurn 0 = b :=
  Spark.ext rfl (g.clock.shift_zero _) rfl

lemma atTurn_atTurn (r s) : (b.atTurn r).atTurn s = b.atTurn (r + s) :=
  Spark.ext rfl (g.clock.shift_shift ..) rfl

@[simp] lemma spin_shape (r) : (b.spin u r).shape = b.face := rfl
lemma spin_colors (r i) : (b.spin u r).colors i = (b.atTurn (r i)).colors := rfl
lemma spin_const (r) : b.spin u (fun _ => r) = (b.atTurn r).palette u := rfl

lemma spin_eq_shift (r) : b.spin u r = (b.palette u).shift r :=
  congrArg (fun x : Ramp _ _ => x.palette u) (b.star.ramp_shift b.slot (fun _ => b.center) r).symm

@[simp] lemma spin_zero : b.spin u 0 = b.palette u := by
  rw [show (0 : I → g.d.Leg → ℝ) = fun _ => 0 from rfl, spin_const, atTurn_zero]

@[simp] lemma spin_reindex (r) (f : J → I) :
    (b.spin u r).reindex v f = b.spin v (r ∘ f) := rfl

lemma spin_shift (r s) : (b.spin u r).shift s = b.spin u (r + s) := by
  refine Palette.ext rfl ?_
  funext i a
  change g.clock.shift (s i) ((b.atTurn (r i)).colors a) =
    (b.atTurn (r i + s i)).colors a
  rw [← atTurn_atTurn, (b.atTurn _).atTurn_colors]

variable {P Q : g.clock.Color → Prop} {R : (I → g.clock.Color) → Prop}

lemma all_iff : b.All P ↔ ∀ k, P (b.star.color b.center k) := by
  constructor
  · intro h k
    rw [← b.colors_name k]
    exact h _
  · intro h a
    exact h _

lemma all_of_face (h : ∀ a ∈ b.face, P (b.colors a)) : b.All P := by
  refine b.all_iff.mpr ?_
  intro k
  rw [← b.colors_name]
  exact h _ (b.star.name_mem_face ..)

/-- Filter distributes over the (finite) palette. -/
lemma eventually_all {α : Type*} {l : Filter α} {P : α → g.clock.Color → Prop}
    (h : b.All fun t => ∀ᶠ i in l, P i t) : ∀ᶠ i in l, b.All (P i) := by
  simp only [all_iff] at *
  exact Filter.eventually_all.mpr h

lemma atTurn_all (r) : (b.atTurn r).All P ↔ b.All (fun t => P (g.clock.shift r t)) := by
  simp only [All, atTurn_colors]

lemma stars : (b.palette u).Stars b.slot := b.star.ramp_stars ..

lemma spin_stars (r) : (b.spin u r).Stars b.slot := b.star.ramp_stars ..

lemma pal (h : b.All fun t => R (fun _ => t)) : (b.palette u).Pal b.slot R :=
  ⟨b.slots, b.stars u, fun a _ => h a⟩

lemma spin_pal {r} (h : b.All fun t => R (fun i => g.clock.shift (r i) t)) :
    (b.spin u r).Pal b.slot R := by
  rw [spin_eq_shift]
  exact ⟨b.slots, (b.stars u).shift r, fun a _ => h a⟩

variable {b}

lemma All.center (h : b.All P) : P b.center := b.colors_hub ▸ h _

lemma All.mono (h : b.All P) (k : ∀ ⦃t⦄, P t → Q t) : b.All Q :=
  fun _ => k (h _)

lemma All.and (h : b.All P) (k : b.All Q) : b.All (fun t => P t ∧ Q t) :=
  fun _ => ⟨h _, k _⟩

lemma Short.center (h : b.Short) : g.d.Short g.clock b.center := h.short.center

lemma rat (h : g.clock.RatLen b.center) : b.All g.clock.RatLen :=
  b.all_iff.mpr (b.star.rat_color h)

/-- Stars fit near any given color, with fresh names. -/
lemma exists_near (slot : ℕ) (avoid : Face) (t : g.clock.Color)
    (hp : ∀ᶠ t in 𝓝 t, P t) :
    ∃ s : g.clock.Star, Disjoint (s.face slot) avoid ∧ (mk slot t s).All P := by
  have h := ClockData.Star.eventually_color isCompact_singleton (P := fun _ t => P t)
    (K := {t}) (by rintro _ rfl; exact (continuous_snd.tendsto _).eventually hp)
  obtain ⟨δ, hd, hd'⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨s, hs, hn⟩ := ClockData.Star.exists_fresh (c := g.clock)
    (avoid.image Prod.snd) (show 0 < δ from hd')
  refine ⟨s, Finset.disjoint_left.mpr ?_, (all_iff _).mpr (hd s hs t rfl)⟩
  intro a ha ha'
  exact Finset.disjoint_left.mp hn (s.mem_face.mp ha).2 (Finset.mem_image_of_mem _ ha')

lemma exists_short (g : Config F) (slot : ℕ) :
    ∃ s : g.clock.Star, (mk slot g.base s).Short := by
  obtain ⟨s, _, hs⟩ := exists_near slot ∅ g.base g.short.eventually
  exact ⟨s, hs, rat g.ratLen⟩

/-- Copy a spark, with any fresh names. -/
lemma exists_copy (b : Spark g) (avoid : Face) :
    ∃ c : Spark g, c.slot = b.slot ∧ Disjoint c.face avoid ∧
      (∀ P, c.All P ↔ b.All P) := by
  obtain ⟨name, hn⟩ := ClockData.Star.exists_name (c := g.clock) (avoid.image Prod.snd)
  let c : Spark g := { b with star.name := name }
  refine ⟨c, rfl, Finset.disjoint_left.mpr ?_, fun P => ?_⟩
  · intro a ha ha'
    obtain ⟨k, hk⟩ := c.star.mem_names.mp (c.star.mem_face.mp ha).2
    exact hn k (hk.symm ▸ Finset.mem_image_of_mem Prod.snd ha')
  · have he : c.star.color c.center = b.star.color b.center := by
      funext k
      cases k <;> rfl
    rw [all_iff, all_iff, he]

end Spark

end OAI.NumberTheory.Langlands.ArithmeticShtukas
