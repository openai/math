module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Buzz
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Grant.Fees
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Yardstick

/-!
# Drum: indexed spool for pressure

In this layer we work solely along home widths; estimates for
parameters allowed to vary with k are available by selection too.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

abbrev Line := ℕ → Bus

structure Drum where
  G : ℕ → Type
  [group : ∀ k, Group (G k)]
  [top : ∀ k, TopologicalSpace (G k)]
  [isTG : ∀ k, IsTopologicalGroup (G k)]
  [compact : ∀ k, CompactSpace (G k)]
  [meas : ∀ k, MeasurableSpace (G k)]
  [borel : ∀ k, BorelSpace (G k)]
  B : ∀ k, Surface (G k)
  P : ∀ k, Spool (B k)
  rules : ∀ k, (P k).Rules
  X : ℕ → Geo finiteKit
  e : ∀ k, (P k).Y.Embed (X k)
  u : ℕ → ℝ
  pos : ∀ k, 0 ≤ u k

attribute [instance] Drum.group Drum.top Drum.isTG Drum.compact Drum.meas Drum.borel

variable (d : Drum) (A : Line)

abbrev Drum.Y (k) := (d.P k).Y

/-- Bag sequence. -/
abbrev Carton := ∀ k, Bag (d.Y k) (A k)

abbrev Bands := ∀ k, Band (d.B k)

abbrev Lead (A T : Line) := ∀ k, (A k) →+ (T k)

abbrev Cells {d : Drum} (b : Bands d) (A T : Line) :=
  ∀ k, (b k).Cell → (A k) →+ (T k)

variable {d A}

/-- Affordable uniformly, allowing parameters. -/
def Funded {I : ℕ → Type} (v : Grant home) (r : ∀ k, I k → ℝ) (p : ∀ k, I k → Prop) :=
  ∃ a, v.Pays a ∧ ∀ᶠ k in home.f, ∀ i, p k i → r k i ≤ a k

namespace Funded

variable {v : Grant home} {I : ℕ → Type} {p : ∀ k, I k → Prop}
    {r : ∀ k, I k → ℝ}

lemma nonneg (h : Funded v r p) :
    ∃ a, v.Pays a ∧ (∀ k, 0 ≤ a k) ∧ ∀ᶠ k in home.f, ∀ i, p k i → r k i ≤ a k :=
  let ⟨_,hv,e⟩ := h
  ⟨_,hv.max .zero,fun _ => le_max_right ..,
    e.mono fun _ h i hi => (h i hi).trans (le_max_left ..)⟩

lemma eval (h : Funded v r p) {i : ∀ k, I k} (e : ∀ᶠ k in home.f, p k (i k)) :
    v.Pays (fun k => r k (i k)) :=
  let ⟨_,hv,b⟩ := h
  hv.pay ((b.and e).mono fun _ ⟨a,h⟩ => a _ h)

lemma of_max [∀ k, Nonempty (I k)]
    (m : ∀ᶠ k in home.f, (∃ i, p k i) → ∃ j, p k j ∧ ∀ i, p k i → r k i ≤ r k j)
    (h : ∀ i : ∀ k, I k, (∀ᶠ k in home.f, p k (i k)) → v.Pays (fun k => r k (i k))) :
    Funded v r p := by

  by_cases e : ∀ᶠ k in home.f, ∃ i, p k i
  · obtain ⟨i,b⟩ := home.U.eventually_exists.mp (e.mp m)
    exact ⟨_,h i (b.mono fun _ q => q.1),b.mono fun _ q => q.2⟩
  · exact ⟨_,.zero,(Ultrafilter.eventually_not.mpr e).mono
      fun _ q i hi => (q ⟨i,hi⟩).elim⟩

lemma of_range [∀ k, Nonempty (I k)] (m : ∀ k, (Set.range (r k)).Finite)
    (h : ∀ i : ∀ k, I k, (∀ᶠ k in home.f, p k (i k)) → v.Pays (fun k => r k (i k))) :
    Funded v r p := by
  refine of_max (.of_forall fun k hp => ?_) h
  let s := {i | p k i}
  have sn : (r k '' s).Nonempty := Set.Nonempty.image _ hp
  have f := (m k).subset (Set.image_subset_range (r k) s)
  obtain ⟨j,hj,hv⟩ := f.mem_toFinset.mp (f.toFinset.max'_mem (f.toFinset_nonempty.mpr sn))
  exact ⟨j,hj,fun i hi => (f.toFinset.le_max' _ (f.mem_toFinset.mpr ⟨i,hi,rfl⟩)).trans_eq hv.symm⟩

lemma finite [∀ k, Finite (I k)] [∀ k, Nonempty (I k)]
    (h : ∀ i : ∀ k, I k, v.Pays (fun k => r k (i k))) :
    Funded v r (fun _ _ => True) :=
  of_range (fun _ => Set.finite_range _) fun i _ => h i

lemma expect (h : Funded v r (fun _ _ => True)) (p : ∀ k, FinLaw (I k)) :
    v.Pays (fun k => (p k).expect (r k)) :=
  let ⟨_,hv,b⟩ := h
  hv.pay (b.mono fun k a => (p k).expect_le fun i _ => a i trivial)

end Funded

variable {T R : Line}
    (v : Grant home) (x : Carton d A) (y : Carton d T)

/-- Cheap generic transmission. -/
def Sings (f : Lead A T) :=
  v.Pays (fun k => (x k).give (y k) (clearFog _) (f k))

/-- Cheap aperture transmission. -/
def Sounds (b : Bands d) (f : Cells b A T) :=
  v.Pays (fun k => hiss _ _ (x k) (y k) (f k))

variable {v x y} {z : Carton d R}

lemma sings_funded {I : ℕ → Type} [∀ k, Nonempty (I k)]
    (f : ∀ k, I k → A k →+ T k) {p : ∀ k, I k → Prop}
    (h : ∀ i : ∀ k, I k, (∀ᶠ k in home.f, p k (i k)) → Sings v x y (fun k => f k (i k))) :
    Funded v (fun k i => (x k).give (y k) (clearFog _) (f k i)) p :=
  Funded.of_range (fun k =>
    have : Finite ((A k) →+ (T k)) := Finite.of_injective _ DFunLike.coe_injective
    (Set.finite_range ((x k).give (y k) (clearFog _))).subset
    (fun _ ⟨_,e⟩ => ⟨_,e⟩)) h

section
variable {f f' : Lead A T}

lemma Sings.weaken (h : Sings v x y f) {w} (l : v ≤ w) : Sings w x y f := l h

lemma Sings.congr (h : Sings v x y f) (e : ∀ᶠ k in home.f, f k = f' k) :
    Sings v x y f' :=
  Pays.congr h (e.mono fun _ a => congrArg _ a)

lemma Sings.add (h : Sings v x y f) (h' : Sings v x y f') :
    Sings v x y (fun k => f k + f' k) :=
  (Pays.add h h').pay (.of_forall fun _ => Bag.give_add ..)

lemma Sings.neg (h : Sings v x y f) :
    Sings v x y (fun k => - f k) :=
  Pays.congr h (.of_forall fun _ => (Bag.give_neg ..).symm)

lemma Sings.zero : Sings v x y (fun _ => 0) :=
  Pays.zero.congr (.of_forall fun _ => (Bag.give_zero ..).symm)

lemma Sings.chain (h : Sings v x y f) {g} (l : Sings v y z g) :
    Sings v x z (fun k => (g k).comp (f k)) :=
  ((Pays.add h l).times 2).pay (.of_forall fun _ => Bag.give_chain ..)

end

section
variable {b : Bands d} {f f' : Cells b A T}

lemma Sounds.weaken (h : Sounds v x y b f) {w} (l : v ≤ w) : Sounds w x y b f := l h

lemma Sounds.congr (h : Sounds v x y b f)
    (e : ∀ᶠ k in home.f, ∀ i ∈ (b k).p.support, f k i = f' k i) :
    Sounds v x y b f' :=
  Pays.congr h (e.mono fun _ a => loud_congr _ fun i hi => congrArg _ (a i hi))

lemma Sounds.add (h : Sounds v x y b f) (h' : Sounds v x y b f') :
    Sounds v x y b (fun k i => f k i + f' k i) :=
  (Pays.add h h').pay (.of_forall fun _ => hiss_add ..)

lemma Sounds.neg (h : Sounds v x y b f) :
    Sounds v x y b (fun k i => - f k i) :=
  Pays.congr h (.of_forall fun _ => (hiss_neg ..).symm)

lemma Sounds.zero : Sounds v x y b (fun _ _ => 0) :=
  Pays.zero.congr (.of_forall fun _ => (hiss_zero ..).symm)

lemma Sounds.chain (h : Sounds v x y b f) {g} (l : Sounds v y z b g) :
    Sounds v x z b (fun k i => (g k i).comp (f k i)) :=
  ((Pays.add h l).times 2).pay (.of_forall fun _ => hiss_chain ..)

lemma Sounds.localizes
    (h : ∀ i : ∀ k, (b k).Cell, (∀ᶠ k in home.f, i k ∈ (b k).p.support) →
      Sings v x y (fun k => f k (i k))) :
    Sounds v x y b f :=
  have : ∀ k, Nonempty (b k).Cell := fun _ => (b _).p.nonempty
  let ⟨_,a,e⟩ := sings_funded f (p := fun k j => j ∈ (b k).p.support) h
  a.pay (e.mono fun _ => hiss_bound _ _ _ _ _)

lemma Sings.sounds {f} (h : Sings v x y f) (b : Bands d) :
    Sounds v x y b (fun k _ => f k) := Sounds.localizes fun _ _ => h

lemma Sounds.sum {I : Type} [Fintype I] {f : I → Cells b A T}
    (h : ∀ j, Sounds v x y b (f j)) :
    Sounds v x y b (fun k i => ∑ j, f j k i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using Sounds.zero
  | insert j _ e ih => simpa only [Finset.sum_insert e] using (h j).add ih
end

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
