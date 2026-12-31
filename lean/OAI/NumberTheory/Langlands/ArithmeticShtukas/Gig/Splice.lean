module
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Peg ratios

A variant of the record-scale lemma for arbitrary markers for a face,
not determined by a persistent heading. The price calibration rescales
a plate measured in the gauge of one year to that of the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Filter Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}

variable {s : I → Schedule c} {t : J → Schedule c}
variable {r : V.Reindex U} {F : Face} {p : ℕ → ℝ}

lemma quotients_scale (h : Schedule.Quotients s r t F p)
    (q : Fuel) (X : J → Tray) (m : J → Marker)
    (valid : ∀ᶠ j in V.f, (m j).For F) :
    Tendsto (fun j => (q.scale (s (r j)) (X j)).unit (m j) /
      (q.scale (t j) (X j)).unit (m j)) V.f (𝓝 (∏ i ∈ F.slots, p i)) := by
  let f j i := (i,(m j).name i)
  have hi (i : ℕ) (x : i ∈ F.slots) :
      Tendsto (fun j => (s (r j)).pixel (f j i) / (t j).pixel (f j i)) V.f (𝓝 (p i)) := by
    intro z hz
    have : ∀ᶠ j in V.f, ∀ a : F, (a:Col).1 = i →
        (s (r j)).pixel a / (t j).pixel a ∈ z := by
      refine eventually_all.mpr fun a => ?_
      by_cases h' : (a:Col).1 = i
      · subst i
        exact ((h.lim a a.prop).eventually (eventually_mem_set.mpr hz)).mono fun _ k _ => k
      · exact .of_forall fun _ hai => (h' hai).elim
    rw [Filter.mem_map]
    filter_upwards [this, valid] with j hz' w
    exact hz' ⟨f j i,Marker.fits_iff.mp w.2.2 i (by rwa [w.1])⟩ rfl
  refine (tendsto_finsetProd _ hi).congr' ?_
  filter_upwards [valid] with j w
  have inj : Set.InjOn (m j).token ↑(m j).slots := fun _ _ _ _ e => congrArg Token.slot e
  rw [q.scale_unit,q.scale_unit,mul_div_mul_left _ _ ((q.proxy _).unit_pos _).ne',
    ← Finset.prod_div_distrib, Marker.word, Finset.prod_image inj, w.1]
  rfl

variable {A : S.Patch} {q : Fuel} {d : Deck U} {x : S.Records}

lemma unit_touched (a : A.Fueled U q s)
    (k : A.OK d x) :
    ∀ᶠ i in U.f, ∀ m : Marker, m.word ⊆ (x.tray i).kit.tokens →
      (x.scale i).unit m = (q.scale (s i) (x.tray i)).unit m := by
  filter_upwards [a, k.scale, k.tray] with i ha hk e m vm
  rw [← q.regulator_unit]
  rw [ha, ← e] at hk
  exact Finset.prod_congr rfl fun _ ht => hk _ (vm ht)

lemma quotients_record (h : Schedule.Quotients s r t F p)
    (a : A.Fueled U q s) (k : A.OK d x)
    (m : I → Marker)
    (valid : ∀ᶠ i in U.f, (m i).For F ∧ (m i).word ⊆ (x.tray i).kit.tokens) :
    Tendsto (fun j => (x.scale (r j)).unit (m (r j)) /
      (q.scale (t j) (x.tray (r j))).unit (m (r j))) V.f (𝓝 (∏ i ∈ F.slots, p i)) := by
  have val := r.tendsto.eventually valid
  refine (quotients_scale h q (fun j => x.tray (r j)) (fun j => m (r j))
    (val.mono fun _ w => w.1)).congr' ?_
  filter_upwards [val, r.tendsto.eventually (unit_touched a k)] with j w hi
  rw [hi _ w.2]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
