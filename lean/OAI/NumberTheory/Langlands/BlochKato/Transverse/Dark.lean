module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Design
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RollTrail
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Telescope
public import OAI.NumberTheory.Langlands.BlochKato.Section.RailSymm

/-!
# Dark coefficient

A regular prefix against free triangles. Its dark coefficient
is the negative second coefficient of its loss. To bound it,
run the row telescope on the complementary cell, with intrinsic
free triangles passed to the cell. Even a single crude stripe
suffices.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {s : ℝ} {L : PointLift (legMeasure G p)}
  {x y : F.Generic}

namespace Dawn

variable (k : Dawn R p s L)
include k

lemma dark_nonneg (x z) : 0 ≤ R.dark p s x z := by
  rw [k.dark]; exact le_max_right ..

lemma dark_invariant {σ} (hσ : R.symm σ) (x) :
    R.dark p s (σ.generic x) = R.dark p s x := by
  funext z
  have e (t) := (k.jet.inv_j k.good z).aut hσ (F.free.tip x) (F.rail p s 0 t)
  simp [tip] at e
  simp [k.dark,Design.dark,tip,e]

lemma dark_of_trail {z d} (hd : 0 ≤ d)
    (h : Trail s (fun t => R.j p z (F.free.tip x) (F.rail p s 0 t)) (rk x) (-d)) :
    R.dark p s x z = d := by
  rw [k.dark,Design.dark,h.second_eq,neg_neg,max_eq_left hd]

variable [F.Sound] [BasicAPI]

lemma dark_bot : R.dark p s ⊥ = 0 := by
  funext z; exact k.dark_of_trail le_rfl (by simpa using Trail.zero)

variable [AxisAPI] [RRAPI]

lemma dark_top : R.dark p s ⊤ = 0 := by
  funext z
  exact k.dark_of_trail le_rfl (by simpa [F.basic.rk_top] using (k.film z).rail k.pos 0)

lemma dark_trail (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (F.free.tip x) (F.rail p s 0 t)) (rk x) (-R.dark p s x z) ∧
      R.dark p s x z ≤ (ding (R.j p z) F.free x ⊤).toReal + (rk (⊤ : F.Generic)-rk x)*s/2 := by
  have h := hx.cell F.rr.regular_top le_top
  filter_upwards [k.jet.ding_local k.good k.free h] with z finite
  let Y := F.rail p s 0
  let K := F.free.sect ⊥ ⊤ ⊔ F.rep x
  have f := k.jet.film k.good z k.free h
  have track := (F.track_rail p s 0).toRolls
  have hz : fragment F.free x ⊤ (Y 0) = K := by unfold K; rw [sect_tip]; simp [fragment,Y,rail]
  obtain ⟨hi,b,major⟩ := f.telescope k.pos (fragment_rolls F.free x ⊤ track)
    ((R.j p z).zero hz.ge) finite (a := 0) le_rfl zero_lt_one
  have low := (k.film z).rail k.pos 0
  rw [neg_zero] at low
  have le : ∀ᶠ t in atTop, R.j p z F.free.val (Y t) ≤ R.j p z (F.free.tip x) (Y t) + hi t := by
    filter_upwards [major] with t ht
    rw [← tip_top,add_comm]
    exact le_add_self.trans ((fragment_split F.free _ h.le _).trans_le (add_le_add ht le_rfl))
  have tip := k.jet.film_tip k.good z k.free hx
  obtain ⟨u,hu,bound,trail⟩ := tip.rolls k.pos track (fun t => by
    rw [rail,sub_zero]; exact F.triangle_mono p s t (tip_le ..))
    (low.cast (by rw [add_sub_cancel, F.basic.rk_top]) rfl) b le
  rw [k.dark_of_trail hu trail]
  simp only [zero_add, div_one,mul_one,sub_zero] at bound
  exact ⟨trail,bound.trans (add_le_add (ENNReal.toReal_mono finite (Film.stripe_le le_rfl)) le_rfl)⟩

lemma dark_integrable (hx : F.Regular x) : Integrable (R.dark p s x) (legMeasure G p) := by
  have ht := k.dark_trail hx
  have meas := k.readable (ht.mono fun _ h => h.1)
  refine ((k.jet.ding_integrable k.good k.free (hx.cell F.rr.regular_top le_top)).add
    (integrable_const ((rk (⊤ : F.Generic)-rk x)*s/2))).mono' meas.aestronglyMeasurable ?_
  exact ht.mono fun z h => (Real.norm_of_nonneg (k.dark_nonneg x z)).trans_le h.2

lemma rail_trail (hx : F.Regular x) (a) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (F.free.tip x) (F.rail p s a t))
        (rk x) (-R.dark p s x z - rk x * a) :=
  (k.dark_trail hx).mono fun _ h => by
    simpa [rail, sub_eq_add_neg] using h.1.shift (-a)

end Dawn
end OAI.NumberTheory.Langlands.BlochKato.Transverse
