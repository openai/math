module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Rise

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι}
variable {d : Station C α} {u : Config S K α} {k l : Sector ι}

/-- Given full datum at some cost, transmit also its reduction at an
apex for the mass cost minus a rise rebate. -/
lemma together {f : α → A} {g : α → B} (e : ∀ x y, f x = f y → g x = g y)
    (h : Hue a d k g)
    {c : ℝ} (i : Offer (cold d) 0 (tap a f p) c)
    {L} (lg : rangeLog g ≤ L)
    {z : ℝ} (hz : 0 ≤ z) (top : ∀ s ∈ k, p (dir s) ≤ z) :
    d.reel.price .cold (tap a f p + tap a g (z • coord none)) ≤
      c + (z * k.mass - rise k p) * L := by
  let q : Face ι := z • coord none
  have later : Offer (cold d) (0 + tap a f p) (tap a g q) ((z * k.mass - rise k p) * L) := by
    apply (offer_sharp h.faces (Finset.insert_nonempty p {0})
      (Finset.subset_insert q _) (Finset.mem_insert_self ..) ?_).weaken
    · simp only [faceTop_sup (Finset.insert_nonempty ..),
        Finset.sup'_insert (Finset.insert_nonempty ..),
        Finset.sup'_insert (Finset.singleton_nonempty _),
        Finset.sup'_singleton, zero_apply]
      rw [setIntegral_congr_fun k.compact.measurableSet
        (g := fun s => z - max (p (dir s)) 0) (fun s m => by
          rw [show q (dir s) = z by simp [q], sup_eq_left.mpr (sup_le (top s m) hz)])]
      apply (mul_le_mul_of_nonneg_left lg (setIntegral_nonneg k.compact.measurableSet
        (fun s m => sub_nonneg.mpr (max_le (top s m) hz)))).trans
      rw [integral_sub (integrable_const _)
        ((show Continuous (fun s => max (p (dir s)) 0) by fun_prop).continuousOn.integrableOn_compact
          k.compact), setIntegral_const, smul_eq_mul, mul_comm _ z]
      exact le_rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl|rfl)
      · exact (Offer.read holds_record.add_left).by_eq e
      · exact Offer.base
  have j := i.step later
  have t := j.cost good_zero
  rw [zero_add,cold_q _ j.good, cold_q _ good_zero,d.ready.roll.cold_zero,zero_add] at t
  exact t

lemma Hue.offer {f : α → A} (h : Hue a d k f) (p) {L} (lg : rangeLog f ≤ L) :
    Offer (cold d) u (tap a f p) (rise k p * L) := by
  refine (Offer.base.copy p).weaken ?_
  rw [zero_add, sub_zero]
  exact (h.solo_le_rise p).trans (mul_le_mul_of_nonneg_left lg (rise_nonneg ..))

/-- Information cheap on one side, plus a main term; transmit a
small increase in alphabet-size. -/
structure Tilt (a : Chart S ι) (d : Station C α) (k : Sector ι)
    (r : α → A) (L H : ℝ) (q : Face ι) : Prop where
  via :
    ∃ (l : Sector ι), l.carrier ⊆ side q ∧
    ∃ (U V : Type) (u : α → U) (v : α → V),
      Hue a d l u ∧ rangeLog u ≤ L ∧
      Hue a d k v ∧ rangeLog v ≤ L + 2/H^2 ∧
      ∀ x y, u x = u y → v x = v y → r x = r y

variable {r : α → A} {L H : ℝ}

def spillage (L H : ℝ) := (2 * L + 8) / H

lemma Tilt.offer (hq : Tilt a d k r L H q) (hl : 0 ≤ L) (hh : 1 ≤ H)
    {t : ℝ} (ht : 0 ≤ t) (size : t * ‖dual ι q‖ = H)
    (e : p = t • q + coord none) :
    Offer (cold d) u (tap a r p) (rise k p * L + spillage L H) := by
  obtain ⟨l,m,_,_,_,_,i,o,j,s,b⟩ := hq.via
  refine ((i.offer p o).fetch₂ (j.offer p s) b).weaken ?_
  have hpos : 0 < H := by positivity
  have vert : ‖dual ι (coord none)‖ = 1 := by simp [Scene.up]
  have big : ‖dual ι (t • q)‖ = H := by rw [map_smul,norm_smul,Real.norm_of_nonneg ht,size]
  have small : rise l p ≤ 2 / H := by
    have sub : l.carrier ⊆ side (t • q) :=
      fun _ x => mul_nonpos_of_nonneg_of_nonpos ht (m x)
    rw [le_div_iff₀ hpos,mul_comm _ H,e,← big]
    exact (rise_quadratic sub (coord none)).trans (by rw [vert]; norm_num)
  have bound : rise k p ≤ 4 * H := by
    apply (rise_le k p).trans
    rw [e,map_add]
    linarith only [norm_add_le (dual ι (t • q)) (dual ι (coord none)), vert, big, hh]
  rw [mul_add, spillage,add_left_comm]
  refine add_le_add le_rfl ((add_le_add
    (mul_le_mul_of_nonneg_right small hl)
    (mul_le_mul_of_nonneg_right bound (by positivity))).trans ?_)
  exact le_of_eq (by field_simp; ring)

lemma short {f : α → B} (e : ∀ x y, r x = r y → f x = f y)
    (h : Hue a d k f) (lg : rangeLog f ≤ L)
    (hl : 0 ≤ L) (hh : 1 ≤ H)
    (ne : q ≠ 0)
    (left : Tilt a d k r L H q) (right : Tilt a d k r L H (-q)) :
    ∃ z : ℝ, 0 ≤ z ∧
      d.reel.price .cold (send 1 r + send z f) ≤
        spillage L H + z * (k.mass * L) := by
  let t := H / ‖dual ι q‖
  have pos : 0 < ‖dual ι q‖ := norm_pos_iff.mpr (by simpa)
  have ht : 0 ≤ t := by unfold t; positivity
  have size : t * ‖dual ι q‖ = H := div_mul_cancel₀ _ pos.ne'
  let p := t • q + coord none
  let s := t • (-q) + coord none
  have high (w : Face ι) : ∀ᶠ z : ℝ in atTop, ∀ u ∈ k, w (dir u) ≤ z := by
    obtain ⟨z,m⟩ := k.compact.bddAbove_image
      (show Continuous (fun u => w (dir u)) by fun_prop).continuousOn
    exact (eventually_ge_atTop z).mono fun _ le u mu => (m ⟨u,mu,rfl⟩).trans le
  obtain ⟨z,hz,m,n⟩ := ((eventually_ge_atTop 0).and ((high p).and (high s))).exists
  refine ⟨z,hz,?_⟩
  have i := together e h (left.offer hl hh ht size rfl) lg hz m
  have j := together e h (right.offer hl hh ht (by simpa using size) rfl) lg hz n
  have v := (cold d).convex (good_record.add good_record) (good_record.add good_record)
    (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    ((mix_tap a r p s).add (.refl (tap a f (z • coord none))))
  rw [cold_q _ (good_record.add good_record),cold_q _ (good_record.add good_record),
    cold_q _ (good_record.add good_record),
    show (1 - (1/2:ℝ)) • p + (1/2:ℝ) • s = (1:ℝ) • coord none by dsimp [p,s]; module] at v
  rw [← show tap (K := K) a r ((1:ℝ) • coord none) = send 1 r by rw [tap,here_vertical],
    ← show tap (K := K) a f (z • coord none) = send z f by rw [tap,here_vertical]]
  apply v.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left i (by norm_num))
    (mul_le_mul_of_nonneg_left j (by norm_num))).trans (le_of_eq (by ring))

end OAI.NumberTheory.EllipticRank.ANG
