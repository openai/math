module

import OAI.NumberTheory.Langlands.PlacesRational

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Banks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-!
Two fresh banks on TimeGroup poles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem mass_pole (p : Pole K) : mass p = Pole.width p := rfl
theorem mass_anchor (X : Anchor K) : mass (Pole.anchor X) = Anchor.width X :=
  Pole.width_anchor X

theorem anchor_nn {X : Anchor K} (h : 0 ≤ X) : 0 ≤ Pole.anchor X := ⟨le_rfl,h⟩

theorem apart_anchor {p : Pole K} {X} (h : 0 ≤ p) (d : Apart p.2 X) :
    Apart p (Pole.anchor X) :=
  Prod.ext (inf_eq_right.mpr h.1) d

theorem Apart.anchor {X Y : Anchor K} (d : Apart X Y) :
    Apart (Pole.anchor X) (Pole.anchor Y) :=
  apart_anchor (anchor_nn d.left) d

private theorem right_fresh {x : Pin} (hx : 0 ≤ x) {r : ℝ} (hr : 0 ≤ r) :
    ∃ y, Apart x y ∧ Pin.width y = r := by
  classical
  obtain ⟨v, hv⟩ := x.finite.exists
  refine ⟨r • Pin.base v, ?_, by simp⟩
  refine le_antisymm (fun z => ?_) (le_inf hx (fun z => mul_nonneg hr (Pin.base_nonneg v z)))
  by_cases h : z.rational = v
  · exact min_le_of_left_le (hv z h).le
  refine min_le_of_right_le ?_
  show _ ≤ (0 : ℝ)
  simp [h]

private theorem left_fresh {X : Anchor K} (hx : 0 ≤ X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Y, Apart X Y ∧ Anchor.width Y = r := by
  obtain ⟨C,hc⟩ := X.support_time
  let a := C + 1
  refine ⟨Anchor.bar K a (a+1) r, ?_, by simp⟩
  ext z
  rw [Voice.inf_apply, Anchor.bar_apply, Voice.zero_apply]
  split
  · next h =>
      have e : X z = 0 := by
        by_contra ne
        exact not_le_of_gt (lt_add_one C) (h.1.trans (abs_le.mp (hc z ne)).2)
      rw [e, inf_eq_left.mpr hr]
  · exact inf_eq_right.mpr (hx z)

instance : Banks (Pole K) where
  bank
    | false => (Pole.anchor.comp (LinearMap.snd ℝ _ _)).toAddMonoidHom
    | true => ((Pole.pin K).comp (LinearMap.fst ℝ _ _)).toAddMonoidHom
  monoBank
    | false => fun _ _ h => ⟨le_rfl,h.2⟩
    | true => fun _ _ h => ⟨h.1,le_rfl⟩
  bothBank
    | false, p => Prod.ext (zero_add p.1) (add_zero p.2)
    | true, p => Prod.ext (add_zero p.1) (zero_add p.2)
  sameBank s p := by cases s <;> rfl
  freshBank s p hp r hr := by
    cases s
    · obtain ⟨X,d,e⟩ := left_fresh hp.2 hr
      exact ⟨_, apart_anchor hp d, rfl, (mass_anchor X).trans e⟩
    · obtain ⟨x,d,e⟩ := right_fresh hp.1 hr
      exact ⟨Pole.pin K x, Prod.ext d (inf_eq_right.mpr hp.2), rfl, (Pole.width_pin x).trans e⟩

theorem anchor_left {X : Anchor K} (h : 0 ≤ X) : Side false (Pole.anchor X) :=
  ⟨anchor_nn h, rfl⟩

instance : Flowing (Pole K) where
  money hp := Pole.width_nonneg hp
  fresh hp _ hr := by
    obtain ⟨q,_,d,e⟩ := fresh_side true hp hr
    exact ⟨q,d,e⟩
  split {p} hp {r} hr le := by
    rcases hr.eq_or_lt with he|hr
    · exact ⟨0,le_rfl,hp,(map_zero _).trans he⟩
    have pos := hr.trans_le le
    have dr := (div_pos hr pos).le
    have dl := (div_le_one pos).mpr le
    refine ⟨(r / mass p) • p,
      ⟨fun x => mul_nonneg dr (hp.1 x), fun x => mul_nonneg dr (hp.2 x)⟩,
      ⟨fun x => mul_le_of_le_one_left (hp.1 x) dl, fun x => mul_le_of_le_one_left (hp.2 x) dl⟩, ?_⟩
    rw [mass_pole, map_smul]
    exact div_mul_cancel₀ _ pos.ne'

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
