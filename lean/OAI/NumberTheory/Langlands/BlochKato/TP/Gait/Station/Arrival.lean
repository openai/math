module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Shapes

import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Savings

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Switch
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Spans
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Stitch
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Square

/-!
# The Assay invariant
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] [DecidableEq J]
  {F : Fabric R (HD I K)}
  {p : Panel K} {d : Desk K} {M : Roll F J} {spin : F.Spin}
  {x y : ℕ} (s : Station p d M spin)

  {l : Label K} {k : ℕ → ℕ}

include s

private lemma safe (x) (dr : Drive (fun _ => l) k) :
    Purse p d.v x (d.bill I x k) ∧
    ∀ a, HB.const I a ≤ -(p.bed I).w (d.bill I x k) x := by
  refine ⟨Desk.purse_bill I s.base x dr.swift,fun a => ?_⟩
  have c : (1 : HB I) ≤ d.S.card := by
    apply (HB.draw_one.le (HB.draw_natCast _)).mpr
    filter_upwards with _ _
    exact_mod_cast (show 1 ≤ d.S.card from s.rig.pins.card_pos)
  rw [Desk.w_bill I s.base _ _ dr.swift, ite_eq_left rfl, neg_neg]
  have hh := dr.swift.one_le_pace I
  exact (dr.le_pace I a).trans <| (le_self_pow₀ hh (by decide)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hh) _) c)

variable [Fabric.ForestTheorem]

private lemma predict (ne : x ≠ y) (dr : Drive (fun _ => l) k)
    (mass : d.width y < (turn l.e).mass) {a a' b}
    (h : d.Match M x y (fun _ => l) k a b)
    (h' : d.Match M x y (fun _ => l) k a' b) : a = a' := by
  have he := h.see_eq (s.paid ne dr) h'
  rw [dr.path_const] at he
  obtain ⟨w,deep⟩ := s.safe x dr
  have v : l.Valid := dr.valid.exists.choose_spec
  have heavy : width p.b d.v y < (turn l.e).mass := by
    rw [s.base]
    exact mass
  have frozen := freeze_mass s.rig.use.loom ne heavy w
    (fun r => by rw [hdr]; exact deep r)
  exact funext fun j => slot_inj (arc_pos v.card.nonneg) _ _
    (frozen 1 (by decide)) (congrFun he j)

variable [PaletteAPI K]

theorem assay : d.Assay M where
  downgrade ne _ _ _ mk := s.downgrade ne mk
  match_of_on ne _ _ dr := s.match_of_on ne dr
  on_of_matches ne _ v := s.on_of_matches ne v
  predict_mass ne _ _ dr mass := s.predict ne dr mass
  determine_mass ne _ v mass a a' _ h h' := by
    apply s.valid.peek_ext
    intro m hm
    obtain ⟨k,dr,mk⟩ := v.exists_drive_ge hm
    have eq := s.predict ne dr mass (s.match_of_on ne dr h) (s.match_of_on ne dr h')
    rw [← s.valid.lower_peek a dr.swift hm mk,
      ← s.valid.lower_peek a' dr.swift hm mk, eq]
  read ne _ _ h h' _ _ := s.read ne h h'
  extend h ha u rel :=
    let ⟨binder⟩ := s.rig.has_binder (c:=d.v) h false
    let ⟨v,eq,_,r⟩ := binder.extend _ ha u (fun _ _ => trivial) rel
    ⟨v, fun x _ y _ => r x y, eq⟩

omit [Fabric.ForestTheorem] in
theorem shapes : d.Shapes M where
  shrink ne _ _ v v' le a b := by
    unfold Desk.On
    rw [ride_iff _ _ (s.rig.sits ne v.card),ride_iff _ _ (s.rig.sits ne v'.card)]
    exact (s.rig.reads ne a b).mono v.card v'.card le
  turn ne _ _ v v' eq a b := by
    unfold Desk.On
    rw [ride_iff _ _ (s.rig.sits ne v.card),ride_iff _ _ (s.rig.sits ne.symm v'.card)]
    constructor
    · intro h
      apply s.rig.reverse ne.symm v'.card
      rwa [← eq,turn_turn]
    · intro h
      apply s.rig.reverse ne v.card
      rwa [eq]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
