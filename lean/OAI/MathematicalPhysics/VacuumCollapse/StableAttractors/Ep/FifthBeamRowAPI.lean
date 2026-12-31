module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceBare

-- internal

/-!
# Bare launch and single-slot laws

The laws in `RowLaw` (except in-cell, see `ResponseAPI`) from
the generic mask analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
public section

open scoped Price

open Fifth
open Far (Row)
open BP Cell Scale -- internal

variable [Epoch]

omit [Epoch] in
/-- Linearity commutes with subpower sums of profiles. -/
theorem ProfileLinear.sum {d b : ℝ} {L : ℋ (Profile → Profile)}
    (h : ProfileLinear d L)
    {ι : Type} {s : ℋ (Finset ι)} (hs : K.Bd 0 (Nat.cast (R := ℝ) s.card))
    {u : ℋ (ι → Profile)} (hu : ∀ i : ℋ ι, Ev (i ∈ s) → K.Rapid d b (u i)) :
    K.Similar (L (∑ i ∈ s, u i)) (∑ i ∈ s, L (u i)) := /-impl-/ by
  intro x
  simp only [Pi.sub_apply, Finset.sum_apply]
  refine map_hsum_of_add (D := K.Rapid d b) (f := fun v => L v x)
    (fun v w hv hw => h.add hv hw x) hs.modt ?_
  intro r hr
  have hb : K.Bd 0 (r.card : ℋ ℝ) := by
    refine hs.mono_left ?_
    evt [hr]; simpa using Finset.card_le_card hr
  exact Rapid.hsum_zero hb fun i hi => hu i (by evt [hr, hi]; exact hr hi)

variable [BeamOK] {g : ℋ Gate} {r : ℋ Row} {i : ℋ Addr} {n : ℋ ℤ}

/-- Law of a bare row. -/
theorem rowLaw (hg : OnBoard g) (ep : ℋ ℤ)
    (hr : Ev (g.HasRow r)) (hn : Tone n) (e : ℝ) : RowLaw g ep r n e := /-impl-/ by
  have h := good_row hg ep hr hn
  constructor
  case small =>
    intro f hf v hv
    exact h.send_small hf .zero (by rw [p_gate]; exact hv)
  case rapid =>
    intro f hf b v hv
    refine (h.send_rapid hf .zero hv).mono le_rfl ?_
    obtain ⟨hs, _, hb⟩ := row_size hg hr
    simp only [p_gate, Mask.row, hs]
    linarith only [hb]
  case add =>
    intro f hf i hi b b' v hv y hy
    refine similar_of fun x => ?_
    simp only [row_send, Pi.add_apply, send_apply]
    have hv' : Ready (.row r n) e (min b b') v :=
      Ready.mono hv (min_le_left _ _)
    simpa only [Function.update_eq_self] using h.add_slot hf (h.cut x) .zero hi hv'
      (F := Function.update v i) (by evt []; intros; simp [Function.update_apply])
      (hv' i hi) (hy.mono le_rfl (min_le_right _ _))
  case smul =>
    intro f hf b v hv z hz
    refine similar_of fun x => ?_
    simp only [row_send, Pi.smul_apply, send_apply]
    exact h.smul hf (h.cut x) .zero hv hz (by evt []; intros; rfl)
  case flip =>
    intro f hf b v hv
    simpa only [row_send, row_flip, reflect_zero] using h.send_star hf .zero hv
  case sync =>
    intro f f' hf hf' b b' v v' hv hv' τ ht he hvv
    simpa only [row_send, shift_gate] using h.send_sync hf hf' .zero .zero hv hv'
      (by simp only [gate_out]; exact ht) he .refl hvv
  case plot =>
    intro m f hf b v hv pf pv
    exact h.send_plot hf (fun _ _ => .zero) hv pf .zero pv

/-- Law of a relay. -/
theorem relayLaw (hg : OnBoard g) (ep : ℋ ℤ)
    (hr : Ev (g.IsRelay r i)) (hn : Tone n) (e : ℝ) : RelayLaw g ep r i n e := /-impl-/ by
  have h := good_relay hg ep hr hn
  constructor
  case small =>
    intro f hf u hu v hv
    simpa only [relay_feed, relay_send] using! h.send_small hf (relay_bg hg ep hu)
      (v := fun _ => v) (by rw [p_gate]; exact .const hv)
  case rapid =>
    intro f hf u hu b v hv
    simp only [relay_send]
    refine (h.send_rapid hf (relay_bg hg ep hu) (.const hv)).mono le_rfl ?_
    simp only [Mask.relay, size_one, p_gate]
    price
  case linear =>
    intro f hf u hu
    simp only [relay_send]
    exact h.linear (i := i) (Ev.all rfl) hf (relay_bg hg ep hu)
  case flip =>
    intro f hf u hu b v hv
    simpa only [relay_flip, relay_send] using! h.send_star hf (relay_bg hg ep hu) (.const hv)
  case sync =>
    intro f f' hf hf' u u' hu hu' b b' v v' hv hv' τ ht he huu hvv
    simpa only [relay_send, shift_gate] using h.send_sync hf hf'
      (relay_bg hg ep hu) (relay_bg hg ep hu') (.const hv) (.const hv')
      (by simp only [gate_out]; exact ht) he huu (fun _ _ => hvv)
  case plot =>
    intro m f hf u hu b v hv pf pu pv
    simp only [relay_send]
    exact h.send_plot hf (fun t ht => relay_bg hg ep (hu t ht)) (fun t ht => .const (hv t ht))
      pf pu (fun _ _ => pv)

/-- Law of a pass operation through any cell. -/
theorem Cell.passLaw {c : ℋ Cell} (hc : Ev c.Ok)
    (hi : Ev (i ∈ c.inputs)) (hn : Tone n) (e : ℝ) : Cell.PassLaw c i n e := /-impl-/ by
  have h := good_one hc hi hn
  constructor
  case small =>
    intro f hf v hv
    simpa only [one_feed, pass_send] using! h.send_small hf .zero (.const hv)
  case rapid =>
    intro f hf b v hv
    simp only [pass_send]
    refine (h.send_rapid hf .zero (.const hv)).mono le_rfl ?_
    simp only [Mask.one, size_one, BP.p]
    price
  case linear =>
    intro f hf
    simp only [pass_send]
    exact h.linear (i := i) (Ev.all rfl) hf .zero
  case flip =>
    intro f hf b v hv
    simpa only [pass_send, one_flip, reflect_zero] using! h.send_star hf .zero (.const hv)
  case sync =>
    intro f f' hf hf' b b' v v' hv hv' τ ht he hvv
    simp only [pass_send]
    exact h.send_sync hf hf' .zero .zero (.const hv) (.const hv') ht he .refl (fun _ _ => hvv)
  case plot =>
    intro m f hf b v hv pf pv
    simp only [pass_send]
    exact h.send_plot hf (fun _ _ => .zero) (fun t ht => .const (hv t ht)) pf .zero (fun _ _ => pv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
