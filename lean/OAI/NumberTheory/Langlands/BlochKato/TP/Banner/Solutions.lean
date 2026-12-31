module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Echoes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service

/-!
# Solutions from batched replay

The candidate columns are assumed to land in the prescribed growth class.
By the pressure test, they land in solutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale Amp Concerto
open scoped NNReal ENNReal

set_option autoImplicit false

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {L : ACloud E X} {C : Concerto E Amp.w} {H : Type} [Fintype H]

variable {act : Finset ℕ} {e : H → L.tame →ₗ[E.R] C.Score} {P : Tactus C}

private lemma Echoes.takes {t : Unit} [Epoch t] {U : Zoom E} {I : Batch}
    {F : Cascade C U I} (echo : Echoes act e F) {x : L.tame} {r : ℝ≥0}
    (hx : x.val ∈ L.ball r) (i : H) : F.Takes act 0.06 (e i x) := by
  intro m
  let a := m.act (fun _ => x)
  have hi : input L U I a.val ∈ U.ice (tray I fun _ => L) room := by
    apply U.ice_mono _ one_le_room
    apply U.ice_mul_le _ _ (qp_std r)
    · rw [mul_one]
      apply U.ice_of_floe
      change _ ∈ U.floe _ (uf.cls (fun _ => (r:ℝ)))
      rw [U.floe_cls]
      have ag : ∀ᶠ ω in U.env, ∀ j, U.rep a.val ω j = a ⟨ω,j⟩ := a.agrees
      filter_upwards [rep_row U (fun _ => L.tame.subtype) a.val, ag] with ω w h
      rw [Real.toNNReal_coe]
      intro j
      rw [w, h]
      exact L.stable r _ hx
    · ultra; simp
  obtain ⟨q,ql,qa,-⟩ := echo (fun _ => a.val) (fun _ => hi)
  have z : row U I (fun _ => e i) a.val = (m.act (fun _ => e i x)).val :=
    Track.eq_of (a.map (fun _ => e i)) _ (.of_forall fun _ => E.equivar_linearMap (e i) _ x)
  rw [← z]
  exact ⟨_, ql i, qa i⟩

/-- Raw-score growth on a given input plus aligned batch replay of the family
implies that score belongs to the actual solution space. -/
lemma SameTune.solution (ok : SameTune act e P) (service : P.Service)
    {i : H} {x : L.tame} (hx : e i x ∈ (ACloud.pi C.line).tame) :
    e i x ∈ (C.hall act (P.tests 0.06)).tame := by
  intro c hc
  have d := ENNReal.half_pos hc.ne'
  obtain ⟨r,u⟩ := x.property _ d
  obtain ⟨s,v⟩ := hx _ d
  refine ⟨s, le_trans ?_ (ENNReal.add_halves c).le⟩
  unfold ACloud.fee at u v ⊢
  refine E.payBoth u v (fun m hm h => ?_)
  rw [(service.ready ..).ball]
  refine service.oracle (by norm_num) _ h ?_
  intro t ep
  obtain ⟨U,F,g,a⟩ := ok theater
  rw [← E.equivar_linearMap (e i)]
  exact ⟨U,F,g,a.takes hm i⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
