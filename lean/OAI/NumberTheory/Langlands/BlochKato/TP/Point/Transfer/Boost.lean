module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay

/-!
# Transfer of vanishing properties to a fleet
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}


namespace Point.Transfer

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

lemma fleet_pos (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Pos) : (T.fleet F).Pos := by
  intro j hj x
  apply T.lanes_ext
  let X n i := (F n i).A
  change ∀ᶠ ω in T.env, ∀ i, T.rep ((T.dc X).p j x) ω i = T.rep (0 : T.dc X) ω i
  filter_upwards [T.eventually h, T.rep_dc_p X j x,
    T.lanes_zero (fun n i => X n i)] with ω h p z i
  rw [p,z]
  exact h i j hj _

variable {P : Packets K} {b : ℕ → ℝ}

lemma fleet_aligned (ok : (P.hbed I b).OK)
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Aligned (P.bed b)) :
    (T.fleet F).Aligned (P.hbed I b) where
  ok := ok
  pos := T.fleet_pos F (h.mono fun _ h i => (h i).pos)
  covered := T.fleet_covered F (h.mono fun _ h i => (h i).covered)
  lower {d} J hc k hk := by
    apply (T.wChart F (draw d)).van
    filter_upwards [h, (draw d).cold hc] with n h hc i
    exact (h i).lower J (hc i) _ hk
  upper {d} J hc k hk := by
    apply (T.wChart F (draw d)).van
    filter_upwards [h, (draw d).hot hc] with n h hc i
    exact (h i).upper J (hc i) _ hk

lemma fleet_boost
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Boost (P.bed b) (shortRoad K)) :
    (T.fleet F).Boost (P.hbed I b) (hRoad I K) where
  lower {l} hl {d} J hJ hc k hk := by
    apply (T.slotChart F hl.cart (draw d)).van
    filter_upwards [h, hl.drop, (draw d).cold hc] with n h hl hc i
    exact (h i).lower (hl i) J (by rwa [Route.used_drop]) (hc i) _ hk
  upper {l} hl {d} J hJ hc k hk := by
    apply (T.slotChart F hl.cart (draw d)).van
    filter_upwards [h, hl.drop, (draw d).hot hc] with n h hl hc i
    apply (h i).upper (hl i) J (by rwa [Route.used_drop, Route.pay_drop]) _ k hk
    rw [Route.pay_drop]
    exact hc i

end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
