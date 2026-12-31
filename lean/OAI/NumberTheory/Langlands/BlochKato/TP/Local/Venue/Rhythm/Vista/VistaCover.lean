module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Arcade.Resolve

/-!
# Long windows are covers of boxes
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm.Vista

variable {g : V.Rhythm} (v : g.Vista)

private lemma pathPair {i j k : V.Box} {a : i.obj →+ j.obj} {b : j.obj →+ k.obj}
    (ha : V.Straight a) (hb : V.Straight b) :
    g.hall.Path (i := i) (j := k) (b.comp a) :=
  @R.Arcade.Path.comp g.hall i j k a b (.step (Edge.step hb)) (.step (Edge.step ha))

theorem cover (j : V.Box) {t} (ht : 0 ≤ t) (k : v.To j t) :
    g.hall.Cover (i := v.win j.n j.d ht) (j := j) k.map.f.toAddMonoidHom where
  edge := Edge.step (v.to_straight j ht k)
  surj := k.same_surj
  kernel S hs := by
    refine k.ker_induction (fun x => x ∈ S) ?_ S.zero_mem (fun _ _ => S.add_mem)
    intro c hc nn
    exact hs (v.win j.n (j.d-c) ht) _
      (Edge.step (.move _ _ (sub_le_self _ nn) ((W.F _).to_up _ (sub_le_self _ nn))))
      (k.ker_gen hc nn)
  lift := by
    intro i a ha
    cases ha with
    | loop hu =>
      exact ⟨_, _, _, Edge.step (v.to_straight _ ht k), k.same_surj,
        .step (Edge.loop hu _), hu.natural (v.to_straight _ ht k)⟩
    | step h =>
      obtain ⟨s, hs, hts, π⟩ := v.to_long i t
      cases h with
      | @move n _ d _ d' _ _ le u =>
        have short := (W.F n).shortenTo v.e {V.cut} d ht hts
        have path := short.trans ((W.F n).to_up _ le)
        exact ⟨_, _, _, Edge.step (v.to_straight _ hs π), π.same_surj,
          .step (Edge.step (.move _ _ le path)), path.diamond k π u⟩
      | @down n m _ d _ _ le =>
        have short := (W.F m).shortenTo v.e {V.cut} d ht hts
        have a₁ := Straight.move (v.view m d hs) (v.view m d ht) le_rfl short
        have a₂ := Straight.down (v.view n d hs) (v.view m d hs) le
        refine ⟨v.win n d hs, _, _, Edge.step (v.to_straight _ hs π), π.same_surj,
          pathPair (g:=g) a₂ a₁, fun z => ?_⟩
        exact (short.map_trans k _).trans ((W.goes le).map_to π (short.trans k) z).symm

end Rhythm.Vista
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
