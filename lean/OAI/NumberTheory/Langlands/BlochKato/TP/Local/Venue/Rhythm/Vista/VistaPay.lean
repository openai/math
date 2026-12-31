module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista
public import OAI.NumberTheory.Langlands.BlochKato.TP.Speed

/-!
# Evaluation identities on Vista windows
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


variable {I J : Gap p}

lemma pay_to (i : V.Box) {t} (ht : 0 ≤ t) (k : v.To i t)
    (a : g.vault I J) (z) :
    k.map.f ((g.pay I J (v.win i.n i.d ht) a).f z) =
      (g.pay I J i a).f (k.map.f z) :=
  g.pay_natural (v.to_straight i ht k) a z

lemma pay_shorten (n d) {s t} (hs : 0 ≤ s) (le : s ≤ t)
    (a : g.vault I J) (z) :
    ((W.F n).shortenTo v.e {V.cut} d hs le).map.f
      ((g.pay I J (v.win n d (hs.trans le)) a).f z) =
      (g.pay I J (v.win n d hs) a).f (((W.F n).shortenTo _ _ _ hs le).map.f z) :=
  v.pay_to (v.win n d hs) _ ((W.F _).shortenTo _ _ _ hs le) _ _

lemma pay_down {m n} (le : m ≤ n) (d) {t} (ht : 0 ≤ t)
    (a : g.vault I J) (z) :
    ((W.slot (v.cuts t) d).down le).f
      ((g.pay I J (v.win n d ht) a).f z) =
      (g.pay I J (v.win m d ht) a).f (((W.slot _ _).down le).f z) :=
  g.pay_natural (Straight.down (v.view n d ht) (v.view m d ht) le) _ _

theorem pay_ext {a b : g.vault I J}
    (h : ∀ n d {t} (ht : 0 ≤ t),
      g.pay I J (v.win n d ht) a = g.pay I J (v.win n d ht) b) :
    a = b := by
  apply g.pay_ext
  intro i
  obtain ⟨t,ht,k⟩ := v.to_exists i
  ext z
  obtain ⟨z,rfl⟩ := k.same_surj z
  rw [← v.pay_to i ht k, ← v.pay_to i ht k, h]

theorem pay_image {a b : g.vault I J}
    (h : ∀ n d {t} (ht : 0 ≤ t) z, ∃ y,
      (g.pay I J (v.win n d ht) a).f y = (g.pay I J (v.win n d ht) b).f z)
    (i : V.Box) (z : i.obj) :
    ∃ y, (g.pay I J i a).f y = (g.pay I J i b).f z := by
  obtain ⟨t,ht,k⟩ := v.to_exists i
  obtain ⟨z,rfl⟩ := k.same_surj z
  obtain ⟨y,hy⟩ := h i.n i.d ht z
  exact ⟨k.map.f y, by rw [← v.pay_to i ht k, hy, v.pay_to i ht k]⟩

lemma run_win (n d) {t} (ht : 0 ≤ t) (a) :
    g.run (v.win n d ht) (v.copy a) = (v.lit n).sat {V.cut} d ht a :=
  v.run_copy _ _

end Rhythm.Vista
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
