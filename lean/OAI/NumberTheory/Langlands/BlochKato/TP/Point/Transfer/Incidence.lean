module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Chart

/-!
# Incidence between slots in a fleet

In particular gives coherence for making different choices of drawn
representatives (compare via To of the slot with itself). The rep lemmas
end in a universally quantified hypothesis needed for the row incidence to
make sense, so no dependent cast or padding is needed.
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

open DC Function

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
  (F : ∀ n, I n → Fabric (E n).R (Paint K))

variable {T F}

lemma rep_to (hc : Cart c c') (hl : Cart l l') (hd : Draw d d') (he : Draw e e')
    (u : (T.fleet F).To c d l e) (x : (T.fleet F).slot c d) :
    ∀ᶠ ω in T.env, ∀ i (v : (F (T.idx ω) i).To (c' _ i) (d' _ i) (l' _ i) (e' _ i)),
      (T.slotChart F hl he).rep (u.map.f x) ω i =
        v.map.f ((T.slotChart F hc hd).rep x ω i) := by
  obtain ⟨x, rfl⟩ := (T.fleet F).rf_surj _ _ x
  rw [Fabric.To.map_rf]
  let y := (⟨x, u.w x.property⟩ : ((T.fleet F).w e).space)
  filter_upwards [T.zoom_rf F hc hd x, T.zoom_rf F hl he y, T.rep_wChart F hd x,
    T.rep_wChart F he y] with ω a b c d i v
  rw [a, b, Fabric.To.map_rf]
  refine congrArg _ (Subtype.ext ?_)
  exact (d i).trans (c i).symm

lemma repH_to (hc : Cart c c') (hl : Cart l l') (hd : Draw d d') (he : Draw e e')
    (u : (T.fleet F).To c d l e) (j) (x : ((T.fleet F).slot c d).H j) :
    ∀ᶠ ω in T.env, ∀ i (v : (F (T.idx ω) i).To (c' _ i) (d' _ i) (l' _ i) (e' _ i)),
      (T.slotChart F hl he).repH j (u.map.H j x) ω i =
        v.map.H j ((T.slotChart F hc hd).repH j x ω i) := by
  obtain ⟨x, _, d, rfl⟩ := DC.exists_cls _ x
  rw [Hom.H_cls _ _ d]
  filter_upwards [(T.slotChart F hc hd).repH_cls j d,
    (T.slotChart F hl he).repH_cls j (u.map.cycle d), rep_to hc hl hd he u x,
    (T.dc_d_zero_iff _).mp ((T.slotChart F hc hd).cross.cycle d)] with ω a b c d i v
  rw [a, b, c i v]
  exact (v.map.H_cls _ (d i)).symm

lemma zoom_to (hc : Cart c c') (hl : Cart l l') (hd : Draw d d') (he : Draw e e')
    (u : (T.fleet F).To c d l e) {g}
    (h : ∀ᶠ n in uf.f, ∀ i, ∃ v : (F n i).To (c' n i) (d' n i) (l' n i) (e' n i),
      g n i = v.map) :
    (T.slotChart F hc hd).Zoom (T.slotChart F hl he) u.map g := by
  intro x
  filter_upwards [rep_to hc hl hd he u x, T.eventually h] with ω a b i
  obtain ⟨v, h⟩ := b i
  rw [h, a i v]

variable (T F)

lemma rep_up (hc : Cart c c') (hd : Draw d d') (he : Draw e e') (h : d ≤ e)
    (x : (T.fleet F).slot c d) :
    ∀ᶠ ω in T.env, ∀ i (a : d' (T.idx ω) i ≤ e' (T.idx ω) i),
      (T.slotChart F hc he).rep (((T.fleet F).up c h).f x) ω i =
        ((F _ i).up (c' _ i) a).f ((T.slotChart F hc hd).rep x ω i) := by
  filter_upwards [rep_to hc hc hd he ((T.fleet F).to_up c h) x] with ω r i a
  exact r i ((F _ i).to_up _ a)

lemma repH_up (hc : Cart c c') (hd : Draw d d') (he : Draw e e') (h : d ≤ e)
    (j) (x : ((T.fleet F).slot c d).H j) :
    ∀ᶠ ω in T.env, ∀ i (a : d' (T.idx ω) i ≤ e' (T.idx ω) i),
      (T.slotChart F hc he).repH j (((T.fleet F).up c h).H j x) ω i =
        ((F _ i).up (c' _ i) a).H j ((T.slotChart F hc hd).repH j x ω i) := by
  filter_upwards [repH_to hc hc hd he ((T.fleet F).to_up c h) j x] with ω r i a
  exact r i ((F _ i).to_up _ a)

variable (G : ∀ n, I n → Fabric (E n).R (Paint K))
  (f : ∀ n i, (F n i).A ⟶d (G n i).A) {r : HD I K}

lemma fleet_carries {r'} (hr : Draw r r')
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Carries (G n i) (f n i) (r' n i)) :
    (T.fleet F).Carries (T.fleet G) (T.dcMap f) r := by
  intro d
  change ((T.fleet F).w d).space ≤ ((T.fleet G).w (d+r)).space.comap
    (T.flock (fun n i => (f n i).f))
  rw [T.fleet_w F (draw d), T.fleet_w G ((draw d).add hr), ← lane_comap]
  apply T.lane_mono
  filter_upwards [h] with n h i
  exact h i _

variable {T F G f}

lemma rep_carries (hc : Cart c c') (hd : Draw d d') (he : Draw e e')
    (hf : (T.fleet F).Carries (T.fleet G) (T.dcMap f) r)
    (h : d+r ≤ e) (x : (T.fleet F).slot c d) :
    ∀ᶠ ω in T.env, ∀ i r₀
      (v : (F (T.idx ω) i).Carries (G _ i) (f _ i) r₀)
      (a : d' _ i + r₀ ≤ e' _ i),
      (T.slotChart G hc he).rep ((hf.map c h).f x) ω i =
        (v.map (c' _ i) a).f ((T.slotChart F hc hd).rep x ω i) := by
  obtain ⟨x, rfl⟩ := (T.fleet F).rf_surj _ _ x
  rw [hf.map_rf]
  let y : ((T.fleet G).w e).space := ⟨_, hf.w h x.property⟩
  filter_upwards [T.zoom_rf F hc hd x, T.zoom_rf G hc he y,
    T.rep_wChart F hd x, T.rep_wChart G he y, T.rep_dcMap f x.val]
    with ω a b c d e i r₀ v _
  rw [a, b, v.map_rf]
  refine congrArg _ (Subtype.ext ?_)
  exact (d i).trans ((e i).trans (congrArg _ (c i).symm))

lemma repH_carries (hc : Cart c c') (hd : Draw d d') (he : Draw e e')
    (hf : (T.fleet F).Carries (T.fleet G) (T.dcMap f) r)
    (h : d+r ≤ e) (j) (x : ((T.fleet F).slot c d).H j) :
    ∀ᶠ ω in T.env, ∀ i r₀
      (v : (F (T.idx ω) i).Carries (G _ i) (f _ i) r₀)
      (a : d' _ i + r₀ ≤ e' _ i),
      (T.slotChart G hc he).repH j ((hf.map c h).H j x) ω i =
        (v.map (c' _ i) a).H j ((T.slotChart F hc hd).repH j x ω i) := by
  obtain ⟨x, _, dx, rfl⟩ := DC.exists_cls _ x
  rw [Hom.H_cls _ _ dx]
  filter_upwards [(T.slotChart F hc hd).repH_cls j dx,
    (T.slotChart G hc he).repH_cls j ((hf.map c h).cycle dx), rep_carries hc hd he hf h x,
    (T.dc_d_zero_iff _).mp ((T.slotChart F hc hd).cross.cycle dx)] with ω b c d e i r₀ v a
  rw [b, c, d i r₀ v a]
  exact ((v.map _ a).H_cls _ (e i)).symm

end Point.Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP
