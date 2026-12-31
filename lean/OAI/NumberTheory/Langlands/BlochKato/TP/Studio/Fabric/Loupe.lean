module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Loupe: detecting strict properties on sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
variable (F : Fabric R D)

/--
A small reflection principle. A strict non-containment at `x`
can already be seen on sections at some simultaneously shifted twists,
preserving all incidences satisfied by `x`.
-/
def Loupe : Prop :=
  ∀ ⦃d e : D⦄ ⦃K : Set D⦄ (x : F.A),
    x ∈ (F.w d).space → x ∉ (F.den K e).space →
    ∃ u : D, ∃ y ∈ F.W (d+u), y ∉ (F.den K (e+u)).space ∧
      ∀ L f, x ∈ (F.den L f).space → y ∈ (F.den L (f+u)).space

/-- Section class in a slot. -/
def castH (K : Set D) (d) : F.W d →ₗ[R] (F.slot K d).H 0 :=
  ((F.rf K d).H 0).comp (((F.w d).cx.mkH 0).comp (F.Wcycles d).toLinearMap)

variable {F} {K : Set D} {d : D}

lemma To.kill_iff (p : F.Pos) {L : Set D} {e} (h : F.To K d L e) (y : F.W d) :
    h.map.H 0 (F.castH K d y) = 0 ↔ y.val ∈ (F.den L e).space := by
  unfold castH
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.H_mkH, Hom.H_mkH,
    map_eq_zero_iff _ (p.slot L e).inj, ← Subtype.coe_inj]
  change (F.rf L e).f ⟨y.val,_⟩ = 0 ↔ _
  exact F.rf_zero L e _

lemma castH_zero (p : F.Pos) (y : F.W d) :
    F.castH K d y = 0 ↔ y.val ∈ (F.den K d).space := by
  unfold castH
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.H_mkH,
    map_eq_zero_iff _ (p.slot K d).inj, ← Subtype.coe_inj]
  exact F.rf_zero K d _

/-- If strict detection fails it fails already on `H⁰`. -/
lemma Loupe.track (h : F.Loupe) (p : F.Pos) (z : F.slot K d) (hne : z ≠ 0) :
    ∃ u, ∃ t : (F.slot K (d+u)).H 0, t ≠ 0 ∧
      ∀ L e (a : F.To K d L e) (b : F.To K (d+u) L (e+u)),
        a.map.f z = 0 → b.map.H 0 t = 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj K d z
  rw [Ne, F.rf_zero] at hne
  obtain ⟨u,y,hy,yn,k⟩ := h _ x.2 hne
  refine ⟨_, F.castH _ _ ⟨y,hy⟩, by rwa [Ne, castH_zero p], ?_⟩
  intro L e a b ha
  rw [a.map_rf, F.rf_zero] at ha
  rw [b.kill_iff p]
  exact k L e ha

lemma Loupe.detect (h : F.Loupe) (p : F.Pos) {I : Type} {L : I → Set D}
    (ar : ∀ i d, F.To K d (L i) d)
    (test : ∀ d, ∃ i, Injective ((ar i d).map.H 0))
    (z : F.slot K d) (hz : ∀ i, (ar i d).map.f z = 0) : z = 0 := by
  by_contra hn
  obtain ⟨u,t,ht,H⟩ := h.track p z hn
  obtain ⟨i,hi⟩ := test (d+u)
  exact ht ((map_eq_zero_iff _ hi).mp (H _ _ (ar i d) (ar i _) (hz i)))

variable [IsOrderedAddMonoid D] {c : D}

lemma Loupe.guard (h : F.Loupe) (p : F.Pos) (hc : 0 ≤ c)
    (test : ∀ d, (F.up K (le_add_of_nonneg_right (a := d) hc)).H 0 = 0) :
    F.Guard K c := by
  refine ⟨hc, fun d x hx => ?_⟩
  by_contra hn
  obtain ⟨u,y,hy,yn,_⟩ := h x hx hn
  rw [add_right_comm d] at yn
  let a : F.To K (d+u) K (d+u+c) := F.to_up _ (le_add_of_nonneg_right hc)
  have ha : a.map.H 0 = 0 := test _
  exact yn ((a.kill_iff p ⟨y,hy⟩).mp (by rw [ha]; rfl))

lemma Loupe.monic (h : F.Loupe) (p : F.Pos) (hc : 0 ≤ c)
    (test : ∀ d, Injective ((F.up K (sub_le_self d hc)).H 0)) :
    F.Monic K c := by
  rw [F.monic_iff hc]
  rintro d x ⟨hx,hk⟩
  by_contra hn
  obtain ⟨u,y,hy,yn,k⟩ := h x hx hn
  rw [sub_add_eq_add_sub] at hy yn
  let a : F.To K (d+u-c) K (d+u) := F.to_up _ (sub_le_self _ hc)
  have ha : Injective (a.map.H 0) := test _
  have kill := (a.kill_iff p ⟨y,hy⟩).mpr (k _ _ hk)
  rw [map_eq_zero_iff _ ha, castH_zero p] at kill
  exact yn kill

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
