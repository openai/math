module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion

/-!
# More on affine charts: refinements and morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X Y : Sch R} {f : R →+* S}

/-- Affine neighborhoods of points over a local ring. -/
lemma exists_affChart_contains_le [IsLocalRing S] {x : X.pt f} {V : X.scheme.left.Opens}
    (h : X.support x ∈ V) : ∃ c : X.AffChart, c.contains x ∧ c.opens ≤ V := by
  obtain ⟨c,hc,hV⟩ := exists_affChart_le h
  exact ⟨c,(c.contains_iff _).mpr hc,hV⟩

namespace AffChart

variable (c : X.AffChart)

lemma exists_common [IsLocalRing S] (d : X.AffChart) {x : X.pt f} (hc : c.contains x)
    (hd : d.contains x) : ∃ e : X.AffChart, e.contains x ∧ e ≤ c ∧ e ≤ d := by
  obtain ⟨e,h,hle⟩ := exists_affChart_contains_le (x := x) (V := c.opens ⊓ d.opens)
    ⟨(c.contains_iff _).mp hc,(d.contains_iff _).mp hd⟩
  exact ⟨e,h,le_inf_iff.mp hle⟩

lemma probe_lift {x : X.pt f} (h : c.contains x) :
    spMap (c.lift h) ≫ X.probe c.pt = X.probe x := by
  rw [← probe_map _ (c.lift_a h), map_lift]

lemma prop_lift {x : X.pt f} (hx : c.contains x) (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] (h : P (X.probe x)) : P (spMap (c.lift hx)) := by
  have h' : IsPullback (𝟙 _) (spMap (c.lift hx)) (X.probe x) (X.probe c.pt) :=
    .of_horiz_isIso_mono ⟨by rw [Category.id_comp, probe_lift]⟩
  exact IsZariskiLocalAtTarget.of_isPullback h' h

lemma ringProp_lift {x : X.pt f} (hx : c.contains x) (P : MorphismProperty Scheme.{0})
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    [HasRingHomProperty P Q] (h : P (X.probe x)) : Q (c.lift hx) :=
  (HasRingHomProperty.Spec_iff (P := P)).mp (c.prop_lift hx P h)

instance openImmersion_res {c d : X.AffChart} (h : d ≤ c) :
    IsOpenImmersion (spMap (res h)) :=
  c.prop_lift _ (@IsOpenImmersion) d.openImmersion

/-- Refine an affine chart by inverting one element. -/
@[instance_reducible]
def away (s : c.S) : X.AffChart where
  S := Localization.Away s
  a := (algebraMap c.S _).comp c.a
  pt := X.map _ rfl c.pt
  openImmersion := by rw [probe_map]; unfold spMap; infer_instance

lemma away_le (s : c.S) : c.away s ≤ c :=
  c.contains_map_pt _ _

lemma res_away (s : c.S) : res (c.away_le s) = algebraMap c.S (Localization.Away s) :=
  c.lift_map_pt _ _

lemma contains_away_iff (s : c.S) {x : X.pt f} (hx : c.contains x) :
    (c.away s).contains x ↔ IsUnit (c.lift hx s) := by
  constructor
  · intro h
    rw [lift_mono (c.away_le s) h, res_away, RingHom.comp_apply]
    exact IsUnit.map _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s)
  intro h
  let i : Localization.Away s →+* S := IsLocalization.Away.lift s h
  have e : i.comp (algebraMap _ _) = c.lift hx := IsLocalization.Away.lift_comp s h
  have w : i.comp (c.away s).a = f := by
    change (i.comp (algebraMap _ _)).comp c.a = _
    rw [e, lift_a]
  have hx' : X.map i w (c.away s).pt = x :=
    (X.map_map_eq e _).trans (c.map_lift hx)
  exact hx' ▸ (c.away s).contains_map_pt i w

lemma exists_away_le [IsLocalRing S] {x : X.pt f} (hx : c.contains x)
    {V : X.scheme.left.Opens} (h : X.support x ∈ V) :
    ∃ s, IsUnit (c.lift hx s) ∧ (c.away s).opens ≤ V := by
  obtain ⟨s,hs,he⟩ := exists_unit_open c.pt _ (c.lift_a hx) V (by rwa [map_lift])
  exact ⟨s,hs,he _ rfl (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s)⟩

variable (u : X ⟶ Y) (d : Y.AffChart)

/-- The morphism maps the first affine chart into the second. -/
def MapsTo : Prop := d.contains (u.app _ c.pt)

lemma mapsTo_iff : c.MapsTo u d ↔ c.opens ≤ u.scheme.left ⁻¹ᵁ d.opens := by
  rw [MapsTo, contains, probe_app]
  constructor <;> rintro h _ ⟨p,rfl⟩ <;> exact h ⟨p,rfl⟩

variable {c u d}

namespace MapsTo

variable (h : c.MapsTo u d)

lemma contains (h : c.MapsTo u d) {x : X.pt f} (hx : c.contains x) :
    d.contains (u.app _ x) := by
  rw [← c.map_lift hx, u.naturality]
  exact d.contains_map h _ _

def map (h : c.MapsTo u d) : d.S →+* c.S := d.lift h

lemma triangle : h.map.comp d.a = c.a := d.lift_a h

lemma app_pt : Y.map _ h.triangle d.pt = u.app _ c.pt := d.map_lift h

lemma square :
    spMap h.map ≫ Y.probe d.pt = X.probe c.pt ≫ u.scheme.left :=
  (d.probe_lift h).trans (probe_app u _)

lemma lift {x : X.pt f} (hx : c.contains x) :
    d.lift (h.contains hx) = (c.lift hx).comp h.map :=
  d.map_inj (hi := d.lift_a _) (hj := ringHom_triangle h.triangle (c.lift_a hx))
    (by rw [map_lift, ← Y.map_map _ h.triangle _ (c.lift_a hx),
      app_pt, ← u.naturality, map_lift])

lemma coord {x : X.pt f} (hx : c.contains x) (s : d.S) :
    d.coord s (u.app _ x) = c.coord (h.map s) x := by
  rw [coord_of_contains _ (h.contains hx), coord_of_contains _ hx, h.lift]
  rfl

lemma prop (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] [IsZariskiLocalAtSource P] (hu : P u.scheme.left) :
    P (spMap h.map) := by
  refine d.prop_lift h P ?_
  rw [probe_app]
  exact IsZariskiLocalAtSource.comp hu _

lemma ringProp (P : MorphismProperty Scheme.{0})
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    [HasRingHomProperty P Q] (hu : P u.scheme.left) :
    Q h.map :=
  (HasRingHomProperty.Spec_iff (P := P)).mp (h.prop P hu)

include h

lemma shrink {b : X.AffChart} (k : b ≤ c) : b.MapsTo u d :=
  h.contains (le_iff.mp k)

lemma map_shrink {b : X.AffChart} (k : b ≤ c) :
    (h.shrink k).map = (res k).comp h.map :=
  h.lift (le_iff.mp k)

lemma away (s : c.S) : (c.away s).MapsTo u d := h.shrink (c.away_le s)

lemma map_away (s : c.S) :
    (h.away s).map = (algebraMap c.S (Localization.Away s)).comp h.map := by
  rw [← res_away]
  exact h.map_shrink _

lemma mono {e : Y.AffChart} (k : d ≤ e) : c.MapsTo u e :=
  contains_mono k h

lemma map_mono {e : Y.AffChart} (k : d ≤ e) :
    (h.mono k).map = h.map.comp (res k) :=
  lift_mono k h

variable {Z : Sch R} {v : Y ⟶ Z} {e : Z.AffChart}

lemma comp (k : d.MapsTo v e) : c.MapsTo (u ≫ v) e := k.contains h

lemma map_comp (k : d.MapsTo v e) :
    (h.comp k).map = h.map.comp k.map :=
  k.lift h

end MapsTo

lemma mapsTo_id (c : X.AffChart) : c.MapsTo (𝟙 X) c := c.contains_pt

lemma map_id (c : X.AffChart) : c.mapsTo_id.map = .id _ := c.lift_pt

lemma exists_mapsTo [IsLocalRing S] {x : X.pt f} (hx : d.contains (u.app _ x)) :
    ∃ c : X.AffChart, c.contains x ∧ c.MapsTo u d := by
  simp_rw [mapsTo_iff]
  apply exists_affChart_contains_le
  rw [d.contains_iff, support_app] at hx
  exact hx

lemma exists_mapsTo_away [IsLocalRing S] {x : X.pt f} (hx : c.contains x)
    (hd : d.contains (u.app _ x)) :
    ∃ s, IsUnit (c.lift hx s) ∧ (c.away s).MapsTo u d := by
  simp_rw [mapsTo_iff]
  apply exists_away_le
  rw [d.contains_iff, support_app] at hd
  exact hd

end AffChart

lemma exists_of_locally [IsLocalRing T]
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    (h : RingHom.Locally Q f) (g : S →+* T) :
    ∃ s, IsUnit (g s) ∧ Q ((algebraMap S (Localization.Away s)).comp f) := by
  obtain ⟨t,ht,h⟩ := h
  have : ∃ s ∈ t, IsUnit (g s) := by
    by_contra! he
    have : Ideal.span t ≤ (IsLocalRing.maximalIdeal T).comap g :=
      Ideal.span_le.mpr he
    exact (Ideal.comap_isPrime g (IsLocalRing.maximalIdeal T)).ne_top
      (top_le_iff.mp (by rwa [ht] at this))
  obtain ⟨s,hs,e⟩ := this
  exact ⟨s,e,h s hs⟩

lemma AffChart.exists_refine {c : X.AffChart} [IsLocalRing S] {x : X.pt f} (hx : c.contains x)
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    (h : RingHom.Locally Q c.a) :
    ∃ b : X.AffChart, b.contains x ∧ b ≤ c ∧ Q b.a := by
  obtain ⟨s,hs,e⟩ := exists_of_locally h (c.lift hx)
  exact ⟨c.away s, (c.contains_away_iff _ hx).mpr hs, c.away_le _, e⟩

lemma AffChart.MapsTo.exists_refine {c : X.AffChart} {u : X ⟶ Y} {d : Y.AffChart}
    (hc : c.MapsTo u d) [IsLocalRing S] {x : X.pt f} (hx : c.contains x)
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    (h : RingHom.Locally Q hc.map) :
    ∃ (b : X.AffChart) (hb : b.MapsTo u d), b.contains x ∧ b ≤ c ∧ Q hb.map := by
  obtain ⟨s,hs,e⟩ := exists_of_locally h (c.lift hx)
  exact ⟨_, hc.away s, (c.contains_away_iff _ hx).mpr hs, c.away_le _,
    by rw [hc.map_away]; exact e⟩

lemma prop_of_charts (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    {Y : Scheme} (u : X.scheme.left ⟶ Y)
    (h : ∀ {K} [Field K] {g : R →+* K} (x : X.pt g), ∃ c : X.AffChart,
      c.contains x ∧ P (X.probe c.pt ≫ u)) :
    P u := by
  let I := {c : X.AffChart // P (X.probe c.pt ≫ u)}
  have ha : IsAtlas (fun i : I => i.val) :=
    .of_exists_contains_field (by
      intro K _ g x
      obtain ⟨c,hc,hP⟩ := h x
      exact ⟨⟨c,hP⟩,hc⟩)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) ha.cover]
  intro i
  exact (i : I).property

lemma ringProp_of_charts (P : MorphismProperty Scheme.{0})
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    [HasRingHomProperty P Q]
    (h : ∀ {K} [Field K] {g : R →+* K} (x : X.pt g), ∃ c : X.AffChart,
      c.contains x ∧ Q c.a) :
    P X.scheme.hom := by
  apply prop_of_charts
  intro K _ g x
  obtain ⟨c,hc,hQ⟩ := h x
  exact ⟨c,hc,by rw [probe_over]; exact (HasRingHomProperty.Spec_iff (P := P)).mpr hQ⟩

lemma AffChart.prop_hom_iff (c : X.AffChart) (u : X ⟶ Y)
    (P : MorphismProperty Scheme.{0}) [P.RespectsIso] :
    P (c.hom ≫ u).scheme.left ↔ P (X.probe c.pt ≫ u.scheme.left) := by
  rw [show c.hom ≫ u = _ from ofPt_comp u c.pt, ← prop_probe_iff P, probe_app]

lemma NatHom.prop_of_charts (u : X ⟶ Y)
    (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (h : ∀ {K} [Field K] {g : R →+* K} (x : X.pt g), ∃ c : X.AffChart,
      c.contains x ∧ P (c.hom ≫ u).scheme.left) :
    P u.scheme.left :=
  Sch.prop_of_charts P _ (by simp_rw [← AffChart.prop_hom_iff]; exact h)

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
