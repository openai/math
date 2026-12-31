module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EarlyClock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Principal

/-!
# Continuity at rising components
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Sites Gauge CategoryTheory Opposite

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}

namespace Princ

variable (A)

/-- Standard typeclass view of away. -/
@[implicit_reducible] def algebra (f : A) : Algebra A (away A f) :=
  inferInstanceAs (Algebra A (Localization.Away f))

attribute [local instance] algebra

lemma localization (f : A) : IsLocalization.Away f (away A f) :=
  inferInstanceAs (IsLocalization.Away f (Localization.Away f))

attribute [local instance] localization

variable {A} {f : A}

lemma unit {g : A} (h : f ∣ g) : IsUnit (toAway A g f) :=
  isUnit_of_dvd_unit (map_dvd (toAway A g).hom h) (toAway_unit A g)

lemma lifts {g : A} (h : f ∣ g) :
    ∃ l, toAway A f ≫ l = toAway A g :=
  (principal_toAway A f).exists_lift _ (unit h)

lemma positive_patch {r : Gauge A} {S : Submonoid A} (hf : f ∈ S) (hS : 0 < r.region S 1)
    {s : Finset (away A f)} (hs : Ideal.span (s : Set (away A f)) = ⊤) :
    ∃ (T : Submonoid A) (_ : S ≤ T) (_ : 0 < r.region T 1) (w : A) (_ : w ∈ T)
      (l : away A f ⟶ away A w), toAway A f ≫ l = toAway A w ∧ ∃ u ∈ s, IsUnit (l u) := by
  let a (u : s) := (IsLocalization.Away.sec f u.val).1
  have ha (u : s) : Associated (toAway A f (a u)) u.val :=
    IsLocalization.Away.associated_sec_fst f u.val
  have hi : ⊤ ≤ Ideal.map (algebraMap A (away A f)) (Ideal.span (Set.range a)) := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro u hu
    exact Ideal.mem_of_dvd _ (ha ⟨u, hu⟩).dvd
      (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨u, hu⟩, rfl⟩))
  obtain ⟨z, hz, hza⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers f) (away A f) _ 1).mp (hi trivial)
  rw [mul_one] at hza
  obtain ⟨u, hu⟩ : ∃ u, 0 < r.region (S ⊔ Submonoid.powers (a u)) 1 := by
    by_contra! bad
    exact (hS.trans_le (r.cover_local (Submonoid.powers_le.mpr hf hz) hza 1)).not_ge
      (Finset.sum_nonpos fun u _ => bad u)
  obtain ⟨l, hl⟩ := lifts (dvd_mul_right f (a u))
  refine ⟨_, le_sup_left, hu, _, Submonoid.mul_mem _ (le_sup_left (α := Submonoid A) hf)
    (le_sup_right (α := Submonoid A) (Submonoid.mem_powers _)), l, hl, _, u.prop,
    ((ha u).map l.hom).isUnit_iff.mp ?_⟩
  change IsUnit ((toAway A f ≫ l) (a u))
  rw [hl]
  exact unit (dvd_mul_left ..)

end Princ

attribute [local instance] Princ.algebra Princ.localization

variable [HaveComponent k]

lemma Component.principal (hc : FppfClosed A) (c : Component A) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧
      ∀ g ∈ s, ∃ x, Clock.component x = c.map (toAway A g) := by
  obtain ⟨s, hs, h⟩ := c.locally.principal_finset hc
  exact ⟨s, hs, fun g hg => Locally.holds
    (h g hg (terminalArrow (toAway A g).op) (toAway_unit A g))⟩

lemma Clock.paths (hc : FppfClosed A) {x y : Clock A} (e : x.component = y.component) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧
      ∀ g ∈ s, ∀ {B : CommAlgCat.{0} k} (l : A ⟶ B), IsUnit (l g) →
        (x.map l.hom.toRingHom).Path (y.map l.hom.toRingHom) := by
  obtain ⟨s, hs, h⟩ := ((x.component_eq y).mp e).principal_finset hc
  exact ⟨s, hs, fun g hg _ l hl => Locally.holds (h g hg (terminalArrow l.op) hl)⟩

lemma Clock.locus_dvd {c : Component A} {p : ℕ} {a : A} {l : A ⟶ B}
    {x : Clock B} (hx : x.component = c.map l)
    (hp : c.locus p ≤ PrimeSpectrum.basicOpen a) :
    ∃ n : ℕ, l a ∣ x.r p ^ n := by
  have h : PrimeSpectrum.basicOpen (x.r p) ≤ PrimeSpectrum.basicOpen (l a) := by
    rw [← x.locus_component, hx, Component.locus_map]
    intro y hy
    exact hp (x := spaceMap l.op y) hy
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_le_basicOpen_iff ..).mp h
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

namespace Component

variable {c : Component A} {r : Gauge A} {S : Submonoid A} {f g : A}

/-- Two representatives are connected after possibly shrinking the region. -/
lemma compare_patch (hc : FppfClosed A) (hS : 0 < r.region S 1)
    (hf : f ∈ S) (hg : g ∈ S)
    {x : Clock (away A f)} (hx : x.component = c.map (toAway A f))
    {y : Clock (away A g)} (hy : y.component = c.map (toAway A g)) :
    ∃ (T : Submonoid A) (_ : S ≤ T) (_ : 0 < r.region T 1) (w : A) (_ : w ∈ T)
      (l : away A f ⟶ away A w) (m : away A g ⟶ away A w),
      toAway A f ≫ l = toAway A w ∧ toAway A g ≫ m = toAway A w ∧
        (x.map l.hom.toRingHom).Path (y.map m.hom.toRingHom) := by
  obtain ⟨i, hi⟩ := Princ.lifts (dvd_mul_right f g)
  obtain ⟨j, hj⟩ := Princ.lifts (dvd_mul_left g f)
  have e : (x.map i.hom.toRingHom).component = (y.map j.hom.toRingHom).component := by
    rw [← Clock.map_component, ← Clock.map_component, hx, hy,
      ← map_comp, ← map_comp, hi, hj]
  obtain ⟨s, hs, h⟩ := Clock.paths (hc.away (f*g) (away A (f*g))) e
  obtain ⟨T, hT, ht, w, hw, l, hl, u, hu, hlu⟩ :=
    Princ.positive_patch (S.mul_mem hf hg) hS hs
  exact ⟨_, hT, ht, _, hw, i ≫ l, j ≫ l, by rw [← Category.assoc, hi, hl],
    by rw [← Category.assoc, hj, hl], h u hu l hlu⟩

lemma Rises.ac (hd : c.Rises r) (hc : FppfClosed A) (hr : r.Strong)
    {x : Clock (away A f)} (hx : x.component = c.map (toAway A f)) :
    x.mask.AC (r.here (away A f) (Submonoid.mem_powers f)) := by
  by_contra hn
  obtain ⟨S, hf, hS, t, ht, he⟩ := Mask.bad_region _ hn
  obtain ⟨s, hs, h⟩ := c.principal hc
  let p (i : Fin (s.card+1)) : ℕ := (Set.Infinite.natEmbedding _ hd i.val).val
  have hp : Function.Injective p :=
    Subtype.val_injective.comp ((Set.Infinite.natEmbedding _ hd).injective.comp Fin.val_injective)
  have hgate (i) : ∃ a, c.locus (p i) ≤ PrimeSpectrum.basicOpen a ∧ Dawn r a :=
    (Set.Infinite.natEmbedding _ hd i.val).prop
  choose a ha H using hgate
  obtain ⟨T, hT, hpos, g, hg, i, j, hij, hi, hj⟩ :=
    Dawn.two (f := fun g : s => g.val) (by simpa using hs) (by simp) H hS
  obtain ⟨y, hy⟩ := h _ g.prop
  have hf' := hf (Submonoid.mem_powers f)
  obtain ⟨U, hU, hu, w, hw, l, m, hl, hm, path⟩ :=
    compare_patch hc hpos hg (hT hf') hy hx
  refine Mask.not_smaller hf' (x := x.mask) ht he m.hom.toRingHom
    (by exact ConcreteCategory.congr_hom hm) (hT.trans hU) hw hu ?_
  change (x.map m.hom.toRingHom).mask.AC (r.here _ hw)
  refine Clock.ac_path hr hw (hi.mono hU) (hj.mono hU) (hp.ne hij)
    l.hom.toRingHom (by exact ConcreteCategory.congr_hom hl) y
    (by exact Clock.locus_dvd hy (ha i)) (by exact Clock.locus_dvd hy (ha j)) path

end Component

theorem haveClockRead (k : Type) [Field k] [HaveComponent k] : ClockRead k where
  continuous {_} hc {_} hr {_} hd _ {_} hx := by
    have h := (Mask.numerator (hd.ac hc hr hx))
    exact h
