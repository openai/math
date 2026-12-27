module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual

/-!
# Schemes respect nilpotent pullbacks

If `A → C ← B` are ring maps with `B → C` surjective with nil kernel,
then compatible points of a scheme over `A` and `B` come uniquely from
the pullback ring (`Sch.setPullback`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false

namespace BSD.Common

/-- Elementary setwise pullback criterion. -/
structure SetPullback {P A B C : Type*} (p : P → A) (q : P → B)
    (i : A → C) (j : B → C) : Prop where
  comm : ∀ x, i (p x) = j (q x)
  ext {x y} : p x = p y → q x = q y → x = y
  lift (a b) : i a = j b → ∃ x, p x = a ∧ q x = b

variable {R P A B C : Type} [CommRing R] [CommRing P]
  [CommRing A] [CommRing B] [CommRing C]
  {p : P →+* A} {q : P →+* B} {i : A →+* C} {j : B →+* C}

/-- Surjection with nil kernel. -/
structure NilSurj (p : P →+* A) : Prop where
  surj : Function.Surjective p
  nil {x} : p x = 0 → IsNilpotent x


lemma NilSurj.spec (h : NilSurj p) : Function.Surjective (PrimeSpectrum.comap p) := by
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ h.surj,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  exact mem_nilradical.mpr (h.nil hx)

lemma SetPullback.nilSurj (sq : SetPullback p q i j) (h : NilSurj j) : NilSurj p where
  surj a := by
    obtain ⟨b,hb⟩ := h.surj (i a)
    obtain ⟨x,hx,-⟩ := sq.lift a b hb.symm
    exact ⟨x,hx⟩
  nil {x} hx := by
    obtain ⟨n,hn⟩ := h.nil (x := q x) (by rw [← sq.comm, hx, map_zero])
    exact ⟨n+1, sq.ext (by rw [map_pow, hx, pow_succ, mul_zero, map_zero])
      (by rw [map_pow, pow_succ, hn, zero_mul, map_zero])⟩

lemma SetPullback.ringHom_lift (sq : SetPullback p q i j)
    (f : R →+* A) (g : R →+* B) (h : i.comp f = j.comp g) :
    ∃ r : R →+* P, p.comp r = f ∧ q.comp r = g := by
  choose r hp hq using fun x => sq.lift (f x) (g x) (RingHom.congr_fun h x)
  exact ⟨{ toFun := r
           map_one' := sq.ext (by simp [hp]) (by simp [hq])
           map_zero' := sq.ext (by simp [hp]) (by simp [hq])
           map_mul' _ _ := sq.ext (by simp [hp]) (by simp [hq])
           map_add' _ _ := sq.ext (by simp [hp]) (by simp [hq]) },
    RingHom.ext hp, RingHom.ext hq⟩

namespace BasicLoc

abbrev loc (s : R) : R →+* Localization.Away s :=
  algebraMap _ _

lemma unit (s : R) : IsUnit (loc s s) := IsLocalization.Away.algebraMap_isUnit s

lemma lift (s : R) (f : R →+* A) (hf : IsUnit (f s)) : ∃ g, RingHom.comp g (loc s) = f :=
  ⟨IsLocalization.Away.lift s hf, RingHom.ext (IsLocalization.Away.lift_eq s hf)⟩

lemma ext {s : R} {f g : Localization.Away s →+* A}
    (h : f.comp (loc s) = g.comp (loc s)) : f = g :=
  IsLocalization.ringHom_ext (.powers s) h

variable {s : P} {t : A}

def map (p : P →+* A) (hp : p s = t) :
    Localization.Away s →+* Localization.Away t :=
  IsLocalization.Away.lift s (g := (loc t).comp p)
    (by rw [RingHom.comp_apply, hp]; exact unit t)

lemma map_loc (hp : p s = t) (x) : map p hp (loc s x) = loc t (p x) :=
  IsLocalization.Away.lift_eq s (g := (loc t).comp p) _ _

lemma map_comp (hp : p s = t) : (map p hp).comp (loc s) = (loc t).comp p :=
  RingHom.ext (map_loc hp)

open Filter

private lemma ev_surj (s : R) (x : Localization.Away s) :
    ∀ᶠ n : ℕ in atTop, ∃ a, loc s s ^ n * x = loc s a := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj s x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ⟨s^(m-n) * a, by rw [map_mul, map_pow, ← ha, mul_comm x, ← mul_assoc,
    ← pow_add, Nat.sub_add_cancel hm]⟩

private lemma ev_zero (s : R) {a} (ha : loc s a = 0) :
    ∀ᶠ n : ℕ in atTop, s ^ n * a = 0 := by
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq s (ha.trans (map_zero _).symm)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, hn, mul_zero, mul_zero]

private lemma of_zero (s : R) {x : Localization.Away s} {n : ℕ}
    (h : loc s s ^ n * x = 0) : x = 0 :=
  ((unit s).pow n).mul_right_eq_zero.mp h


lemma nilSurj (h : NilSurj p) (hp : p s = t) : NilSurj (map p hp) where
  surj a := by
    obtain ⟨n,b,hb⟩ := (ev_surj t a).exists
    obtain ⟨b,rfl⟩ := h.surj b
    obtain ⟨x,hx⟩ := ((unit s).pow n).dvd (a := loc s b)
    exact ⟨x, ((unit t).pow n).mul_left_cancel (by
      rw [hb, ← map_loc hp, hx, map_mul, map_pow, map_loc, hp])⟩
  nil {x} hx := by
    obtain ⟨n,b,hb⟩ := (ev_surj s x).exists
    obtain ⟨m,hm⟩ := (ev_zero t (a := p b) (by
      rw [← map_loc hp, ← hb, map_mul, hx, mul_zero])).exists
    obtain ⟨k,hk⟩ := h.nil (x := s^m * b) (by rw [map_mul, map_pow, hp]; exact hm)
    refine ⟨k, of_zero s (n := (m+n)*k) ?_⟩
    rw [pow_mul, ← mul_pow, pow_add, mul_assoc, hb, ← map_pow, ← map_mul, ← map_pow, hk,
      map_zero]

private lemma ev_ext (hp : p s = t) {x} (hx : map p hp x = 0)
    {n : ℕ} {b : P} (hb : loc s s ^ n * x = loc s b) :
    ∀ᶠ m : ℕ in atTop, p (s^m * b) = p 0 := by
  filter_upwards [ev_zero t (a := p b) (by
    rw [← map_loc hp, ← hb, map_mul, hx, mul_zero])] with m hm
  rw [map_mul, map_pow, hp, hm, map_zero]

lemma setPullback (sq : SetPullback p q i j) {u : B} {v : C}
    (hp : p s = t) (hq : q s = u) (hi : i t = v) (hj : j u = v) :
    SetPullback (map p hp) (map q hq) (map i hi) (map j hj) where
  comm := by
    suffices (map i hi).comp (map p hp) = (map j hj).comp (map q hq) from RingHom.congr_fun this
    apply ext
    ext
    simp only [RingHom.comp_apply, map_loc, sq.comm]
  ext {x y} h k := by
    obtain ⟨n,b,hb⟩ := (ev_surj s (x-y)).exists
    obtain ⟨m,h₁,h₂⟩ := ((ev_ext hp (by rw [map_sub, h, sub_self]) hb).and
      (ev_ext hq (by rw [map_sub, k, sub_self]) hb)).exists
    apply sub_eq_zero.mp (of_zero s (n := m+n) _)
    rw [pow_add, mul_assoc, hb, ← map_pow, ← map_mul, sq.ext h₁ h₂, map_zero]
  lift x y h := by
    obtain ⟨n,⟨a,ha⟩,b,hb⟩ := ((ev_surj t x).and (ev_surj u y)).exists
    have he : loc v (i a) = loc v (j b) := by
      rw [← map_loc hi, ← map_loc hj, ← ha, ← hb]
      simp only [map_mul, map_pow, map_loc, hi, hj, h]
    obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq v he
    obtain ⟨z,h₁,h₂⟩ := sq.lift (t^m * a) (u^m * b)
      (by simp only [map_mul, map_pow, hi, hj]; exact hm)
    obtain ⟨w,hw⟩ :=
      ((unit s).pow (m+n)).dvd (a := loc s z)
    refine ⟨w, ((unit t).pow (m+n)).mul_left_cancel ?_, ((unit u).pow (m+n)).mul_left_cancel ?_⟩
    · simpa only [map_loc, h₁, map_mul, map_pow, hp, pow_add, mul_assoc, ha]
        using congrArg (map p hp) hw.symm
    · simpa only [map_loc, h₂, map_mul, map_pow, hq, pow_add, mul_assoc, hb]
        using congrArg (map q hq) hw.symm

end BasicLoc

/-- A family of elements whose basic opens cover. -/
def BasicCover {I : Type*} (s : I → R) : Prop :=
  ∀ x : PrimeSpectrum R, ∃ i, s i ∉ x.asIdeal

lemma BasicCover.map {I : Type*} {s : I → P} (h : BasicCover s) (p : P →+* A) :
    BasicCover fun i => p (s i) :=
  fun x => h (PrimeSpectrum.comap p x)

open BasicLoc

namespace Sch

variable {X : Sch R} {f : R →+* P} {a : R →+* A} {b : R →+* B} {c : R →+* C}

lemma probe_specMap (hp : p.comp f = a) :
    (spec a).probe (specId a) ≫ (specMap p hp).scheme.left =
      spMap p ≫ (spec f).probe (specId f) :=
  (probe_ofPt _).trans (probe_map p hp (specId f))

lemma prop_specMap (Q : MorphismProperty Scheme.{0}) [Q.RespectsIso] (hp : p.comp f = a) :
    Q (specMap p hp).scheme.left ↔ Q (spMap p) := by
  rw [← Q.cancel_left_of_respectsIso ((spec a).probe (specId a)), probe_specMap,
    Q.cancel_right_of_respectsIso]

variable {I : Type*} {s : I → P}

lemma isCover_loc (f : R →+* P) (h : BasicCover s) :
    IsCover (fun i => specMap (a := f) (loc (s i)) rfl) where
  openImmersion i := (prop_specMap (@IsOpenImmersion) _).mpr
    (IsOpenImmersion.of_isLocalization (s i))
  covers x := by
    obtain ⟨x,rfl⟩ := ((spec f).probe (specId f)).surjective x
    obtain ⟨i,hi⟩ := h x
    obtain ⟨x,rfl⟩ : x ∈ Set.range (spMap (loc (s i))) := by
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (s i)) (s i)).ge hi
    refine ⟨i, (spec _).probe (specId _) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, probe_specMap]
    rfl

abbrev atLoc (X : Sch R) (s : P) (x : X.pt f) : X.pt ((loc s).comp f) :=
  X.map (loc s) rfl x

lemma ext_loc (h : BasicCover s) {x y : X.pt f}
    (he : ∀ i, X.atLoc (s i) x = X.atLoc (s i) y) : x = y :=
  (ofPtEquiv _ _).injective <| (isCover_loc f h).hom_ext fun i =>
    (specMap_ofPt _ _ _ _).trans <| (congrArg X.ofPt (he i)).trans (specMap_ofPt _ _ _ _).symm

lemma glue_loc_of_pair (h : BasicCover s)
    (x : ∀ i, X.pt ((loc (s i)).comp f))
    (he : ∀ (i j) {T : Type} [CommRing T] {t : R →+* T}
      (α : Localization.Away (s i) →+* T) (β : Localization.Away (s j) →+* T)
      (hα : α.comp ((loc (s i)).comp f) = t)
      (hβ : β.comp ((loc (s j)).comp f) = t),
      α.comp (loc (s i)) = β.comp (loc (s j)) →
      X.map α hα (x i) = X.map β hβ (x j)) :
    ∃ y : X.pt f, ∀ i, X.atLoc (s i) y = x i := by
  obtain ⟨g,hg⟩ := (isCover_loc f h).exists_glue (fun i => X.ofPt (x i)) (by
    intro i j _ _ _ α β e
    exact he i j _ _ α.property β.property (congrArg Subtype.val e))
  obtain ⟨y,rfl⟩ := (ofPtEquiv _ _).surjective g
  exact ⟨y, fun i => (ofPtEquiv _ _).injective
    ((specMap_ofPt _ _ _ _).symm.trans (hg i))⟩

end Sch

namespace BasicLoc

variable {s t : P}

lemma exists_res (h : s ∣ t) :
    ∃ g, RingHom.comp g (loc s) = loc t :=
  lift _ _ (isUnit_of_dvd_unit (map_dvd _ h) (unit t))

def res (h : s ∣ t) : Localization.Away s →+* Localization.Away t :=
  (exists_res h).choose

lemma res_comp (h : s ∣ t) : (res h).comp (loc s) = loc t :=
  (exists_res h).choose_spec

lemma res_comp_assoc (h : s ∣ t) (f : R →+* P) :
    (res h).comp ((loc s).comp f) = (loc t).comp f :=
  congrArg (RingHom.comp · f) (res_comp h)

end BasicLoc

namespace Sch

variable {X : Sch R} {f : R →+* P} {a : R →+* A} {b : R →+* B} {c : R →+* C}

lemma glue_loc {I : Type*} {s : I → P} (h : BasicCover s)
    (x : ∀ i, X.pt ((loc (s i)).comp f))
    (he : ∀ i j,
      X.map _ (res_comp_assoc (dvd_mul_right (s i) (s j)) f) (x i) =
      X.map _ (res_comp_assoc (dvd_mul_left _ _) f) (x j)) :
    ∃ y : X.pt f, ∀ i, X.atLoc (s i) y = x i := by
  apply glue_loc_of_pair h
  intro i j T _ t α β hα hβ e
  obtain ⟨γ,hγ⟩ := BasicLoc.lift (s i * s j) (α.comp (loc _)) (by
    rw [map_mul]
    refine ((unit _).map α).mul ?_
    rw [e]
    exact (unit _).map β)
  have w : γ.comp ((loc _).comp f) = t := by
    rw [← RingHom.comp_assoc, hγ]; exact hα
  have k := congrArg (X.map γ w) (he i j)
  rw [X.map_map, X.map_map] at k
  refine (X.map_congr ?_ _).trans (k.trans (X.map_congr ?_ _))
  · apply BasicLoc.ext
    rw [RingHom.comp_assoc, res_comp, hγ]
  · apply BasicLoc.ext
    rw [RingHom.comp_assoc, res_comp, hγ, e]

variable {s t : P} {u v : A}

lemma mapBase_loc (e : p s = u) (hp : p.comp f = a) :
    (BasicLoc.map p e).comp ((loc s).comp f) = (loc u).comp a := by
  rw [← RingHom.comp_assoc, BasicLoc.map_comp, RingHom.comp_assoc, hp]

lemma map_atLoc (e : p s = u) (hp : p.comp f = a) (x : X.pt f) :
    X.map _ (mapBase_loc e hp) (X.atLoc s x) = X.atLoc u (X.map p hp x) := by
  rw [atLoc, atLoc, map_map, map_map]
  exact X.map_congr (BasicLoc.map_comp e) _

lemma res_atLoc (h : s ∣ t) (x : X.pt f) :
    X.map _ (res_comp_assoc h f) (X.atLoc s x) = X.atLoc t x :=
  X.map_map_eq (res_comp h) _

lemma map_res_loc (e : p s = u) (e' : p t = v)
    (h : s ∣ t) (h' : u ∣ v) (hp : p.comp f = a)
    (x : X.pt ((loc s).comp f)) :
    X.map _ (mapBase_loc e' hp) (X.map _ (res_comp_assoc h f) x) =
      X.map _ (res_comp_assoc h' a) (X.map _ (mapBase_loc e hp) x) := by
  rw [map_map, map_map]
  apply X.map_congr
  apply BasicLoc.ext
  rw [RingHom.comp_assoc, res_comp, BasicLoc.map_comp, RingHom.comp_assoc,
    BasicLoc.map_comp, ← RingHom.comp_assoc, res_comp]

lemma AffChart.contains_of_nilSurj (d : X.AffChart)
    (h : NilSurj p) (hp : p.comp f = a) (x : X.pt f)
    (hx : d.contains (X.map p hp x)) : d.contains x := by
  rw [contains, probe_map] at hx
  rintro _ ⟨y,rfl⟩
  obtain ⟨y,rfl⟩ := h.spec y
  exact hx ⟨y,rfl⟩

lemma AffChart.exists_contains_atLoc (d : X.AffChart)
    (x : X.pt f) (m : PrimeSpectrum P) (hm : X.probe x m ∈ d.opens) :
    ∃ s, s ∉ m.asIdeal ∧ d.contains (X.atLoc s x) := by
  obtain ⟨-,⟨s,rfl⟩,h₁,h₂⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show m ∈ _ from hm) (d.opens.isOpen.preimage (X.probe x).continuous)
  refine ⟨s,h₁,?_⟩
  rw [contains, atLoc, probe_map]
  rintro _ ⟨y,rfl⟩
  exact h₂ ((PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).le ⟨y,rfl⟩)

variable (sq : SetPullback p q i j) (h : NilSurj j)
    (hp : p.comp f = a) (hq : q.comp f = b) (hi : i.comp a = c) (hj : j.comp b = c)

include sq h

private lemma setPullback_ext {x y : X.pt f}
    (h₁ : X.map p hp x = X.map p hp y) (h₂ : X.map q hq x = X.map q hq y) : x = y := by
  apply X.probe_injective
  let S := Bool.rec (motive := fun _ => CommRingCat) (.of A) (.of B)
  let k : ∀ t, CommRingCat.of P ⟶ S t := Bool.rec (CommRingCat.ofHom p) (CommRingCat.ofHom q)
  apply Arch.eq_of_joint S k
  · exact fun _ _ he => sq.ext (he false) (he true)
  · exact fun x => ⟨false,(sq.nilSurj h).spec x⟩
  rintro (_ | _)
  · exact (probe_map p hp x).symm.trans ((congrArg _ h₁).trans (probe_map p hp y))
  · exact (probe_map q hq x).symm.trans ((congrArg _ h₂).trans (probe_map q hq y))

private lemma setPullback_chart (d : X.AffChart)
    (x : X.pt a) (y : X.pt b)
    (e : X.map i hi x = X.map j hj y)
    (hx : d.contains x) :
    ∃ z : X.pt f, X.map p hp z = x ∧ X.map q hq z = y := by
  have hy := d.contains_of_nilSurj h hj y (e ▸ d.contains_map hx i hi)
  obtain ⟨f₁,h₁,rfl⟩ := d.exists_lift hx
  obtain ⟨f₂,h₂,rfl⟩ := d.exists_lift hy
  rw [map_map, map_map] at e
  obtain ⟨g, hg₁, hg₂⟩ := sq.ringHom_lift _ _ (d.map_inj e)
  have hg : g.comp d.a = f := RingHom.ext fun z =>
    sq.ext
      (RingHom.congr_fun (show (p.comp g).comp d.a = p.comp f by rw [hg₁, hp, h₁]) z)
      (RingHom.congr_fun (show (q.comp g).comp d.a = q.comp f by rw [hg₂, hq, h₂]) z)
  exact ⟨X.map g hg d.pt, X.map_map_eq hg₁ _, X.map_map_eq hg₂ _⟩

/-- Schemes respect nilpotent pullbacks of rings. -/
lemma setPullback :
    SetPullback (X.map p hp) (X.map q hq) (X.map i hi) (X.map j hj) where
  comm x := by rw [map_map, map_map]; exact X.map_congr (RingHom.ext sq.comm) _
  ext := setPullback_ext sq h hp hq
  lift x y e := by
    have locsq (s : P) := BasicLoc.setPullback sq (s := s) rfl rfl (sq.comm s) rfl
    have key (m : PrimeSpectrum P) :
        ∃ (s : P) (_ : s ∉ m.asIdeal) (z : X.pt ((loc s).comp f)),
          X.map _ (mapBase_loc rfl hp) z = X.atLoc (p s) x ∧
          X.map _ (mapBase_loc rfl hq) z = X.atLoc (q s) y := by
      obtain ⟨m,rfl⟩ := (sq.nilSurj h).spec m
      obtain ⟨d,hd⟩ := X.exists_affChart (X.probe x m)
      obtain ⟨t,hs,hx⟩ := d.exists_contains_atLoc x m hd
      obtain ⟨s,rfl⟩ := (sq.nilSurj h).surj t
      exact ⟨s,hs, setPullback_chart (locsq s) (BasicLoc.nilSurj h _)
        (mapBase_loc rfl hp) (mapBase_loc rfl hq)
        (mapBase_loc (sq.comm s) hi) (mapBase_loc rfl hj)
        d _ _ (by rw [map_atLoc _ hi, map_atLoc _ hj, e]) hx⟩
    choose s hs z hz using key
    have cov : BasicCover s := fun m => ⟨m,hs m⟩
    obtain ⟨z',hz'⟩ := glue_loc cov z (by
      intro m n
      apply setPullback_ext (locsq _) (BasicLoc.nilSurj h _)
        (mapBase_loc rfl hp) (mapBase_loc rfl hq)
      · rw [map_res_loc rfl _ _ (map_dvd p (dvd_mul_right _ _)) hp,
          map_res_loc rfl _ _ (map_dvd p (dvd_mul_left _ _)) hp,
          (hz m).1, (hz n).1, res_atLoc, res_atLoc]
      · rw [map_res_loc rfl _ _ (map_dvd q (dvd_mul_right _ _)) hq,
          map_res_loc rfl _ _ (map_dvd q (dvd_mul_left _ _)) hq,
          (hz m).2, (hz n).2, res_atLoc, res_atLoc])
    refine ⟨z', ext_loc (cov.map p) (fun m => ?_), ext_loc (cov.map q) (fun m => ?_)⟩
    · rw [← map_atLoc rfl, hz', (hz m).1]
    · rw [← map_atLoc rfl, hz', (hz m).2]

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
