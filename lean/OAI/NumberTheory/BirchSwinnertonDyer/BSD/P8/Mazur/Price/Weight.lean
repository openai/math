module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Ballast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Smooth
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Charging lengths against a four-term sequence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Price

open Function P6.Length P6.Brand
open PowerSeries (C X)
open Nat (Primes)

/-! ## Four-term sequences, up to powers of two -/
section

variable {R : Type} [CommRing R]
variable {A J Y F : Type} [AddCommGroup A] [Module R A] [AddCommGroup J] [Module R J]
  [AddCommGroup Y] [Module R Y] [AddCommGroup F] [Module R F]

/-- Exactness at the middle term, up to powers of two. -/
structure Joins (f : A →ₗ[R] J) (g : J →ₗ[R] Y) : Prop where
  comp x : g (f x) = 0
  lift x : g x = 0 → ∃ (n : ℕ) (z : A), f z = (2 : R)^n • x

/-- Right exact sequence starting with `f`, up to powers of two. -/
def Link (f : A →ₗ[R] J)
    (Y F : Type) [AddCommGroup Y] [Module R Y] [AddCommGroup F] [Module R F] : Prop :=
  ∃ (g : J →ₗ[R] Y) (h : Y →ₗ[R] F), Joins f g ∧ Joins g h ∧
    ∀ x, ∃ y, h y = (2 : R) • x

variable {f : A →ₗ[R] J} (S : Submonoid R)

private lemma cost (f : A →ₗ[R] J) (cok : ∀ x, ∃ s ∈ S, ∃ y, f y = s • x) :
    gauge S A = gauge S f.ker + gauge S J := by
  have zero : gauge S (Cok f) = 0 := by
    apply P6.Length.gauge_zero
    intro z
    obtain ⟨x,rfl⟩ := Cok.onto f z
    obtain ⟨s,hs,e⟩ := cok x
    exact ⟨s,hs,by rw [← map_smul,Cok.zero_iff]; exact e⟩
  have e : Exact f.range.subtype (Cok.mk f) := fun x => by
    rw [Cok.zero_iff]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩
  rw [gauge_exact S e (Submodule.subtype_injective _) (Cok.onto f),zero,add_zero,
    gauge_exact S f.rangeRestrict.exact_subtype_ker_map
      (Submodule.subtype_injective _) f.surjective_rangeRestrict,
    LinearMap.ker_rangeRestrict]

lemma Joins.bill {g : J →ₗ[R] Y} (e : Joins f g) (two : (2 : R) ∈ S) :
    gauge S A = gauge S f.ker + gauge S g.ker := by
  rw [cost S (f.codRestrict g.ker e.comp),LinearMap.ker_codRestrict]
  intro x
  obtain ⟨n,y,h⟩ := e.lift x x.2
  exact ⟨_,S.pow_mem two n,y,Subtype.ext h⟩

lemma Link.cancel (l : Link f Y F) (two : (2 : R) ∈ S)
    (inj : Injective f) (len : gauge S A = gauge S F) :
    gauge S Y = gauge S J := by
  have zero : gauge S f.ker = 0 := by
    refine P6.Length.gauge_zero (fun x => ⟨1,S.one_mem,?_⟩)
    rw [one_smul]; exact Subtype.ext (inj ((LinearMap.mem_ker.mp x.2).trans (map_zero _).symm))
  obtain ⟨g,h,e,e',surj⟩ := l
  rw [cost S h (fun x => ⟨2,two,surj x⟩), ← len, e.bill S two, zero, zero_add,
    e'.bill S two, add_comm]

/-! ### Quotienting by an element -/

def compare (f : A →ₗ[R] J) (a : A) :
    A ⧸ (R ∙ a) →ₗ[R] J ⧸ (R ∙ f a) :=
  Submodule.mapQ _ _ f ((Submodule.span_singleton_le_iff_mem ..).mpr
    (Submodule.mem_span_singleton_self (f a)))

lemma inj_compare (a : A) (i : Injective f) : Injective (compare f a) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero _ (x := f x)).mp hy)
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_span_singleton.mpr ⟨r,i ((map_smul ..).trans e)⟩)

/-- Descending to these quotients leaves the same cokernel. -/
lemma exit_compare (f : A →ₗ[R] J) (a : A) :
    ∃ g : J ⧸ (R ∙ f a) →ₗ[R] J ⧸ f.range, Exact (compare f a) g ∧ Surjective g := by
  have le : R ∙ f a ≤ f.range.mkQ.ker := by
    rw [Submodule.ker_mkQ,Submodule.span_singleton_le_iff_mem]; exact ⟨a,rfl⟩
  let W := R ∙ f a
  let g := W.liftQ f.range.mkQ le
  refine ⟨g,fun y => ⟨?_,?_⟩, fun y => ?_⟩
  · intro hy
    obtain ⟨j,rfl⟩ := W.mkQ_surjective y
    obtain ⟨x,rfl⟩ : j ∈ f.range := (Submodule.Quotient.mk_eq_zero _).mp hy
    exact ⟨Submodule.mkQ _ x,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    change f.range.mkQ (f x) = _
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  · obtain ⟨j,rfl⟩ := f.range.mkQ_surjective y
    exact ⟨W.mkQ j,rfl⟩

lemma Link.quotient (l : Link f Y F) (a : A) : Link (compare f a) Y F := by
  obtain ⟨g,h,e,e',surj⟩ := l
  let Z := R ∙ a
  let W := R ∙ f a
  have le : W ≤ g.ker := (Submodule.span_singleton_le_iff_mem ..).mpr (e.comp a)
  refine ⟨W.liftQ g le, h, ⟨?_, ?_⟩, ⟨?_, ?_⟩, surj⟩
  · rintro x; obtain ⟨x,rfl⟩ := Z.mkQ_surjective x; exact e.comp x
  · intro y hy
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    obtain ⟨n,z,hz⟩ := e.lift x hy
    exact ⟨n, Z.mkQ z, show W.mkQ (f z) = _ by rw [hz, map_smul]⟩
  · intro x; obtain ⟨x,rfl⟩ := W.mkQ_surjective x; exact e'.comp _
  · intro y hy
    obtain ⟨n,x,hx⟩ := e'.lift y hy
    exact ⟨n, W.mkQ x, hx⟩

end

/-! ## Length formula -/

variable {p : Primes}
  {A : Type} [AddCommGroup A] [Module (Λ p) A]

lemma small [Finite A] (v : Ideal (Λ p)) [v.IsPrime] (ht : v.height = 1) :
    gauge v.primeCompl A = 0 := by
  obtain ⟨r,nr,h⟩ := finite_away v ht A
  exact P6.Length.gauge_zero (fun y => ⟨r,nr,h y⟩)

lemma Joins.same {J Y : Type} [AddCommGroup J] [Module (Λ p) J]
    [AddCommGroup Y] [Module (Λ p) Y] [Finite Y]
    {f : A →ₗ[Λ p] J} {g : J →ₗ[Λ p] Y} (e : Joins f g)
    (v : Ideal (Λ p)) [v.IsPrime] (ht : v.height = 1) (two : (2 : Λ p) ∉ v)
    (ker : ∀ x, f x = 0 → ∃ s ∈ v.primeCompl, s • x = 0) :
    gauge v.primeCompl A = gauge v.primeCompl J := by
  have zero : gauge v.primeCompl f.ker = 0 :=
    P6.Length.gauge_zero (fun x => (ker x x.2).imp fun _ h => ⟨h.1,Subtype.ext h.2⟩)
  rw [e.bill _ two,zero,zero_add,
    gauge_exact _ g.rangeRestrict.exact_subtype_ker_map (Submodule.subtype_injective _)
      g.surjective_rangeRestrict,
    show gauge v.primeCompl g.range = 0 from small v ht, add_zero,
    LinearMap.ker_rangeRestrict]

/-- The ratio z/b realizes equality of lengths on the branch. -/
def Weight (z : A) (b : ℤ_[p])
    (D : Type) [AddCommGroup D] [Module (Λ p) D] : Prop :=
  b ≠ 0 ∧ ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
    Nonempty (LocalizedModule v.primeCompl A ≃ₗ[Localization v.primeCompl]
        Localization v.primeCompl) ∧
      ∃ w : LocalizedModule v.primeCompl A,
        algebraMap (Λ p) (Localization v.primeCompl) (C b) • w = LocalizedModule.mk z 1 ∧
        idx (LinearMap.toSpanSingleton (Localization v.primeCompl) _ w) =
          gauge v.primeCompl D

def Paid (L : Λ p)
    (Y : Type) [AddCommGroup Y] [Module (Λ p) Y] : Prop :=
  (∀ y : Y, ∃ r : Λ p, r ≠ 0 ∧ r • y = 0) ∧
  ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
    gauge v.primeCompl Y = gauge v.primeCompl (Λ p ⧸ Ideal.span {L}) ∧
    gauge v.primeCompl Y ≠ ⊤

private lemma height_prime {x : Λ p} (h : Prime x) : (Ideal.span {x}).height = 1 :=
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h.ne_zero) h.not_isUnit

lemma unit_two (ptwo : p.val ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have h : IsUnit ((2 : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr <| PadicInt.norm_natCast_eq_one_iff.mpr <|
      (Nat.coprime_primes p.property Nat.prime_two).mpr ptwo
  simpa using h

private lemma normalized (r : Λ p) (b : ℤ_[p]) (hb : b ≠ 0)
    (local_div : ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
      algebraMap (Λ p) (Localization v.primeCompl) (C b) ∣
        algebraMap (Λ p) (Localization v.primeCompl) r) :
    ∃ (d : ℤ_[p]) (L : Λ p), d ≠ 0 ∧ (p.val ≠ 2 → d = 1) ∧ C b*L = C d*r := by
  by_cases ptwo : p.val = 2
  · exact ⟨b, r, hb, fun h => (h ptwo).elim, rfl⟩
  have u : IsUnit (2 : Λ p) := by
    have h := unit_two ptwo
    simpa [map_ofNat] using h.map C
  let v := Ideal.span {(p.val : Λ p)}
  have hv : v.IsPrime := (Ideal.span_singleton_prime (vertical_prime p).ne_zero).mpr
    (vertical_prime p)
  obtain ⟨x, hx⟩ := local_div v (height_prime (vertical_prime p))
    (fun h => hv.ne_top (v.eq_top_of_isUnit_mem h u))
  obtain ⟨⟨y,s⟩,e⟩ := IsLocalization.surj v.primeCompl x
  have q : r * s = C b * y := by
    apply IsLocalization.injective (Localization v.primeCompl) v.primeCompl_le_nonZeroDivisors
    rw [map_mul, map_mul, hx, mul_assoc, e]
  have h : C b ∣ r := by
    obtain ⟨n, hn⟩ := p_dvd p hb
    have : IsRelPrime (p.val : Λ p) s :=
      (vertical_prime p).irreducible.isRelPrime_iff_not_dvd.mpr
        (fun h => s.property (Ideal.mem_span_singleton.mpr h))
    exact (this.pow_left.of_dvd_left hn).dvd_of_dvd_mul_right ⟨_,q⟩
  obtain ⟨L, hL⟩ := h
  exact ⟨1, L, one_ne_zero, fun _ => rfl, by rw [map_one, one_mul]; exact hL.symm⟩

lemma tall (p : Primes) : ∃ v : Ideal (Λ p), v.IsPrime ∧ v.height = 1 ∧ (2 : Λ p) ∉ v := by
  let v := Ideal.span {(X : Λ p)}
  have hv : v.IsPrime := (Ideal.span_singleton_prime PowerSeries.X_prime.ne_zero).mpr
    PowerSeries.X_prime
  have ht := height_prime (p := p) PowerSeries.X_prime
  have two : (2 : Λ p) ∉ v := by
    dsimp [v]
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_ofNat]
    norm_num
  exact ⟨v,hv,ht,two⟩

private lemma pay (L : Λ p) (hL : L ≠ 0)
    (eq : ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
      gauge v.primeCompl A = gauge v.primeCompl (Λ p ⧸ Ideal.span {L})) : Paid L A := by
  have ne (v : Ideal (Λ p)) [v.IsPrime] (ht : v.height = 1) (two : (2 : Λ p) ∉ v) :
      gauge v.primeCompl A ≠ ⊤ := by
    have := dvr_slot v ht
    rw [eq v ht two, (Port.scal v.primeCompl).quot_single L, idx_scalar]
    exact mt IsDiscreteValuationRing.addVal_eq_top_iff.mp
      ((map_ne_zero_iff _ (IsLocalization.injective (Localization v.primeCompl)
         v.primeCompl_le_nonZeroDivisors)).mpr hL)
  refine ⟨fun y => ?_, fun v _ ht two => ⟨eq v ht two, ne v ht two⟩⟩
  by_contra! h
  have inj : Injective (LinearMap.toSpanSingleton (Λ p) A y) :=
    (injective_iff_map_eq_zero _).mpr (fun r e => by_contra fun hr => h r hr e)
  obtain ⟨v,_,ht,two⟩ := tall p
  have := dvr_slot v ht
  apply ne v ht two
  exact top_unique (dvr_inf.symm.trans_le <| Module.length_le_of_injective _
    ((Port.scal v.primeCompl).inject (Port.std v.primeCompl A) inj))

open Port

variable {J : Ideal (Λ p)} {t : Λ p}

variable
  {D : Type} [AddCommGroup D] [Module (Λ p) D]
  {Y : Type} [AddCommGroup Y] [Module (Λ p) Y]
  {z : A} {b : ℤ_[p]}

lemma Weight.integral (w : Weight z b D) (g : A →ₗ[Λ p] Λ p) :
    ∃ (d : ℤ_[p]) (L : Λ p), d ≠ 0 ∧ (p.val ≠ 2 → d = 1) ∧ C b * L = C d * g z := by
  refine normalized _ b w.1 (fun v _ ht h2 => ?_)
  let a := std v.primeCompl A
  let r := scal v.primeCompl
  obtain ⟨-,x,(hx : _ = a.inb z),-⟩ := w.2 v ht h2
  refine ⟨a.map r g x, ?_⟩
  rw [← smul_eq_mul, ← map_smul, hx, a.on_inb]; rfl

lemma inj_line {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) {f : M →ₗ[R] R} {x : M} (hx : f x ≠ 0) : Injective f := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have eq : e x • y = e y • x := e.injective (by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm])
  exact e.injective (mul_right_cancel₀ hx (by
    rw [map_zero, zero_mul, ← smul_eq_mul, ← map_smul, ← eq, map_smul, hy, smul_zero]))

private lemma denominator {d : ℤ_[p]} (dn : d ≠ 0) (d1 : p.val ≠ 2 → d = 1)
    {v : Ideal (Λ p)} [v.IsPrime] (two : (2 : Λ p) ∉ v) :
    C d ∉ v := by
  by_cases e : p.val = 2
  · have : (p.val : Λ p) ∉ v := by simpa [e] using two
    exact horizontal_half p v this dn
  · rw [d1 e,map_one]
    exact v.primeCompl.one_mem

/-! ### Consequences of the line condition -/

private lemma loc_inj (v : Ideal (Λ p)) [v.IsPrime] :
    Injective (algebraMap (Λ p) (Localization v.primeCompl)) :=
  IsLocalization.injective _ v.primeCompl_le_nonZeroDivisors

lemma Weight.thin (w : Weight z b D) (g : A →ₗ[Λ p] Λ p) (ng : g z ≠ 0)
    (plain : ∀ r : Λ p, r ≠ 0 → ∀ x : A, r • x = 0 → x = 0) : Injective g := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨v,_,ht,h2⟩ := tall p
  obtain ⟨e⟩ := (w.2 v ht h2).1
  let a := std v.primeCompl A
  let r := scal v.primeCompl
  have nz : a.map r g (a.inb z) ≠ 0 := by
    rw [a.on_inb]
    exact ((map_ne_zero_iff _ (loc_inj v)).mpr ng)
  have ky : a.inb x = a.inb 0 := inj_line e nz (by rw [a.on_inb,a.on_inb,hx,map_zero g])
  obtain ⟨s,h⟩ := IsLocalizedModule.exists_of_eq (S := v.primeCompl) ky
  exact plain s (fun he => s.property (he ▸ v.zero_mem)) x (h.trans (smul_zero _))

private lemma idx_unit {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    {r : R} (u : IsUnit r) (x : A) :
    idx (LinearMap.toSpanSingleton R A (r • x)) = idx (LinearMap.toSpanSingleton R A x) := by
  unfold idx
  rw [LinearMap.range_toSpanSingleton,LinearMap.range_toSpanSingleton,
    Submodule.span_singleton_smul_eq u]

section
variable (w : Weight z b D) (v : Ideal (Λ p)) [v.IsPrime] (ht : v.height = 1)
  (h2 : (2 : Λ p) ∉ v)
include w ht h2

lemma Weight.cancel (r : Λ p) (nr : r ≠ 0) (x y : LocalizedModule v.primeCompl A)
    (e : r • x = r • y) : x = y := by
  rw [← algebraMap_smul (Localization v.primeCompl),
    ← algebraMap_smul (Localization v.primeCompl) r y] at e
  obtain ⟨i⟩ := (w.2 v ht h2).1
  exact i.injective (smul_right_injective _ ((map_ne_zero_iff _ (loc_inj v)).mpr nr)
    (by dsimp only; rw [← map_smul, ← map_smul, e]))

lemma Weight.clears :
    ∃ (r : Λ p) (a : A), r ∉ v ∧ C b • a = r • z := by
  let t := std v.primeCompl A
  obtain ⟨-,x,hx,-⟩ := w.2 v ht h2
  rw [algebraMap_smul] at hx
  obtain ⟨⟨a,r⟩,h⟩ := IsLocalizedModule.surj v.primeCompl t.inb x
  have e : t.inb (C b • a) = t.inb (r.val • z) := by
    rw [map_smul,map_smul, ← h, Submonoid.smul_def, smul_comm,hx]; rfl
  obtain ⟨c,hc⟩ := IsLocalizedModule.exists_of_eq (S := v.primeCompl) e
  exact ⟨c.val*r.val,c.val • a,v.primeCompl.mul_mem c.property r.property,
    by rw [smul_comm,mul_smul]; exact hc⟩

lemma Weight.price {a : A} {r : Λ p} (e : C b • a = r • z) (rv : r ∉ v) :
    gauge v.primeCompl (A ⧸ Λ p ∙ a) = gauge v.primeCompl D := by
  let t := std v.primeCompl A
  obtain ⟨-,x,hx,wt⟩ := w.2 v ht h2
  rw [algebraMap_smul] at hx
  have h : t.inb a = algebraMap (Λ p) (Localization v.primeCompl) r • x :=
    w.cancel v ht h2 (C b) ((map_ne_zero_iff _ PowerSeries.C_injective).mpr w.1) _ _ (by
      rw [← map_smul,e,map_smul,algebraMap_smul,smul_comm (C b),hx]; rfl)
  rw [t.quot_single a,h,← wt]
  exact idx_unit (IsLocalization.map_units _ (⟨r,rv⟩ : v.primeCompl)) _

end

private lemma switch (v : Ideal (Λ p)) [v.IsPrime] (r : Λ p) (rv : r ∉ v) (L : Λ p) :
    gauge v.primeCompl (Λ p ⧸ Λ p ∙ (r * L)) =
      gauge v.primeCompl (Λ p ⧸ Ideal.span {L}) := by
  let t := scal v.primeCompl
  rw [t.quot_single (r*L),t.quot_single L,← smul_eq_mul, map_smul,
    ← algebraMap_smul (Localization v.primeCompl)]
  exact idx_unit (IsLocalization.map_units _ (⟨r,rv⟩ : v.primeCompl)) _

/-! ### The four-term length calculation -/

/-- Construct the quotient sequence at a lifted representative a (r times
the zeta element). Compare its second term by division i. Then localize on
the basic open of r (and d), at height one away from two. -/
lemma receipt {f : A →ₗ[Λ p] J} (i : J →ₗ[Λ p] Λ p) [Finite (Λ p ⧸ i.range)]
    (j : Injective i) (chain : Link f Y D) (inj : Injective f)
    (w : Weight z b D) {d L : Λ p} (hz : C b * L = d * i (f z))
    (a : A) (r : Λ p) (e : C b • a = r • z) :
    ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v → r ∉ v → d ∉ v →
      gauge v.primeCompl Y = gauge v.primeCompl (Λ p ⧸ Ideal.span {L}) := by
  have ha : d * i (f a) = r * L :=
    mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).mpr w.1) (by
      have h : C b * i (f a) = r * i (f z) := by
        rw [← smul_eq_mul, ← map_smul, ← map_smul, e, map_smul, map_smul, smul_eq_mul]
      linear_combination d * h - r * hz)

  have q := chain.quotient a
  have ni := inj_compare a inj
  have cp := inj_compare (f a) j
  obtain ⟨g,ex,surj⟩ := exit_compare i (f a)

  intro v _ ht h2 rv dv
  have len := gauge_exact v.primeCompl ex cp surj
  rw [small (A := Λ p ⧸ i.range) v ht, add_zero] at len
  rw [q.cancel _ h2 ni (w.price v ht h2 e rv), ← len,
    ← switch v d dv (i (f a)), ha, switch v r rv]

/-- Given the four-term sequence and input length identity, measure the zeta class:
this picks out a series (up to denominator) with the desired length accounting. -/
theorem charge {f : A →ₗ[Λ p] J} (reach : Reaches J t)
    (chain : Link f Y D) (w : Weight z b D)
    (plain : ∀ r : Λ p, r ≠ 0 → ∀ x : A, r • x = 0 → x = 0) :
    ∃ (d : ℤ_[p]) (L : Λ p), d ≠ 0 ∧ (p.val ≠ 2 → d = 1) ∧
      C b * (t * L) = C d * (f z : Λ p) ∧ (L ≠ 0 → Paid L Y) := by
  obtain ⟨i,hi,_⟩ := reach
  obtain ⟨d,L,dn,d1,(eq : _ = C d * i (f z))⟩ := w.integral (i.comp f)
  refine ⟨d,L,dn,d1,by rw [hi, mul_left_comm, eq, mul_left_comm], fun hL => ?_⟩
  have nz : i (f z) ≠ 0 := right_ne_zero_of_mul
    (eq ▸ mul_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).mpr w.1) hL)
  have inj : Injective f :=
    fun _ _ e => w.thin (i.comp f) nz plain (congrArg i e)
  have j : Injective i :=
    fun x y e => Subtype.ext (by rw [hi x,hi y,e])
  have check := receipt i j chain inj w eq
  refine pay L hL ?_
  by_cases one : b = 1
  · -- a single quotient sequence globally
    have all := check z 1 (by rw [one,map_one])
    exact fun v _ ht h2 => all v ht h2 v.primeCompl.one_mem (denominator dn d1 h2)
  · -- use different sequences as needed
    intro v _ ht h2
    obtain ⟨r,a,rv,e⟩ := w.clears v ht h2
    exact check a r e v ht h2 rv (denominator dn d1 h2)

/-! ### Adjusting representatives of the zeta line -/

lemma Weight.twice (w : Weight z b D) : Weight z (2*b) D := by
  refine ⟨mul_ne_zero (by norm_num) w.1, fun v _ ht h2 => ?_⟩
  obtain ⟨e,x,hx,wt⟩ := w.2 v ht h2
  let ι := algebraMap (Λ p) (Localization v.primeCompl)
  obtain ⟨u,hu⟩ : IsUnit (ι 2) := IsLocalization.map_units _ (⟨_,h2⟩ : v.primeCompl)
  refine ⟨e, (↑u⁻¹ : Localization v.primeCompl) • x, ?_, ?_⟩
  · rw [map_mul,map_ofNat,map_mul,mul_comm,mul_smul,← hu,
      ← mul_smul _ (↑u⁻¹ : Localization v.primeCompl),Units.mul_inv,one_smul,hx]
  · rw [← wt]
    exact idx_unit (Units.isUnit _) _

lemma Weight.represent (w : Weight z b D) (odd : p.val ≠ 2) (e : A ≃ₗ[Λ p] Λ p) :
    ∃ y, C b • y = z ∧ Weight (p := p) y 1 D := by
  obtain ⟨d,u,-,d1,h⟩ := w.integral e.toLinearMap
  obtain ⟨y,rfl⟩ := e.surjective u
  rw [d1 odd, map_one, one_mul] at h
  have he : C b • y = z := e.injective (by rw [map_smul]; exact h)
  refine ⟨y,he,one_ne_zero,fun v _ ht h2 => ?_⟩
  let a := std v.primeCompl A
  obtain ⟨⟨j⟩,x,(hx : _ = a.inb z),wt⟩ := w.2 v ht h2
  refine ⟨⟨j⟩,x,?_,wt⟩

  rw [map_one,map_one,one_smul]
  exact w.cancel v ht h2 (C b) ((map_ne_zero_iff _ PowerSeries.C_injective).mpr w.1)
    x (a.inb y) (by rw [← algebraMap_smul (Localization v.primeCompl),hx,← map_smul a.inb,he])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Price
