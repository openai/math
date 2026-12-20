module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Frac
import Mathlib.RingTheory.Localization.NumDen

/-!
# Weights of horizontal units

A unit on horizontal points over a vertical `R` is
a unit times a (possibly negative) power of the parameter,
assuming a UFD and prime parameter.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {R : Type} [CommRing R]

/-- Horizontal unit. -/
structure HU (s : B.X.pt R) where
  val {S : Type} [CommRing S] [IsLocalRing S] {t : B.X.pt S}
    (φ : R →+* S) (h : s.map φ = t) (u : Horiz t) : S
  unit {S : Type} [CommRing S] [IsLocalRing S] {t : B.X.pt S}
    (φ : R →+* S) (h : s.map φ = t) (u : Horiz t) : IsUnit (val φ h u)
  natural {S : Type} [CommRing S] [IsLocalRing S] {t : B.X.pt S}
    (φ : R →+* S) (h : s.map φ = t) (u : Horiz t)
    {T : Type} [CommRing T] [IsLocalRing T] {t' : B.X.pt T}
    (ψ : S →+* T) (h' : t.map ψ = t') (u' : Horiz t') :
    ψ (val φ h u) = val (ψ.comp φ) (by rw [← Scheme.pt.map_map,h,h']) u'

namespace HU

private lemma is_power [UniqueFactorizationMonoid R] [IsDomain R] {a p : R}
    (ha : a ≠ 0) (hp : Prime p)
    (h : ∀ q : R, Prime q → q ∣ a → q ∣ p) :
    ∃ n : ℕ, Associated (p ^ n) a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a u =>
    use 0
    rw [pow_zero]
    exact ⟨u.unit,one_mul a⟩
  | h₃ a q na hq ih =>
    have e := hq.irreducible.associated_of_dvd hp.irreducible (h q hq (dvd_mul_right ..))
    obtain ⟨n,w⟩ := ih na (fun _ pr d => h _ pr (dvd_mul_of_dvd_right d q))
    use n+1
    rw [pow_succ']
    exact e.symm.mul_mul w

variable [IsLocalRing R] {v : B.V} {s : B.X.pt R}

/-- Unit-expression of weight `m`. -/
def Weight (hs : Over v s) (x : HU s) (m : ℤ) : Prop :=
  ∃ (i j : ℕ) (a b : R), IsUnit a ∧ IsUnit b ∧ m = i - (j : ℤ) ∧
    ∀ {T : Type} [CommRing T] [IsLocalRing T] {t : B.X.pt T}
      (φ : R →+* T) (h : s.map φ = t) (u : Horiz t),
      φ (hs.par ^ i * a) = x.val φ h u * φ (hs.par ^ j * b)

theorem exists_weight [IsDomain R] [UniqueFactorizationMonoid R]
    (hs : Over v s) (p : Prime hs.par) (x : HU s) :
    ∃ m, Weight hs x m := by
  let i := fr R
  have hi : Function.Injective i := IsFractionRing.injective ..
  have u := (hs.dense (mem_nonZeroDivisors_of_ne_zero p.ne_zero)).frac
  obtain ⟨a,⟨b,hb⟩,ab,e⟩ := IsFractionRing.exists_reduced_fraction R (x.val i rfl u)
  have eq : i a = x.val i rfl u * i b := by
    rw [← e]; exact (IsLocalization.mk'_spec _ _ _).symm
  have nb := nonZeroDivisors.ne_zero hb
  have na : a ≠ 0 := by
    rw [← map_ne_zero_iff _ hi,eq]
    exact mul_ne_zero (x.unit ..).ne_zero ((map_ne_zero_iff _ hi).mpr nb)

  have rel {T : Type} [CommRing T] [IsLocalRing T]
      (φ : R →+* T) (h : Horiz (s.map φ)) :
      φ a = x.val φ rfl h * φ b := by
    obtain ⟨L,_,_,f,g,c,hf,_,ic,rfl,e⟩ := bridge φ h i hi
    have eqL : f a = x.val f rfl hf * f b := by
      have k : (s.map f).map c = s.map i := by rw [Scheme.pt.map_map,e]
      apply ic
      rw [map_mul, x.natural _ _ _ _ k u]
      convert eq using 1
      · exact DFunLike.congr_fun e _
      · congr 1
        · congr
        · exact DFunLike.congr_fun e _
    rw [← x.natural f rfl hf g (s.map_map ..) h]
    exact (congrArg g eqL).trans (map_mul ..)

  have dp (q : R) (hq : Prime q) (d : q ∣ a ∨ q ∣ b) : q ∣ hs.par := by
    by_contra k
    let P := Ideal.span {q}
    have : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
    let f := algebraMap R (Localization.AtPrime P)
    have u (z : R) : IsUnit (f z) ↔ ¬ q ∣ z :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ P z).trans
        (not_congr Ideal.mem_span_singleton)
    have hf := (hs.horiz_map_iff f).mpr ((u _).mpr k)
    have e : q ∣ a ↔ q ∣ b := by
      rw [← not_iff_not, ← u, ← u, rel _ hf, IsUnit.mul_iff]
      exact and_iff_right (x.unit ..)
    rw [e,or_self] at d
    exact hq.not_isUnit (ab (e.mpr d) d)

  obtain ⟨n,c,hc⟩ := is_power na p (fun _ hq d => dp _ hq (.inl d))
  obtain ⟨m,d,hd⟩ := is_power nb p (fun _ hq d => dp _ hq (.inr d))
  refine ⟨_,n,m,c,d,c.isUnit,d.isUnit,rfl,?_⟩
  rintro T _ _ _ φ rfl u
  rw [hc,hd]
  exact rel _ u

variable {hs : Over v s} {x y : HU s} {m n : ℤ}

lemma Weight.map (hx : Weight hs x m)
    {S : Type} [CommRing S] [IsLocalRing S] {t : B.X.pt S}
    (φ : R →+* S) (h : s.map φ = t) (ht : Over v t) {z : HU t}
    (hz : ∀ {T : Type} [CommRing T] [IsLocalRing T] {t' : B.X.pt T}
      (ψ : S →+* T) (k : t.map ψ = t') (u : Horiz t'),
      x.val (ψ.comp φ) (by rw [← Scheme.pt.map_map,h,k]) u = z.val ψ k u) :
    Weight ht z m := by
  obtain ⟨i,j,a,b,ua,ub,rfl,e⟩ := hx
  refine ⟨i,j,φ a,φ b,ua.map _,ub.map _,rfl,?_⟩
  intro T _ _ t' ψ k u
  rw [← hz, ← hs.map_par φ h ht, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact e (ψ.comp φ) _ u

lemma Weight.compare [IsDomain R] (d : HDense s)
    (hx : Weight hs x m) (hy : Weight hs y n) (D : R)
    (e : ∀ {T : Type} [CommRing T] [IsLocalRing T] {t : B.X.pt T}
      (φ : R →+* T) (h : s.map φ = t) (u : Horiz t),
      x.val φ h u = y.val φ h u * φ D) :
    n ≤ m ∧ (m ≤ n → IsUnit D) := by
  rcases lt_or_ge n m with h|h
  · exact ⟨h.le, fun a => (h.not_ge a).elim⟩
  obtain ⟨i,j,a,b,ua,ub,rfl,hx⟩ := hx
  obtain ⟨k,l,c,g,uc,ug,rfl,hy⟩ := hy
  let φ := fr R
  have u := d.frac
  have raw :
      hs.par^(i+l) * (a*g) = hs.par^(k+j) * (c*b*D) := by
    calc
      _ = hs.par^i * a * (hs.par^l * g) := by rw [pow_add]; ac_rfl
      _ = hs.par^k * c * (hs.par^j * b) * D := by
        have hi : Function.Injective φ := IsFractionRing.injective ..
        apply hi
        rw [map_mul φ, hx φ rfl u, e φ]
        symm
        rw [map_mul φ,map_mul φ, hy φ rfl u]
        ring
      _ = _ := by rw [pow_add]; ac_rfl
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (show i+l ≤ k+j from by omega)
  have n : hs.par ≠ 0 := fun h0 =>
    ((hs.horiz_map_iff φ).mp u).ne_zero (by rw [h0,map_zero])
  rw [hp,pow_add hs.par (i+l),mul_assoc, mul_right_inj' (pow_ne_zero _ n)] at raw
  have := ua.mul ug
  rw [raw, IsUnit.mul_iff, IsUnit.mul_iff] at this
  refine ⟨?_, fun _ => this.2.2⟩
  have : p = 0 := by
    by_contra hp
    exact hs.not_unit (isUnit_of_dvd_unit (dvd_pow_self _ hp) this.1)
  omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.HU
