module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Localization.Cardinality


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam

open Nat (Primes)
open Common Patch Brand
open scoped PowerSeries.WithPiTopology

abbrev Entries (E : EC ℚ) (p : Primes) :=
  (m : Finset Primes) → Γ → E.cofShape → A p m

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {h : Γ} {S : Finset Primes}

def seat (V : Entries E p) : Γ → E.cofShape → Λ p :=
  rinse (trim p ∅) (V ∅)

lemma seat_zero : seat (0 : Entries E p) = 0 :=
  rinse_zero _

lemma seat_add (V W : Entries E p) : seat (V + W) = seat V + seat W :=
  rinse_add _ _ _

lemma seat_zsmul (a : ℤ) (V : Entries E p) : seat (a • V) = (a : Λ p) • seat V := by
  rw [seat, Pi.smul_apply, ← Int.cast_smul_eq_zsmul (A p ∅), rinse_smul, map_intCast]
  rfl

/-- An integral Euler system away from S, normalized on the axis h. -/
structure Coach (τ : Branch p) (h : Γ) (S : Finset Primes) (V : Entries E p) : Prop where
  continuous {m} : Disjoint m S → Continuous (V m)
  law {m} : Disjoint m S → Law (E.gear p (gust τ m)) (V m)
  front {m} : Disjoint m S → V m (EC.axis h) = 0
  step {m : Finset Primes} {q : Primes} (hq : q ∉ m) (hd : Disjoint (insert q m) S) :
    rinse (aug p (Finset.subset_insert q m)) (V (insert q m)) =
      E.token p (gust τ m) q • V m

namespace Coach

variable {V W : Entries E p}

lemma zero : Coach τ h S (0 : Entries E p) where
  continuous _ := continuous_const
  law _ := Law.zero
  front _ := rfl
  step _ _ := by rw [Pi.zero_apply, rinse_zero, Pi.zero_apply, smul_zero]

lemma add (v : Coach τ h S V) (w : Coach τ h S W) : Coach τ h S (V + W) where
  continuous hd := (v.continuous hd).add (w.continuous hd)
  law hd := (v.law hd).add (w.law hd)
  front hd := by simp only [Pi.add_apply, v.front hd, w.front hd, add_zero]
  step hq hd := by
    simp only [Pi.add_apply, rinse_add, v.step hq hd, w.step hq hd, smul_add]

lemma zsmul (v : Coach τ h S V) (a : ℤ) : Coach τ h S (a • V) where
  continuous {m} hd := by
    rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul (A p m)]
    exact (v.continuous hd).const_smul _
  law {m} hd := by
    rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul (A p m)]
    exact (v.law hd).smul _
  front hd := by rw [Pi.smul_apply, Pi.smul_apply, v.front hd, smul_zero]
  step {m q} hq hd := by
    rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul (A p (insert q m)), rinse_smul, v.step hq hd,
      map_intCast, smul_comm, Pi.smul_apply a, ← Int.cast_smul_eq_zsmul (A p m)]

lemma sum {ι : Type} {V : ι → Entries E p} (s : Finset ι)
    (v : ∀ i, Coach τ h S (V i)) : Coach τ h S (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s his ih => rw [Finset.sum_insert his]; exact (v i).add ih

lemma norm (v : Coach τ h S V) {m n : Finset Primes} (hs : n ⊆ m)
    (hd : Disjoint m S) (hp : p ∉ m) :
    rinse (aug p hs) (V m) = (∏ q ∈ m \ n, E.token p (gust τ n) q) • V n := by
  induction m using Finset.strongInductionOn with
  | _ m ih =>
    rcases eq_or_ne n m with rfl|hne
    · rw [Finset.sdiff_self, Finset.prod_empty, one_smul]
      funext g i; exact aug_refl ..
    obtain ⟨q, hqm, hqn⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hs hne)
    obtain ⟨m, hq, rfl⟩ : ∃ a : Finset Primes, q ∉ a ∧ insert q a = m :=
      ⟨m.erase q, Finset.notMem_erase _ _, Finset.insert_erase hqm⟩
    have hi := Finset.subset_insert q m
    have hs' : n ⊆ m := fun r hr =>
      (Finset.mem_insert.mp (hs hr)).resolve_left (fun he => hqn (he ▸ hr))
    rw [Finset.mem_insert, not_or] at hp
    have hrec := ih m (Finset.ssubset_insert hq) hs' (hd.mono_left hi) hp.2
    calc
      _ = rinse (aug p hs') (rinse (aug p hi) (V (insert q m))) := by
        funext; exact (aug_aug ..).symm
      _ = _ := by
        rw [v.step hq hd, rinse_smul, hrec, E.aug_token τ m (Ne.symm hp.1),
          Finset.insert_sdiff_of_notMem _ hqn,
          Finset.prod_insert (fun hm => hq (Finset.mem_sdiff.mp hm).1),
          smul_smul]

lemma rel (v : Coach τ h S V) (hh : E.axle p h ≠ 0) {m T : Finset Primes}
    (hd : Disjoint m S) (ht : E.Eligible p T) :
    Relative (T ∪ m) (E.gear p (gust τ m)) (V m) where
  law := v.law hd
  continuous := v.continuous hd
  quiet := (ht.mono Finset.subset_union_left).quiet_gust Finset.subset_union_right
    (v.law hd) (v.continuous hd)
  arch := E.axis_arch p _ (EC.regular_gust_map m hh) (v.law hd) (v.front hd)

lemma fund (v : Coach τ h S V) (hh : E.axle p h ≠ 0) {T : Finset Primes}
    (ht : E.Eligible p T) :
    Nonempty (Patch.Euler T (E.cof.act p) τ (seat V)) := by
  have hd {m} (u : Usable p T S m) : Disjoint m S :=
    Finset.disjoint_left.mpr fun q hq => (u q hq).2.1
  refine ⟨⟨S, V, fun _ _ => rfl, fun u => v.rel hh (hd u) ht, ?_⟩⟩
  intro m n hs u g i
  have h := v.norm hs (hd u) (fun hp => (u p hp).1 ht.mem)
  have e : (∏ q ∈ m \ n, wheel (E.cof.act p) q (algebraMap ℤ_[p] (A p n)) (gust τ n)) =
      ∏ q ∈ m \ n, E.token p (gust τ n) q := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have g := u q (Finset.mem_sdiff.mp hq).1
    exact E.wheel_token g.2.2.1 (ht.degree q g.1) _
  rw [e]
  exact congrFun (congrFun h g) i

lemma bonded (v : Coach τ h S V) (hh : E.axle p h ≠ 0)
    {y : E.cofShape → ℤ} {d : Λ p}
    (hv : E.Verse y p (wind τ) {p} d (seat V)) :
    E.Bonded τ y h d (seat V) := by
  obtain ⟨_,ht⟩ := E.exists_eligible p
  obtain ⟨e⟩ := v.fund hh ht
  have he := e.relative
  refine ⟨⟨he.continuous, he.law, hv, ?_⟩, fun h => v.fund hh h⟩
  funext i
  simp only [seat, rinse, v.front (Finset.disjoint_empty_left _), Pi.zero_apply, map_zero]

end Coach

/-! ### Normalization on an axis -/

section Fasten

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℤ_[p] R] [Algebra ℤ_[p] A]
variable (f : R →+* A) {χ : Γ →* R} {ψ : Γ →* A}
variable (hf : ∀ x, f (algebraMap _ _ x) = algebraMap ℤ_[p] A x)
variable (hm : ∀ g, f (χ g) = ψ g)

include hf hm

private lemma coin_fasten (z : Γ → E.cofShape → R) :
    Coin (E.gear p ψ) (rinse f (E.fasten p χ h z))
      ((algebraMap ℤ_[p] A (E.axle p h)) • rinse f z) := by
  have hc := (E.fasten_coin p χ h z).map f
  have he : pushC f χ = ψ := MonoidHom.ext hm
  rw [E.pushM_gear_ring p χ f hf, he, rinse_smul, hf] at hc
  exact hc

private lemma square (hh : IsRegular (algebraMap ℤ_[p] A (E.axle p h)))
    (a b : A) {z : Γ → E.cofShape → R} {w : Γ → E.cofShape → A}
    (hc : Coin (E.gear p ψ) (a • rinse f z) (a • (b • w))) (ha : IsRegular a) :
    rinse f (E.fasten p χ h z) = b • E.fasten p ψ h w := by
  suffices a • rinse f (E.fasten p χ h z) = a • (b • E.fasten p ψ h w) from
    funext fun g => funext fun i => ha.1 (congrFun (congrFun this g) i)
  apply E.axis_coin p ψ hh
  · refine ((coin_fasten f hf hm z).smul a).trans (Coin.trans ?_
      (((E.fasten_coin p ψ h w).symm.smul b).smul a))
    rw [smul_comm a, smul_comm b, smul_comm a (algebraMap _ _ _)]
    exact hc.smul _
  · funext i; simp only [Pi.smul_apply, rinse_def, EC.fasten_axis, Pi.zero_apply,
      map_zero, smul_zero]

end Fasten

def normalize (τ : Branch p) (h : Γ) (V : Entries E p) : Entries E p :=
  fun m => E.fasten p (gust τ m) h (V m)

lemma seat_normalize (V : Entries E p) :
    Coin (E.gear p (wind τ)) (seat (normalize τ h V))
      ((algebraMap _ (Λ p) (E.axle p h)) • seat V) :=
  coin_fasten (trim p ∅) (trim_algebraMap p ∅) (trim_gust τ) _

lemma coach (V : Entries E p) (hh : E.axle p h ≠ 0)
    (continuous : ∀ {m}, Disjoint m S → Continuous (V m))
    (law : ∀ {m}, Disjoint m S → Law (E.gear p (gust τ m)) (V m))
    (step : ∀ {m : Finset Primes} {q : Primes} (_ : q ∉ m), Disjoint (insert q m) S →
      ∃ a : ℕ, 0 < a ∧ Coin (E.gear p (gust τ m))
        ((a : A p m) • rinse (aug p (Finset.subset_insert q m)) (V (insert q m)))
        ((a : A p m) • E.token p (gust τ m) q • V m)) :
    Coach τ h S (normalize τ h V) where
  continuous hd := E.continuous_fasten p _ _
    (E.continuous_gear p _ (EC.continuous_gust_scalar ..) (continuous_gust τ)) (continuous hd)
  law hd := E.fasten_law p _ _ (law hd)
  front _ := E.fasten_axis ..
  step {m q} hq hd := by
    obtain ⟨a, ha, hc⟩ := step hq hd
    refine square _ (aug_algebraMap p _) (aug_gust τ _) (EC.regular_gust_map m hh) _ _ hc ?_
    rw [← map_natCast (algebraMap ℤ_[p] (A p m))]
    exact EC.regular_gust_map m (Nat.cast_ne_zero.mpr ha.ne')

/-!
### Arithmetic interpolation

Upgrade of Verse with equivariance. A package of classes with these
laws and nonzero total multiplier (after evaluation) both
supports horizontal denominator clearance and descends period ratios.
-/

variable {y : E.cofShape → ℤ} {d : Λ p}

lemma pad_ne {A : Type} [CommRing A] [IsDomain A] (f : Λ p →+* A) (hp : (p.val : A) ≠ 0)
    {x : ℤ_[p]} (hx : x ≠ 0) :
    f (algebraMap ℤ_[p] _ x) ≠ 0 := by
  rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow, map_natCast,
    map_mul, map_pow, map_natCast]
  exact mul_ne_zero (((Units.isUnit _).map _).map _).ne_zero (pow_ne_zero _ hp)

lemma pad_complex_ne (f : Λ p →+* ℂ) {x : ℤ_[p]} (hx : x ≠ 0) :
    f (algebraMap ℤ_[p] _ x) ≠ 0 := pad_ne _ (Nat.cast_ne_zero.mpr p.2.ne_zero) hx

open Cardinal in
/-- Horizontal residue fields embed in ℂ (as abstract fields). -/
lemma horizontal (v : Ideal (Λ p)) [v.IsPrime] (hp : (p.val : Λ p) ∉ v) :
    ∃ f : Λ p →+* ℂ, ∀ x, f x = 0 ↔ x ∈ v := by
  have card : #(Λ p) ≤ 𝔠 := by
    obtain ⟨i⟩ := Plate.padic_emb p.val
    have : Function.Injective (fun (x : Λ p) n => i (PowerSeries.coeff n x : ℤ_[p])) :=
      fun _ _ e => PowerSeries.ext (fun n => PadicInt.ext (i.injective (congrFun e n)))
    exact (mk_le_of_injective this).trans (by simp)
  let R := Λ p ⧸ v
  let K := FractionRing R
  let f : Λ p →+* R := Ideal.Quotient.mk v
  have : CharZero R := by
    refine charZero_of_injective_ringHom (f := f.comp (algebraMap ℤ_[p] _)) ?_
    rw [injective_iff_map_eq_zero]
    have hp' : (p.val : R) ≠ 0 := by
      rw [← map_natCast f]
      exact mt Ideal.Quotient.eq_zero_iff_mem.mp hp
    exact fun _ => not_imp_not.mp (pad_ne f hp')
  have hk : #K ≤ 𝔠 :=
    (mk_fractionRing _).le.trans
      ((mk_le_of_surjective Ideal.Quotient.mk_surjective).trans card)
  obtain ⟨j, _⟩ := Plate.extend_emb hk (Rat.castHom _) (Rat.castHom _)
    (RingHom.injective _) (RingHom.injective _)
  refine ⟨j.comp ((algebraMap R K).comp f), fun x => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, map_eq_zero_iff _ j.injective,
    map_eq_zero_iff _ (IsFractionRing.injective R K)]
  exact Ideal.Quotient.eq_zero_iff_mem

variable {z w : Γ → E.cofShape → Λ p}

/-- Arithmetic interpolation. -/
def Song (τ : Branch p) (y : E.cofShape → ℤ) (d : Λ p)
    (z : Γ → E.cofShape → Λ p) : Prop :=
  ∀ (i : Warp p) (f : Λ p →+* ℂ), EC.Test p (wind τ) i f →
    ∃ x : ℂ, E.Pass y i (fun g => f (wind τ g)) (rinse f z) (E.readingPeriod y * x) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : Γ), (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
        E.readingPeriod y * σ x =
          (σ (f (wind τ g)))⁻¹ *
            (σ (f d) * E.twS {p} (fun q => σ (f (wind τ (ratPlace q).arithFrob))))

namespace Song

lemma verse (hz : Song τ y d z) : E.Verse y p (wind τ) {p} d z := by
  intro i f hf
  obtain ⟨x, hx, hg⟩ := hz i f hf
  have he := hg (RingEquiv.refl _) 1 (fun _ => rfl)
  simp only [RingEquiv.refl_apply, map_one, inv_one, one_mul] at he
  rwa [he] at hx

lemma zero : Song τ y 0 0 := by
  intro i f hf
  refine ⟨0, ?_, by simp⟩
  rw [rinse_zero, mul_zero]
  exact EC.Pass.zero

lemma add {d' : Λ p} (hz : Song τ y d z) (hw : Song τ y d' w) :
    Song τ y (d + d') (z + w) := by
  intro i f hf
  obtain ⟨x, px, ex⟩ := hz i f hf
  obtain ⟨y, py, ey⟩ := hw i f hf
  refine ⟨x+y, ?_, ?_⟩
  · rw [rinse_add, mul_add]
    exact px.add py
  · intro σ g h
    rw [map_add, mul_add, ex σ g h, ey σ g h, map_add f, map_add σ, add_mul, mul_add]

lemma smul (hz : Song τ y d z) (a : Λ p) : Song τ y (a*d) (a • z) := by
  intro i f hf
  obtain ⟨x, hx, ex⟩ := hz i f hf
  refine ⟨f a * x, ?_, ?_⟩
  · rw [rinse_smul, mul_left_comm]
    exact hx.smul _
  · intro σ g h
    rw [map_mul, mul_left_comm, ex σ g h, map_mul f, map_mul σ, mul_assoc (σ (f a)),
      mul_left_comm]

lemma coin (hz : Song τ y d z) (hw : Coin (E.gear p (wind τ)) z w) :
    Song τ y d w := by
  obtain ⟨c, rfl⟩ := hw.symm
  suffices Song τ y 0 (post (E.gear p (wind τ)) c) by
    simpa only [add_zero] using hz.add this
  intro i f hf
  refine ⟨0, ?_, by simp⟩
  have ht := EC.Crit.of_post (S := {p}) (y := y) (continuous_wind τ) c i f hf
  simpa using ht

end Song

section Weight

variable {ι : Type} [Fintype ι] {d : ι → Λ p} {V : ι → Entries E p}

private lemma weight_law
    (L : Λ p → (Γ → E.cofShape → Λ p) → Prop)
    (zero : L 0 0) (add : ∀ {a b z w}, L a z → L b w → L (a + b) (z + w))
    (smul : ∀ {a z}, L a z → ∀ b : Λ p, L (b*a) (b • z))
    (hv : ∀ i, L (d i) (seat (V i))) (c : ι → ℤ) :
    L (∑ i, (c i : Λ p) * d i) (seat (∑ i, c i • V i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, seat_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, seat_add, seat_zsmul]
    exact add (smul (hv i) _) ih

lemma weight_song (hv : ∀ i, Song τ y (d i) (seat (V i))) (c : ι → ℤ) :
    Song τ y (∑ i, (c i : Λ p) * d i) (seat (∑ i, c i • V i)) :=
  weight_law _ Song.zero Song.add Song.smul hv c

lemma weight_verse (hv : ∀ i, E.Verse y p (wind τ) {p} (d i) (seat (V i))) (c : ι → ℤ) :
    E.Verse y p (wind τ) {p} (∑ i, (c i : Λ p) * d i) (seat (∑ i, c i • V i)) :=
  weight_law _ EC.Verse.zero EC.Verse.add EC.Verse.smul hv c

end Weight

/-- Enough arithmetic systems: can make a linear combination of their
multipliers nonzero at each complex place. -/
def Cover (τ : Branch p) (y : E.cofShape → ℤ) (h : Γ) (S : Finset Primes) : Prop :=
  ∀ f : Λ p →+* ℂ, ∃ (ι : Type) (_ : Fintype ι)
    (d : ι → Λ p) (V : ι → Entries E p) (b : ι → ℂ),
      (∀ i, Coach τ h S (V i)) ∧ (∀ i, Song τ y (d i) (seat (V i))) ∧
      ∑ i, b i * f (d i) ≠ 0

theorem Cover.liquid (k : Cover τ y h S) (hh : E.axle p h ≠ 0) : E.Liquid τ y h := by
  intro v _ hp fail
  obtain ⟨f, hf⟩ := horizontal v hp
  obtain ⟨ι, _, d, V, b, hc, hs, hk⟩ := k f
  refine hk (Finset.sum_eq_zero fun i _ => ?_)
  have hz := (hc i).bonded hh (hs i).verse
  rw [(hf _).mpr (fail _ _ hz), mul_zero]

theorem Cover.arithmetic (k : Cover τ y h S) {i : Warp p} {f : Λ p →+* ℂ}
    (hf : EC.Test p (wind τ) i f) :
    ∃ x : ℂ, ∀ (σ : ℂ ≃+* ℂ) (g : Γ),
      (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
          E.readingPeriod y * σ x = (σ (f (wind τ g)))⁻¹ *
            E.twS {p} (fun q => σ (f (wind τ (ratPlace q).arithFrob))) := by
  obtain ⟨ι, _, d, V, b, hc, hs, hk⟩ := k f
  choose x px ex using fun j => hs j i f hf
  refine ⟨(∑ j, b j * x j) / (∑ j, b j * f (d j)), fun σ g h => ?_⟩
  rw [map_div₀, ← mul_div_assoc, div_eq_iff ((map_ne_zero σ).mpr hk), map_sum, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, mul_left_comm, ex j σ g h]
  ac_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam
