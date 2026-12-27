module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Warp

/-!
# The full Euler packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Brand Finset
open scoped PowerSeries.WithPiTopology

variable (m : Finset Primes)

def tier := (∏ q ∈ m, q.val) * gConductor

instance : NeZero (tier m) :=
  ⟨mul_ne_zero (prod_ne_zero_iff.mpr (fun q _ => q.prop.ne_zero)) (NeZero.ne _)⟩

variable {m} {q : Primes}

theorem tier_empty : tier ∅ = gConductor := by simp [tier]

theorem tier_insert (hq : q ∉ m) : tier (insert q m) = q.val * tier m := by
  simp [tier, prod_insert hq, mul_assoc]

variable {p : Primes}

theorem arena_tier : arena p (tier m) = arena p gConductor ∪ m := by
  induction m using Finset.induction with
  | empty => rw [tier_empty, union_empty]
  | insert _ _ h ih => rw [tier_insert h, arena_mul, ih, union_insert]

theorem tier_dvd (hq : q ∈ m) : q.val ∣ tier m :=
  dvd_mul_of_dvd_left (dvd_prod_of_mem _ hq) _

theorem tier_mono {n} (e : n ⊆ m) : tier n ∣ tier m :=
  mul_dvd_mul_right (prod_dvd_prod_of_subset _ _ _ e) _

variable {T : Tint ℤ_[p]} (h : Seed p T) (τ : Branch p)

local instance : Tight (A p m) := Tight.of_finite (Λ p) _

theorem Seed.sight_gust (h : Seed p T) : Sight p (bias T (gust τ m)) (tier m) :=
  (h.move _).sight_tint _ _ (continuous_gust τ) (by
    intro g j hg hj he hc
    have a : tips p m g = tips p m j := by
      funext q
      have b : chip q.val.val g = chip q.val.val j := by
        rw [← dropPaint_chip (tier_dvd q.property), ← dropPaint_chip (tier_dvd q.property) j, hc]
      have b' := congrArg Subtype.val b
      simp only [val_chip] at b'
      simp only [tips_apply, tip_apply]
      rw [← gN_betaMod _ hg, ← gN_betaMod _ hj, b']
    simp only [gust_apply, val_galAux, a, gal_apply, he])

def Safe (p : Primes) (a : Gauss ℤ) :=
  Usable p (arena p gConductor) (primes (gNorm a))

variable {a : Gauss ℤ}

theorem Safe.subset (h : Safe p a m) {n} (e : n ⊆ m) : Safe p a n :=
  Usable.subset h e

theorem Safe.add (ha : Cleans p a) (h : Safe p a (insert q m)) (hq : q ∉ m) :
    (gNorm a).Coprime q.val ∧ q ≠ p ∧ ¬ q.val ∣ tier m := by
  obtain ⟨fresh, ok, ne, -⟩ := h q (mem_insert_self ..)
  have : NeZero (gNorm a) := ⟨fun e => p.prop.ne_one (by simpa [e] using ha.coprime)⟩
  refine ⟨(q.prop.coprime_iff_not_dvd.mpr ((mem_primes _).not.mp ok)).symm, ne, fun hd => ?_⟩
  have z : q ∈ arena p (tier m) := mem_arena.mpr (Or.inr hd)
  rw [arena_tier, mem_union] at z
  exact hq (z.resolve_left fresh)

theorem Safe.fits (ha : Cleans p a) (h : Safe p a m) : Fits p a (tier m) := by
  induction m using Finset.induction with
  | empty => rw [tier_empty]; exact fit ha
  | insert _ _ hq ih =>
    rw [tier_insert hq]
    exact (ih (h.subset (subset_insert ..))).mul (h.add ha hq).1

/-- Forget a prime while keeping the character fixed. -/
theorem forget_one [Algebra ℤ_[p] R] [TopologicalSpace R] [Tight R]
    {T : Tint R} (o : Gauge) (ha : Cleans p a)
    (w : Gauss ℤ) (hm : Safe p a (insert q m)) (hq : q ∉ m)
    (hs : Sight p T (tier m)) (g : Γ) :
    chord p o T a w (tier (insert q m)) g =
      fee T q * chord p o T a w (tier m) g := by
  have ht := (hm.subset (subset_insert ..)).fits ha
  obtain ⟨cop, ne, nd⟩ := hm.add ha hq
  rw [tier_insert hq, chord, chord, moment_extra _ o hs ht cop ne nd,
    moment_extra _ o hs ht.starred (by simpa) ne nd]
  ring

variable (o : Gauge) {n : Finset Primes}

theorem forget [Algebra ℤ_[p] R] [TopologicalSpace R] [Tight R]
    {T : Tint R} (ha : Cleans p a) (w : Gauss ℤ) (hm : Safe p a m)
    (e : n ⊆ m) (hs : Sight p T (tier n)) (g : Γ) :
    chord p o T a w (tier m) g =
      (∏ q ∈ m \ n, fee T q) * chord p o T a w (tier n) g := by
  conv_lhs => rw [← sdiff_union_of_subset e]
  refine Finset.induction_on' (motive := fun s => chord p o T a w (tier (s ∪ n)) g =
    (∏ q ∈ s, fee T q) * chord p o T a w (tier n) g) _ (by simp) ?_
  · intro q s qa sa hq ih
    obtain ⟨qm, qn⟩ := mem_sdiff.mp qa
    have hs' := hs.mono (tier_mono (subset_union_right (s₁ := s)))
    have ok := hm.subset (insert_subset qm
      (union_subset (sa.trans sdiff_subset) e))
    rw [insert_union, forget_one o ha w ok (by simp [hq, qn]) hs', ih, prod_insert hq, mul_assoc]

variable (T)

theorem bias_real [Algebra ℤ_[p] R] (χ : Γ →* R) (h : Seed p T)
    (e : χ c = sign τ) : (bias T χ).val c = -(sign τ : Gauss R) := by
  simp [bias_val, h.real, e]

/-- The entry at the foot. -/
def bass (a w Q : Gauss ℤ) :=
  echo (sign τ) (gCast (Λ p) Q)
    (chord p o (bias T (wind τ)) a w gConductor)

theorem Seed.chorus (ha : Cleans p a) (w Q : Gauss ℤ) (h : Seed p T) :
    ∃ e : Euler (arena p gConductor) (rep p T) τ (bass T τ o a w Q),
      ∀ m, e.entry m = echo (sign τ) (gCast (A p m) Q)
        (chord p o (bias T (gust τ m)) a w (tier m)) := by
  refine ⟨⟨primes (gNorm a), fun m => echo (sign τ) (gCast (A p m) Q)
    (chord p o (bias T (gust τ m)) a w (tier m)), ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro g i
    rw [← Function.comp_apply (f := trim p ∅), map_echo, move_chord,
      gMap_cast, move_bias _ _ _ _ (trim_gust τ), tier_empty]
    rfl
  · intro m hm
    rw [← arena_tier, crew, ← rep_bias]
    exact (music_chord o (h.sight_gust τ) (Safe.fits ha hm) w).relative
      (sign_cases τ) (bias_real T τ _ h (gust_conj τ)) _
  · intro m n e hm g i
    rw [← Function.comp_apply (f := aug p e), map_echo, move_chord,
      gMap_cast, move_bias _ _ _ _ (aug_gust τ e)]
    rw [show chord p o (bias T (gust τ n)) a w (tier m) =
      (∏ q ∈ m \ n, wheel (rep p T) q (algebraMap ℤ_[p] (A p n)) (gust τ n)) •
        chord p o (bias T (gust τ n)) a w (tier n) by
          ext j : 1
          rw [forget o ha w hm e (h.sight_gust τ), Pi.smul_apply]
          simp only [wheel_fee, ← map_prod]
          exact (Algebra.smul_def _ _).symm, echo_scale]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
